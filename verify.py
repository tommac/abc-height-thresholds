"""Build the entire paper library, then audit each local theorem via Lean."""
import pathlib
import re
import subprocess
import tempfile
import sys

root = pathlib.Path(__file__).resolve().parent / "lean"
allow = {"propext", "Classical.choice", "Quot.sound"}

def check(condition, message):
    if not condition:
        raise SystemExit(message)

names = []
files = sorted((root / "Height").glob("*.lean"))
imports = (root / "Height.lean").read_text()
check(files, "No modules to audit")
for p in files:
    check(f"import Height.{p.stem}\n" in imports, f"{p.name} is missing from the root")
    src = p.read_text()
    check(not re.search(r"\b(?:sorry|admit|axiom|native_decide|unsafe)\b", src), f"Review {p.name}")
    namespace = "Frey.Transfer" if p.stem in {"Transfer", "TransferSmall"} else "Frey"
    if p.stem == "Article":
        namespace = ""
        check(not re.search(r"^namespace ", src, re.M), "Check global article statements")
    else:
        check(src.count("namespace " + namespace + "\n") == 1, f"Check namespace of {p.name}")
    decls = re.findall(r"^(?:theorem|lemma) +([^\s({]+)", src, re.M)
    check(decls, f"No theorems in {p.name}")
    names.extend((namespace + "." if namespace else "") + d for d in decls)
check(len(set(names)) == len(names), "Duplicate theorem names")
print(f"Checking {len(files)} source modules", flush=True)
subprocess.run(["lake", "env", "lean", "--version"], cwd=root, check=True)
subprocess.run(["lake", "build", "Height"], cwd=root, check=True)
with tempfile.TemporaryDirectory() as tmp:
    audit = pathlib.Path(tmp) / "Audit.lean"
    audit.write_text("import Height\n" + "".join("#print axioms " + t + "\n" for t in names))
    p = subprocess.run(["lake", "env", "lean", str(audit)], cwd=root, text=True,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print(p.stdout, end="")
    check(p.returncode == 0, "Lean audit failed")
    for t in names:
        found = re.findall(r"^'" + re.escape(t) +
            r"' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])\s*$",
            p.stdout, re.M)
        check(len(found) == 1, "Missing or repeated report for " + t)
        extra = set(filter(None, map(str.strip, found[0].split(",")))) - allow
        check(not extra, f"Unexpected axioms for {t}: {sorted(extra)}")
print(f"PASS. {len(names)} theorem reports. Only {', '.join(sorted(allow))} allowed.")
