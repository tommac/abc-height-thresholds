# Logarithmic endpoint obstructions for two weighted radicals in the abc conjecture

**[certXiv · published edition 1](https://certxiv.org/abs/certxiv:2612.00105v1)**

Tom Maciejewski · [Revision manuscript](thresholds.pdf) · [LaTeX](thresholds.tex) · [Statements](CLAIMS.md) · [Axiom audit](VERIFICATION.txt) · [Kernel log](KERNEL.txt)

## What the revision adds

The triple 5⁵ + 7⁵ = 19932 starts a sequence for which the quartic factor of a signed difference of fifth powers remains 1661 times a square. An increasing power of three divides the remaining linear factor. This makes one sequence work at every eligible level.

For the residue sum at every m ≥ 5 and the gcd sum at every positive multiple of 10, a bounded error at coefficient 6m/(m−3) is impossible. Even with an added term D log log c, the coefficient D must be at least 3(m−1)/(m−3). This gives 27/7 for the gcd sum at level ten. The result is a lower bound. The corresponding upper estimates for every larger leading coefficient are conditional on rational abc.

[Article.lean](lean/Height/Article.lean) states the simultaneous bound, the two threshold equivalences, the level-ten obstruction and a limitation on using degree estimates for new factors. The last result assumes two numerical constraints on multiplicities. It leaves open methods using further arithmetic information about the factors.

## Evidence by edition

The published first edition earned TCB-0 in the [independent replay](https://certxiv.org/api/v1/jobs/job-9728d56c2bcd) at [873cb13](https://github.com/tommac/abc-height-thresholds/tree/873cb13923f77df3e5440f4453854f79f07d8d8e). The service logged 19 compiled Lean files and 50 theorem names. The 11 manuscript mappings carried paper-level evidence. The first edition's local axiom audit covered 156 named theorems and lemmas.

The distribution commit e6cda58 changed no proof inputs. Check that claim with `git diff --exit-code 873cb13 e6cda58 -- lean verify.py certxiv.json`. This revision adds nine modules and an article-level summary module. Of the 18 earlier proof modules, only the scope comment in Frey.lean changed. See [the file manifest](PROOF-SHA256.txt).

The revision has a separate local audit of 229 named theorems and lemmas in 28 modules. Run the kernel replay from the lean directory with `LEAN_NUM_THREADS=1 lake env leanchecker -v Height`. The public edition's verification applies only to that edition.

## Reproduce

Install [elan](https://github.com/leanprover/elan), Git and Python 3.10 or newer. From the root of a clean checkout run

```sh
cd lean
lake exe cache get
cd ..
python3 verify.py
```

The first run needs network access for the toolchain and pinned dependencies. The cache supplies compiled Mathlib files. The verifier builds the local library and asks Lean for the axiom dependencies of every explicitly declared theorem and lemma in the 28 modules. The audit accepts only propext, Classical.choice and Quot.sound. A clean replay checks 229 declarations. The expected toolchain is Lean 4.35.0, with Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`.

`cd lean && lake build` builds all the proofs independently of the Python audit. To inspect the precise hypotheses start with [AllSharp](lean/Height/AllSharp.lean) and [Sharp](lean/Height/Sharp.lean). The supplementary [Twists](lean/Height/Twists.lean) reduction ends at an explicitly stated Diophantine hypothesis. It is outside the proof of the paper's results.

To rebuild the PDF run `tectonic thresholds.tex`. The manuscript identifies the source of the polynomial transformations and the earlier work on stacky heights.

## Cite the published first edition

Tom Maciejewski. “[Logarithmic endpoint obstructions for two weighted radicals in the abc conjecture](https://certxiv.org/abs/certxiv:2612.00105v1).” *certXiv* (2026), certxiv:2612.00105v1. [BibTeX](citation.bib).

Use the edition link above to distinguish the first edition from this revision.
