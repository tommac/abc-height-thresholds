# Logarithmic endpoint obstructions for two weighted radicals in the abc conjecture

**[Published in certXiv · certxiv:2612.00105v1](https://certxiv.org/abs/certxiv:2612.00105v1)**

Tom Maciejewski · [Linked PDF](thresholds.pdf) · [LaTeX](thresholds.tex) · [Claim map](CLAIMS.md) · [Local audit](VERIFICATION.txt)

For positive coprime integers a and b, put c = a + b. Two functions measure how much of the prime factorization of abc remains visible at level m. One uses gcds and one uses residues. Their difference is unbounded, but on the levels studied in the paper they have the same threshold for a bounded-error estimate for the Frey j-height.

**Unconditional result.** At the coefficient 6m/(m−3), the additive error for the residue sum is at least 3(m−2)/(m−3) times log log c up to a constant, on arbitrarily large triples for every m > 3. The gcd sum has this obstruction for multiples of four or six, and an obstruction with coefficient 3 for all multiples of three. The proof makes the relevant divisibility grow along an explicit sequence of primitive triples.

**Conditional result.** Rational abc implies sufficiency of every larger coefficient. The family of sharp threshold statements implies rational abc. The upper bound remains conditional. The paper treats explicit arithmetic sums and makes no assertion identifying a prime sum with a field discriminant.

At level six the seed 81 + 44 = 125 generates coprime triples t² + 44s⁶ = r³. At step N, the integer t is divisible by 3^(N+1) and 125^(3^N) ≤ r³ ≤ 125^(9^N). This raises the lower bound on the coefficient of log log c from 3 for the cubic construction to 4 at this level. See [the recurrence](lean/Height/SixOrbit.lean), [the prime-sum estimate](lean/Height/SixBound.lean) and [the height gap](lean/Height/SixGap.lean).

## Independent verification

certXiv awarded the paper TCB-0 following an independent Lean 4.35.0 replay. The runner reports 19 compiled files and 50 kernel-checked theorems. All seven references passed. The 11 author mappings have paper-level evidence only. See the [replay report](https://certxiv.org/api/v1/jobs/job-9728d56c2bcd) for the external check and [VERIFICATION.txt](VERIFICATION.txt) for the separate local axiom audit.

## Reproduce

Install [elan](https://github.com/leanprover/elan), Git and Python 3.10 or newer. From the root of a clean checkout run

```sh
cd lean
lake exe cache get
cd ..
python3 verify.py
```

The first run needs network access for the toolchain and pinned dependencies. The cache supplies compiled Mathlib files. The verifier builds the local library and asks Lean for the axiom dependencies of every explicitly declared theorem and lemma in the 18 modules. The audit accepts only propext, Classical.choice and Quot.sound. A clean replay checks 156 declarations. The expected toolchain is Lean 4.35.0, with Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`.

`cd lean && lake build` builds all the proofs independently of the Python audit. To inspect the precise hypotheses start with [AllSharp](lean/Height/AllSharp.lean) and [Sharp](lean/Height/Sharp.lean). The supplementary [Twists](lean/Height/Twists.lean) reduction ends at an explicitly stated Diophantine hypothesis. It is outside the proof of the paper's results.

To rebuild the PDF run `tectonic thresholds.tex`. The manuscript identifies the source of the polynomial transformations and the earlier work on stacky heights.

## Cite the article

Tom Maciejewski. “[Logarithmic endpoint obstructions for two weighted radicals in the abc conjecture](https://certxiv.org/abs/certxiv:2612.00105v1).” *certXiv* (2026), certxiv:2612.00105v1. [BibTeX](citation.bib).

The [source snapshot submitted for independent replay](https://github.com/tommac/abc-height-thresholds/tree/873cb13923f77df3e5440f4453854f79f07d8d8e) preserves the original PDF. The distribution copy above adds the permanent edition link and PDF metadata. All theorem statements, proofs and Lean sources are unchanged. Use the [article page](https://certxiv.org/abs/certxiv:2612.00105v1) for the current verification record.
