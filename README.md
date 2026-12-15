# Logarithmic endpoint obstructions for two weighted radicals in the abc conjecture

Tom Maciejewski · [Preprint](thresholds.pdf) · [LaTeX](thresholds.tex) · [Claim map](CLAIMS.md) · [Local audit](VERIFICATION.txt)

For positive coprime integers a and b, put c = a + b. Two functions measure how much of the prime factorization of abc remains visible at level m. One uses gcds and one uses residues. Their difference is unbounded, but on the levels studied in the paper they have the same threshold for a bounded-error estimate for the Frey j-height.

**Unconditional result.** At the coefficient 6m/(m−3), the additive error for the residue sum is at least 3(m−2)/(m−3) times log log c up to a constant, on arbitrarily large triples for every m > 3. The gcd sum has this obstruction for multiples of four, and an obstruction with coefficient 3 for multiples of three. The proof makes the relevant divisibility grow along an explicit sequence of primitive triples.

**Conditional result.** Rational abc implies sufficiency of every larger coefficient. The family of sharp threshold statements implies rational abc. The upper bound remains conditional. The paper treats explicit arithmetic sums and makes no assertion identifying a prime sum with a field discriminant.

## Reproduce

Install [elan](https://github.com/leanprover/elan), Git and Python 3.10 or newer. From the root of a clean checkout run

```sh
cd lean
lake exe cache get
cd ..
python3 verify.py
```

The first run needs network access for the toolchain and pinned dependencies. The cache supplies compiled Mathlib files. The verifier builds the local library and asks Lean for the axiom dependencies of every explicitly declared theorem and lemma in the 15 modules. The audit accepts only propext, Classical.choice and Quot.sound. A clean replay checks 144 declarations. The expected toolchain is Lean 4.35.0, with Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`.

`cd lean && lake build` builds all the proofs independently of the Python audit. To inspect the precise hypotheses start with [AllSharp](lean/Height/AllSharp.lean) and [Sharp](lean/Height/Sharp.lean). The supplementary [Twists](lean/Height/Twists.lean) reduction ends at an explicitly stated Diophantine hypothesis. It is outside the proof of the paper's results.

To rebuild the PDF run `tectonic thresholds.tex`. The manuscript identifies the source of the polynomial transformations and the earlier work on stacky heights. OpenAI Codex assisted with the research, writing and Lean implementation. This release is a preprint.
