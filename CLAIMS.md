# Statements checked by Lean

The six article statements in [Article.lean](lean/Height/Article.lean) are global. The remaining identifiers use the namespace `Frey` or `Frey.Transfer`. The two main definitions are `tameCost` (gcd sum) and `residueCost` (residue sum), both omitting primes dividing 2m. All bounds use natural logarithms.

| Paper statement | Entry points | Scope |
| --- | --- | --- |
| Theorem 1.1, simultaneous fifth-power bounds | [weightedRadicalSimultaneousGap, weightedRadicalEndpoint, weightedRadicalLevelTen](lean/Height/Article.lean) | One sequence for the residue sum at all m ≥ 5 and the gcd sum at multiples of ten |
| Proposition 3.3 | [tenStep](lean/Height/TenOrbit.lean), [tenOrbitHeight](lean/Height/TenGrowth.lean), [tenSigns, tenCross](lean/Height/TenSign.lean) | Explicit seed, primitivity, quartic identity, height and signed rearrangement |
| Lemma 4.1, fifth powers | [tenCost](lean/Height/TenCost.lean), [tenFamily](lean/Height/TenGap.lean) | Weights with the stated estimates for powers 1, 2 and 5 |
| Theorem 5.1 | [weightedRadicalTransfer](lean/Height/Article.lean), [transfer_limit](lean/Height/Transfer.lean), [four_exact](lean/Height/TransferSmall.lean) | Numerical degree and fibre conditions are explicit assumptions |
| Theorem 1.1, residue sum | [allResidueGap, allResidueObstruction, allResidueNecessary](lean/Height/AllSharp.lean) | Every m > 3, unconditional |
| Theorem 1.1, gcd sum | [saving3, saving4, obstruction3, obstruction4, necessary](lean/Height/Sharp.lean) with [Saving.log_gap](lean/Height/Endpoint.lean) | Multiples of 3 or 4 above 3, unconditional |
| Theorem 1.1, stronger gcd bound for multiples of six | [sixGap, obstruction6](lean/Height/SixGap.lean) | Unconditional. At m = 6 every logarithmic correction coefficient below 4 fails. |
| Theorem 1.2 | [weightedRadicalResidueThreshold, weightedRadicalGcdThreshold](lean/Height/Article.lean), [tenThreshold](lean/Height/TenGap.lean) | Equivalences, with rational abc a proposition in the statements |
| Unbounded levels | [reverse, forward](lean/Height/Frey.lean), [residue_reverse, residue_forward](lean/Height/Stacky.lean) | Requires the stated level estimates for the reverse implication |
| Lemma 2.1 | [invariants, jFraction, cancellation, heightBounds, squeeze, omission](lean/Height/Frey.lean), [residue_squeeze, residue_triple, residue_unbounded_gap](lean/Height/Stacky.lean) | Heights and prime sums on integers |
| Proposition 2.2 | [complementLeast, correctionSum, characterAverage, tameCharacterAverage](lean/Height/Character.lean) | Exact finite sums for all positive levels |
| Proposition 3.1 | [orbit_step_even](lean/Height/Orbit.lean), [cubic_iterate](lean/Height/CubeOrbit.lean), [four_growth](lean/Height/Four.lean) | Existence at every index with product, divisibility, coprimality and height constraints |
| Proposition 3.2 | [sixIdentity, sixCoprime, six_growth](lean/Height/SixOrbit.lean) | Positive primitive triples from the (2,3,6) iteration with index-dependent divisibility and two-sided size bounds |
| Lemma 4.1 | [cubicFamily, triplingBound](lean/Height/Families.lean), [allResidueFamily](lean/Height/AllLevels.lean), [six_cost](lean/Height/SixBound.lean), [sixFamily](lean/Height/SixGap.lean) | The factors of 2 and 3 yield the logarithmic savings |
| Equation (7) | [supportedPowerCost, evenPowerCost](lean/Height/PowerCost.lean), [exceptionCost](lean/Height/Exceptions.lean), [residueExceptionCost](lean/Height/AllLevels.lean) | The residue inequality only needs e ≤ m |

[Quartic](lean/Height/Quartic.lean) supplies another integer family. [Twists](lean/Height/Twists.lean) proves the reduction from bounded gcd cost to a finite collection of diagonal equations. Its final finiteness implications require `DiagonalFiniteness` as a premise. Neither module supplies a proof of Faltings's theorem. No geometric or analytic statement from another draft is asserted here.
