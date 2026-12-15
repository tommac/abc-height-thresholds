module

public import Height.Frey

/-!
From the explicit weighted prime sum to finitely many diagonal Fermat curves.
All factorizations and the map to rational points are unconditional. The
last implication takes finiteness of the indicated rational points as a
hypothesis. The Mordell conjecture lies outside this file.
-/
@[expose] public section
namespace Frey

/-- The m-free coefficient of n. -/
def twist (m n : ℕ) := ∏ p ∈ n.primeFactors, p ^ (n.factorization p % m)

/-- The mth root of the largest mth power dividing n, for m,n positive. -/
def powerPart (m n : ℕ) := ∏ p ∈ n.primeFactors, p ^ (n.factorization p / m)

theorem splitPower (m : ℕ) {n : ℕ} (hn : 0 < n) :
    twist m n * powerPart m n ^ m = n := by
  unfold twist powerPart
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  simp only [← pow_mul, ← pow_add, Nat.mod_add_div']
  exact Nat.prod_factorization_pow_eq_self hn.ne'

theorem twistPos (m : ℕ) {n : ℕ} (hn : 0 < n) : 0 < twist m n := by
  have h := splitPower m hn
  by_contra! h₀
  rw [Nat.eq_zero_of_le_zero h₀,zero_mul] at h
  omega

theorem powerPartPos {m n : ℕ} (hm : 0 < m) (hn : 0 < n) : 0 < powerPart m n := by
  have h := splitPower m hn
  by_contra! h₀
  rw [Nat.eq_zero_of_le_zero h₀,zero_pow hm.ne',mul_zero] at h
  omega

theorem twistValuation (m n p : ℕ) :
    (twist m n).factorization p = n.factorization p % m := by
  unfold twist
  rw [Nat.factorization_prod_apply (fun q hq =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors hq).ne_zero)]
  have diag (q : ℕ) (hq : q ∈ n.primeFactors) :
      (q ^ (n.factorization q % m)).factorization p =
        if q = p then n.factorization q % m else 0 := by
    rw [(Nat.prime_of_mem_primeFactors hq).factorization_pow, Finsupp.single_apply]
  rw [Finset.sum_congr rfl diag, Finset.sum_ite_eq']
  split
  · rfl
  · rename_i h
    have e : n.factorization p = 0 := by
      by_contra he
      exact h (Finsupp.mem_support_iff.mpr he)
    rw [e, Nat.zero_mod]

/-- The finite set of positive coefficients with exponents below m,
supported on primes no larger than N. -/
def twistSet (m N : ℕ) : Set ℕ :=
  {A | 0 < A ∧ (∀ p, A.factorization p < m) ∧ ∀ p, N < p → A.factorization p = 0}

theorem finiteTwistSet {m : ℕ} (hm : 0 < m) (N : ℕ) : (twistSet m N).Finite := by
  let f : ℕ → Fin (N+1) → Fin m :=
    fun A p => ⟨A.factorization p.val % m, Nat.mod_lt _ hm⟩
  apply Set.Finite.of_injOn (f := f) (t := Set.univ) (fun _ _ => Set.mem_univ _) _
    Set.finite_univ
  intro A hA B hB h
  apply Nat.eq_of_factorization_eq hA.1.ne' hB.1.ne'
  intro p
  by_cases hp : N < p
  · rw [hA.2.2 _ hp,hB.2.2 _ hp]
  · have e := congrArg Fin.val (congrFun h ⟨p,by omega⟩)
    change A.factorization p % m = B.factorization p % m at e
    simpa only [Nat.mod_eq_of_lt (hA.2.1 p),Nat.mod_eq_of_lt (hB.2.1 p)] using e

theorem twistMem {m n N : ℕ} (hm : 0 < m) (hn : 0 < n)
    (support : ∀ p, N < p → m ∣ n.factorization p) :
    twist m n ∈ twistSet m N := by
  refine ⟨twistPos m hn, fun p => ?_, fun p hp => ?_⟩
  · rw [twistValuation]
    exact Nat.mod_lt _ hm
  · rw [twistValuation, Nat.mod_eq_zero_of_dvd (support _ hp)]

/-- In a coprime product, the support bound descends to either factor. -/
theorem factorSupport {m a b N : ℕ} (hab : a.Coprime b)
    (support : ∀ p, N < p → m ∣ (a*b).factorization p) :
    ∀ p, N < p → m ∣ a.factorization p := by
  intro p hp
  by_cases h : a.factorization p = 0
  · rw [h]; exact dvd_zero _
  have hmem : p ∈ a.primeFactors := Finsupp.mem_support_iff.mpr h
  obtain ⟨pr,dvd,ne⟩ := Nat.mem_primeFactors.mp hmem
  rw [← Nat.factorization_eq_of_coprime_left hab
    ((Nat.mem_primeFactorsList ne).mpr ⟨pr,dvd⟩)]
  exact support p hp

theorem tripleTwists {m N a b : ℕ} (hm : 0 < m)
    (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (support : ∀ p, N < p → m ∣ (a*b*(a+b)).factorization p) :
    twist m a ∈ twistSet m N ∧ twist m b ∈ twistSet m N ∧
      twist m (a+b) ∈ twistSet m N := by
  have hc : (a*b).Coprime (a+b) :=
    (Nat.coprime_self_add_right.mpr hab).mul_left (Nat.coprime_add_self_right.mpr hab.symm)
  have h := factorSupport hc support
  refine ⟨twistMem hm ha (factorSupport hab h), twistMem hm hb ?_,
    twistMem hm (Nat.add_pos_left ha _) ?_⟩
  · apply factorSupport hab.symm
    rw [Nat.mul_comm b a]
    exact h
  · apply factorSupport hc.symm
    rw [Nat.mul_comm (a+b)]
    exact support

/-- The affine chart Z=1 of A X^m + B Y^m = C Z^m. -/
def diagonalPoints (m A B C : ℕ) : Set (ℚ × ℚ) :=
  {q | (A:ℚ)*q.1^m + (B:ℚ)*q.2^m = (C:ℚ)}

/-- The Diophantine theorem required for all twists at a fixed level. -/
def DiagonalFiniteness (m : ℕ) : Prop :=
  ∀ A B C : ℕ, 0 < A → 0 < B → 0 < C → (diagonalPoints m A B C).Finite

def chartPoint (m a b : ℕ) : ℚ × ℚ :=
  ((powerPart m a : ℚ) / powerPart m (a+b),
    (powerPart m b : ℚ) / powerPart m (a+b))

theorem chartEquation {m a b : ℕ} (hm : 0 < m) (ha : 0 < a) (hb : 0 < b) :
    chartPoint m a b ∈ diagonalPoints m (twist m a) (twist m b) (twist m (a+b)) := by
  have hc : 0 < a+b := by omega
  have hz : (powerPart m (a+b) : ℚ) ≠ 0 := by exact_mod_cast (powerPartPos hm hc).ne'
  have e : twist m a * powerPart m a ^ m + twist m b * powerPart m b ^ m =
      twist m (a+b) * powerPart m (a+b) ^ m := by
    rw [splitPower m ha, splitPower m hb, splitPower m hc]
  change (twist m a : ℚ)*((powerPart m a : ℚ)/powerPart m (a+b))^m +
    (twist m b : ℚ)*((powerPart m b : ℚ)/powerPart m (a+b))^m =
      (twist m (a+b) : ℚ)
  rw [div_pow, div_pow, ← mul_div_assoc, ← mul_div_assoc, ← add_div,
      div_eq_iff (pow_ne_zero _ hz)]
  exact_mod_cast e

def parameter (z : ℕ × ℕ) : ℚ := (z.1 : ℚ) / (z.1+z.2 : ℕ)

def chartParameter (m A C : ℕ) (q : ℚ × ℚ) : ℚ := (A:ℚ)*q.1^m / C

theorem recoverParameter (m : ℕ) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    chartParameter m (twist m a) (twist m (a+b)) (chartPoint m a b) =
      parameter (a,b) := by
  have left : (twist m a : ℚ) * (powerPart m a : ℚ)^m = (a:ℚ) := by
    exact_mod_cast splitPower m ha
  have right : (twist m (a+b) : ℚ) * (powerPart m (a+b) : ℚ)^m = ((a+b:ℕ):ℚ) := by
    exact_mod_cast splitPower m (show 0 < a+b by omega)
  change (twist m a : ℚ) * ((powerPart m a : ℚ)/powerPart m (a+b))^m /
    twist m (a+b) = (a:ℚ) / ((a+b:ℕ):ℚ)
  rw [div_pow, ← mul_div_assoc, ← div_mul_eq_div_div,
    mul_comm ((powerPart m (a+b) : ℚ)^m), left, right]

theorem parameterInj : Set.InjOn parameter {z | primitive z} := by
  rintro ⟨a,b⟩ ⟨ha,hb,hab⟩ ⟨u,v⟩ ⟨hu,hv,huv⟩ h
  change 0 < a at ha
  change 0 < b at hb
  change a.Coprime b at hab
  change 0 < u at hu
  change 0 < v at hv
  change u.Coprime v at huv
  change (a:ℚ) / ((a+b:ℕ):ℚ) = (u:ℚ) / ((u+v:ℕ):ℚ) at h
  have h' := (div_eq_div_iff (by positivity) (by positivity)).mp h
  have cross : a*(u+v) = u*(a+b) := by exact_mod_cast h'
  have eq : a*v = u*b := by nlinarith
  have h₁ : a ∣ u := hab.dvd_of_dvd_mul_right (by rw [← eq]; exact dvd_mul_right _ _)
  have h₂ : u ∣ a := huv.dvd_of_dvd_mul_right (by rw [eq]; exact dvd_mul_right _ _)
  have : a = u := Nat.dvd_antisymm h₁ h₂
  subst u
  have : v = b := Nat.eq_of_mul_eq_mul_left ha eq
  subst v
  rfl

def boundedPairs (m : ℕ) (B : ℝ) : Set (ℕ × ℕ) :=
  {z | primitive z ∧ tameCost m (z.1*z.2*(z.1+z.2)) ≤ B}

def twistParameters (m N : ℕ) : Set ℚ :=
  ⋃ A ∈ twistSet m N, ⋃ B ∈ twistSet m N, ⋃ C ∈ twistSet m N,
    chartParameter m A C '' diagonalPoints m A B C

theorem boundedMap {m : ℕ} (hm : 0 < m) (B : ℝ) :
    ∃ N : ℕ, Set.MapsTo parameter (boundedPairs m B) (twistParameters m N) := by
  obtain ⟨N,hN⟩ := boundedExceptionalSupport hm B
  refine ⟨N,?_⟩
  rintro ⟨a,b⟩ ⟨⟨ha,hb,hab⟩,cost⟩
  obtain ⟨h₁,h₂,h₃⟩ := tripleTwists hm ha hb hab (hN _ cost)
  refine Set.mem_iUnion₂.mpr ⟨twist m a,h₁,?_⟩
  refine Set.mem_iUnion₂.mpr ⟨twist m b,h₂,?_⟩
  refine Set.mem_iUnion₂.mpr ⟨twist m (a+b),h₃,?_⟩
  exact ⟨chartPoint m a b,chartEquation hm ha hb,recoverParameter m ha hb⟩

theorem finiteParameters {m N : ℕ} (hm : 0 < m)
    (fin : ∀ A ∈ twistSet m N, ∀ B ∈ twistSet m N, ∀ C ∈ twistSet m N,
      (diagonalPoints m A B C).Finite) : (twistParameters m N).Finite := by
  have h := finiteTwistSet hm N
  unfold twistParameters
  exact h.biUnion fun A hA => h.biUnion fun B hB => h.biUnion fun C hC =>
    (fin A hA B hB C hC).image _

/-- For any fixed cost bound only finitely many specified curves are
needed. Here the rational-point finiteness statement is the hypothesis
of the resulting implication. -/
theorem boundedTwistReduction {m : ℕ} (hm : 0 < m) (B : ℝ) :
    ∃ S : Set ℕ, S.Finite ∧ (∀ A ∈ S, 0 < A ∧ ∀ p, A.factorization p < m) ∧
      ((∀ A ∈ S, ∀ D ∈ S, ∀ C ∈ S, (diagonalPoints m A D C).Finite) →
        (boundedPairs m B).Finite) := by
  obtain ⟨N,hN⟩ := boundedMap hm B
  refine ⟨twistSet m N, finiteTwistSet hm N,fun _ h => ⟨h.1,h.2.1⟩,?_⟩
  intro fin
  exact Set.Finite.of_injOn hN (fun _ h₁ _ h₂ => parameterInj h₁.1 h₂.1)
    (finiteParameters hm fin)

theorem finitePairsOfDiagonal {m : ℕ} (hm : 3 < m) (fin : DiagonalFiniteness m) (B : ℝ) :
    (boundedPairs m B).Finite := by
  obtain ⟨S,_,hS,h⟩ := boundedTwistReduction (show 0 < m by omega) B
  exact h (fun A hA D hD C hC => fin A D C (hS A hA).1 (hS D hD).1 (hS C hC).1)

theorem finiteJOfDiagonal {m : ℕ} (hm : 3 < m) (fin : DiagonalFiniteness m) (B : ℝ) :
    (rationalJ '' boundedPairs m B).Finite :=
  (finitePairsOfDiagonal hm fin B).image rationalJ

end Frey
