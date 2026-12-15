module

public import Height.Frey

/-!
# A character average for the tame discriminant weight

For every positive level, summing the least nonnegative corrections
to j times a valuation gives the gcd weight. The arithmetic identities
below hold for all levels, including composite levels and the trivial
level, and include the character j = 0 whose correction vanishes.
-/
@[expose] public section
namespace Frey
noncomputable section
open Real Finset

def correction (m v j : ℕ) : ℕ := (m - (j*v) % m) % m

variable {m : ℕ}

theorem correction_eq (hm : 0 < m) (v j : ℕ) :
    correction m v j = if m ∣ j*v then 0 else m - (j*v) % m := by
  rw [correction]
  by_cases hd : m ∣ j*v
  · simp [hd, Nat.mod_eq_zero_of_dvd hd]
  · rw [ite_eq_right hd]
    have h : (j*v) % m ≠ 0 := mt Nat.dvd_of_mod_eq_zero hd
    exact Nat.mod_eq_of_lt (by omega)

theorem correction_pair (hm : 0 < m) (v j : ℕ) (hj : j ≤ m) :
    correction m v j + correction m v (m-j) = if m ∣ j*v then 0 else m := by
  have a := Nat.mod_lt (j*v) hm
  have b := Nat.mod_lt ((m-j)*v) hm
  have h : (j*v % m + (m-j)*v % m) % m = 0 := by
    rw [Nat.add_mod_mod, Nat.mod_add_mod, ← Nat.add_mul, Nat.add_sub_of_le hj,
      Nat.mul_mod_right]
  have s : j*v % m + (m-j)*v % m = 0 ∨ j*v % m + (m-j)*v % m = m := by
    by_cases hl : j*v % m + (m-j)*v % m < m
    · exact Or.inl ((Nat.mod_eq_of_lt hl).symm.trans h)
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h
      omega
  rw [correction_eq hm, correction_eq hm]
  simp only [Nat.dvd_iff_mod_eq_zero]
  split_ifs <;> omega

theorem correctionSum (hm : 0 < m) (v : ℕ) :
    2 * ∑ j ∈ range m, correction m v j = m * (m - Nat.gcd m v) := by
  have hdiv (j : ℕ) : m ∣ j*v ↔ m / Nat.gcd m v ∣ j := by
    rw [Nat.div_dvd_iff_dvd_mul (Nat.gcd_dvd_left m v) (Nat.gcd_pos_of_pos_left v hm),
      Nat.mul_comm (Nat.gcd m v), Nat.dvd_mul_gcd_iff_dvd_mul]
  let q := m / Nat.gcd m v
  have count : #((range m).filter (fun j => ¬ q ∣ j+1)) = m - Nat.gcd m v := by
    have e := Finset.card_filter_add_card_filter_not (s := range m) (fun j => q ∣ j+1)
    rw [Nat.card_multiples, Finset.card_range] at e
    have hq : m / q = Nat.gcd m v := Nat.div_div_self (Nat.gcd_dvd_left m v) hm.ne'
    omega
  have reflSum : ∑ j ∈ range (m+1), correction m v (m-j) =
      ∑ j ∈ range (m+1), correction m v j := by
    simpa using Finset.sum_range_reflect (correction m v) (m+1)
  have extend : ∑ j ∈ range (m+1), correction m v j = ∑ j ∈ range m, correction m v j := by
    simp [Finset.sum_range_succ, correction]
  rw [← extend, two_mul]
  calc
    _ = ∑ j ∈ range (m+1), (correction m v j + correction m v (m-j)) := by
      rw [Finset.sum_add_distrib, reflSum]
    _ = ∑ j ∈ range (m+1), (if q ∣ j then 0 else m) := by
      exact Finset.sum_congr rfl fun j hj => by
        simp only [correction_pair hm v j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)), hdiv, q]
    _ = m * (m - Nat.gcd m v) := by
      rw [Finset.sum_range_succ', Finset.sum_ite]
      simp [count, mul_comm]

theorem correctionAverage (hm : 0 < m) (v : ℕ) :
    1 - (Nat.gcd m v : ℝ) / m =
      2 / (m : ℝ)^2 * ∑ j ∈ range m, (correction m v j : ℝ) := by
  have h := congrArg (fun n : ℕ => (n : ℝ)) (correctionSum hm v)
  have hd : Nat.gcd m v ≤ m := Nat.le_of_dvd hm (Nat.gcd_dvd_left m v)
  simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum, Nat.cast_sub hd] at h
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  field_simp
  linarith only [h]

def complement (m n j : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, p ^ correction m (n.factorization p) j

theorem logComplement (m n j : ℕ) :
    log (complement m n j : ℝ) =
      ∑ p ∈ n.primeFactors, (correction m (n.factorization p) j : ℝ) * log p := by
  rw [complement, Nat.cast_prod, Real.log_prod]
  · simp only [Nat.cast_pow, Real.log_pow]
  · exact fun p hp => by
      exact_mod_cast pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero

theorem characterAverage (hm : 0 < m) (n : ℕ) :
    cost m n = 2 / (m : ℝ)^2 * ∑ j ∈ range m, log (complement m n j : ℝ) := by
  simp_rw [logComplement]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [weight, correctionAverage hm, mul_assoc, Finset.sum_mul]

/-- At one prime this is the least amount that makes the exponent divisible by m. -/
theorem correctionLeast (hm : 0 < m) (v j : ℕ) :
    IsLeast {x : ℕ | m ∣ j*v + x} (correction m v j) := by
  rw [correction_eq hm]
  by_cases h : m ∣ j*v
  · rw [ite_eq_left h]
    exact ⟨by simpa using h, fun _ _ => Nat.zero_le _⟩
  rw [ite_eq_right h]
  have hr : j*v % m < m := Nat.mod_lt _ hm
  have h0 : j*v % m ≠ 0 := mt Nat.dvd_of_mod_eq_zero h
  constructor
  · apply Nat.dvd_of_mod_eq_zero
    rw [← Nat.mod_add_mod, Nat.add_sub_of_le hr.le, Nat.mod_self]
  · intro x hx
    have he := Nat.mod_eq_zero_of_dvd hx
    rw [← Nat.mod_add_mod] at he
    by_contra! hlt
    rw [Nat.mod_eq_of_lt (by omega)] at he
    omega

/-- The product definition is the classical least multiplier Φ_m(n^j). -/
theorem complementLeast (hm : 0 < m) {n : ℕ} (hn : 0 < n) (j : ℕ) :
    IsLeast {x : ℕ | 0 < x ∧ ∃ y : ℕ, n^j * x = y^m} (complement m n j) := by
  have pos : 0 < complement m n j :=
    Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  constructor
  · refine ⟨pos, ∏ p ∈ n.primeFactors, p ^ ((j * n.factorization p +
        correction m (n.factorization p) j) / m), ?_⟩
    have hj : n^j = ∏ p ∈ n.primeFactors, p ^ (n.factorization p * j) := by
      simp_rw [pow_mul]
      rw [Finset.prod_pow, ← Nat.prod_primeFactors_pow_factorization hn.ne']
    rw [hj, complement, ← Finset.prod_mul_distrib, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [← pow_mul, Nat.div_mul_cancel (correctionLeast hm _ _).1, ← pow_add,
      Nat.mul_comm (n.factorization p) j]
  · rintro x ⟨hx,y,hy⟩
    apply Nat.le_of_dvd hx
    apply (Nat.factorization_le_iff_dvd pos.ne' hx.ne').mp
    intro p
    have hv : m ∣ j*n.factorization p + x.factorization p := by
      have e := congrArg (fun t : ℕ => t.factorization p) hy
      simp only [Nat.factorization_mul (pow_ne_zero j hn.ne') hx.ne',
        Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at e
      exact ⟨y.factorization p, e⟩
    rw [complement, Nat.factorization_prod_apply (fun q hq =>
      pow_ne_zero _ (Nat.prime_of_mem_primeFactors hq).ne_zero)]
    have diag (q : ℕ) (hq : q ∈ n.primeFactors) :
        (q ^ correction m (n.factorization q) j).factorization p =
          if q = p then correction m (n.factorization q) j else 0 := by
      rw [(Nat.prime_of_mem_primeFactors hq).factorization_pow, Finsupp.single_apply]
    rw [Finset.sum_congr rfl diag, Finset.sum_ite_eq']
    split
    · exact (correctionLeast hm _ _).2 hv
    · exact Nat.zero_le _

/-- The same average restricted to primes away from 2m. -/
theorem tameCharacterAverage (hm : 0 < m) (n : ℕ) :
    tameCost m n = 2 / (m : ℝ)^2 * ∑ j ∈ range m,
      ∑ p ∈ n.primeFactors with ¬ p ∣ 2*m,
        (correction m (n.factorization p) j : ℝ) * log p := by
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [weight, correctionAverage hm, mul_assoc, Finset.sum_mul]

end
end Frey
