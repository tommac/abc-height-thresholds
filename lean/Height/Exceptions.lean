module

public import Height.PowerCost

@[expose] public section
namespace Frey
open Real

/-- Discard the primes belonging to a fixed exceptional radical R before
charging the remaining primes to the e-th root. -/
theorem exceptionCost {m e D u R : ℕ} (hm : 0 < m) (hd : e ∣ m)
    (hD : 0 < D) (hu : 0 < u) (hR : 0 < R)
    (supp : ∀ p : ℕ, p.Prime → p ∣ D → p ∣ R) :
    tameCost m (D*u^e) ≤ log R + (1-(e:ℝ)/m)*log u := by
  have hem : (e:ℝ) ≤ m := by exact_mod_cast Nat.le_of_dvd hm hd
  have hm' : 0 < (m:ℝ) := by positivity
  have hα := sub_nonneg.mpr ((div_le_one hm').mpr hem)
  let S := (D*u^e).primeFactors.filter (fun p => ¬p ∣ 2*m)
  have split := Finset.sum_filter_add_sum_filter_not S (fun p => p ∣ D) (weight m (D*u^e))
  change (∑ p ∈ S, weight m (D*u^e) p) ≤ _
  rw [← split]
  apply add_le_add
  · have bound : (∑ p ∈ S with p ∣ D, weight m (D*u^e) p) ≤ ∑ p ∈ R.primeFactors, log p := by
      refine (Finset.sum_le_sum (fun p hp => (weightBounds hm
        (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).2.1)).trans ?_
      apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun p _ _ => log_natCast_nonneg p)
      intro p hp
      obtain ⟨hp,h⟩ := Finset.mem_filter.mp hp
      have pr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
      exact Nat.mem_primeFactors.mpr ⟨pr,supp _ pr h,hR.ne'⟩
    rw [← logRad] at bound
    apply bound.trans
    apply Real.log_le_log
    · exact_mod_cast Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos :
        ∀ p ∈ R.primeFactors, 0 < p)
    · exact_mod_cast Nat.le_of_dvd hR (Nat.prod_primeFactors_dvd R)
  · let T := S.filter (fun p => ¬p ∣ D)
    have facts (p : ℕ) (hp : p ∈ T) :
        p ∈ u.primeFactors ∧ e ∣ (D*u^e).factorization p := by
      obtain ⟨h,hnd⟩ := Finset.mem_filter.mp hp
      obtain ⟨pr,hdiv,_⟩ := Nat.mem_primeFactors.mp (Finset.mem_filter.mp h).1
      refine ⟨Nat.mem_primeFactors.mpr ⟨pr, pr.dvd_of_dvd_pow
        ((pr.dvd_mul.mp hdiv).resolve_left hnd), hu.ne'⟩, ?_⟩
      rw [Nat.factorization_mul hD.ne' (pow_ne_zero _ hu.ne'), Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hnd, zero_add, Nat.factorization_pow,
        Finsupp.smul_apply, smul_eq_mul]
      exact dvd_mul_right _ _
    rw [← logFact hu.ne', Finset.mul_sum]
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (s := T) (t := u.primeFactors)
      (f := fun p => (1-(e:ℝ)/m)*((u.factorization p:ℝ)*log p))
      (fun p hp => (facts p hp).1) (fun p _ _ =>
        mul_nonneg hα (mul_nonneg (by positivity) (log_natCast_nonneg p))))
    apply Finset.sum_le_sum
    intro p hp
    obtain ⟨hp',hv⟩ := facts p hp
    have ge : (e:ℝ) ≤ (Nat.gcd m ((D*u^e).factorization p) : ℝ) := by
      exact_mod_cast Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hm) (Nat.dvd_gcd hd hv)
    have hf : (1:ℝ) ≤ u.factorization p := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hp'
      exact_mod_cast Nat.pos_of_ne_zero hp'
    apply le_trans (mul_le_mul_of_nonneg_right
      (sub_le_sub_left (div_le_div_of_nonneg_right ge hm'.le) 1) (log_natCast_nonneg p))
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (log_natCast_nonneg p) hf) hα

end Frey
