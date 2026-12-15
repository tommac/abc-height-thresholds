module

public import Height.Frey

/-! The omitted-prime sum on products with power structure. -/
@[expose] public section
namespace Frey
open Real

theorem supportedPowerCost {m e D u : ℕ} (hm : 0 < m) (hd : e ∣ m)
    (hD0 : 0 < D) (hD : ∀ p : ℕ, p.Prime → p ∣ D → p ∣ 2*m) (hu : 0 < u) :
    tameCost m (D*u^e) ≤ (1-(e:ℝ)/m)*log u := by
  have hem : (e:ℝ) ≤ m := by exact_mod_cast Nat.le_of_dvd hm hd
  have hm' : 0 < (m:ℝ) := by positivity
  have hα := sub_nonneg.mpr ((div_le_one hm').mpr hem)
  let S := (D*u^e).primeFactors.filter (fun p => ¬p ∣ 2*m)
  have facts (p : ℕ) (hp : p ∈ S) :
      p ∈ u.primeFactors ∧ e ∣ (D*u^e).factorization p := by
    obtain ⟨h,hp'⟩ := Finset.mem_filter.mp hp
    obtain ⟨pr,hdiv,_⟩ := Nat.mem_primeFactors.mp h
    have hnd : ¬p ∣ D := fun h => hp' (hD p pr h)
    refine ⟨Nat.mem_primeFactors.mpr ⟨pr, pr.dvd_of_dvd_pow
      ((pr.dvd_mul.mp hdiv).resolve_left hnd), hu.ne'⟩, ?_⟩
    rw [Nat.factorization_mul hD0.ne' (pow_ne_zero _ hu.ne'), Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnd, zero_add, Nat.factorization_pow,
      Finsupp.smul_apply, smul_eq_mul]
    exact dvd_mul_right _ _
  rw [← logFact hu.ne', Finset.mul_sum]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (s := S) (t := u.primeFactors)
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

theorem cubeCost {m a b u : ℕ} (hm : 0 < m) (h3 : 3 ∣ m) (hu : 0 < u)
    (h : a*b*(a+b) = 6*u^3) :
    tameCost m (a*b*(a+b)) ≤ (1-3/(m:ℝ))*log ((a+b:ℕ):ℝ) := by
  have hD : 6 ∣ 2*m := Nat.mul_dvd_mul_left 2 h3
  have ht := supportedPowerCost hm h3 (by decide : 0 < 6) (fun _ _ h => h.trans hD) hu
  have hc : u ≤ a+b := by
    by_contra! hn
    have h₁ : a*b*(a+b) ≤ (a+b)^3 := by
      rw [pow_succ, sq]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega))
    have h₂ := Nat.pow_lt_pow_left hn (by decide : 3 ≠ 0)
    omega
  have hm' : (3:ℝ) ≤ m := by exact_mod_cast Nat.le_of_dvd hm h3
  have α := sub_nonneg.mpr ((div_le_one (by positivity : 0 < (m:ℝ))).mpr hm')
  rw [h]
  norm_num at ht
  exact ht.trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
    (by exact_mod_cast hc)) α)

theorem tameCoprime {m x y : ℕ} (hx : 0 < x) (hy : 0 < y) (h : x.Coprime y) :
    tameCost m (x*y) = tameCost m x + tameCost m y := by
  have dis := h.disjoint_primeFactors
  unfold tameCost
  rw [Nat.primeFactors_mul hx.ne' hy.ne', Finset.filter_union, Finset.sum_union
    (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) dis)]
  congr 1
  · apply Finset.sum_congr rfl
    intro p hp
    have hy' : ¬p ∣ y := fun hp' => Finset.disjoint_left.mp dis (Finset.mem_filter.mp hp).1
      (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1,
        hp',hy.ne'⟩)
    simp only [weight, Nat.factorization_mul hx.ne' hy.ne', Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hy', add_zero]
  · apply Finset.sum_congr rfl
    intro p hp
    have hx' : ¬p ∣ x := fun hp' => Finset.disjoint_left.mp dis.symm (Finset.mem_filter.mp hp).1
      (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1,
        hp',hx.ne'⟩)
    simp only [weight, Nat.factorization_mul hx.ne' hy.ne', Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hx', zero_add]

theorem evenPowerCost {m e D u : ℕ} (hm : 0 < m) (hd : e ∣ m) (hD : D ∣ 2*m)
    (hu : 0 < u) (N : ℕ) :
    tameCost m (D*(2^N*u)^e) ≤ (1-(e:ℝ)/m)*log u := by
  have hD0 := Nat.pos_of_dvd_of_pos hD (by positivity : 0 < 2*m)
  rw [mul_pow, ← mul_assoc]
  apply supportedPowerCost hm hd (by positivity) _ hu
  intro p pr hp
  rcases pr.dvd_mul.mp hp with h|h
  · exact h.trans hD
  · exact dvd_mul_of_dvd_left (pr.dvd_of_dvd_pow (pr.dvd_of_dvd_pow h)) _

end Frey
