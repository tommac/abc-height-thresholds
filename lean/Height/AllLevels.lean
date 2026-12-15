module

public import Height.Stacky

/-!
# Tripling and the residue sum at every level m > 3

At a prime with valuation e·t, the least nonnegative representative of
−e·t modulo m is at most (m−e)t when e ≤ m. This elementary estimate
works without assuming e divides m.
-/

@[expose] public section
namespace Frey
open Real

theorem negativeResidueBound {m e : ℕ} (he : e ≤ m) (t : ℕ) :
    (if m ∣ e*t then 0 else m - (e*t % m)) ≤ (m-e)*t := by
  split
  · exact Nat.zero_le _
  next hd =>
    have hpos : 0 < e*t % m := Nat.pos_of_ne_zero (fun h => hd (Nat.dvd_of_mod_eq_zero h))
    have hdiv := Nat.mod_add_div (e*t) m
    have hlt : m * (e*t / m) < m*t := by
      have := Nat.mul_le_mul_right t he
      omega
    have hq : e*t / m + 1 ≤ t := Nat.lt_of_mul_lt_mul_left hlt
    have hmul := Nat.mul_le_mul_left m hq
    rw [Nat.mul_add, Nat.mul_one] at hmul
    rw [Nat.sub_mul]
    omega

theorem residuePowerWeight {m n p e t : ℕ} (hm : 0 < m) (he : e ≤ m)
    (hv : n.factorization p = e*t) :
    residueWeight m n p ≤ (1-(e:ℝ)/m)*((t:ℝ)*log p) := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hem : (e:ℝ) ≤ m := by exact_mod_cast he
  have hα := sub_nonneg.mpr ((div_le_one hm').mpr hem)
  rw [residueWeight, hv]
  by_cases hd : m ∣ e*t
  · rw [ite_eq_left hd]
    exact mul_nonneg hα (mul_nonneg (by positivity) (Real.log_natCast_nonneg p))
  · have hnat := negativeResidueBound he t
    rw [ite_eq_right hd] at hnat ⊢
    have hr : (m:ℝ) - ((e*t % m:ℕ):ℝ) ≤ ((m:ℝ)-e) * t := by
      have hcast := Nat.cast_le (α := ℝ) |>.mpr hnat
      rw [Nat.cast_sub (Nat.mod_lt _ hm).le, Nat.cast_mul, Nat.cast_sub he] at hcast
      exact hcast
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (Real.log_natCast_nonneg p)
    field_simp
    linarith only [hr]

/-- Discard the primes belonging to a fixed exceptional radical R before
charging the remaining primes to the e-th root. -/
theorem residueExceptionCost {m e D u R : ℕ} (hm : 0 < m) (he : e ≤ m)
    (hD : 0 < D) (hu : 0 < u) (hR : 0 < R)
    (supp : ∀ p : ℕ, p.Prime → p ∣ D → p ∣ R) :
    residueCost m (D*u^e) ≤ log R + (1-(e:ℝ)/m)*log u := by
  have hem : (e:ℝ) ≤ m := by exact_mod_cast he
  have hm' : 0 < (m:ℝ) := by positivity
  have hα := sub_nonneg.mpr ((div_le_one hm').mpr hem)
  let S := (D*u^e).primeFactors.filter (fun p => ¬p ∣ 2*m)
  have split := Finset.sum_filter_add_sum_filter_not S (fun p => p ∣ D) (residueWeight m (D*u^e))
  change (∑ p ∈ S, residueWeight m (D*u^e) p) ≤ _
  rw [← split]
  apply add_le_add
  · have bound : (∑ p ∈ S with p ∣ D, residueWeight m (D*u^e) p) ≤ ∑ p ∈ R.primeFactors, log p := by
      refine (Finset.sum_le_sum (fun p hp => ?_)).trans
        (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ => log_natCast_nonneg p)
      · have hmem := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
        exact (residueWeightBounds hm hmem).2.1.trans (weightBounds hm hmem).2.1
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
        p ∈ u.primeFactors ∧ (D*u^e).factorization p = e * u.factorization p := by
      obtain ⟨h,hnd⟩ := Finset.mem_filter.mp hp
      obtain ⟨pr,hdiv,_⟩ := Nat.mem_primeFactors.mp (Finset.mem_filter.mp h).1
      refine ⟨Nat.mem_primeFactors.mpr ⟨pr, pr.dvd_of_dvd_pow
        ((pr.dvd_mul.mp hdiv).resolve_left hnd), hu.ne'⟩, ?_⟩
      rw [Nat.factorization_mul hD.ne' (pow_ne_zero _ hu.ne'), Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hnd, zero_add, Nat.factorization_pow,
        Finsupp.smul_apply, smul_eq_mul]
    rw [← logFact hu.ne', Finset.mul_sum]
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (s := T) (t := u.primeFactors)
      (f := fun p => (1-(e:ℝ)/m)*((u.factorization p:ℝ)*log p))
      (fun p hp => (facts p hp).1) (fun p _ _ =>
        mul_nonneg hα (mul_nonneg (by positivity) (log_natCast_nonneg p))))
    apply Finset.sum_le_sum
    intro p hp
    exact residuePowerWeight hm he (facts p hp).2

theorem residueCoprime {m x y : ℕ} (hx : 0 < x) (hy : 0 < y) (h : x.Coprime y) :
    residueCost m (x*y) = residueCost m x + residueCost m y := by
  have dis := h.disjoint_primeFactors
  unfold residueCost
  rw [Nat.primeFactors_mul hx.ne' hy.ne', Finset.filter_union, Finset.sum_union
    (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) dis)]
  congr 1
  · apply Finset.sum_congr rfl
    intro p hp
    have hy' : ¬p ∣ y := fun hp' => Finset.disjoint_left.mp dis (Finset.mem_filter.mp hp).1
      (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1,
        hp',hy.ne'⟩)
    simp only [residueWeight, Nat.factorization_mul hx.ne' hy.ne', Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hy', add_zero]
  · apply Finset.sum_congr rfl
    intro p hp
    have hx' : ¬p ∣ x := fun hp' => Finset.disjoint_left.mp dis.symm (Finset.mem_filter.mp hp).1
      (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1,
        hp',hx.ne'⟩)
    simp only [residueWeight, Nat.factorization_mul hx.ne' hy.ne', Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hx', zero_add]

theorem residueTriplingBound {m N a b u v : ℕ} (hm : 3 < m)
    (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) (hu : 0 < u) (hv : 0 < v)
    (hf : b*(a+b) = 10*u^4) (hs : a = (3^N*v)^2) :
    residueCost m (a*b*(a+b)) ≤
      (1-3/(m:ℝ))*log ((a+b:ℕ):ℝ) - (1-2/(m:ℝ))*N*log 3 + log 30 := by
  obtain ⟨_,hu',hv',_,_⟩ := quarticParameters (by decide : 0 < 4) (dvd_refl _) ha hb hc
    (by decide : 0 < 10) hu (by positivity) hf hs
  have hcop := hc.mul_right (Nat.coprime_self_add_right.mpr hc)
  have add : residueCost m (a*b*(a+b)) =
      residueCost m ((3^N*v)^2) + residueCost m (10*u^4) := by
    rw [mul_assoc, residueCoprime ha (by positivity) hcop, hf, hs]
  have hm0 : 0 < m := by omega
  have hm' : (4:ℝ) ≤ m := by exact_mod_cast hm
  have hpos : 0 < (m:ℝ) := by positivity
  have hβ := sub_nonneg.mpr ((div_le_one hpos).mpr hm')
  have hγ := sub_nonneg.mpr ((div_le_one hpos).mpr (by linarith : (2:ℝ) ≤ m))
  have cu := residueExceptionCost hm0 (by omega : 4 ≤ m) (by decide : 0 < 10) hu (by decide : 0 < 10) (fun _ _ h => h)
  have cv := residueExceptionCost hm0 (by omega : 2 ≤ m) (by positivity : 0 < ((3:ℕ)^N)^2)
    hv (by decide : 0 < 3) (fun _ hp h => hp.dvd_of_dvd_pow (hp.dvd_of_dvd_pow h))
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Real.log_mul (by positivity) (by positivity),
    Real.log_pow] at hv'
  have h30 : log 30 = log 3 + log 10 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  norm_num at cu cv
  rw [add, mul_pow, h30]
  simp only [div_eq_mul_inv] at cu cv hβ hγ ⊢
  linarith only [cu, cv, mul_le_mul_of_nonneg_left hu' hβ,
    mul_le_mul_of_nonneg_left hv' hγ]

/-- The tripling family supplies the same endpoint saving at every
level m > 3, including levels coprime to 2 and 3. -/
theorem allResidueFamily {m : ℕ} (hm : 3 < m) (N : ℕ) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a.Coprime b ∧ N < a+b ∧ a+b ≤ 40^(9^N) ∧
      residueCost m (a*b*(a+b)) ≤
        (1-3/(m:ℝ))*log ((a+b:ℕ):ℝ) - (1-2/(m:ℝ))*N*log 3 + log 30 := by
  obtain ⟨a,b,u,v,ha,hb,hc,hl,hu,hv,hf,hs,hh⟩ := four_large N
  exact ⟨a,b,ha,hb,hc,hl,hh,residueTriplingBound hm ha hb hc hu hv hf hs⟩

end Frey
