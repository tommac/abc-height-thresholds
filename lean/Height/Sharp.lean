module

public import Height.Families
public import Height.Four
public import Height.Endpoint

/-! Unconditional lower obstructions and conditional sufficiency for the prime sum. -/
@[expose] public section
namespace Frey
open Real
variable {m : ℕ}

theorem saving3 (hm : 3 < m) (hd : 3 ∣ m) :
    Saving m (1-3/(m:ℝ)) 2 := by
  refine ⟨by decide,fun N => ?_⟩
  obtain ⟨a,b,ha,hb,hc,hl,hh,ht⟩ := cubicFamily (by omega : 0 < m) hd N
  refine ⟨a,b,ha,hb,hc,hl,hh.trans (Nat.pow_le_pow_left (by decide : 16 ≤ 40) _),?_⟩
  rw [Nat.cast_ofNat]
  exact ht.trans (le_add_of_nonneg_right (Real.log_nonneg (by norm_num)))

theorem saving4 (hm : 3 < m) (hd : 4 ∣ m) :
    Saving m (1-2/(m:ℝ)) 3 := by
  refine ⟨by decide,fun N => ?_⟩
  obtain ⟨a,b,u,v,ha,hb,hc,hl,hu,hv,hf,hs,hh⟩ := four_large N
  refine ⟨a,b,ha,hb,hc,hl,hh,?_⟩
  rw [Nat.cast_ofNat]
  exact triplingBound (by omega : 0 < m) hd ha hb hc hu hv hf hs

theorem obstruction3 (hm : 3 < m) (hd : 3 ∣ m) {D : ℝ} (hlt : D < 3) :
    ¬ BoundedLogEstimate m D := by
  have pos : 3 < (m:ℝ) := by exact_mod_cast hm
  apply (saving3 hm hd).log_optimal hm
    ((threshold (by linarith : 0 < (m:ℝ))).mpr pos).le
  rwa [endpointSlope, coeff_cancel hm, show (6:ℝ)/2 = 3 by norm_num]

theorem obstruction4 (hm : 3 < m) (hd : 4 ∣ m) {D : ℝ}
    (hlt : D < 3*((m:ℝ)-2)/((m:ℝ)-3)) : ¬ BoundedLogEstimate m D := by
  have pos : 3 < (m:ℝ) := by exact_mod_cast hm
  have mp : 0 < (m:ℝ) := by linarith
  have dg : 0 < (m:ℝ)-3 := by linarith
  apply (saving4 hm hd).log_optimal hm
    (sub_nonneg.mpr ((div_le_one mp).mpr (by linarith)))
  have h : endpointSlope m (1-2/(m:ℝ)) = 3*((m:ℝ)-2)/((m:ℝ)-3) := by
    unfold endpointSlope coeff
    field_simp
    ring
  rwa [h]

theorem necessary (hm : 3 < m) (hd : 3 ∣ m ∨ 4 ∣ m) {A : ℝ}
    (bound : BoundedEstimate m A) : coeff m < A := by
  have pos : 3 < (m:ℝ) := by exact_mod_cast hm
  by_contra! h
  have bad : ¬BoundedLogEstimate m 0 := by
    rcases hd with hd|hd
    · exact obstruction3 hm hd (by norm_num)
    · exact obstruction4 hm hd (div_pos (by linarith) (by linarith))
  apply bad
  obtain ⟨C,hC⟩ := bound
  refine ⟨C,fun a b ha hb hc => ?_⟩
  rw [zero_mul,add_zero]
  exact (hC a b ha hb hc).trans (add_le_add_left
    (mul_le_mul_of_nonneg_right h (tameNonneg (by omega) _)) _)

theorem sharp (abc : RationalABC) (hm : 3 < m) (hd : 3 ∣ m ∨ 4 ∣ m) (A : ℝ) :
    BoundedEstimate m A ↔ coeff m < A := by
  refine ⟨necessary hm hd, fun h => ?_⟩
  obtain ⟨C,b⟩ := forward abc hm (A-coeff m) (sub_pos.mpr h)
  rw [add_sub_cancel] at b
  exact ⟨C,b⟩

theorem thresholdEquivalence :
    RationalABC ↔ ∀ m : ℕ, 3 < m → (3 ∣ m ∨ 4 ∣ m) →
      ∀ A : ℝ, BoundedEstimate m A ↔ coeff m < A := by
  refine ⟨fun abc _ hm hd => sharp abc hm hd,fun h => reverse ?_⟩
  intro X
  obtain ⟨k,hk⟩ := exists_nat_gt (max X 3)
  have h1 : X < (k:ℝ) := (le_max_left _ _).trans_lt hk
  have h2 : 3 < k := by exact_mod_cast (le_max_right _ _).trans_lt hk
  have h3 : 3 < 3*k := by omega
  refine ⟨3*k,h1.trans_le (by exact_mod_cast (show k ≤ 3*k by omega)),?_⟩
  intro ε he
  exact (h _ h3 (Or.inl (dvd_mul_right _ _)) _).mpr (lt_add_of_pos_right _ he)

end Frey
