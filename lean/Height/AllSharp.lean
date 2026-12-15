module

public import Height.AllLevels

/-! The residue correction has a sharp obstruction at every level above three. -/
@[expose] public section
namespace Frey
open Real
variable {m : ℕ}

noncomputable def residueSlope (m : ℕ) : ℝ := 3*((m:ℝ)-2)/((m:ℝ)-3)

theorem allResidueGap (hm : 3 < m) (N : ℕ) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a.Coprime b ∧ N < a+b ∧ a+b ≤ 40^(9^N) ∧
      residueSlope m * log (log ((a+b:ℕ):ℝ)) -
        (residueSlope m * log (log 40) + coeff m * log 30 + log 256) ≤
        jHeight a b - coeff m * residueCost m (a*b*(a+b)) := by
  obtain ⟨a,b,ha,hb,hc,hl,hu,h⟩ := allResidueFamily hm N
  refine ⟨a,b,ha,hb,hc,hl,hu,?_⟩
  have pos : 3 < (m:ℝ) := by exact_mod_cast hm
  have mp : 0 < (m:ℝ) := by linarith
  have dg : 0 < (m:ℝ)-3 := by linarith
  have dp : 0 < residueSlope m := div_pos (by linarith) dg
  have id : coeff m * (1-2/(m:ℝ)) = 2*residueSlope m := by
    unfold coeff residueSlope
    field_simp
    ring
  have hlog := loglog_bound (q := 3) (N := N) (by omega : 1 < a+b) hu
  rw [Nat.cast_ofNat] at hlog
  have hcst := mul_le_mul_of_nonneg_left h (coeff_pos hm).le
  rw [mul_add (coeff m), mul_sub (coeff m), ← mul_assoc (coeff m) (1-3/(m:ℝ)),
    coeff_cancel hm, ← mul_assoc (coeff m), ← mul_assoc (coeff m), id] at hcst
  linarith only [(heightBounds ha hb hc).1, hcst, mul_le_mul_of_nonneg_left hlog dp.le]

theorem allResidueObstruction (hm : 3 < m) {D : ℝ} (hD : D < residueSlope m) :
    ¬ ResidueLogEstimate m D := by
  rintro ⟨C,hC⟩
  let K := residueSlope m * log (log 40) + coeff m * log 30 + log 256
  obtain ⟨N,hN⟩ := exists_nat_gt (exp (exp ((C+K)/(residueSlope m-D))))
  obtain ⟨a,b,ha,hb,hc,hl,_,h⟩ := allResidueGap hm N
  have p : 1 < ((a+b:ℕ):ℝ) := by exact_mod_cast (show 1 < a+b by omega)
  have hlog := (Real.lt_log_iff_exp_lt (Real.log_pos p)).mpr
    ((Real.lt_log_iff_exp_lt (zero_lt_one.trans p)).mpr (hN.trans (Nat.cast_lt.mpr hl)))
  rw [div_lt_iff₀ (sub_pos.mpr hD)] at hlog
  unfold K at hlog
  linarith only [hlog,h,hC a b ha hb hc]

theorem allResidueNecessary (hm : 3 < m) {A : ℝ} (bound : ResidueEstimate m A) :
    coeff m < A := by
  by_contra! h
  have pos : 3 < (m:ℝ) := by exact_mod_cast hm
  have dp : 0 < residueSlope m := div_pos (by linarith) (by linarith)
  apply allResidueObstruction hm dp
  obtain ⟨C,hC⟩ := bound
  refine ⟨C,fun a b ha hb hc => ?_⟩
  rw [zero_mul,add_zero]
  exact (hC a b ha hb hc).trans (add_le_add_left
    (mul_le_mul_of_nonneg_right h (residueNonneg (by omega) _)) _)

theorem allResidueThreshold :
    RationalABC ↔ ∀ m : ℕ, 3 < m → ∀ A : ℝ, ResidueEstimate m A ↔ coeff m < A := by
  constructor
  · intro abc m hm A
    refine ⟨allResidueNecessary hm, fun h => ?_⟩
    have b := residue_forward abc hm (A-coeff m) (sub_pos.mpr h)
    rwa [add_sub_cancel] at b
  · intro h
    exact residue_threshold_equivalence.mpr fun m hm _ => h m hm

end Frey
