module

public import Height.SixBound
public import Height.SixOrbit
public import Height.AllSharp

/-! A stronger lower obstruction for the gcd sum at multiples of six. -/
@[expose] public section
namespace Frey
open Real
variable {m : ℕ}

theorem sixFamily (hm : 3 < m) (hd : 6 ∣ m) (N : ℕ) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a.Coprime b ∧ N < a+b ∧ a+b ≤ 125^(9^N) ∧
      tameCost m (a*b*(a+b)) ≤
        (1-3/(m:ℝ))*log ((a+b:ℕ):ℝ) - (1-2/(m:ℝ))*N*log 3 + log 44 := by
  obtain ⟨t,r,s,ht,hr,hs,hcop,hdiv,heq,hlo,_,hhi⟩ := six_growth N
  obtain ⟨hc,h⟩ := six_cost hm hd ht hr hs hcop hdiv heq
  refine ⟨t^2,44*s^6,by positivity,by positivity,hc,?_⟩
  rw [heq]
  exact ⟨hlo,hhi,h⟩

theorem sixGap (hm : 3 < m) (hd : 6 ∣ m) (N : ℕ) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a.Coprime b ∧ N < a+b ∧ a+b ≤ 125^(9^N) ∧
      residueSlope m * log (log ((a+b:ℕ):ℝ)) -
        (residueSlope m * log (log 125) + coeff m * log 44 + log 256) ≤
        jHeight a b - coeff m * tameCost m (a*b*(a+b)) := by
  obtain ⟨a,b,ha,hb,hc,hl,hu,h⟩ := sixFamily hm hd N
  refine ⟨a,b,ha,hb,hc,hl,hu,?_⟩
  have pos : 3 < (m:ℝ) := by exact_mod_cast hm
  have mp : 0 < (m:ℝ) := by linarith
  have dg : 0 < (m:ℝ)-3 := by linarith
  have dp : 0 < residueSlope m := div_pos (by linarith) dg
  have id : coeff m * (1-2/(m:ℝ)) = 2*residueSlope m := by
    unfold coeff residueSlope
    field_simp
    ring
  have hlog := six_loglog (N := N) (by omega : 1 < a+b) hu
  have hcst := mul_le_mul_of_nonneg_left h (coeff_pos hm).le
  rw [mul_add (coeff m), mul_sub (coeff m), ← mul_assoc (coeff m) (1-3/(m:ℝ)),
    coeff_cancel hm, ← mul_assoc (coeff m), ← mul_assoc (coeff m), id] at hcst
  linarith only [(heightBounds ha hb hc).1, hcst, mul_le_mul_of_nonneg_left hlog dp.le]

theorem obstruction6 (hm : 3 < m) (hd : 6 ∣ m) {D : ℝ} (hD : D < residueSlope m) :
    ¬ BoundedLogEstimate m D := by
  rintro ⟨C,hC⟩
  let K := residueSlope m * log (log 125) + coeff m * log 44 + log 256
  obtain ⟨N,hN⟩ := exists_nat_gt (exp (exp ((C+K)/(residueSlope m-D))))
  obtain ⟨a,b,ha,hb,hc,hl,_,h⟩ := sixGap hm hd N
  have p : 1 < ((a+b:ℕ):ℝ) := by exact_mod_cast (show 1 < a+b by omega)
  have hlog := (Real.lt_log_iff_exp_lt (Real.log_pos p)).mpr
    ((Real.lt_log_iff_exp_lt (zero_lt_one.trans p)).mpr (hN.trans (Nat.cast_lt.mpr hl)))
  rw [div_lt_iff₀ (sub_pos.mpr hD)] at hlog
  unfold K at hlog
  linarith only [hlog,h,hC a b ha hb hc]

end Frey
