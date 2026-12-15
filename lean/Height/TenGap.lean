module

public import Height.TenCost
public import Height.TenGrowth
public import Height.TenSign

/-! A single orbit and simultaneous logarithmic obstructions at all eligible levels. -/
@[expose] public section
namespace Frey
open Real

theorem tenAbsDiff (u v : ℤ) :
    ((v+u)^5-(v-u)^5).natAbs =
      2*u.natAbs*(u.natAbs^4+10*u.natAbs^2*v.natAbs^2+5*v.natAbs^4) := by
  rw [tenDifference, Int.natAbs_mul, Int.natAbs_mul, show (2:ℤ).natAbs = 2 by decide]
  congr 1
  apply Int.ofNat_inj.mp
  have h : 0 ≤ tenPsi u v := by unfold tenPsi; positivity
  have eq (z : ℤ) : (z.natAbs:ℤ)^4 = z^4 := by
    rw [show (4:ℕ) = 2*2 by decide, pow_mul, Int.natAbs_sq, ← pow_mul]
  rw [Int.natCast_natAbs, abs_of_nonneg h]
  simp only [Nat.cast_add, Nat.cast_mul,
    Nat.cast_pow, Nat.cast_ofNat, Int.natAbs_sq, eq]
  rfl

theorem tenFamily (N : ℕ) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a.Coprime b ∧ N < a+b ∧ a+b ≤ 2097152^(9^N) ∧
      ∀ (m : ℕ) (W : ℕ → ℝ), 5 ≤ m → TenRule m W →
        W (a*b*(a+b)) ≤ (1-3/(m:ℝ))*log ((a+b:ℕ):ℝ) -
          (1-1/(m:ℝ))*N*log 3 + log 9966 := by
  obtain ⟨u,v,w,h,hw,hs,hD,hX,hY⟩ := tenOrbitHeight N
  obtain ⟨a,b,ha,hb,hc,hl,hmax,hprod,he,hx,hy⟩ := tenSigns h
  have hhi := hmax.trans_le (max_le (max_le hX hY) hD)
  have hm := (le_max_left _ _).trans hmax.ge
  have cross := tenCross h
  have h3 : 3^(N+1) ∣ u.natAbs := by
    rw [← Int.natCast_dvd]
    push_cast
    exact h.2.2.2.1
  obtain ⟨hu,hw'⟩ := tenSizes hs
  rw [tenAbsDiff,hs] at he hprod
  rw [hs] at cross
  refine ⟨a,b,ha,hb,hc,hl,hhi,fun m W h₅ rule => ?_⟩
  rw [hprod]
  exact tenCost rule h₅ hx hy (Int.natAbs_pos.mpr h.2.2.2.2.2.2.1) hw he cross
    ((pow_dvd_pow _ (Nat.le_succ _)).trans h3) hu hw' hm

noncomputable def tenSlope (m : ℕ) : ℝ := 3*((m:ℝ)-1)/((m:ℝ)-3)

noncomputable def tenLoss (m : ℕ) : ℝ :=
  tenSlope m * log (log 2097152) + coeff m * log 9966 + log 256

theorem tenLogLog {c N : ℕ} (hc : 1 < c) (hu : c ≤ 2097152^(9^N)) :
    log (log c) ≤ N * (2 * log 3) + log (log 2097152) := by
  have hc' : 1 < (c : ℝ) := by exact_mod_cast hc
  have hu' : (c : ℝ) ≤ 2097152 ^ (9 ^ N : ℕ) := by exact_mod_cast hu
  have hp : (0:ℝ) < ((9^N:ℕ):ℝ) := by positivity
  have ht := Real.log_le_log (Real.log_pos hc')
    (Real.log_le_log (zero_lt_one.trans hc') hu')
  rw [Real.log_pow, Real.log_mul hp.ne'
    (Real.log_pos (by norm_num : (1:ℝ) < 2097152)).ne'] at ht
  push_cast at ht
  rw [Real.log_pow, show log (9:ℝ) = 2*log 3 by
    rw [show (9:ℝ) = 3^2 by norm_num, Real.log_pow, Nat.cast_ofNat]] at ht
  exact ht

theorem tenSimultaneousGap (N : ℕ) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a.Coprime b ∧ N < a+b ∧ a+b ≤ 2097152^(9^N) ∧
      ∀ (m : ℕ) (W : ℕ → ℝ), 5 ≤ m → TenRule m W →
        tenSlope m * log (log ((a+b:ℕ):ℝ)) - tenLoss m ≤
          jHeight a b - coeff m * W (a*b*(a+b)) := by
  obtain ⟨a,b,ha,hb,hc,hl,hu,h⟩ := tenFamily N
  refine ⟨a,b,ha,hb,hc,hl,hu,fun m W hm rule => ?_⟩
  have hm' : 3 < m := by omega
  have pos : 3 < (m:ℝ) := by exact_mod_cast hm'
  have mp : 0 < (m:ℝ) := by linarith
  have dg : 0 < (m:ℝ)-3 := by linarith
  have dp : 0 < tenSlope m := div_pos (by linarith) dg
  have id : coeff m * (1-1/(m:ℝ)) = 2*tenSlope m := by
    unfold coeff tenSlope
    field_simp
    ring
  have hlog := tenLogLog (N := N) (by omega : 1 < a+b) hu
  have hcst := mul_le_mul_of_nonneg_left (h m W hm rule) (coeff_pos hm').le
  rw [mul_add (coeff m), mul_sub (coeff m), ← mul_assoc (coeff m) (1-3/(m:ℝ)),
    coeff_cancel hm', ← mul_assoc (coeff m), ← mul_assoc (coeff m), id] at hcst
  unfold tenLoss
  linarith only [(heightBounds ha hb hc).1, hcst, mul_le_mul_of_nonneg_left hlog dp.le]

variable {m : ℕ} {W : ℕ → ℝ}

theorem tenObstruction (hm : 5 ≤ m) (rule : TenRule m W) {D : ℝ} (hD : D < tenSlope m) :
    ¬ ∃ C : ℝ, ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b →
      jHeight a b ≤ coeff m * W (a*b*(a+b)) + D*log (log ((a+b:ℕ):ℝ)) + C := by
  rintro ⟨C,hC⟩
  obtain ⟨N,hN⟩ := exists_nat_gt (exp (exp ((C+tenLoss m)/(tenSlope m-D))))
  obtain ⟨a,b,ha,hb,hc,hl,_,h⟩ := tenSimultaneousGap N
  have p : 1 < ((a+b:ℕ):ℝ) := by exact_mod_cast (show 1 < a+b by omega)
  have hlog := (Real.lt_log_iff_exp_lt (Real.log_pos p)).mpr
    ((Real.lt_log_iff_exp_lt (zero_lt_one.trans p)).mpr (hN.trans (Nat.cast_lt.mpr hl)))
  rw [div_lt_iff₀ (sub_pos.mpr hD)] at hlog
  linarith only [hlog,h m W hm rule,hC a b ha hb hc]

theorem tenResidueObstruction (hm : 5 ≤ m) {D : ℝ} (hD : D < tenSlope m) :
    ¬ ResidueLogEstimate m D := tenObstruction hm (tenResidueRule hm) hD

theorem tenGcdObstruction (hm : 5 ≤ m) (hd : 10 ∣ m) {D : ℝ} (hD : D < tenSlope m) :
    ¬ BoundedLogEstimate m D := tenObstruction hm (tenGcdRule hm hd) hD

theorem tenNecessary (hm : 5 ≤ m) (hd : 10 ∣ m) {A : ℝ}
    (bound : BoundedEstimate m A) : coeff m < A := by
  by_contra! h
  have pos : 5 ≤ (m:ℝ) := by exact_mod_cast hm
  have dp : 0 < tenSlope m := div_pos (by linarith) (by linarith)
  apply tenGcdObstruction hm hd dp
  obtain ⟨C,hC⟩ := bound
  refine ⟨C,fun a b ha hb hc => ?_⟩
  rw [zero_mul,add_zero]
  exact (hC a b ha hb hc).trans (add_le_add_left
    (mul_le_mul_of_nonneg_right h (tameNonneg (by omega) _)) _)

theorem tenThreshold :
    RationalABC ↔ ∀ m : ℕ, 5 ≤ m → 10 ∣ m → ∀ A : ℝ,
      BoundedEstimate m A ↔ coeff m < A := by
  refine ⟨fun abc m hm hd A => ⟨tenNecessary hm hd, fun h => ?_⟩,fun h => reverse ?_⟩
  · obtain ⟨C,b⟩ := forward abc (by omega : 3 < m) (A-coeff m) (sub_pos.mpr h)
    rw [add_sub_cancel] at b
    exact ⟨C,b⟩
  · intro X
    obtain ⟨k,hk⟩ := exists_nat_gt (max X 3)
    have h1 : X < (k:ℝ) := (le_max_left _ _).trans_lt hk
    have h2 : 3 < k := by exact_mod_cast (le_max_right _ _).trans_lt hk
    refine ⟨10*k,h1.trans_le (by exact_mod_cast (show k ≤ 10*k by omega)),?_⟩
    intro ε hε
    exact (h _ (by omega : 5 ≤ 10*k) (dvd_mul_right _ _) _).mpr
      (lt_add_of_pos_right _ hε)

end Frey
