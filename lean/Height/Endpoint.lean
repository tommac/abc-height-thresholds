module

public import Height.Frey

/-!
# Endpoint obstruction from a family of primitive pairs

The statements here concern the actual rational j-height and the explicit
arithmetic tame cost. They use the height comparison in Frey.lean and do not
assume a level estimate or rational abc.
-/

@[expose] public section
namespace Frey
noncomputable section
open Real

def Saving (m : ℕ) (s : ℝ) (q : ℕ) : Prop :=
  2 ≤ q ∧ ∀ N : ℕ, ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a.Coprime b ∧ N < a+b ∧
    a+b ≤ 40^((q^2)^N) ∧ tameCost m (a*b*(a+b)) ≤
      (1-3/(m:ℝ))*log ((a+b:ℕ):ℝ) - s*N*log q + log 30

def BoundedEstimate (m : ℕ) (A : ℝ) : Prop :=
  ∃ C : ℝ, ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b →
    jHeight a b ≤ A * tameCost m (a*b*(a+b)) + C

def BoundedLogEstimate (m : ℕ) (D : ℝ) : Prop :=
  ∃ C : ℝ, ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b →
    jHeight a b ≤ coeff m * tameCost m (a*b*(a+b)) + D * log (log ((a+b:ℕ):ℝ)) + C

def endpointSlope (m : ℕ) (s : ℝ) := coeff m * s / 2

def endpointLoss (m : ℕ) (s : ℝ) :=
  endpointSlope m s * log (log 40) + coeff m * log 30 + log 256

variable {m : ℕ} {s : ℝ} {q : ℕ}

theorem coeff_pos (hm : 3 < m) : 0 < coeff m := by
  have hm' : 3 < (m:ℝ) := by exact_mod_cast hm
  have hm0 : 0 < (m:ℝ) := by linarith
  have h : 0 < (m:ℝ)-3 := by linarith
  unfold coeff
  positivity

theorem coeff_cancel (hm : 3 < m) : coeff m * (1-3/(m:ℝ)) = 6 := by
  have hm' : 3 < (m:ℝ) := by exact_mod_cast hm
  have hm0 : 0 < (m:ℝ) := by linarith
  have h : 0 < (m:ℝ)-3 := by linarith
  unfold coeff
  field_simp

theorem tameNonneg (hm : 0 < m) (n : ℕ) : 0 ≤ tameCost m n :=
  Finset.sum_nonneg fun _ hp => (weightBounds hm (Finset.mem_filter.mp hp).1).1

theorem endpointSlope_pos (hm : 3 < m) (hs : 0 < s) : 0 < endpointSlope m s :=
  div_pos (mul_pos (coeff_pos hm) hs) (by norm_num)

theorem loglog_bound {c N : ℕ} (hc : 1 < c) (hu : c ≤ 40^((q^2)^N)) :
    log (log c) ≤ N * (2 * log q) + log (log 40) := by
  have hc' : 1 < (c : ℝ) := by exact_mod_cast hc
  have hu' : (c : ℝ) ≤ 40 ^ ((q ^ 2) ^ N : ℕ) := by exact_mod_cast hu
  have hp : (0 : ℝ) < (((q ^ 2) ^ N : ℕ) : ℝ) := by
    by_contra! h
    have hz : (q ^ 2) ^ N = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast h)
    rw [hz, pow_zero] at hu
    omega
  have ht := Real.log_le_log (Real.log_pos hc')
    (Real.log_le_log (zero_lt_one.trans hc') hu')
  rw [Real.log_pow, Real.log_mul hp.ne' (Real.log_pos (by norm_num : (1 : ℝ) < 40)).ne'] at ht
  push_cast at ht
  rw [Real.log_pow, Real.log_pow, Nat.cast_ofNat] at ht
  exact ht

/-- Linear gain in the index, before transferring to the height. -/
theorem Saving.index_gap (h : Saving m s q) (hm : 3 < m) (N : ℕ) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a.Coprime b ∧ N < a+b ∧ a+b ≤ 40^((q^2)^N) ∧
      coeff m * s * log q * N - coeff m * log 30 - log 256 ≤
        jHeight a b - coeff m * tameCost m (a*b*(a+b)) := by
  obtain ⟨a,b,ha,hb,hab,hlo,hhi,hsave⟩ := h.2 N
  refine ⟨a,b,ha,hb,hab,hlo,hhi,?_⟩
  have hheight := (heightBounds ha hb hab).1
  have hcost := mul_le_mul_of_nonneg_left hsave (coeff_pos hm).le
  rw [mul_add (coeff m), mul_sub (coeff m), ← mul_assoc (coeff m) (1-3/(m:ℝ)), coeff_cancel hm] at hcost
  linarith only [hheight, hcost]

/-- A lower bound at the endpoint with every additive loss explicit. -/
theorem Saving.log_gap (h : Saving m s q) (hm : 3 < m) (hs : 0 ≤ s) (N : ℕ) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a.Coprime b ∧ N < a+b ∧ a+b ≤ 40^((q^2)^N) ∧
      endpointSlope m s * log (log ((a+b:ℕ):ℝ)) - endpointLoss m s ≤
        jHeight a b - coeff m * tameCost m (a*b*(a+b)) := by
  obtain ⟨a,b,ha,hb,hab,hlo,hhi,hgap⟩ := h.index_gap hm N
  refine ⟨a,b,ha,hb,hab,hlo,hhi,le_trans ?_ hgap⟩
  have hsl : 0 ≤ endpointSlope m s := div_nonneg (mul_nonneg (coeff_pos hm).le hs) (by norm_num)
  have hlog := mul_le_mul_of_nonneg_left (loglog_bound (by omega : 1 < a+b) hhi) hsl
  have hid : endpointSlope m s * ((N:ℝ) * (2 * log q)) = coeff m * s * log q * N := by
    unfold endpointSlope
    ring
  rw [mul_add, hid] at hlog
  unfold endpointLoss
  linarith only [hlog]

/-- This bound includes negative proposed coefficients, by nonnegativity
of the tame cost. -/
theorem Saving.below_gap (h : Saving m s q) (hm : 3 < m) (hs : 0 ≤ s) (A : ℝ) (N : ℕ) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a.Coprime b ∧ N < a+b ∧ a+b ≤ 40^((q^2)^N) ∧
      (6-max A 0 * (1-3/(m:ℝ))) * log ((a+b:ℕ):ℝ) - max A 0 * log 30 - log 256 ≤
        jHeight a b - A * tameCost m (a*b*(a+b)) := by
  obtain ⟨a,b,ha,hb,hab,hlo,hhi,hsave⟩ := h.2 N
  refine ⟨a,b,ha,hb,hab,hlo,hhi,?_⟩
  have hheight := (heightBounds ha hb hab).1
  have hq : 0 < log q := Real.log_pos (by exact_mod_cast h.1)
  have hsave' : tameCost m (a*b*(a+b)) ≤
      (1-3/(m:ℝ))*log ((a+b:ℕ):ℝ) + log 30 :=
    hsave.trans (add_le_add_left (sub_le_self _ (by positivity)) _)
  have hcost := (mul_le_mul_of_nonneg_right (le_max_left A 0)
    (tameNonneg (by omega : 0 < m) (a*b*(a+b)))).trans
      (mul_le_mul_of_nonneg_left hsave' (le_max_right A 0))
  linarith only [hheight, hcost]

/-- Every smaller coefficient fails, even if the additive constant is
allowed to depend on the level and the proposed coefficient. -/
theorem Saving.optimal (h : Saving m s q) (hm : 3 < m) (hs : 0 ≤ s)
    {A : ℝ} (hA : A < coeff m) : ¬ BoundedEstimate m A := by
  rintro ⟨C,hC⟩
  have hm' : 3 < (m:ℝ) := by exact_mod_cast hm
  have ht := (threshold (by linarith : 0 < (m:ℝ))).mpr hm'
  let d := 6 - max A 0 * (1-3/(m:ℝ))
  have hd : 0 < d := by
    have hx := mul_lt_mul_of_pos_right (max_lt hA (coeff_pos hm)) ht
    rw [coeff_cancel hm] at hx
    exact sub_pos.mpr hx
  obtain ⟨N,hN⟩ := exists_nat_gt (exp ((C + max A 0 * log 30 + log 256) / d))
  obtain ⟨a,b,ha,hb,hab,hlo,_,hgap⟩ := h.below_gap hm hs A N
  have hc : 0 < ((a+b:ℕ):ℝ) := by positivity
  have hlog := (Real.lt_log_iff_exp_lt hc).mpr (hN.trans (Nat.cast_lt.mpr hlo))
  rw [div_lt_iff₀ hd] at hlog
  unfold d at hlog
  linarith only [hlog, hgap, hC a b ha hb hab]

/-- Every logarithmic correction smaller than the explicit slope fails at
the endpoint. In particular, a positive saving forces an unbounded gap. -/
theorem Saving.log_optimal (h : Saving m s q) (hm : 3 < m) (hs : 0 ≤ s)
    {D : ℝ} (hD : D < endpointSlope m s) : ¬ BoundedLogEstimate m D := by
  rintro ⟨C,hC⟩
  obtain ⟨N,hN⟩ := exists_nat_gt (exp (exp ((C + endpointLoss m s) / (endpointSlope m s - D))))
  obtain ⟨a,b,ha,hb,hab,hlo,_,hgap⟩ := h.log_gap hm hs N
  have hc : 1 < ((a+b:ℕ):ℝ) := by exact_mod_cast (show 1 < a+b by omega)
  have hlog := (Real.lt_log_iff_exp_lt (Real.log_pos hc)).mpr
    ((Real.lt_log_iff_exp_lt (zero_lt_one.trans hc)).mpr (hN.trans (Nat.cast_lt.mpr hlo)))
  rw [div_lt_iff₀ (sub_pos.mpr hD)] at hlog
  linarith only [hlog, hgap, hC a b ha hb hab]

theorem Saving.no_endpoint (h : Saving m s q) (hm : 3 < m) (hs : 0 < s) :
    ¬ BoundedEstimate m (coeff m) := by
  rintro ⟨C,hC⟩
  apply h.log_optimal hm hs.le (endpointSlope_pos hm hs)
  exact ⟨C, by simpa using hC⟩

end
end Frey
