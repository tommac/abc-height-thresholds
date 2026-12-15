module

public import Height.Sharp

/-! Height and prime-sum estimates for the (2,3,6) orbit. -/
@[expose] public section
namespace Frey
open Real

theorem six_cost {m t r s N : ℕ} (hm : 3 < m) (hd : 6 ∣ m)
    (ht : 0 < t) (hr : 0 < r) (hs : 0 < s)
    (hcop : t.Coprime (44*s)) (hdiv : 3^(N+1) ∣ t)
    (heq : t^2 + 44*s^6 = r^3) :
    (t^2).Coprime (44*s^6) ∧
    tameCost m (t^2*(44*s^6)*r^3) ≤
      (1-3/(m:ℝ))*log ((r^3:ℕ):ℝ) - (1-2/(m:ℝ))*N*log 3 + log 44 := by
  have h0 : 0 < m := by omega
  have h2 : 2 ∣ m := dvd_trans (by decide : 2 ∣ 6) hd
  have h3 : 3 ∣ m := dvd_trans (by decide : 3 ∣ 6) hd
  have hc : (t^2).Coprime (44*s^6) := by
    obtain ⟨h₁,h₂⟩ := Nat.coprime_mul_iff_right.mp hcop
    exact (h₁.mul_right (h₂.pow_right 6)).pow_left 2
  refine ⟨hc,?_⟩
  have hd' : (t^2*(44*s^6)).Coprime (r^3) := by
    rw [← heq]
    exact (Nat.coprime_self_add_right.mpr hc).mul_left
      (Nat.coprime_add_self_right.mpr hc.symm)
  rw [tameCoprime (by positivity) (by positivity) hd',
    tameCoprime (by positivity) (by positivity) hc]
  have hb := exceptionCost h0 hd (by decide : 0 < 44) hs (by decide : 0 < 44) (fun _ _ h => h)
  have hcc := supportedPowerCost h0 h3 (by decide : 0 < 1) (fun _ _ h => h.trans (one_dvd _)) hr
  obtain ⟨v,hv⟩ := (dvd_trans (pow_dvd_pow 3 (Nat.le_succ N)) hdiv)
  have hv0 : 0 < v := Nat.pos_of_mul_pos_left (hv ▸ ht : 0 < 3^N*v)
  have ha := supportedPowerCost h0 h2 (by positivity : 0 < (3^N:ℕ)^2)
    (fun p hp h => (hp.dvd_of_dvd_pow (hp.dvd_of_dvd_pow h)).trans
      (dvd_mul_of_dvd_right h3 2)) hv0
  have hlo : (3^N*v)^2 ≤ r^3 := by rw [← hv]; omega
  have hso : s^6 ≤ r^3 := by omega
  have htlog := Real.log_le_log (by positivity : (0:ℝ) < (((3^N*v)^2:ℕ):ℝ))
    (Nat.cast_le.mpr hlo)
  have hslog := Real.log_le_log (by positivity : (0:ℝ) < ((s^6:ℕ):ℝ)) (Nat.cast_le.mpr hso)
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    Real.log_mul (by positivity) (by positivity), Real.log_pow] at htlog
  rw [Nat.cast_pow, Real.log_pow] at hslog
  have hrlog : log ((r^3:ℕ):ℝ) = 3*log r := by rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]
  have mp : 0 < (m:ℝ) := by positivity
  have m6 : 6 ≤ (m:ℝ) := by exact_mod_cast Nat.le_of_dvd h0 hd
  have z2 := sub_nonneg.mpr ((div_le_one mp).mpr (by linarith : (2:ℝ) ≤ m))
  have z6 := sub_nonneg.mpr ((div_le_one mp).mpr m6)
  rw [hv,mul_pow]
  norm_num only [Nat.cast_ofNat,one_mul] at ha hb hcc htlog hslog
  rw [hrlog] at htlog hslog ⊢
  simp only [div_eq_mul_inv] at ha hb hcc z2 z6 ⊢
  linarith only [ha,hb,hcc,mul_le_mul_of_nonneg_left htlog z2,
    mul_le_mul_of_nonneg_left hslog z6]

theorem six_loglog {c N : ℕ} (hc : 1 < c) (hu : c ≤ 125^(9^N)) :
    log (log c) ≤ N * (2 * log 3) + log (log 125) := by
  have hc' : 1 < (c : ℝ) := by exact_mod_cast hc
  have hu' : (c : ℝ) ≤ 125 ^ ((3 ^ 2) ^ N : ℕ) := by
    rw [show (3:ℕ)^2 = 9 by norm_num]
    exact_mod_cast hu
  have hp : (0:ℝ) < (((3^2)^N:ℕ):ℝ) := by positivity
  have ht := Real.log_le_log (Real.log_pos hc')
    (Real.log_le_log (zero_lt_one.trans hc') hu')
  rw [Real.log_pow, Real.log_mul hp.ne'
    (Real.log_pos (by norm_num : (1:ℝ) < 125)).ne'] at ht
  push_cast at ht
  rw [Real.log_pow, show log (9:ℝ) = 2*log 3 by
    rw [show (9:ℝ) = 3^2 by norm_num, Real.log_pow, Nat.cast_ofNat]] at ht
  exact ht

end Frey
