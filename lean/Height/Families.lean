module

public import Height.CubeOrbit
public import Height.Quartic
public import Height.Exceptions

@[expose] public section
namespace Frey
open Real

theorem cubicFamily {m : ℕ} (hm : 0 < m) (h3 : 3 ∣ m) (N : ℕ) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a.Coprime b ∧ N < a+b ∧ a+b ≤ 16^(4^N) ∧
      tameCost m (a*b*(a+b)) ≤
        (1-3/(m:ℝ))*log ((a+b:ℕ):ℝ) - (1-3/(m:ℝ))*N*log 2 := by
  obtain ⟨a,b,u,ha,hb,hc,hl,hu,hf,hh⟩ := cubic_large N
  refine ⟨a,b,ha,hb,hc,hl,hh,?_⟩
  have dv : 6 ∣ 2*m := Nat.mul_dvd_mul_left 2 h3
  have ht := evenPowerCost hm h3 dv hu N
  have hm' : (3:ℝ) ≤ m := by exact_mod_cast Nat.le_of_dvd hm h3
  have hα := sub_nonneg.mpr ((div_le_one (by positivity : 0 < (m:ℝ))).mpr hm')
  have hsize : 2^N*u ≤ a+b := by
    by_contra! hn
    have h₁ : a*b*(a+b) ≤ (a+b)^3 := by
      rw [pow_succ, sq]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega))
    have h₂ := Nat.pow_lt_pow_left hn (by decide : 3 ≠ 0)
    omega
  have hlog := Real.log_le_log (by positivity : (0:ℝ) < ((2^N*u:ℕ):ℝ))
    (Nat.cast_le.mpr hsize)
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Real.log_mul (by positivity) (by positivity),
    Real.log_pow] at hlog
  rw [hf]
  norm_num at ht
  linarith only [ht,mul_le_mul_of_nonneg_left hlog hα]

theorem quarticParameters {m a b u v D : ℕ} (hm : 0 < m) (h4 : 4 ∣ m)
    (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) (hD : 0 < D)
    (hu : 0 < u) (hv : 0 < v) (prod : b*(a+b) = D*u^4) (sq : a = v^2) :
    tameCost m (a*b*(a+b)) = tameCost m (v^2) + tameCost m (D*u^4) ∧
    2*log u ≤ log ((a+b:ℕ):ℝ) ∧ 2*log v ≤ log ((a+b:ℕ):ℝ) ∧
    0 ≤ 1-4/(m:ℝ) ∧ 0 ≤ 1-2/(m:ℝ) := by
  have hcop : a.Coprime (b*(a+b)) := hc.mul_right (Nat.coprime_self_add_right.mpr hc)
  have h₁ : u^2 ≤ a+b := by
    by_contra! hh
    have ub : u^4 ≤ (a+b)^2 := by
      calc
        _ ≤ D*u^4 := Nat.le_mul_of_pos_left _ hD
        _ = b*(a+b) := prod.symm
        _ ≤ (a+b)^2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ (by omega)
    have lt := Nat.pow_lt_pow_left hh (by decide : 2 ≠ 0)
    rw [← pow_mul] at lt
    exact (not_lt.mpr ub) lt
  have h₂ : v^2 ≤ a+b := by omega
  have log2 (z : ℕ) (hz : 0 < z) (h : z^2 ≤ a+b) :
      2*log z ≤ log ((a+b:ℕ):ℝ) := by
    have hl := Real.log_le_log (by positivity : (0:ℝ)<((z^2:ℕ):ℝ)) (Nat.cast_le.mpr h)
    simpa only [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] using hl
  have hm' : (4:ℝ) ≤ m := by exact_mod_cast Nat.le_of_dvd hm h4
  refine ⟨?_,log2 u hu h₁,log2 v hv h₂,?_,?_⟩
  · rw [mul_assoc,tameCoprime ha (by positivity) hcop,prod,sq]
  · exact sub_nonneg.mpr ((div_le_one (by positivity : 0 < (m:ℝ))).mpr hm')
  · exact sub_nonneg.mpr ((div_le_one (by positivity : 0 < (m:ℝ))).mpr (by linarith))

theorem quarticFamily {m : ℕ} (hm : 0 < m) (h4 : 4 ∣ m) (N : ℕ) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a.Coprime b ∧ N < a+b ∧ a+b ≤ 16^(4^N) ∧
      tameCost m (a*b*(a+b)) ≤
        (1-3/(m:ℝ))*log ((a+b:ℕ):ℝ) - (1-4/(m:ℝ))*N*log 2 := by
  obtain ⟨a,b,u,v,ha,hb,hc,hl,hu,hv,hf,hs,hh⟩ := quartic_large N
  refine ⟨a,b,ha,hb,hc,hl,hh,?_⟩
  obtain ⟨add,hu',hv',hβ,hγ⟩ := quarticParameters hm h4 ha hb hc
    (by decide : 0 < 2) (by positivity) hv hf hs
  have h2 : 2 ∣ m := dvd_trans (by decide : 2 ∣ 4) h4
  have cu := evenPowerCost hm h4 (dvd_mul_right 2 m) hu N
  have cv := supportedPowerCost hm h2 (by decide : 0 < 1)
    (fun _ _ h => h.trans (one_dvd _)) hv
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Real.log_mul (by positivity) (by positivity),
    Real.log_pow] at hu'
  norm_num at cu cv
  rw [add]
  simp only [div_eq_mul_inv] at cu cv hβ hγ ⊢
  linarith only [cu, cv, mul_le_mul_of_nonneg_left hu' hβ, mul_le_mul_of_nonneg_left hv' hγ]

theorem triplingBound {m N a b u v : ℕ} (hm : 0 < m) (h4 : 4 ∣ m)
    (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) (hu : 0 < u) (hv : 0 < v)
    (hf : b*(a+b) = 10*u^4) (hs : a = (3^N*v)^2) :
    tameCost m (a*b*(a+b)) ≤
      (1-3/(m:ℝ))*log ((a+b:ℕ):ℝ) - (1-2/(m:ℝ))*N*log 3 + log 30 := by
  obtain ⟨add,hu',hv',hβ,hγ⟩ := quarticParameters hm h4 ha hb hc
    (by decide : 0 < 10) hu (by positivity) hf hs
  have h2 : 2 ∣ m := dvd_trans (by decide : 2 ∣ 4) h4
  have cu := exceptionCost hm h4 (by decide : 0 < 10) hu (by decide : 0 < 10) (fun _ _ h => h)
  have cv := exceptionCost hm h2 (by positivity : 0 < ((3:ℕ)^N)^2)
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

end Frey
