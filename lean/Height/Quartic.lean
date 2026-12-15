module

public import Height.Frey

/-!
A quartic iteration with seed (a,b)=(1,1). Each step raises the
guaranteed 2-adic divisibility of the fourth-power factor by one.
The two-sided height estimate records the cost of each step.
-/
@[expose] public section
namespace Frey

def quarticRoot (a b : ℕ) : ℕ :=
  Int.natAbs ((a:ℤ)^2 - 4*a*b - 4*(b:ℤ)^2)

theorem quarticIdentity (a b : ℕ) :
    quarticRoot a b ^ 2 + 16*b*(a+b)*a^2 = (a+2*b)^4 := by
  apply Int.ofNat_inj.mp
  unfold quarticRoot
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Int.natAbs_sq]
  ring

theorem quarticCoprime {a b : ℕ} (hc : a.Coprime b) (h2 : a.Coprime 2) :
    (quarticRoot a b ^ 2).Coprime (16*b*(a+b)*a^2) ∧
    (quarticRoot a b ^ 2).Coprime 2 := by
  have h₁ : (a+2*b).Coprime 2 := (Nat.coprime_add_mul_left_left a 2 b).mpr h2
  have h₂ : (a+2*b).Coprime b := (Nat.coprime_add_mul_right_left a b 2).mpr hc
  have h₃ : (a+2*b).Coprime (a+b) := by
    rw [show a+2*b = b+(a+b) by omega,Nat.coprime_add_self_left,
      Nat.coprime_add_self_right]
    exact hc.symm
  have h₄ : (a+2*b).Coprime a := Nat.coprime_self_add_left.mpr (h2.mul_right hc).symm
  have h₅ : (a+2*b).Coprime 16 := h₁.pow_right 4
  have h : (a+2*b).Coprime (16*b*(a+b)*a^2) :=
    ((h₅.mul_right h₂).mul_right h₃).mul_right (h₄.pow_right 2)
  have cop : (quarticRoot a b ^ 2).Coprime (16*b*(a+b)*a^2) := by
    rw [← Nat.coprime_add_self_left,quarticIdentity]
    exact h.pow_left 4
  exact ⟨cop, Nat.Coprime.of_dvd_right
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (by decide : 2 ∣ 16) b) (a+b)) (a^2)) cop⟩

theorem quarticProduct {a b u v N : ℕ} (prod : b*(a+b) = 2*(2^N*u)^4) (square : a=v^2) :
    (16*b*(a+b)*a^2)*(a+2*b)^4 = 2*(2^(N+1)*((a+2*b)*u*v))^4 := by
  rw [mul_assoc 16 b (a+b),prod,square,pow_succ]
  ring

theorem quartic_growth (N : ℕ) :
    ∃ a b u v : ℕ, 0 < a ∧ 0 < b ∧ a.Coprime b ∧ N < a+b ∧
      0 < u ∧ 0 < v ∧ b*(a+b) = 2*(2^N*u)^4 ∧ a = v^2 ∧
      2^(4^N) ≤ a+b ∧ 4*(a+b) ≤ 2^(3*4^N) ∧ a.Coprime 2 := by
  induction N with
  | zero =>
    exact ⟨1,1,1,1,by decide⟩
  | succ N ih =>
    obtain ⟨a,b,u,v,ha,hb,hc,hs,hu,hv,hprod,hsq,hlo,hup,h2⟩ := ih
    let w := quarticRoot a b
    let B := 16*b*(a+b)*a^2
    have sum : w^2+B = (a+2*b)^4 := quarticIdentity a b
    obtain ⟨cop,odd⟩ := quarticCoprime hc h2
    have hw : 0 < w := by
      by_contra! h
      change (w^2).Coprime 2 at odd
      rw [Nat.eq_zero_of_le_zero h,zero_pow (by decide), Nat.coprime_zero_left] at odd
      omega
    have hB : 0 < B := by unfold B; positivity
    have step : a+b < w^2+B := by
      rw [sum]
      exact lt_of_lt_of_le (by omega : a+b < a+2*b) (Nat.le_self_pow (by decide) _)
    refine ⟨w^2,B,(a+2*b)*u*v,w,by positivity,hB,cop,by omega,
      by positivity,hw,?_,rfl,?_,?_,odd⟩
    · rw [sum]
      exact quarticProduct hprod hsq
    · rw [sum,pow_succ, pow_mul]
      exact Nat.pow_le_pow_left (by omega) _
    · calc
        _ = 4*(a+2*b)^4 := by rw [sum]
        _ ≤ (4*(a+b))^4 := by
          have h : 2*(a+2*b) ≤ 4*(a+b) := by omega
          have e := Nat.pow_le_pow_left h 4
          rw [mul_pow] at e
          exact le_trans (Nat.mul_le_mul_right _ (by decide : 4 ≤ (2:ℕ)^4)) e
        _ ≤ (2^(3*4^N))^4 := Nat.pow_le_pow_left hup _
        _ = _ := by rw [pow_succ (4:ℕ) N,← mul_assoc, pow_mul 2 (3*4^N)]

theorem quartic_large (N : ℕ) :
    ∃ a b u v : ℕ, 0 < a ∧ 0 < b ∧ a.Coprime b ∧ N < a+b ∧
      0 < u ∧ 0 < v ∧ b*(a+b) = 2*(2^N*u)^4 ∧ a = v^2 ∧ a+b ≤ 16^(4^N) := by
  obtain ⟨a,b,u,v,ha,hb,hc,hs,hu,hv,prod,square,_,upper,_⟩ := quartic_growth N
  refine ⟨a,b,u,v,ha,hb,hc,hs,hu,hv,prod,square,?_⟩
  have h : a+b ≤ 2^(3*4^N) := by omega
  rw [pow_mul] at h
  exact h.trans (Nat.pow_le_pow_left (by decide : (2:ℕ)^3 ≤ 16) _)

end Frey
