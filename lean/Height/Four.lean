module

public import Height.Frey
public import Mathlib.RingTheory.Int.Basic

/-!
Tripling on the quartic family, with the square leg accumulating
powers of 3. We use the integer polynomials directly. The seed
(a,b,c)=(9,1,10) puts the square leg in the zero residue class.
-/
@[expose] public section
namespace Frey

def fourP (a b : ℕ) : ℤ := 4*(b:ℤ)^2-3*(a:ℤ)^2

def fourQ (a b : ℕ) : ℕ := a^2+8*a*b+4*b^2

def fourR (a b : ℕ) : ℤ :=
  (a:ℤ)^4 - 24*b*(a+(b:ℤ))*((b:ℤ)^2+(a+(b:ℤ))^2)

theorem fourIdentity (a b : ℕ) :
    a*(fourR a b).natAbs^2 + b*(fourP a b).natAbs^4 =
      (a+b)*fourQ a b ^ 4 := by
  apply Int.ofNat_inj.mp
  have e (z : ℤ) : (z.natAbs:ℤ)^4 = z^4 := by
    rw [show (4:ℕ)=2*2 by decide, pow_mul, Int.natAbs_sq, ← pow_mul]
  simp only [fourQ, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat, Int.natAbs_sq, e]
  unfold fourR fourP
  ring

theorem fourPFactors {a b : ℕ} (hc : a.Coprime b) (h₂ : a.Coprime 2) :
    (fourP a b).natAbs.Coprime 2 ∧ (fourP a b).natAbs.Coprime (a+b) ∧
    (fourP a b).natAbs.Coprime (fourQ a b) := by
  have h : IsCoprime (a:ℤ) (b:ℤ) := hc.isCoprime
  have odd : IsCoprime (a:ℤ) 2 := h₂.isCoprime
  have hp₂ : IsCoprime (fourP a b) (2:ℤ) := by
    rw [show fourP a b = (a:ℤ)^2 + 2*(2*(b:ℤ)^2-2*(a:ℤ)^2) by unfold fourP; ring]
    exact (odd.pow_left (m:=2)).add_mul_left_left _
  have hpc : IsCoprime (fourP a b) ((a+b:ℕ):ℤ) := by
    have hbc : IsCoprime (b:ℤ) ((a+b:ℕ):ℤ) :=
      (Nat.coprime_add_self_right.mpr hc.symm).isCoprime
    rw [show fourP a b = (b:ℤ)^2 + ((a+b:ℕ):ℤ)*(3*b-3*(a:ℤ)) by
          unfold fourP; push_cast; ring]
    exact (hbc.pow_left (m:=2)).add_mul_left_left _
  have hpa : IsCoprime (fourP a b) (a:ℤ) := by
    rw [show fourP a b = (2*(b:ℤ))^2 + a*(-3*(a:ℤ)) by unfold fourP; ring]
    exact ((odd.symm.mul_left h.symm).pow_left (m:=2)).add_mul_left_left _
  have hps : IsCoprime (fourP a b) ((a:ℤ)+2*b) := by
    have h₁ : IsCoprime (2:ℤ) ((a:ℤ)+2*b) := odd.symm.add_mul_left_right _
    have h₂' : IsCoprime (a:ℤ) ((a:ℤ)+2*b) := by
      have t := (odd.mul_right h).add_mul_left_right (1:ℤ)
      simpa only [mul_one, add_comm] using t
    rw [show fourP a b = -(2*(a:ℤ)^2) + ((a:ℤ)+2*b)*(2*b-(a:ℤ)) by
      unfold fourP; ring]
    exact (h₁.mul_left (h₂'.pow_left (m:=2))).neg_left.add_mul_left_left _
  have hpq : IsCoprime (fourP a b) (fourQ a b:ℤ) := by
    rw [show (fourQ a b:ℤ) = (2:ℤ)^2*a*((a:ℤ)+2*b) + fourP a b * 1 by
      unfold fourQ fourP; push_cast; ring]
    exact (((hp₂.pow_right (n:=2)).mul_right hpa).mul_right hps).add_mul_left_right _
  exact ⟨Int.isCoprime_iff_nat_coprime.mp hp₂,
    Int.isCoprime_iff_nat_coprime.mp hpc, Int.isCoprime_iff_nat_coprime.mp hpq⟩

theorem fourCoprime {a b : ℕ} (hc : a.Coprime b) (h₂ : a.Coprime 2) :
    (a*(fourR a b).natAbs^2).Coprime (b*(fourP a b).natAbs^4) := by
  obtain ⟨_,hpc,hpq⟩ := fourPFactors hc h₂
  have hbq : b.Coprime (fourQ a b) := by
    rw [show fourQ a b = a^2 + b*(8*a+4*b) by unfold fourQ; ring,
      Nat.coprime_add_mul_left_right]
    exact hc.symm.pow_right 2
  have hbc : b.Coprime (a+b) := Nat.coprime_add_self_right.mpr hc.symm
  rw [← Nat.coprime_add_self_left,fourIdentity]
  exact ((hbc.mul_right (hbq.pow_right 4)).mul_left
    ((hpc.mul_right (hpq.pow_right 4)).pow_left 4)).symm

theorem fourRFactors {a b : ℕ} (h₂ : a.Coprime 2) (h₃ : 3 ∣ a) :
    (fourR a b).natAbs.Coprime 2 ∧ 3 ∣ (fourR a b).natAbs := by
  constructor
  · have odd : IsCoprime (a:ℤ) 2 := h₂.isCoprime
    have h : IsCoprime (fourR a b) (2:ℤ) := by
      unfold fourR
      rw [show (a:ℤ)^4 - 24*b*(a+(b:ℤ))*((b:ℤ)^2+(a+(b:ℤ))^2) =
        (a:ℤ)^4 + 2*(-12*b*(a+(b:ℤ))*((b:ℤ)^2+(a+(b:ℤ))^2)) by ring]
      exact (odd.pow_left (m:=4)).add_mul_left_left _
    exact Int.isCoprime_iff_nat_coprime.mp h
  · rw [← Int.natCast_dvd]
    unfold fourR
    apply dvd_sub
    · exact dvd_pow (by exact_mod_cast h₃) (by decide)
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (by norm_num : ((3:ℕ):ℤ) ∣ 24) _) _) _

theorem fourQBounds (a b : ℕ) :
    (a+b)^2 ≤ fourQ a b ∧ fourQ a b ≤ 4*(a+b)^2 := by
  unfold fourQ
  constructor <;> nlinarith [Nat.zero_le (a*b),Nat.zero_le (a^2),Nat.zero_le (b^2)]

theorem four_growth (N : ℕ) :
    ∃ a b u v : ℕ, 0 < a ∧ 0 < b ∧ a.Coprime b ∧ N < a+b ∧
      0 < u ∧ 0 < v ∧ b*(a+b) = 10*u^4 ∧ a = (3^N*v)^2 ∧
      10^(9^N) ≤ a+b ∧ 4*(a+b) ≤ 40^(9^N) ∧ a.Coprime 2 ∧ 3 ∣ a := by
  induction N with
  | zero => exact ⟨9,1,1,3,by decide⟩
  | succ N ih =>
    obtain ⟨a,b,u,v,ha,hb,hc,hs,hu,hv,hprod,hsq,hlo,hup,h₂,h₃⟩ := ih
    let P := (fourP a b).natAbs
    let Q := fourQ a b
    let R := (fourR a b).natAbs
    let A := a*R^2
    let B := b*P^4
    have sum : A+B = (a+b)*Q^4 := fourIdentity a b
    obtain ⟨hP,_,_⟩ := fourPFactors hc h₂
    obtain ⟨hR,hdiv⟩ := fourRFactors (b:=b) h₂ h₃
    have pos (n : ℕ) (h : n.Coprime 2) : 0 < n := by
      by_contra! hn
      rw [Nat.eq_zero_of_le_zero hn,Nat.coprime_zero_left] at h
      omega
    have hp : 0 < P := pos _ hP
    have hr : 0 < R := pos _ hR
    obtain ⟨w,hw⟩ := hdiv
    change R = 3*w at hw
    have hw' : 0 < w := by omega
    have qlo : (a+b)^2 ≤ Q := (fourQBounds a b).1
    have qhi : Q ≤ 4*(a+b)^2 := (fourQBounds a b).2
    have hq : 0 < Q := lt_of_lt_of_le (by positivity) qlo
    have lower : (a+b)^9 ≤ A+B := by
      rw [sum,show (a+b)^9=(a+b)*((a+b)^2)^4 by ring]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left qlo 4)
    have upper : 4*(A+B) ≤ (4*(a+b))^9 := by
      rw [sum,← mul_assoc]
      calc
        _ ≤ 4*(a+b)*(4*(a+b)^2)^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left qhi 4)
        _ = 4^5*(a+b)^9 := by ring
        _ ≤ 4^9*(a+b)^9 := Nat.mul_le_mul_right _ (by decide)
        _ = _ := (mul_pow _ _ _).symm
    have growth : a+b < A+B := by
      have h : 1 < (a+b)^8 := lt_of_lt_of_le (by omega : 1 < a+b)
        (Nat.le_self_pow (by decide) _)
      have h' : (a+b)*1 < (a+b)*(a+b)^8 := Nat.mul_lt_mul_of_pos_left h (by omega)
      rw [mul_one, ← pow_succ'] at h'
      exact h'.trans_le lower
    have hA : 0 < A := by unfold A; positivity
    have hB : 0 < B := by unfold B; positivity
    refine ⟨A,B,u*P*Q,v*w,hA,hB,fourCoprime hc h₂,by omega,
      by positivity,by positivity,?_,?_,?_,?_,h₂.mul_left (hR.pow_left 2),
      dvd_mul_of_dvd_left h₃ _⟩
    · rw [sum]
      unfold B
      calc
        _ = b*(a+b)*(P*Q)^4 := by ring
        _ = _ := by rw [hprod]; ring
    · unfold A
      rw [hsq,hw,pow_succ (3:ℕ) N]
      ring
    · rw [pow_succ (9:ℕ) N,pow_mul]
      exact (Nat.pow_le_pow_left hlo 9).trans lower
    · rw [pow_succ (9:ℕ) N,pow_mul]
      exact upper.trans (Nat.pow_le_pow_left hup 9)

theorem four_large (N : ℕ) :
    ∃ a b u v : ℕ, 0 < a ∧ 0 < b ∧ a.Coprime b ∧ N < a+b ∧
      0 < u ∧ 0 < v ∧ b*(a+b) = 10*u^4 ∧ a = (3^N*v)^2 ∧ a+b ≤ 40^(9^N) := by
  obtain ⟨a,b,u,v,ha,hb,hc,hs,hu,hv,prod,square,_,upper,_⟩ := four_growth N
  exact ⟨a,b,u,v,ha,hb,hc,hs,hu,hv,prod,square,by omega⟩

end Frey
