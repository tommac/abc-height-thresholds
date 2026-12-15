module

public import Mathlib.RingTheory.Int.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

/-!
# The integer tripling orbit in signature (2,3,6)

The polynomial relation is the degree-nine transformation in Vidūnas,
arXiv:0811.4641v1, §3, (30) after clearing denominators. The variables
are z = (t/3)² and d = 44s⁶. The proof uses only integer identities.
-/
@[expose] public section
namespace Frey

def sixF (z d : ℕ) : ℕ := 9*z^3 + 99*z^2*d + 27*z*d^2 + d^3

def sixG (z d : ℕ) : ℤ :=
  3*(z:ℤ)^4 - 72*(z:ℤ)^3*d - 90*(z:ℤ)^2*(d:ℤ)^2 - 16*(z:ℤ)*(d:ℤ)^3 - (d:ℤ)^4

def sixH (z d : ℕ) : ℤ := 3*(z:ℤ)-d

theorem sixIdentity (z d : ℕ) :
    81*z*(sixG z d).natAbs^2 + d*(9*z+d)^2*(sixH z d).natAbs^6 = (sixF z d)^3 := by
  apply Int.ofNat_inj.mp
  have e (x : ℤ) : (x.natAbs:ℤ)^6 = x^6 := by
    rw [show (6:ℕ) = 2*3 by decide, pow_mul, Int.natAbs_sq, ← pow_mul]
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Int.natAbs_sq, e]
  unfold sixF sixG sixH
  push_cast
  ring

theorem sixBounds (z d : ℕ) :
    9*z+d ≤ sixF z d ∧ sixF z d ≤ (9*z+d)^3 := by
  unfold sixF
  constructor
  · have hz : z ≤ z^3 := Nat.le_self_pow (by decide) _
    have hd : d ≤ d^3 := Nat.le_self_pow (by decide) _
    omega
  · linarith only [Nat.zero_le (z^3), Nat.zero_le (z^2*d)]

theorem six_step {v r s : ℕ} (hr : 9*v^2 + 44*s^6 = r^3) :
    let z := v^2
    let d := 44*s^6
    let t' := 3*(3*v)*(sixG z d).natAbs
    let r' := sixF z d
    let s' := s*r*(sixH z d).natAbs
    t'^2 + 44*s'^6 = r'^3 ∧ (r^3)^3 ≤ r'^3 ∧ r'^3 ≤ (r^3)^9 := by
  dsimp only
  have h := sixIdentity (v^2) (44*s^6)
  rw [hr] at h
  obtain ⟨hl,hu⟩ := sixBounds (v^2) (44*s^6)
  rw [hr] at hl hu
  refine ⟨?_, Nat.pow_le_pow_left hl 3, ?_⟩
  · rw [← h]
    ring
  · exact (Nat.pow_le_pow_left hu 3).trans_eq (pow_mul (r^3) 3 3).symm

theorem sixFactors {z d : ℕ} (hc : (3*z).Coprime d) (he : 2 ∣ d) :
    (3*(3*z)*(sixG z d).natAbs).Coprime (d*((9*z+d)*(sixH z d).natAbs)) ∧
      0 < (sixH z d).natAbs := by
  let U := (9*(z:ℤ)+d)*sixH z d
  have h3 : IsCoprime (3:ℤ) (d:ℤ) := (Nat.coprime_mul_iff_left.mp hc).1.isCoprime
  have hz : IsCoprime (z:ℤ) (d:ℤ) := (Nat.coprime_mul_iff_left.mp hc).2.isCoprime
  have ho : IsCoprime (2:ℤ) (z:ℤ) :=
    ((Nat.coprime_mul_iff_left.mp hc).2.coprime_dvd_right he).symm.isCoprime
  have h23 : IsCoprime (2:ℤ) 3 := (by decide : Nat.Coprime 2 3).isCoprime
  have h2U : IsCoprime (2:ℤ) U := by
    have hp := h23.mul_right ho
    have hq := (h23.pow_right (n:=2)).mul_right ho
    obtain ⟨k,hk⟩ := he
    unfold U sixH
    rw [hk]
    push_cast
    rw [show 9*(z:ℤ)=3^2*z by ring]
    exact (hq.add_mul_left_right _).mul_right (IsCoprime.sub_mul_left_right_iff.mpr hp)
  have h3U : IsCoprime (3:ℤ) U := by
    refine IsCoprime.mul_right ?_ (IsCoprime.mul_sub_left_right_iff.mpr h3)
    rw [show 9*(z:ℤ) = 3*(3*z) by ring]
    exact h3.mul_add_left_right _
  have hzU : IsCoprime (z:ℤ) U :=
    (hz.mul_add_right_right 9).mul_right (IsCoprime.mul_sub_right_right_iff.mpr hz)
  have hGd : IsCoprime (sixG z d) (d:ℤ) := by
    rw [show sixG z d = 3*(z:ℤ)^4 + d*(-72*(z:ℤ)^3 - 90*(z:ℤ)^2*d -
        16*(z:ℤ)*d^2 - (d:ℤ)^3) by unfold sixG; ring]
    exact (h3.mul_left (hz.pow_left (m:=4))).add_mul_left_left _
  have hGU : IsCoprime (sixG z d) U := by
    rw [show sixG z d = -(2^9*3*(z:ℤ)^4) + U*((d:ℤ)^2+10*(z:ℤ)*d+57*(z:ℤ)^2) by
      unfold U sixH sixG; ring]
    exact (((h2U.pow_left (m:=9)).mul_left h3U).mul_left
      (hzU.pow_left (m:=4))).neg_left.add_mul_left_left _
  have h := ((h3.mul_right h3U).mul_left ((h3.mul_right h3U).mul_left
    (hz.mul_right hzU))).mul_left (hGd.mul_right hGU)
  constructor
  · have ha := Int.isCoprime_iff_nat_coprime.mp h
    unfold U at ha
    rw [show 9*(z:ℤ)+d = ((9*z+d:ℕ):ℤ) by push_cast; rfl] at ha
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at ha
    exact ha
  · have hh : Nat.Coprime 2 (sixH z d).natAbs :=
      Int.isCoprime_iff_nat_coprime.mp h2U.of_mul_right_right
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn, Nat.coprime_zero_right] at hh
    omega

theorem sixCoprime {v r s : ℕ} (hc : (3*v).Coprime (44*s))
    (hr : 9*v^2 + 44*s^6 = r^3) :
    (3*(3*v)*(sixG (v^2) (44*s^6)).natAbs).Coprime
      (44*(s*r*(sixH (v^2) (44*s^6)).natAbs)) ∧ 0 < (sixH (v^2) (44*s^6)).natAbs := by
  obtain ⟨h44,hs⟩ := Nat.coprime_mul_iff_right.mp hc
  obtain ⟨h3,hv⟩ := Nat.coprime_mul_iff_left.mp (h44.mul_right (hs.pow_right 6))
  obtain ⟨h,hpos⟩ := sixFactors (h3.mul_left (hv.pow_left 2))
    (dvd_mul_of_dvd_left (by decide : 2 ∣ 44) _)
  rw [hr] at h
  refine ⟨(h.coprime_dvd_left ?_).coprime_dvd_right ?_, hpos⟩
  · exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl _)
      (Nat.mul_dvd_mul (dvd_refl _) (dvd_pow_self _ (by decide)))) (dvd_refl _)
  · rw [← mul_assoc 44, ← mul_assoc 44, mul_assoc (44*s)]
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl _) (dvd_pow_self _ (by decide)))
      (Nat.mul_dvd_mul (dvd_pow_self _ (by decide)) (dvd_refl _))

theorem six_iterate (N : ℕ) :
    ∃ v r s : ℕ, 0 < v ∧ 0 < r ∧ 0 < s ∧ (3*v).Coprime (44*s) ∧
      3^N ∣ v ∧ 9*v^2 + 44*s^6 = r^3 ∧ N < r^3 ∧ 125^(3^N) ≤ r^3 ∧ r^3 ≤ 125^(9^N) := by
  induction N with
  | zero => exact ⟨3,5,1,by decide⟩
  | succ N ih =>
    obtain ⟨v,r,s,hv,hr,hs,hc,hd,he,hN,hlo,hhi⟩ := ih
    let z := v^2
    let d := 44*s^6
    let G := (sixG z d).natAbs
    let H := (sixH z d).natAbs
    let V := 3*v*G
    let R := sixF z d
    let S := s*r*H
    obtain ⟨hcop,hH⟩ := sixCoprime hc he
    have hcop' : (3*V).Coprime (44*S) := by
      unfold V
      rw [← mul_assoc]
      exact hcop
    have hS : 0 < S := Nat.mul_pos (Nat.mul_pos hs hr) hH
    have hV : 0 < V := by
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h, mul_zero, Nat.coprime_zero_left] at hcop'
      omega
    have hD : 3^(N+1) ∣ V := by
      rw [pow_succ']
      exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul_left 3 hd) _
    obtain ⟨hnew,hmin,hmax⟩ := six_step he
    change (3*(3*v)*G)^2 + 44*S^6 = R^3 at hnew
    change (r^3)^3 ≤ R^3 at hmin
    change R^3 ≤ (r^3)^9 at hmax
    have hgt : 1 < r^3 := by rw [← he]; nlinarith [show 0 < s^6 by positivity]
    have hg : r^3 < R^3 := (lt_self_pow₀ hgt (by decide : 1 < (3:ℕ))).trans_le hmin
    have hR : 0 < R := by
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h] at hg
      norm_num at hg
    refine ⟨V,R,S,hV,hR,hS,hcop',hD,?_,by omega,?_,?_⟩
    · rw [← hnew]
      unfold V
      ring
    · rw [pow_succ (3:ℕ) N, pow_mul]
      exact (Nat.pow_le_pow_left hlo 3).trans hmin
    · rw [pow_succ (9:ℕ) N, pow_mul]
      exact hmax.trans (Nat.pow_le_pow_left hhi 9)

theorem six_growth (N : ℕ) :
    ∃ t r s : ℕ, 0 < t ∧ 0 < r ∧ 0 < s ∧ t.Coprime (44*s) ∧
      3^(N+1) ∣ t ∧ t^2 + 44*s^6 = r^3 ∧ N < r^3 ∧
      125^(3^N) ≤ r^3 ∧ r^3 ≤ 125^(9^N) := by
  obtain ⟨v,r,s,hv,hr,hs,hc,hd,he,hN,hlo,hhi⟩ := six_iterate N
  refine ⟨3*v,r,s,by positivity,hr,hs,hc,?_,?_,hN,hlo,hhi⟩
  · rw [pow_succ']
    exact Nat.mul_dvd_mul_left 3 hd
  · rw [mul_pow]
    exact he

end Frey
