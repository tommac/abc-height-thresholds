module

public import Height.TenPolynomials
public import Height.TenOrbit

/-!
The signed degree-nine recurrence at (u,v) = (6,1) and its positive
square-root factor. The three absolute fifth-power terms have a common
height bound 2^(21·9^N).
-/
@[expose] public section
namespace Frey

def tenSequence : ℕ → ℤ × ℤ × ℕ
  | 0 => (6,1,1)
  | N+1 =>
    let (u,v,w) := tenSequence N
    (u*tenP u v, v*tenQ u v, w*(tenR u v).natAbs)

theorem tenSequenceSpec (N : ℕ) :
    let (u,v,w) := tenSequence N
    TenGood N u v ∧ 0 < w ∧ tenPsi u v = 1661*(w:ℤ)^2 ∧
      3 * max u.natAbs v.natAbs ≤ 18^(9^N) := by
  induction N with
  | zero =>
    change TenGood 0 6 1 ∧ _
    exact ⟨tenSeed, by decide⟩
  | succ N ih =>
    rw [tenSequence]
    generalize tenSequence N = z at ih ⊢
    obtain ⟨u,v,w⟩ := z
    obtain ⟨good,hw,hs,hsize⟩ := ih
    have hu : u ≠ 0 := good.2.2.2.2.2.2.1
    have hr := tenRPositive (v := v) hu
    refine ⟨tenStep good, Nat.mul_pos hw (Int.natAbs_pos.mpr hr.ne'), ?_, ?_⟩
    · rw [tenIdentity, hs, Nat.cast_mul, mul_pow, Int.natAbs_sq, mul_assoc]
    · have step := (tenScaledGrowth u v).trans (Nat.pow_le_pow_left hsize 9)
      rw [← pow_mul, ← Nat.pow_succ] at step
      exact step

theorem tenGrowthOrbit (N : ℕ) :
    ∃ u v : ℤ, ∃ w : ℕ, TenGood N u v ∧ 0 < w ∧ tenPsi u v = 1661*(w:ℤ)^2 ∧
      3 * max u.natAbs v.natAbs ≤ 18^(9^N) := by
  have h := tenSequenceSpec N
  generalize tenSequence N = z at h
  obtain ⟨u,v,w⟩ := z
  exact ⟨u,v,w,h⟩

theorem tenOrbitHeight (N : ℕ) :
    ∃ u v : ℤ, ∃ w : ℕ, TenGood N u v ∧ 0 < w ∧
      u.natAbs^4 + 10*u.natAbs^2*v.natAbs^2 + 5*v.natAbs^4 = 1661*w^2 ∧
      ((v+u)^5-(v-u)^5).natAbs ≤ 2097152^(9^N) ∧
      (v+u).natAbs^5 ≤ 2097152^(9^N) ∧ (v-u).natAbs^5 ≤ 2097152^(9^N) := by
  obtain ⟨u,v,w,good,hw,hs,hsize⟩ := tenGrowthOrbit N
  exact ⟨u,v,w,good,hw,tenNatural hs,tenHeight hsize⟩

end Frey
