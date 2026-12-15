module

public import Height.TenBase

/-!
The degree-nine recurrence preserves the square class of the homogeneous
quartic obtained from the difference of two fifth powers.
-/
@[expose] public section
namespace Frey

def tenPsi (u v : ℤ) : ℤ := u^4 + 10*u^2*v^2 + 5*v^4

def tenR (u v : ℤ) : ℤ :=
  u^16 + 40*u^14*v^2 + 140*u^12*v^4 + 1400*u^10*v^6 + 8150*u^8*v^8 +
    7000*u^6*v^10 + 3500*u^4*v^12 + 5000*u^2*v^14 + 625*v^16

theorem tenQuartic (u v : ℤ) :
    let x := v+u
    let y := v-u
    x^4+x^3*y+x^2*y^2+x*y^3+y^4 = tenPsi u v := by
  dsimp only [tenPsi]
  ring

theorem tenDifference (u v : ℤ) :
    (v+u)^5-(v-u)^5 = 2*u*tenPsi u v := by
  unfold tenPsi
  ring

set_option maxHeartbeats 1800000 in
theorem tenIdentity (u v : ℤ) :
    tenPsi (u*tenP u v) (v*tenQ u v) = tenPsi u v * tenR u v ^ 2 := by
  unfold tenPsi tenP tenQ tenR
  ring

theorem tenRPositive {u v : ℤ} (hu : u ≠ 0) : 0 < tenR u v := by
  unfold tenR
  positivity

theorem tenNatural {u v : ℤ} {w : ℕ}
    (h : tenPsi u v = 1661*(w:ℤ)^2) :
    u.natAbs^4 + 10*u.natAbs^2*v.natAbs^2 + 5*v.natAbs^4 = 1661*w^2 := by
  apply Int.ofNat_inj.mp
  have eq (z : ℤ) : (z.natAbs:ℤ)^4 = z^4 := by
    rw [show (4:ℕ) = 2*2 by decide, pow_mul, Int.natAbs_sq, ← pow_mul]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Int.natAbs_sq, eq]
  exact h

theorem tenSizes {u v : ℤ} {w : ℕ}
    (h : u.natAbs^4 + 10*u.natAbs^2*v.natAbs^2 + 5*v.natAbs^4 = 1661*w^2) :
    let A := max (v+u).natAbs (v-u).natAbs
    u.natAbs ≤ A ∧ w ≤ A^2 := by
  intro A
  have h₁ : (v+u).natAbs ≤ A := le_max_left _ _
  have h₂ : (v-u).natAbs ≤ A := le_max_right _ _
  have hu : u.natAbs ≤ A := by omega
  have hv : v.natAbs ≤ A := by omega
  refine ⟨hu, ?_⟩
  have hu4 := Nat.pow_le_pow_left hu 4
  have hv4 := Nat.pow_le_pow_left hv 4
  have huv := Nat.mul_le_mul (Nat.pow_le_pow_left hu 2) (Nat.pow_le_pow_left hv 2)
  have bound : 1661*w^2 ≤ 16*A^4 := by
    linarith only [h, hu4, hv4, huv]
  by_contra! hw
  have ht := Nat.pow_lt_pow_left hw (by decide : 2 ≠ 0)
  rw [← pow_mul] at ht
  change A^4 < w^2 at ht
  omega

theorem tenPolynomialBounds (u v : ℤ) :
    let M := max u.natAbs v.natAbs
    (tenP u v).natAbs ≤ 306*M^8 ∧ (tenQ u v).natAbs ≤ 98*M^8 := by
  intro M
  have hu : u.natAbs ≤ M := le_max_left _ _
  have hv : v.natAbs ≤ M := le_max_right _ _
  have a := Nat.pow_le_pow_left hu 8
  have b := Nat.pow_le_pow_left hv 8
  have c := Nat.mul_le_mul (Nat.pow_le_pow_left hu 2) (Nat.pow_le_pow_left hv 6)
  have d := Nat.mul_le_mul (Nat.pow_le_pow_left hu 4) (Nat.pow_le_pow_left hv 4)
  have e := Nat.mul_le_mul (Nat.pow_le_pow_left hu 6) (Nat.pow_le_pow_left hv 2)
  constructor
  · unfold tenP
    refine le_trans (Int.natAbs_sub_le _ _) ?_
    refine le_trans (Nat.add_le_add_right (Int.natAbs_add_le _ _) _) ?_
    refine le_trans (Nat.add_le_add_right
      (Nat.add_le_add_right (Int.natAbs_add_le _ _) _) _) ?_
    simp only [Int.natAbs_mul, Int.natAbs_pow, show (75:ℤ).natAbs = 75 by decide,
      show (200:ℤ).natAbs = 200 by decide, show (30:ℤ).natAbs = 30 by decide]
    linarith only [a,b,c,d]
  · unfold tenQ
    refine le_trans (Int.natAbs_sub_le _ _) ?_
    refine le_trans (Nat.add_le_add_right (Int.natAbs_sub_le _ _) _) ?_
    refine le_trans (Nat.add_le_add_right
      (Nat.add_le_add_right (Int.natAbs_sub_le _ _) _) _) ?_
    simp only [Int.natAbs_mul, Int.natAbs_pow, show (25:ℤ).natAbs = 25 by decide,
      show (40:ℤ).natAbs = 40 by decide, show (30:ℤ).natAbs = 30 by decide,
      show (3:ℤ).natAbs = 3 by decide]
    linarith only [a,b,d,e]

theorem tenGrowth (u v : ℤ) :
    max (u*tenP u v).natAbs (v*tenQ u v).natAbs ≤
      306*(max u.natAbs v.natAbs)^9 := by
  let M := max u.natAbs v.natAbs
  obtain ⟨hp,hq⟩ := tenPolynomialBounds u v
  rw [Int.natAbs_mul, Int.natAbs_mul]
  apply max_le
  · apply le_trans (Nat.mul_le_mul (show u.natAbs ≤ M from le_max_left _ _) hp)
    change M*(306*M^8) ≤ 306*M^9
    exact le_of_eq (by ring)
  · apply le_trans (Nat.mul_le_mul (show v.natAbs ≤ M from le_max_right _ _) hq)
    change M*(98*M^8) ≤ 306*M^9
    linarith only [Nat.zero_le (M^9)]

theorem tenScaledGrowth (u v : ℤ) :
    3 * max (u*tenP u v).natAbs (v*tenQ u v).natAbs ≤
      (3 * max u.natAbs v.natAbs)^9 := by
  refine (Nat.mul_le_mul_left 3 (tenGrowth u v)).trans ?_
  rw [← Nat.mul_assoc, Nat.mul_pow]
  exact Nat.mul_le_mul_right _ (by decide)

theorem tenHeight {u v : ℤ} {n : ℕ}
    (h : 3 * max u.natAbs v.natAbs ≤ 18^n) :
    ((v+u)^5-(v-u)^5).natAbs ≤ 2097152^n ∧
    (v+u).natAbs^5 ≤ 2097152^n ∧ (v-u).natAbs^5 ≤ 2097152^n := by
  let M := max u.natAbs v.natAbs
  have hu : u.natAbs ≤ M := le_max_left _ _
  have hv : v.natAbs ≤ M := le_max_right _ _
  have h₁ := Int.natAbs_add_le v u
  have h₂ := Int.natAbs_sub_le v u
  have x := Nat.pow_le_pow_left (show (v+u).natAbs ≤ 2*M by omega) 5
  have y := Nat.pow_le_pow_left (show (v-u).natAbs ≤ 2*M by omega) 5
  have total : (v+u).natAbs^5 + (v-u).natAbs^5 ≤ 2097152^n := by
    calc
      _ ≤ (2*M)^5+(2*M)^5 := Nat.add_le_add x y
      _ ≤ (3*M)^5 := by linarith only [Nat.zero_le (M^5)]
      _ ≤ (18^n)^5 := Nat.pow_le_pow_left h 5
      _ = (18^5)^n := by rw [← pow_mul, Nat.mul_comm, pow_mul]
      _ ≤ _ := Nat.pow_le_pow_left (by decide) n
  have diff := Int.natAbs_sub_le ((v+u)^5) ((v-u)^5)
  rw [Int.natAbs_pow, Int.natAbs_pow] at diff
  exact ⟨diff.trans total, by omega, by omega⟩

end Frey
