module

public import Height.Frey

/-!
A cubic iteration for the low-level Frey examples. The new triple
has product equal to the old product times an explicit cube. The only
possible extra common prime in the construction is 3.
-/
@[expose] public section
namespace Frey

theorem orbitIdentity {a b : ℕ} (hab : b ≤ a) :
    b*(2*a+b)^3 + (a+b)*(a-b)^3 = a*(a+2*b)^3 := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [Nat.add_sub_cancel_left]
  ring

theorem orbitCoprime {a b : ℕ} (hab : b < a) (hc : a.Coprime b)
    (h3 : 3 ∣ a*b*(a+b)) :
    (b*(2*a+b)^3).Coprime ((a+b)*(a-b)^3) := by
  have h₃ : Nat.Coprime 3 (a-b) := by
    apply Nat.prime_three.coprime_iff_not_dvd.mpr
    intro h
    simp only [Nat.prime_three.dvd_mul] at h3
    have hd : 3 ∣ a ∧ 3 ∣ b := by omega
    have : 3 = 1 := (Nat.Coprime.of_dvd_left hd.1 hc).eq_one_of_dvd hd.2
    omega
  have h₁ : b.Coprime (a+b) := Nat.coprime_add_self_right.mpr hc.symm
  have h₂ : b.Coprime (a-b) := (Nat.coprime_sub_self_right hab.le).mpr hc.symm
  have h₄ : (2*a+b).Coprime (a+b) := by
    rw [show 2*a+b=a+(a+b) by omega, Nat.coprime_add_self_left]
    exact Nat.coprime_self_add_right.mpr hc
  have h₅ : (2*a+b).Coprime (a-b) := by
    rw [show 2*a+b=2*(a-b)+3*b by omega, Nat.coprime_mul_right_add_left]
    exact h₃.mul_left h₂
  exact (h₁.mul_right (h₂.pow_right 3)).mul_left
    ((h₄.mul_right (h₅.pow_right 3)).pow_left 3)

/-- Ordered coprime step, including the even cube multiplier and both height bounds. -/
theorem orbit_step_even {a b : ℕ} (hb : 0 < b) (hab : b < a)
    (hc : a.Coprime b) (h3 : 3 ∣ a*b*(a+b)) :
    ∃ x y u : ℕ, 0 < y ∧ y < x ∧ x.Coprime y ∧ 3 ∣ x*y*(x+y) ∧
      0 < u ∧ x*y*(x+y) = a*b*(a+b)*u^3 ∧ (a+b)^3 ≤ x+y ∧
      2 ∣ u ∧ x+y ≤ 8*(a+b)^4 := by
  let B := b*(2*a+b)^3
  let C := (a+b)*(a-b)^3
  let u := (a+2*b)*(2*a+b)*(a-b)
  have ha := hb.trans hab
  have hp : 0 < a-b := Nat.sub_pos_of_lt hab
  have hB : 1 < B := by
    have h : 1 < (2*a+b)^3 := lt_of_lt_of_le (by omega : 1 < 2*a+b)
      (Nat.le_self_pow (by decide) _)
    exact h.trans_le (Nat.le_mul_of_pos_left _ hb)
  have hC : 0 < C := by unfold C; positivity
  have hu : 0 < u := by unfold u; positivity
  have hBC : B.Coprime C := orbitCoprime hab hc h3
  have hne : B ≠ C := by
    intro e
    have : B = 1 := (Nat.coprime_self B).mp (by rw [e] at hBC ⊢; exact hBC)
    omega
  have hsum : B+C = a*(a+2*b)^3 := orbitIdentity hab.le
  have hmul : B*C*(B+C) = a*b*(a+b)*u^3 := by
    rw [hsum]
    unfold B C u
    ring
  have hsize : (a+b)^3 ≤ B+C := by
    rw [hsum]
    exact (Nat.pow_le_pow_left (by omega : a+b ≤ a+2*b) 3).trans
      (Nat.le_mul_of_pos_left _ ha)
  have hupper : B+C ≤ 8*(a+b)^4 := by
    rw [hsum]
    calc
      _ ≤ (a+b) * (2*(a+b))^3 := Nat.mul_le_mul (Nat.le_add_right _ _)
        (Nat.pow_le_pow_left (by omega) _)
      _ = _ := by ring
  have heven : 2 ∣ u := by
    unfold u
    simp only [Nat.prime_two.dvd_mul]
    omega
  have hd : 3 ∣ B*C*(B+C) := by rw [hmul]; exact dvd_mul_of_dvd_left h3 _
  rcases lt_or_gt_of_ne hne with h|h
  · refine ⟨C,B,u,by omega,h,hBC.symm,?_,hu,?_,?_,heven,?_⟩
    · rwa [Nat.mul_comm C B,Nat.add_comm C B]
    · rwa [Nat.mul_comm C B,Nat.add_comm C B]
    · rwa [Nat.add_comm C B]
    · rwa [Nat.add_comm C B]
  · exact ⟨B,C,u,hC,h,hBC,hd,hu,hmul,hsize,heven,hupper⟩

theorem orbit_step {a b : ℕ} (hb : 0 < b) (hab : b < a)
    (hc : a.Coprime b) (h3 : 3 ∣ a*b*(a+b)) :
    ∃ x y u : ℕ, 0 < y ∧ y < x ∧ x.Coprime y ∧ 3 ∣ x*y*(x+y) ∧
      0 < u ∧ x*y*(x+y) = a*b*(a+b)*u^3 ∧ (a+b)^3 ≤ x+y := by
  obtain ⟨x,y,u,hy,hxy,hco,hd,hu,hmul,hsize,_,_⟩ := orbit_step_even hb hab hc h3
  exact ⟨x,y,u,hy,hxy,hco,hd,hu,hmul,hsize⟩

end Frey
