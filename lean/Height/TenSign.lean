module

public import Height.TenBase

/-! Coprimality and rearrangement of the signed fifth-power difference. -/

@[expose] public section
namespace Frey

theorem tenPrime {p : ℕ} {x : ℤ} (hp : p.Prime) (h : ¬ (p:ℤ) ∣ x) :
    IsCoprime (p:ℤ) x := by
  rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast, hp.coprime_iff_not_dvd,
    ← Int.natCast_dvd]
  exact h

theorem tenPack (x y : ℤ) (N : ℕ) (h : IsCoprime x y)
    (hx : x ≠ 0) (hy : y ≠ 0) (hd : N < (x-y).natAbs) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a.Coprime b ∧ N < a+b ∧
      a+b = max (max x.natAbs y.natAbs) (x-y).natAbs ∧
      a*b*(a+b) = x.natAbs*y.natAbs*(x-y).natAbs ∧
      (x.natAbs*y.natAbs).Coprime (x-y).natAbs := by
  have hxd : IsCoprime x (x-y) := by
    simpa only [mul_one] using
      (IsCoprime.mul_sub_left_right_iff.mpr h : IsCoprime x (x*1-y))
  have hyd : IsCoprime y (x-y) := by
    simpa only [mul_one] using
      (IsCoprime.sub_mul_left_right_iff.mpr h.symm : IsCoprime y (x-y*1))
  have h1 := Int.isCoprime_iff_nat_coprime.mp hxd
  have h2 := Int.isCoprime_iff_nat_coprime.mp hyd
  have h3 := h1.mul_left h2
  have hx' := Int.natAbs_pos.mpr hx
  have hy' := Int.natAbs_pos.mpr hy
  obtain he | he | he :
      x.natAbs + y.natAbs = (x-y).natAbs ∨
      x.natAbs + (x-y).natAbs = y.natAbs ∨
      y.natAbs + (x-y).natAbs = x.natAbs := by omega
  · exact ⟨_, _, hx', hy', Int.isCoprime_iff_nat_coprime.mp h, by omega, by omega,
      by rw [he], h3⟩
  · refine ⟨_, _, hx', by omega, h1, by omega, by omega, ?_, h3⟩
    rw [he]
    ring
  · refine ⟨_, _, hy', by omega, h2, by omega, by omega, ?_, h3⟩
    rw [he]
    ring

theorem tenCross {N : ℕ} {u v : ℤ} (h : TenGood N u v) :
    (2*u.natAbs).Coprime (u.natAbs^4+10*u.natAbs^2*v.natAbs^2+5*v.natAbs^4) := by
  obtain ⟨hc,hu,hv,_,_,h5,_,_⟩ := h
  have h2v : IsCoprime (2:ℤ) v := tenPrime Nat.prime_two hv
  have h5u : IsCoprime (5:ℤ) u := tenPrime Nat.prime_five h5
  have h25 : IsCoprime (2:ℤ) 5 := (by decide : Nat.Coprime 2 5).isCoprime
  have hp : IsCoprime u (u^4+10*u^2*v^2+5*v^4) := by
    rw [show u^4+10*u^2*v^2+5*v^4 = 5*v^4+u*(u^3+10*u*v^2) by ring]
    exact (h5u.symm.mul_right (hc.pow_right (n:=4))).add_mul_left_right _
  have hq : IsCoprime (2:ℤ) (u^4+10*u^2*v^2+5*v^4) := by
    obtain ⟨w,hw⟩ := hu
    rw [show u^4+10*u^2*v^2+5*v^4 = 5*v^4+2*(w*(u^3+10*u*v^2)) by rw [hw]; ring]
    exact (h25.mul_right (h2v.pow_right (n:=4))).add_mul_left_right _
  have hs : IsCoprime (2*u) ((u.natAbs^4+10*u.natAbs^2*v.natAbs^2+5*v.natAbs^4:ℕ):ℤ) := by
    push_cast
    simp only [← abs_pow, abs_of_nonneg (show 0 ≤ u^4 by positivity),
      abs_of_nonneg (show 0 ≤ u^2 by positivity),
      abs_of_nonneg (show 0 ≤ v^2 by positivity),
      abs_of_nonneg (show 0 ≤ v^4 by positivity)]
    exact hq.mul_left hp
  rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_mul, Int.natAbs_natCast] at hs
  exact hs

theorem tenSigns {N : ℕ} {u v : ℤ} (h : TenGood N u v) :
    let X := (v+u).natAbs
    let Y := (v-u).natAbs
    let D := ((v+u)^5-(v-u)^5).natAbs
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a.Coprime b ∧ N < a+b ∧
      a+b = max (max (X^5) (Y^5)) D ∧ a*b*(a+b) = (X*Y)^5*D ∧
      ((X*Y)^5).Coprime D ∧ 0 < X ∧ 0 < Y := by
  obtain ⟨hc,hu,hv,h3,_,_,hu0,_⟩ := h
  have hx : v+u ≠ 0 := by omega
  have hy : v-u ≠ 0 := by omega
  have h2x : IsCoprime (2:ℤ) (v+u) := by
    obtain ⟨w,hw⟩ := hu
    rw [hw]
    exact (tenPrime Nat.prime_two hv).add_mul_left_right _
  have hux : IsCoprime u (v+u) := by simpa only [mul_one] using hc.add_mul_left_right 1
  have hxy : IsCoprime (v+u) (v-u) := by
    rw [show v-u = (v+u)*1 - 2*u by ring]
    exact IsCoprime.mul_sub_left_right_iff.mpr (h2x.mul_left hux).symm
  have hD : N < ((v+u)^5-(v-u)^5).natAbs := by
    rw [show (v+u)^5-(v-u)^5 = u*(2*(u^4+10*u^2*v^2+5*v^4)) by ring, Int.natAbs_mul]
    have hu3 : 3^(N+1) ∣ u.natAbs := by
      rw [← Int.natCast_dvd]
      push_cast
      exact h3
    have hlarge : N+1 < 3^(N+1) := Nat.lt_pow_self (by decide)
    have hu' := Nat.le_of_dvd (Int.natAbs_pos.mpr hu0) hu3
    have hpos : 0 < 2*(u^4+10*u^2*v^2+5*v^4) := by positivity
    exact lt_of_lt_of_le (by omega : N < u.natAbs)
      (Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr hpos.ne'))
  obtain ⟨a,b,ha,hb,hab,hn,hm,hp,hcd⟩ := tenPack _ _ N hxy.pow
    (pow_ne_zero 5 hx) (pow_ne_zero 5 hy) hD
  rw [Int.natAbs_pow, Int.natAbs_pow] at hm hp hcd
  dsimp only
  rw [mul_pow]
  exact ⟨a,b,ha,hb,hab,hn,hm,hp,hcd,Int.natAbs_pos.mpr hx,Int.natAbs_pos.mpr hy⟩

end Frey
