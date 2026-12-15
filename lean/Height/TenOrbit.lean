module

public import Height.TenBase

/-!
# Primitivity and divisibility in the degree-nine iteration

The Bézout identity for P and Q leaves only primes dividing 2, 5 or v.
The conditions at 2 and 5 are inherited. Each step increases the guaranteed
exponent at 3 by one while retaining a unit in the other coordinate.
-/
@[expose] public section
namespace Frey

theorem tenBezout (u v : ℤ) :
    (24*u^6 + 311*u^4*v^2 + 120*u^2*v^4 - 75*v^6) * tenP u v +
    (-8*u^6 + 3*u^4*v^2 + 240*u^2*v^4 + 1505*v^6) * tenQ u v =
      2^8 * 5^3 * v^14 := by
  unfold tenP tenQ
  ring

theorem tenPAtFive {u v : ℤ} (h5 : IsCoprime u 5) : IsCoprime (tenP u v) 5 := by
  rw [show tenP u v = -(u^8) + 5*(15*v^8 + 40*u^2*v^6 + 6*u^4*v^4) by unfold tenP; ring]
  exact (h5.pow_left (m:=8)).neg_left.add_mul_left_left _

theorem tenCoprime {u v : ℤ} (hc : IsCoprime u v) (h2 : 2 ∣ u) (h5 : IsCoprime u 5) :
    IsCoprime (u * tenP u v) (v * tenQ u v) := by
  have hv : IsCoprime (tenP u v) v := by
    rw [show tenP u v = -(u^8) + v*(75*v^7 + 200*u^2*v^5 + 30*u^4*v^3) by
      unfold tenP; ring]
    exact (hc.pow_left (m:=8)).neg_left.add_mul_left_left _
  have hu : IsCoprime u (tenQ u v) := by
    rw [show tenQ u v = 5^2*v^8 + u*(-30*u^3*v^4 - 40*u^5*v^2 - 3*u^7) by
      unfold tenQ; ring]
    exact ((h5.pow_right (n:=2)).mul_right (hc.pow_right (n:=8))).add_mul_left_right _
  have hp2 : IsCoprime (tenP u v) 2 := by
    have hv2 := (hc.of_isCoprime_of_dvd_left h2).symm
    have h75 : IsCoprime (75:ℤ) 2 := Int.isCoprime_iff_nat_coprime.mpr (by decide)
    obtain ⟨k,hk⟩ := h2
    rw [hk, show tenP (2*k) v = 75*v^8 + 2*(400*k^2*v^6 + 240*k^4*v^4 - 128*k^8) by
      unfold tenP; ring]
    exact (h75.mul_left (hv2.pow_left (m:=8))).add_mul_left_left _
  have hp5 : IsCoprime (tenP u v) 5 := tenPAtFive h5
  have hpq : IsCoprime (tenP u v) (tenQ u v) := by
    have h := ((hp2.pow_right (n:=8)).mul_right (hp5.pow_right (n:=3))).mul_right
      (hv.pow_right (n:=14))
    rw [← tenBezout u v] at h
    rw [mul_comm _ (tenP u v), add_comm, IsCoprime.add_mul_left_right_iff] at h
    exact h.of_mul_right_right
  exact (hc.mul_right hu).mul_left (hv.mul_right hpq)

theorem tenThree {u v : ℤ} (hu : 3 ∣ u) : 3 ∣ tenP u v := by
  obtain ⟨k,rfl⟩ := hu
  refine ⟨25*v^8 + 600*k^2*v^6 + 810*k^4*v^4 - 2187*k^8, ?_⟩
  unfold tenP
  ring

theorem tenStep {N : ℕ} {u v : ℤ} (h : TenGood N u v) :
    TenGood (N+1) (u*tenP u v) (v*tenQ u v) := by
  obtain ⟨hc,h2,_,h3,_,h5,_,_⟩ := h
  have p2 : Prime (2:ℤ) := by decide
  have p3 : Prime (3:ℤ) := by decide
  have p5 : Prime (5:ℤ) := by decide
  have h5u := (p5.coprime_iff_not_dvd.mpr h5).symm
  have hc' := tenCoprime hc h2 h5u
  have h2' : 2 ∣ u*tenP u v := dvd_mul_of_dvd_left h2 _
  have h3' : 3^((N+1)+1) ∣ u*tenP u v := by
    rw [pow_succ]
    exact mul_dvd_mul h3 (tenThree ((dvd_pow_self _ (Nat.succ_ne_zero N)).trans h3))
  have h5' : ¬ 5 ∣ u*tenP u v :=
    p5.coprime_iff_not_dvd.mp (h5u.mul_left (tenPAtFive h5u)).symm
  have h2v := p2.coprime_iff_not_dvd.mp (hc'.of_isCoprime_of_dvd_left h2')
  have h3v := p3.coprime_iff_not_dvd.mp (hc'.of_isCoprime_of_dvd_left
    ((dvd_pow_self _ (Nat.succ_ne_zero (N+1))).trans h3'))
  exact ⟨hc',h2',h2v,h3',h3v,h5',fun e => h5' (e.symm ▸ dvd_zero 5),
    fun e => h2v (e.symm ▸ dvd_zero 2)⟩

theorem tenSeed : TenGood 0 6 1 := by
  exact ⟨Int.isCoprime_iff_nat_coprime.mpr (by decide), by decide⟩







end Frey
