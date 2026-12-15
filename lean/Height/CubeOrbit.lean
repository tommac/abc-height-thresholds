module

public import Height.Orbit

/-!
# Cubic iteration with a growing power of two

Starting at (2,1), every step adds a factor 2 to the multiplier whose
cube occurs in the product. The rescaled height 2(a+b) grows at most
by taking a fourth power.
-/

@[expose] public section
namespace Frey

theorem cubic_iterate (N : ℕ) :
    ∃ a b u : ℕ, 0 < b ∧ b < a ∧ a.Coprime b ∧ N < a+b ∧ 0 < u ∧
      a*b*(a+b) = 6*(2^N*u)^3 ∧ 3^(3^N) ≤ a+b ∧ 2*(a+b) ≤ 6^(4^N) := by
  induction N with
  | zero => exact ⟨2,1,1,by decide⟩
  | succ N ih =>
    obtain ⟨a,b,u,hb,hab,hcop,hsize,hu,hprod,hlo,hhi⟩ := ih
    have hd : 3 ∣ a*b*(a+b) := by
      rw [hprod]
      exact dvd_mul_of_dvd_left (by decide : 3 ∣ 6) _
    obtain ⟨x,y,w,hy,hxy,hco,_,hw,hmul,hmin,heven,hmax⟩ :=
      orbit_step_even hb hab hcop hd
    obtain ⟨v,rfl⟩ := heven
    have hv : 0 < v := by omega
    have hg : a+b < (a+b)^3 := lt_self_pow₀ (by omega) (by decide)
    refine ⟨x,y,u*v,hy,hxy,hco,by omega,Nat.mul_pos hu hv,?_,?_,?_⟩
    · rw [hmul,hprod,pow_succ]
      ring
    · rw [pow_succ, pow_mul]
      exact (Nat.pow_le_pow_left hlo 3).trans hmin
    · calc
        _ ≤ 2*(8*(a+b)^4) := Nat.mul_le_mul_left _ hmax
        _ = (2*(a+b))^4 := by ring
        _ ≤ (6^(4^N))^4 := Nat.pow_le_pow_left hhi _
        _ = 6^(4^(N+1)) := by rw [← pow_mul, pow_succ]

theorem cubic_large (N : ℕ) :
    ∃ a b u : ℕ, 0 < a ∧ 0 < b ∧ a.Coprime b ∧ N < a+b ∧ 0 < u ∧
      a*b*(a+b) = 6*(2^N*u)^3 ∧ a+b ≤ 16^(4^N) := by
  obtain ⟨a,b,u,hb,hab,hcop,hsize,hu,hprod,_,hhi⟩ := cubic_iterate N
  exact ⟨a,b,u,hb.trans hab,hb,hcop,hsize,hu,hprod,
    (show a+b ≤ 6^(4^N) by omega).trans (Nat.pow_le_pow_left (by decide) _)⟩

end Frey
