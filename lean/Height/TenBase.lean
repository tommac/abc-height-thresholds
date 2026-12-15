module

public import Mathlib.RingTheory.Int.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

/-! Polynomials and local conditions for the degree-nine recurrence. -/

@[expose] public section
namespace Frey

def tenP (u v : ℤ) : ℤ := 75*v^8 + 200*u^2*v^6 + 30*u^4*v^4 - u^8

def tenQ (u v : ℤ) : ℤ := 25*v^8 - 30*u^4*v^4 - 40*u^6*v^2 - 3*u^8

def TenGood (N : ℕ) (u v : ℤ) : Prop :=
  IsCoprime u v ∧ 2 ∣ u ∧ ¬ 2 ∣ v ∧ 3^(N+1) ∣ u ∧ ¬ 3 ∣ v ∧ ¬ 5 ∣ u ∧ u ≠ 0 ∧ v ≠ 0

theorem tenSeedPsi : (6:ℤ)^4 + 10*(6:ℤ)^2 + 5 = 1661 := by norm_num

end Frey
