module

public import Height.TenGap
public import Height.SixGap
public import Height.TransferSmall

/-!
# Statements for the paper, with the prime sums and level ranges explicit

These entry points have global, unambiguous names. The internal estimates
allow an arbitrary weight satisfying TenRule. Here it is discharged for both
prime sums and the order of the quantifiers makes simultaneity explicit.
-/
@[expose] public section
open Frey Real

theorem weightedRadicalSimultaneousGap (N : ℕ) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a.Coprime b ∧ N < a+b ∧ a+b ≤ 2097152^(9^N) ∧
      ∀ m : ℕ, 5 ≤ m →
        let n := a*b*(a+b)
        let B := 3*((m:ℝ)-1)/((m:ℝ)-3)
        let E := B*log (log ((a+b:ℕ):ℝ)) -
          (B*log (log 2097152) + coeff m * log 9966 + log 256)
        E ≤ jHeight a b - coeff m * residueCost m n ∧
        (10 ∣ m → E ≤ jHeight a b - coeff m * tameCost m n) := by
  obtain ⟨a,b,ha,hb,hc,hl,hu,h⟩ := tenSimultaneousGap N
  exact ⟨a,b,ha,hb,hc,hl,hu, fun m hm =>
    ⟨h m _ hm (tenResidueRule hm),fun hd => h m _ hm (tenGcdRule hm hd)⟩⟩

theorem weightedRadicalEndpoint {m : ℕ} (hm : 5 ≤ m) {D : ℝ}
    (hlt : D < 3*((m:ℝ)-1)/((m:ℝ)-3)) :
    ¬ ResidueLogEstimate m D ∧ (10 ∣ m → ¬ BoundedLogEstimate m D) :=
  ⟨tenResidueObstruction hm hlt, fun hd => tenGcdObstruction hm hd hlt⟩

theorem weightedRadicalLevelTen {D : ℝ} (hlt : D < 27/7) :
    ¬ BoundedLogEstimate 10 D := by
  apply tenGcdObstruction (by decide) (by decide)
  norm_num [tenSlope] at *
  exact hlt

theorem weightedRadicalGcdThreshold :
    RationalABC ↔ ∀ m : ℕ, 3 < m → (3 ∣ m ∨ 4 ∣ m ∨ 10 ∣ m) →
      ∀ A : ℝ, BoundedEstimate m A ↔ coeff m < A := by
  constructor
  · intro abc m hm h A
    rcases h with h3|h4|h10
    · exact thresholdEquivalence.mp abc m hm (Or.inl h3) A
    · exact thresholdEquivalence.mp abc m hm (Or.inr h4) A
    · exact tenThreshold.mp abc m (by omega) h10 A
  · intro h
    apply thresholdEquivalence.mpr
    intro m hm h34
    exact h m hm (h34.imp_right Or.inl)

theorem weightedRadicalResidueThreshold :
    RationalABC ↔ ∀ m : ℕ, 3 < m → ∀ A : ℝ, ResidueEstimate m A ↔ coeff m < A :=
  allResidueThreshold

theorem weightedRadicalTransfer {ι : Type*} (k : Frey.Transfer.Rule) {m a b : ℕ}
    (hm : 0 < m) (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b)
    (P : Frey.Transfer.Profile ι) :
    let L := log ((a+b:ℕ):ℝ)
    let S := Frey.Transfer.original k m a b L
    let T := Frey.Transfer.transferred k m a b P L
    (Frey.Transfer.remaining k m P ≤ 0 ∧ 0 ≤ T) ∨
    (0 < Frey.Transfer.remaining k m P ∧ S ≤ T ∧ (m = 4 → S = T)) := by
  rcases Frey.Transfer.transfer_limit k hm ha hb hc P le_rfl with h|h
  · exact Or.inl h
  · refine Or.inr ⟨h.1,h.2,?_⟩
    intro h4
    subst m
    exact ((Frey.Transfer.four_exact k P h.1).2.2.2.2.2 a b _).symm
