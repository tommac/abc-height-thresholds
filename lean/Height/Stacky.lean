module

public import Height.Sharp
public import Mathlib.Data.Nat.Prime.Infinite

/-!
# A residue-weighted cost and its sharp height inequality

This file treats the explicitly defined arithmetic sum. Each retained
prime contributes zero for valuations divisible by m. Otherwise it
contributes (1 − (v mod m)/m) log p. All sums omit primes dividing 2m.
-/

@[expose] public section
namespace Frey
noncomputable section
open Real

def residueWeight (m n p : ℕ) : ℝ :=
  if m ∣ n.factorization p then 0
  else (1 - ((n.factorization p % m : ℕ) : ℝ) / m) * log p

def residueCost (m n : ℕ) : ℝ :=
  ∑ p ∈ n.primeFactors with ¬p ∣ 2*m, residueWeight m n p

variable {m n p : ℕ}

/-- The nonzero residue is sandwiched between the gcd and the valuation. -/
theorem residueWeightBounds (hm : 0 < m) (hp : p ∈ n.primeFactors) :
    0 ≤ residueWeight m n p ∧ residueWeight m n p ≤ weight m n p ∧
      log p - (n.factorization p : ℝ)*log p / m ≤ residueWeight m n p := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hl := Real.log_natCast_nonneg p
  by_cases hd : m ∣ n.factorization p
  · have he : residueWeight m n p = weight m n p := by
      simp [residueWeight, hd, weight, Nat.gcd_eq_left hd, hm'.ne']
    rw [he]
    exact ⟨(weightBounds hm hp).1, le_rfl, (weightBounds hm hp).2.2⟩
  · let v := n.factorization p
    let r := v % m
    have hr : 0 < r := Nat.pos_of_ne_zero (fun hz => hd (Nat.dvd_of_mod_eq_zero hz))
    have hg : Nat.gcd m v ∣ r := by
      rw [Nat.gcd_rec]
      exact Nat.gcd_dvd_left _ _
    have hgr : (Nat.gcd m v : ℝ) ≤ r := by exact_mod_cast Nat.le_of_dvd hr hg
    have hrv : (r:ℝ) ≤ v := by exact_mod_cast Nat.mod_le v m
    have hrm : (r:ℝ) ≤ m := by exact_mod_cast (Nat.mod_lt v hm).le
    rw [residueWeight, ite_eq_right hd, weight]
    refine ⟨mul_nonneg (sub_nonneg.mpr ((div_le_one hm').mpr hrm)) hl,
      mul_le_mul_of_nonneg_right (sub_le_sub_left (div_le_div_of_nonneg_right hgr hm'.le) _) hl,
      ?_⟩
    rw [sub_mul, one_mul, div_mul_eq_mul_div]
    exact sub_le_sub_left
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hrv hl) hm'.le) _

theorem residueNonneg (hm : 0 < m) (n : ℕ) : 0 ≤ residueCost m n :=
  Finset.sum_nonneg fun _ hp => (residueWeightBounds hm (Finset.mem_filter.mp hp).1).1

theorem residue_le_tame (hm : 0 < m) (n : ℕ) : residueCost m n ≤ tameCost m n :=
  Finset.sum_le_sum fun _ hp => (residueWeightBounds hm (Finset.mem_filter.mp hp).1).2.1

/-- The loss at omitted primes is at most log rad(2m). -/
theorem residue_lower (hm : 0 < m) (n : ℕ) :
    log (rad n) - log n / m - log (rad (2*m)) ≤ residueCost m n := by
  by_cases hn : n = 0
  · subst n
    simpa [rad, residueCost] using (Real.log_natCast_nonneg (rad (2*m)))
  let S := n.primeFactors.filter (fun p => p ∣ 2*m)
  have hs : S ⊆ (2*m).primeFactors := by
    intro p hp
    obtain ⟨hp, hd⟩ := Finset.mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hd, by positivity⟩
  have split : (∑ p ∈ S, residueWeight m n p) + residueCost m n =
      ∑ p ∈ n.primeFactors, residueWeight m n p := Finset.sum_filter_add_sum_filter_not _ _ _
  have upper : (∑ p ∈ S, residueWeight m n p) ≤ log (rad (2*m)) := by
    rw [logRad]
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hs fun p _ _ => log_natCast_nonneg p)
    apply Finset.sum_le_sum
    intro p hp
    have hp' := (Finset.mem_filter.mp hp).1
    exact (residueWeightBounds hm hp').2.1.trans (weightBounds hm hp').2.1
  have lower : log (rad n) - log n / m ≤ ∑ p ∈ n.primeFactors, residueWeight m n p := by
    have sumDiv (f : ℕ → ℝ) : (∑ p ∈ n.primeFactors, f p) / m =
        ∑ p ∈ n.primeFactors, f p / m := by simp only [div_eq_mul_inv, Finset.sum_mul]
    rw [logRad, ← logFact hn, sumDiv, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun _ hp => (residueWeightBounds hm hp).2.2
  linarith only [lower, upper, split]

theorem residue_squeeze (hm : 0 < m) (n : ℕ) :
    log (rad n) - log n / m - log (rad (2*m)) ≤ residueCost m n ∧
    residueCost m n ≤ tameCost m n :=
  ⟨residue_lower hm n, residue_le_tame hm n⟩

def ResidueEstimate (m : ℕ) (A : ℝ) : Prop :=
  ∃ C : ℝ, ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b →
    jHeight a b ≤ A * residueCost m (a*b*(a+b)) + C

def ResidueLogEstimate (m : ℕ) (D : ℝ) : Prop :=
  ∃ C : ℝ, ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b →
    jHeight a b ≤ coeff m * residueCost m (a*b*(a+b)) + D * log (log ((a+b:ℕ):ℝ)) + C

def ResidueLevel (m : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ResidueEstimate m (coeff m + ε)

theorem ResidueLogEstimate.toTame (hm : 3 < m) {D : ℝ} (h : ResidueLogEstimate m D) :
    BoundedLogEstimate m D := by
  obtain ⟨C,hC⟩ := h
  refine ⟨C,fun a b ha hb hc => ?_⟩
  have hcost := mul_le_mul_of_nonneg_left (residue_le_tame (by omega : 0 < m) (a*b*(a+b)))
    (coeff_pos hm).le
  exact (hC a b ha hb hc).trans (add_le_add_left (add_le_add_left hcost _) _)

theorem residue_obstruction3 (hm : 3 < m) (hd : 3 ∣ m) {D : ℝ} (hlt : D < 3) :
    ¬ ResidueLogEstimate m D :=
  fun h => obstruction3 hm hd hlt (h.toTame hm)

theorem residue_obstruction4 (hm : 3 < m) (hd : 4 ∣ m) {D : ℝ}
    (hlt : D < 3*((m:ℝ)-2)/((m:ℝ)-3)) : ¬ ResidueLogEstimate m D :=
  fun h => obstruction4 hm hd hlt (h.toTame hm)

theorem ResidueEstimate.toTame (hm : 0 < m) {A : ℝ} (hA : 0 ≤ A)
    (h : ResidueEstimate m A) : BoundedEstimate m A := by
  obtain ⟨C,hC⟩ := h
  exact ⟨C, fun a b ha hb hc => (hC a b ha hb hc).trans (add_le_add_left
    (mul_le_mul_of_nonneg_left (residue_le_tame hm _) hA) _)⟩

theorem residue_necessary (hm : 3 < m) (hd : 3 ∣ m ∨ 4 ∣ m) {A : ℝ}
    (h : ResidueEstimate m A) : coeff m < A := by
  have hm0 : 0 < m := by omega
  by_contra! hle
  have h' : ResidueEstimate m (coeff m) := by
    obtain ⟨C,hC⟩ := h
    exact ⟨C,fun a b ha hb hc => (hC a b ha hb hc).trans
      (add_le_add_left (mul_le_mul_of_nonneg_right hle (residueNonneg hm0 _)) _)⟩
  exact lt_irrefl _ (necessary hm hd (h'.toTame hm0 (coeff_pos hm).le))

/-- The explicit divergent families need no change for the new cost. -/
theorem Saving.residue_gap {s : ℝ} {q : ℕ} (h : Saving m s q)
    (hm : 3 < m) (hs : 0 ≤ s) (N : ℕ) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a.Coprime b ∧ N < a+b ∧ a+b ≤ 40^((q^2)^N) ∧
      endpointSlope m s * log (log ((a+b:ℕ):ℝ)) - endpointLoss m s ≤
        jHeight a b - coeff m * residueCost m (a*b*(a+b)) := by
  obtain ⟨a,b,ha,hb,hc,hl,hu,hg⟩ := h.log_gap hm hs N
  exact ⟨a,b,ha,hb,hc,hl,hu,hg.trans (sub_le_sub_left
    (mul_le_mul_of_nonneg_left (residue_le_tame (by omega : 0 < m) _) (coeff_pos hm).le) _)⟩

theorem residue_triple {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hm : 0 < m) :
    let n := a*b*(a+b)
    log (rad n) - 3 * log ((a+b:ℕ):ℝ) / m ≤ residueCost m n + log (rad (2*m)) := by
  let n := a*b*(a+b)
  have hn : 0 < n := by unfold n; positivity
  have h : n ≤ (a+b)^3 := by
    unfold n
    rw [pow_succ, sq]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.le_add_left _ _))
  have hlog := Real.log_le_log (by exact_mod_cast hn : (0:ℝ) < n)
    (by exact_mod_cast h : (n : ℝ) ≤ ((a+b : ℕ) : ℝ)^3)
  rw [Real.log_pow, Nat.cast_ofNat] at hlog
  exact (sub_le_sub_left (div_le_div_of_nonneg_right hlog (by positivity : (0:ℝ) ≤ m)) _).trans
    (sub_le_iff_le_add.mp (residue_lower hm n))

theorem residue_forward (abc : RationalABC) (hm : 3 < m) : ResidueLevel m := by
  intro ε hε
  have hp : 0 < m := by omega
  have hm' : 3 < (m : ℝ) := by exact_mod_cast hm
  let A := coeff m + ε
  have hA : 0 < A := add_pos (coeff_pos hm) hε
  have hd : 0 < 1-3/(m:ℝ)-6/A := by
    rw [sub_pos, div_lt_iff₀ hA, mul_comm]
    have ht := (threshold (by positivity : (0:ℝ)<m)).mpr hm'
    unfold A
    rw [add_mul, coeff_cancel hm]
    exact lt_add_of_pos_right _ (mul_pos hε ht)
  obtain ⟨C, hC⟩ := abc _ hd
  refine ⟨A*(C+log (rad (2*m))) + log 256, ?_⟩
  intro a b ha hb hab
  let L := log ((a+b : ℕ) : ℝ)
  let n := a*b*(a+b)
  have hr := hC a b ha hb hab
  have hc := residue_triple ha hb hp
  have hj := (heightBounds ha hb hab).2
  have e : 6/A * L ≤ residueCost m n + (C+log (rad (2*m))) := by
    change (1-(1-3/(m:ℝ)-6/A))*L ≤ log (rad n)+C at hr
    change log (rad n) - 3*L/m ≤ residueCost m n + log (rad (2*m)) at hc
    rw [← div_mul_eq_mul_div] at hc
    linarith only [hr,hc]
  have e' := mul_le_mul_of_nonneg_left e hA.le
  rw [← mul_assoc, mul_div_cancel₀ _ hA.ne', mul_add] at e'
  change jHeight a b ≤ 6*L + log 256 at hj
  change jHeight a b ≤ A*residueCost m n + (A*(C+log (rad (2*m))) + log 256)
  linarith only [hj,e']

theorem residue_sharp (abc : RationalABC) (hm : 3 < m) (hd : 3 ∣ m ∨ 4 ∣ m) (A : ℝ) :
    ResidueEstimate m A ↔ coeff m < A := by
  refine ⟨residue_necessary hm hd, fun h => ?_⟩
  have hh := residue_forward abc hm (A-coeff m) (sub_pos.mpr h)
  rwa [add_sub_cancel] at hh

theorem ResidueLevel.toTame (hm : 3 < m) (h : ResidueLevel m) : LevelEstimate m := by
  intro ε he
  exact (h ε he).toTame (by omega) (add_pos (coeff_pos hm) he).le

/-- The reverse implication requires only an unbounded set of levels. -/
theorem residue_reverse (levels : ∀ X : ℝ, ∃ m : ℕ, X < (m:ℝ) ∧ ResidueLevel m) :
    RationalABC := by
  apply reverse
  intro X
  obtain ⟨m, hm, hh⟩ := levels (max X 3)
  have hX : X < (m:ℝ) := (le_max_left _ _).trans_lt hm
  have hm' : 3 < m := by exact_mod_cast (le_max_right _ _).trans_lt hm
  exact ⟨m,hX,hh.toTame hm'⟩

theorem residue_equivalence :
    RationalABC ↔ ∀ m : ℕ, 3 < m → ResidueLevel m := by
  refine ⟨fun abc _ hm => residue_forward abc hm, fun h => residue_reverse ?_⟩
  intro X
  obtain ⟨m,hm⟩ := exists_nat_gt (max X 3)
  exact ⟨m,(le_max_left _ _).trans_lt hm,h m (by exact_mod_cast (le_max_right _ _).trans_lt hm)⟩

theorem residue_threshold_equivalence :
    RationalABC ↔ ∀ m : ℕ, 3 < m → (3 ∣ m ∨ 4 ∣ m) →
      ∀ A : ℝ, ResidueEstimate m A ↔ coeff m < A := by
  refine ⟨fun abc _ hm hd => residue_sharp abc hm hd,fun h => residue_reverse ?_⟩
  intro X
  obtain ⟨k,hk⟩ := exists_nat_gt (max X 3)
  have h1 : X < (k:ℝ) := (le_max_left _ _).trans_lt hk
  have h2 : 3 < k := by exact_mod_cast (le_max_right _ _).trans_lt hk
  have h3 : 3 < 3*k := by omega
  refine ⟨3*k,h1.trans_le (by exact_mod_cast (show k ≤ 3*k by omega)),?_⟩
  intro ε he
  exact (h _ h3 (Or.inl (dvd_mul_right _ _)) _).mpr (lt_add_of_pos_right _ he)

/-- At valuation m−1 a retained prime contributes the full local gap
(m−2) log p / m, while all other prime contributions are nonnegative. -/
theorem residue_local_gap (hm : 2 < m) (hp : p ∈ n.primeFactors)
    (hnd : ¬ p ∣ 2*m) (hv : n.factorization p = m-1) :
    ((m:ℝ)-2) / m * log p ≤ tameCost m n - residueCost m n := by
  have hm0 : 0 < m := by omega
  have hm1 : 1 ≤ m := by omega
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm0
  have he : ¬ m ∣ m-1 := fun hd => by
    have h := Nat.le_of_dvd (by omega : 0 < m-1) hd
    omega
  have hg : Nat.gcd m (m-1) = 1 := (Nat.coprime_self_sub_right hm1).mpr (by simp)
  have hlocal : ((m:ℝ)-2) / m * log p = weight m n p - residueWeight m n p := by
    rw [weight, residueWeight, hv, hg, ite_eq_right he, Nat.mod_eq_of_lt (by omega : m-1 < m),
      Nat.cast_sub hm1, Nat.cast_one]
    field_simp
    ring
  rw [hlocal, tameCost, residueCost, ← Finset.sum_sub_distrib]
  apply Finset.single_le_sum (f := fun q => weight m n q - residueWeight m n q) (a := p)
  · intro q hq
    exact sub_nonneg.mpr (residueWeightBounds hm0 (Finset.mem_filter.mp hq).1).2.1
  · exact Finset.mem_filter.mpr ⟨hp,hnd⟩

/-- The two costs differ by an unbounded amount even on positive primitive
triples. Take a large prime p and the pair (p^(m−1),1). -/
theorem residue_unbounded_gap (hm : 2 < m) (B : ℝ) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a.Coprime b ∧
      B < tameCost m (a*b*(a+b)) - residueCost m (a*b*(a+b)) := by
  have hm' : 2 < (m:ℝ) := by exact_mod_cast hm
  have hd : 0 < ((m:ℝ)-2) / m := div_pos (by linarith) (by linarith)
  obtain ⟨N,hN⟩ := exists_nat_gt (exp (B / (((m:ℝ)-2) / m)))
  obtain ⟨p,hpN,hp⟩ := Nat.exists_infinite_primes (max N (2*m+1))
  have hpbig : 2*m < p := by omega
  have hp0 := hp.pos
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp0
  have hlog := (Real.lt_log_iff_exp_lt hp').mpr (hN.trans_le
    (Nat.cast_le.mpr (show N ≤ p by omega)))
  rw [div_lt_iff₀ hd, mul_comm] at hlog
  let a := p^(m-1)
  have ha : 0 < a := pow_pos hp0 _
  have hpa : p ∣ a := dvd_pow_self _ (by omega : m-1 ≠ 0)
  have hpb : ¬ p ∣ a+1 := by
    intro h
    have h1 : p ∣ 1 := by simpa using Nat.dvd_sub h hpa
    exact hp.ne_one (Nat.eq_one_of_dvd_one h1)
  have hnd : ¬ p ∣ 2*m := fun h =>
    hpbig.not_ge (Nat.le_of_dvd (by omega : 0 < 2*m) h)
  have hmem : p ∈ (a*(a+1)).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp,dvd_mul_of_dvd_left hpa _,by positivity⟩
  have hv : (a*(a+1)).factorization p = m-1 := by
    rw [Nat.factorization_mul ha.ne' (by positivity), Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hpb, add_zero]
    unfold a
    rw [hp.factorization_pow, Finsupp.single_eq_same]
  refine ⟨a,1,ha,by decide,by simp,?_⟩
  rw [mul_one]
  exact hlog.trans_le (residue_local_gap hm hmem hnd hv)

end
end Frey
