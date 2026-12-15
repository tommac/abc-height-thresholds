module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
Arithmetic and polynomial parts of the Frey division-field argument.
The weighted prime sum below is an explicit function of natural numbers.
Identification with the root discriminant up to the exceptional local terms
requires the separate ramification theorem of the paper.
-/
@[expose] public section
namespace Frey
noncomputable section
open Real

def model {R : Type*} [CommRing R] (a b : R) : WeierstrassCurve R :=
  ⟨0, b-a, 0, -a*b, 0⟩

theorem invariants {R : Type*} [CommRing R] (a b : R) :
    (model a b).c₄ = 16*(a^2+a*b+b^2) ∧
    (model a b).Δ = 16*(a*b*(a+b))^2 := by
  simp only [model, WeierstrassCurve.c₄, WeierstrassCurve.Δ,
    WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  constructor <;> ring

theorem jFraction (a b : ℚ) :
    (model a b).c₄^3 / (model a b).Δ =
    256*(a^2+a*b+b^2)^3 / (a*b*(a+b))^2 := by
  rw [(invariants a b).1, (invariants a b).2]
  rw [div_mul_eq_div_div]
  ring

theorem changeAtTwo (a b x y : ℚ) :
    (8*y+4*x)^2 - 4*x*(4*x-a)*(4*x+b) =
    64*(y^2+x*y-(x^3+((b-a-1)/4)*x^2-(a*b/16)*x)) := by ring

theorem changedInvariants (a b : ℚ) :
    let E : WeierstrassCurve ℚ := ⟨1, (b-a-1)/4, 0, -a*b/16, 0⟩
    E.c₄ = a^2+a*b+b^2 ∧ E.Δ = (a*b*(a+b))^2 / 256 := by
  simp only [WeierstrassCurve.c₄, WeierstrassCurve.Δ,
    WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  constructor <;> ring

theorem quadraticBounds (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    3*(a+b)^2/4 ≤ a^2+a*b+b^2 ∧ a^2+a*b+b^2 ≤ (a+b)^2 := by
  constructor <;> nlinarith [sq_nonneg (a-b), mul_nonneg ha hb]

/-- The actual radical of the positive integer n. -/
def rad (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

def weight (m n p : ℕ) : ℝ :=
  (1-(Nat.gcd m (n.factorization p) : ℝ) / m) * log p

def cost (m n : ℕ) : ℝ := ∑ p ∈ n.primeFactors, weight m n p

theorem logRad (n : ℕ) :
    log (rad n) = ∑ p ∈ n.primeFactors, log p := by
  unfold rad
  rw [Nat.cast_prod]
  apply Real.log_prod
  intro p hp
  exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero

theorem logFact {n : ℕ} (hn : n ≠ 0) :
    (∑ p ∈ n.primeFactors, (n.factorization p : ℝ)*log p) = log n := by
  have e : (∏ p ∈ n.primeFactors, p ^ n.factorization p) = n :=
    Nat.prod_factorization_pow_eq_self hn
  have he := congrArg (fun x : ℕ => log x) e
  simp only [Nat.cast_prod, Nat.cast_pow] at he
  rw [Real.log_prod] at he
  · simpa only [Real.log_pow] using he
  · intro p hp
    exact pow_ne_zero _ (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)

theorem weightBounds {m n p : ℕ} (hm : 0 < m) (hp : p ∈ n.primeFactors) :
    0 ≤ weight m n p ∧ weight m n p ≤ log p ∧
      log p - ((n.factorization p : ℝ)*log p)/m ≤ weight m n p := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  obtain ⟨prime, dvd, ne⟩ := Nat.mem_primeFactors.mp hp
  have hlog : 0 ≤ log p := Real.log_nonneg (by exact_mod_cast prime.one_lt.le)
  have h₁ : (Nat.gcd m (n.factorization p) : ℝ) ≤ m := by
    exact_mod_cast Nat.le_of_dvd hm (Nat.gcd_dvd_left m (n.factorization p))
  have h₂ : (Nat.gcd m (n.factorization p) : ℝ) ≤ n.factorization p := by
    exact_mod_cast Nat.le_of_dvd (prime.factorization_pos_of_dvd ne dvd)
      (Nat.gcd_dvd_right m (n.factorization p))
  unfold weight
  refine ⟨mul_nonneg (sub_nonneg.mpr ((div_le_one hm').mpr h₁)) hlog, ?_, ?_⟩
  · exact mul_le_of_le_one_left hlog (sub_le_self _ (by positivity))
  · have h := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h₂ hm'.le) hlog
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div] at h
    rw [sub_mul, one_mul, div_mul_eq_mul_div]
    exact sub_le_sub_left h _

theorem squeeze {m n : ℕ} (hm : 0 < m) (hn : n ≠ 0) :
    log (rad n) - log n / m ≤ cost m n ∧ cost m n ≤ log (rad n) := by
  have sumDiv (f : ℕ → ℝ) : (∑ p ∈ n.primeFactors, f p) / m = ∑ p ∈ n.primeFactors, f p / m := by
    simp only [div_eq_mul_inv, Finset.sum_mul]
  rw [logRad, ← logFact hn, sumDiv, ← Finset.sum_sub_distrib]
  exact ⟨Finset.sum_le_sum fun _ hp => (weightBounds hm hp).2.2,
    Finset.sum_le_sum fun _ hp => (weightBounds hm hp).2.1⟩

theorem levelReduction {M : ℕ} (hM : 0 < M) (v : ℕ) :
    let m := M / M.gcd 2
    M / M.gcd (2*v) = m / m.gcd v := by
  let g := M.gcd 2
  have hg : 0 < g := Nat.gcd_pos_of_pos_left 2 hM
  have hc : (2/g).Coprime (M/g) := (Nat.coprime_div_gcd_div_gcd hg).symm
  have h : M.gcd (2*v) = g*((M/g).gcd v) := by
    calc
      _ = (g*(M/g)).gcd (g*(2/g*v)) := by
        rw [← Nat.mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_left M 2),
          Nat.mul_div_cancel' (Nat.gcd_dvd_right M 2)]
      _ = _ := by
        rw [Nat.gcd_mul_left, Nat.gcd_comm (M/g), hc.gcd_mul_left_cancel, Nat.gcd_comm v]
  exact (congrArg (fun d => M/d) h).trans (Nat.div_div_eq_div_mul _ _ _).symm

theorem tripleCost {a b m : ℕ} (ha : 0 < a) (hb : 0 < b) (hm : 0 < m) :
    let n := a*b*(a+b)
    log (rad n) - 3 * log ((a+b : ℕ) : ℝ) / m ≤ cost m n ∧
      cost m n ≤ log (rad n) := by
  let n := a*b*(a+b)
  have hn : 0 < n := by unfold n; positivity
  have h : n ≤ (a+b)^3 := by
    unfold n
    rw [pow_succ, sq]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.le_add_left _ _))
  have hlog := Real.log_le_log (by exact_mod_cast hn : (0:ℝ) < n)
    (by exact_mod_cast h : (n : ℝ) ≤ ((a+b : ℕ) : ℝ)^3)
  rw [Real.log_pow] at hlog
  norm_num only [Nat.cast_ofNat] at hlog
  have hS := squeeze hm hn.ne'
  exact ⟨(sub_le_sub_left (div_le_div_of_nonneg_right hlog (by positivity : (0:ℝ) ≤ m)) _).trans
    hS.1, hS.2⟩

/-- At every level, valuations divisible by m are invisible. -/
theorem zeroCostOfPowers {m n : ℕ} (hm : 0 < m)
    (hv : ∀ p ∈ n.primeFactors, m ∣ n.factorization p) : cost m n = 0 := by
  apply Finset.sum_eq_zero
  intro p hp
  have h : (m : ℝ) ≠ 0 := by positivity
  simp [weight, Nat.gcd_eq_left (hv p hp), h]

def coeff (m : ℝ) := 6*m/(m-3)

theorem threshold {m : ℝ} (hm : 0 < m) : 0 < 1-3/m ↔ 3 < m := by
  rw [sub_pos, div_lt_one hm]

theorem exactTransfer {m H h d r C B : ℝ} (hm : 3 < m)
    (height : H ≤ 6*h+B) (localBound : r-3*h/m ≤ d+C) :
    H ≤ coeff m * (d+C+(h-r)) + B := by
  have hm' : 0 < m := by linarith
  have h₁ : 0 < m-3 := by linarith
  have hc : 0 < coeff m := by unfold coeff; positivity
  have id : 6*h = coeff m * ((r-3*h/m)+(h-r)) := by
    unfold coeff
    field_simp
    ring
  rw [id] at height
  exact height.trans (add_le_add (mul_le_mul_of_nonneg_left (add_le_add localBound le_rfl) hc.le) le_rfl)

theorem additiveLoss {m e H h d t C B : ℝ} (hm : 3 < m)
    (height : 6*h-B ≤ H)
    (estimate : d ≤ (1-3/m)*h-(1-e/m)*t+C) :
    6*(m-e)/(m-3)*t - coeff m*C-B ≤ H-coeff m*d := by
  have hm' : 0 < m := by linarith
  have h₁ : 0 < m-3 := by linarith
  have hc : 0 < coeff m := by unfold coeff; positivity
  have id : 6*(m-e)/(m-3)*t - coeff m*C-B =
      (6*h-B)-coeff m*((1-3/m)*h-(1-e/m)*t+C) := by
    unfold coeff
    field_simp
    ring
  rw [id]
  exact sub_le_sub height (mul_le_mul_of_nonneg_left estimate hc.le)

/-- The change of coordinates used for the three-cubes family. -/
theorem threeCubes (x y D : ℚ) (hx : x ≠ 0) (he : y^2=x^3-432*D^2) :
    ((36*D+y)/(6*x))^3+((36*D-y)/(6*x))^3=D := by
  field_simp
  linear_combination 216 * D * he

theorem fourthPowers (U V W D : ℚ) (hW : W ≠ 0)
    (he : (U/W^3)^2=(V/W^2)^3-D^2*(V/W^2)) :
    U^2=V*(V^2-D^2*W^4) := by
  field_simp at he
  linarith

theorem pointsThree :
    ∀ p ∈ ([(732,8784),(777,12411),(1281,42273)] : List (ℤ × ℤ)),
      p.2^2=p.1^3-432*854^2 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro p (rfl|rfl|rfl) <;> norm_num

theorem pointsFour :
    ∀ p ∈ ([(-1254,0),(0,0),(-912,25992),(-528,26136),(1650,43560)] : List (ℤ × ℤ)),
      p.2^2=p.1^3-1254^2*p.1 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro p (rfl|rfl|rfl|rfl|rfl) <;> norm_num

def quad (a b : ℕ) := a^2+a*b+b^2

theorem noOddCancellation {a b : ℕ} (h : a.Coprime b) :
    (quad a b).Coprime (a*b*(a+b)) := by
  have h₁ : a.Coprime (quad a b) := by
    rw [show quad a b = b^2+a*(a+b) by unfold quad; ring,
      Nat.coprime_add_mul_left_right]
    exact h.pow_right 2
  have h₂ : b.Coprime (quad a b) := by
    rw [show quad a b = a^2+b*(a+b) by unfold quad; ring,
      Nat.coprime_add_mul_left_right]
    exact h.symm.pow_right 2
  have h₃ : (a+b).Coprime (quad a b) := by
    rw [show quad a b = a^2+(a+b)*b by unfold quad; ring,
      Nat.coprime_add_mul_left_right]
    exact (Nat.coprime_self_add_left.mpr h.symm).pow_right 2
  exact (h₁.symm.mul_right h₂.symm).mul_right h₃.symm

def jNum (a b : ℕ) := 256*(quad a b)^3
def jDen (a b : ℕ) := (a*b*(a+b))^2

theorem cancellation {a b : ℕ} (h : a.Coprime b) :
    (jNum a b).gcd (jDen a b) ∣ 256 := by
  have hc := ((noOddCancellation h).pow_left 3).pow_right 2
  unfold jNum jDen
  rw [hc.gcd_mul_right_cancel]
  exact Nat.gcd_dvd_left _ _

/-- Logarithmic height of j, represented by the explicit numerator
and denominator after cancellation of their common factor. -/
def jHeight (a b : ℕ) : ℝ :=
  log (max (jNum a b) (jDen a b) : ℕ) - log ((jNum a b).gcd (jDen a b))

theorem heightBounds {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : a.Coprime b) :
    let L := log ((a+b : ℕ) : ℝ)
    6*L - log 256 ≤ jHeight a b ∧ jHeight a b ≤ 6*L + log 256 := by
  let c := a+b
  have hc : 0 < c := by unfold c; positivity
  have h₁ : c^2 ≤ 2*quad a b := by
    unfold c quad
    nlinarith [Nat.zero_le (a^2+b^2)]
  have h₂ : quad a b ≤ c^2 := by unfold c quad; nlinarith
  have h₃ : c^6 ≤ jNum a b := by
    calc
      _ = (c^2)^3 := by ring
      _ ≤ (2*quad a b)^3 := Nat.pow_le_pow_left h₁ 3
      _ ≤ _ := by unfold jNum; nlinarith [Nat.zero_le ((quad a b)^3)]
  have h₄ : jNum a b ≤ 256*c^6 := by
    rw [show c^6 = (c^2)^3 by ring]
    exact Nat.mul_le_mul_left 256 (Nat.pow_le_pow_left h₂ 3)
  have h₅ : jDen a b ≤ c^6 := by
    have h₆ : a*b*(a+b) ≤ c^3 := by
      rw [pow_succ, sq]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.le_add_left _ _))
    rw [show c^6 = (c^3)^2 by ring]
    exact Nat.pow_le_pow_left h₆ 2
  have hN : 0 < jNum a b := lt_of_lt_of_le (by positivity) h₃
  have hg := Nat.gcd_pos_of_pos_left (jDen a b) hN
  have hlow := log_le_log (by positivity : 0 < (c:ℝ)^6)
    (by exact_mod_cast h₃ : (c:ℝ)^6 ≤ (jNum a b : ℝ))
  have hhigh := log_le_log (by positivity : 0 < (jNum a b : ℝ))
    (by exact_mod_cast h₄ : (jNum a b : ℝ) ≤ 256*(c:ℝ)^6)
  have hcommon := log_le_log (by positivity : 0 < ((jNum a b).gcd (jDen a b) : ℝ))
    (by exact_mod_cast Nat.le_of_dvd (by decide : 0 < 256) (cancellation h) :
      ((jNum a b).gcd (jDen a b) : ℝ) ≤ 256)
  rw [log_mul (by norm_num) (by positivity), log_pow] at hhigh
  rw [log_pow] at hlow
  norm_num only [Nat.cast_ofNat] at hhigh hlow
  unfold jHeight
  rw [max_eq_left (h₅.trans h₃)]
  exact ⟨sub_le_sub hlow hcommon, (sub_le_self _ (log_natCast_nonneg _)).trans
    (hhigh.trans_eq (add_comm _ _))⟩

def tameCost (m n : ℕ) : ℝ :=
  ∑ p ∈ n.primeFactors with ¬p ∣ 2*m, weight m n p

/-- Omission of all primes above 2m has a uniform, explicit cost. -/
theorem omission {m : ℕ} (hm : 0 < m) (n : ℕ) :
    cost m n - log (rad (2*m)) ≤ tameCost m n ∧ tameCost m n ≤ cost m n := by
  let S := n.primeFactors.filter (fun p => p ∣ 2*m)
  have hs : S ⊆ (2*m).primeFactors := by
    intro p hp
    obtain ⟨hp, hd⟩ := Finset.mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hd, by positivity⟩
  have split : (∑ p ∈ S, weight m n p) + tameCost m n = cost m n :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  have nonneg : 0 ≤ ∑ p ∈ S, weight m n p :=
    Finset.sum_nonneg fun _ hp => (weightBounds hm (Finset.mem_filter.mp hp).1).1
  have upper : (∑ p ∈ S, weight m n p) ≤ log (rad (2*m)) := by
    rw [logRad]
    exact (Finset.sum_le_sum (fun _ hp => (weightBounds hm
      (Finset.mem_filter.mp hp).1).2.1)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hs fun p _ _ => log_natCast_nonneg p)
  constructor <;> linarith

/-- Quantified rational abc in logarithmic form. -/
def RationalABC : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b →
    (1-δ)*log ((a+b : ℕ) : ℝ) ≤ log (rad (a*b*(a+b))) + C

def LevelEstimate (m : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b →
    jHeight a b ≤ (coeff m+ε)*tameCost m (a*b*(a+b)) + C

theorem forward (abc : RationalABC) {m : ℕ} (hm : 3 < m) : LevelEstimate m := by
  intro ε hε
  have hp : 0 < m := by omega
  have hm' : 3 < (m:ℝ) := by exact_mod_cast hm
  have h₁ : 0 < (m:ℝ)-3 := by linarith
  have ha : 0 < coeff m := by unfold coeff; positivity
  let A := coeff m + ε
  have hA : 0 < A := by unfold A; positivity
  have id : coeff m * (1-3/(m:ℝ)) = 6 := by
    unfold coeff
    field_simp
  have hd : 0 < 1-3/(m:ℝ)-6/A := by
    rw [sub_pos, div_lt_iff₀ hA]
    have ht := (threshold (by positivity : (0:ℝ)<m)).mpr hm'
    unfold A
    nlinarith [mul_pos ht hε]
  obtain ⟨C, hC⟩ := abc _ hd
  refine ⟨A*(C+log (rad (2*m))) + log 256, ?_⟩
  intro a b hₐ hᵦ hab
  let L := log ((a+b : ℕ) : ℝ)
  let n := a*b*(a+b)
  have hr := hC a b hₐ hᵦ hab
  have hc := (tripleCost hₐ hᵦ hp).1
  have ho := (omission hp n).1
  have hj := (heightBounds hₐ hᵦ hab).2
  have e : 6/A * L ≤ tameCost m n + (C+log (rad (2*m))) := by
    change (1-(1-3/(m:ℝ)-6/A))*L ≤ log (rad n)+C at hr
    change log (rad n) - 3*L/m ≤ cost m n at hc
    rw [← div_mul_eq_mul_div] at hc
    linarith
  have e' := mul_le_mul_of_nonneg_left e hA.le
  rw [← mul_assoc, mul_div_cancel₀ _ hA.ne', mul_add] at e'
  change jHeight a b ≤ 6*L + log 256 at hj
  change jHeight a b ≤ A*tameCost m n + (A*(C+log (rad (2*m))) + log 256)
  linarith

/-- The converse needs only an unbounded set of admissible levels. -/
theorem reverse (levels : ∀ X : ℝ, ∃ m : ℕ, X < (m:ℝ) ∧ LevelEstimate m) :
    RationalABC := by
  intro δ hδ
  obtain ⟨m, hm, est⟩ := levels (3 + 6/δ)
  have hm' : 3 < (m:ℝ) := by linarith [show 0 < 6/δ by positivity]
  have hp : 0 < m := by exact_mod_cast (show (0:ℝ)<m by linarith)
  have h₁ : 0 < (m:ℝ)-3 := by linarith
  have Apos : 0 < coeff m + 3*δ := by unfold coeff; positivity
  have Amax : coeff m + 3*δ ≤ 6*(1+δ) := by
    have h : 6/δ < (m:ℝ)-3 := by linarith
    rw [div_lt_iff₀ hδ] at h
    unfold coeff
    rw [← le_sub_iff_add_le, div_le_iff₀ h₁]
    nlinarith
  obtain ⟨C,hC⟩ := est (3*δ) (by positivity)
  refine ⟨(C + log 256)/(6*(1+δ)), ?_⟩
  intro a b ha hb hab
  let n := a*b*(a+b)
  let L := log ((a+b : ℕ) : ℝ)
  have hd : tameCost m n ≤ log (rad n) :=
    (omission hp n).2.trans (tripleCost ha hb hp).2
  have h := (heightBounds ha hb hab).1.trans (hC a b ha hb hab)
  have h' := h.trans (add_le_add_left
    ((mul_le_mul_of_nonneg_left hd Apos.le).trans
      (mul_le_mul_of_nonneg_right Amax (log_natCast_nonneg _))) C)
  change 6*L-log 256 ≤ 6*(1+δ)*log (rad n)+C at h'
  change (1-δ)*L ≤ log (rad n)+(C+log 256)/(6*(1+δ))
  rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity : 0 < 6*(1+δ))]
  have hL : 0 ≤ L := log_natCast_nonneg _
  nlinarith [mul_nonneg (sq_nonneg δ) hL]

theorem arithmeticEquivalence :
    RationalABC ↔ ∀ m : ℕ, 3 < m → LevelEstimate m := by
  refine ⟨fun h _ hm => forward h hm, fun h => reverse ?_⟩
  intro X
  obtain ⟨m, hm⟩ := exists_nat_gt (max X 3)
  exact ⟨m, lt_of_le_of_lt (le_max_left _ _) hm,
    h m (by exact_mod_cast (lt_of_le_of_lt (le_max_right X 3) hm))⟩

/-- Explicit modular character rows. The convention for the root itself
uses the derivative. This checks the data, not the group-law descent. -/
def row (p α A : ℤ) (xs : List ℤ) : List Bool :=
  xs.map fun x =>
    let r := if (x-α)%p = 0 then 3*α^2+A else x-α
    decide ((r%p)^((p.toNat-1)/2)%p = p-1)

theorem rowsThree :
    let xs := [732,777,1281]
    row 5 3 0 xs = [false,false,true] ∧
    row 23 1 0 xs = [false,true,true] ∧
    row 29 19 0 xs = [true,false,true] := by decide

theorem rowsFour :
    let xs := [-1254,0,-912,-528,1650]
    let A : ℤ := -(1254^2)
    row 5 1 A xs = [true,false,true,false,false] ∧
    row 5 4 A xs = [true,false,false,true,false] ∧
    row 7 0 A xs = [true,true,true,false,true] ∧
    row 7 1 A xs = [true,true,false,true,false] ∧
    row 13 0 A xs = [true,false,true,true,false] := by decide

theorem rankThree (a b c : Bool) :
    c = false → (b ^^ c) = false → (a ^^ c) = false →
    a = false ∧ b = false ∧ c = false := by
  cases a <;> cases b <;> cases c <;> decide

theorem rankFive (a b c d e : Bool) :
    (a ^^ c) = false → (a ^^ d) = false → (a ^^ b ^^ c ^^ e) = false →
    (a ^^ b ^^ d) = false → (a ^^ c ^^ d) = false →
    a = false ∧ b = false ∧ c = false ∧ d = false ∧ e = false := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

theorem powerInvisible (n : ℕ) {m : ℕ} (hm : 0 < m) :
    cost m (n^m) = 0 := by
  apply zeroCostOfPowers hm
  intro p _
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  exact dvd_mul_right _ _

/-- Arithmetic part of the count of zeros and poles in both constructions. -/
theorem rigidity {p k r e S : ℕ} (h : p = 2*k+1) (hr : r ≤ k)
    (he : p-r+1 ≤ e+1) (hs : e+1 ≤ S) (hu : S ≤ 2+2*(k-r)) :
    r=0 ∧ e=p ∧ S=p+1 := by omega

theorem branchSum {I : Type*} (s : Finset I) (r e : I → ℝ)
    (d m : ℝ)
    (total : ∑ i ∈ s, r i*e i = 3*d)
    (ram : ∑ i ∈ s, r i*(e i-1) = 2*d-2) :
    ∑ i ∈ s, r i*(1-e i/m) = (1-3/m)*d+2 := by
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib] at ram
  have h : ∑ i ∈ s, r i * e i / m = (3*d)/m := by
    simp only [div_eq_mul_inv, ← Finset.sum_mul, total]
  simp only [mul_sub, mul_one, ← mul_div_assoc, Finset.sum_sub_distrib]
  rw [h]
  rw [total] at ram
  have hs : (∑ i ∈ s, r i) = d+2 := by linarith
  rw [hs]
  ring

theorem oddEighth {n : ℕ} (hn : n % 2 = 1) : n^8 % 32 = 1 := by
  have table : ∀ i : Fin 32, i.val % 2 = 1 → i.val^8 % 32 = 1 := by decide
  have h : n % 32 % 2 = 1 := by omega
  rw [Nat.pow_mod]
  exact table ⟨n%32, Nat.mod_lt n (by decide)⟩ h

theorem eighthDivisibility {u v : ℕ} (hu : u % 2 = 1) (hv : v % 2 = 1) :
    32 ∣ u^8-v^8 := by
  have h₁ := oddEighth hu
  have h₂ := oddEighth hv
  omega

theorem towerWindow {k h L x y : ℝ} (hL : 0 ≤ L)
    (hd : (k-1/4)*L ≤ x) (hu : x ≤ (k+5/4)*L)
    (hr : 0 ≤ y) (hc : y ≤ h) (hb : h ≤ L) :
    |x + y - (k-1/4)*L - h| ≤ 3/2*L := by
  rw [abs_le]
  constructor <;> linarith

theorem towerRestriction {H M l D R E : ℝ} (hM : 0 < M) (h : H ≤ M)
    (hl : 0 ≤ l) (hp : l ≤ H/M) (he : |D+l-R| ≤ E) :
    |D-R| ≤ E+1 := by
  have h₁ := (div_le_one hM).mpr h
  rw [abs_le] at he ⊢
  constructor <;> linarith

/-- Each positive primitive triple is indexed by (a,b), with c=a+b. -/
def primitive (z : ℕ × ℕ) : Prop :=
  0 < z.1 ∧ 0 < z.2 ∧ z.1.Coprime z.2

def rationalJ (z : ℕ × ℕ) : ℚ := (jNum z.1 z.2 : ℚ) / jDen z.1 z.2

theorem finiteLogHeight (B : ℝ) :
    {z : ℕ × ℕ | primitive z ∧ log ((z.1+z.2 : ℕ) : ℝ) ≤ B}.Finite := by
  obtain ⟨N,hN⟩ := exists_nat_gt (exp B)
  let f : Fin N × Fin N → ℕ × ℕ := fun z => (z.1.val, z.2.val)
  apply (Set.finite_range f).subset
  rintro ⟨a,b⟩ ⟨⟨ha,hb,_⟩,hl⟩
  change 0 < a at ha
  change 0 < b at hb
  have h : ((a+b : ℕ) : ℝ) < N :=
    lt_of_le_of_lt ((log_le_iff_le_exp (by positivity : (0:ℝ)<((a+b : ℕ):ℝ))).mp hl) hN
  have h' : a+b < N := by exact_mod_cast h
  exact ⟨(⟨a,by omega⟩,⟨b,by omega⟩),rfl⟩

/-- Unconditional elementary finiteness at every fixed j-height. -/
theorem finiteJHeight (B : ℝ) :
    {z : ℕ × ℕ | primitive z ∧ jHeight z.1 z.2 ≤ B}.Finite := by
  apply (finiteLogHeight ((B+log 256)/6)).subset
  intro z hz
  obtain ⟨ha,hb,hc⟩ := hz.1
  exact ⟨hz.1, by linarith [(heightBounds ha hb hc).1,hz.2]⟩

theorem finiteJValues (B : ℝ) :
    (rationalJ '' {z : ℕ × ℕ | primitive z ∧ jHeight z.1 z.2 ≤ B}).Finite :=
  (finiteJHeight B).image rationalJ

/-- For the explicit arithmetic cost a conditional finiteness statement
follows from rational abc. No finiteness theorem for curves is assumed. -/
theorem finiteTameCost (abc : RationalABC) {m : ℕ} (hm : 3 < m) (B : ℝ) :
    {z : ℕ × ℕ | primitive z ∧ tameCost m (z.1*z.2*(z.1+z.2)) ≤ B}.Finite := by
  obtain ⟨C,hC⟩ := forward abc hm 1 zero_lt_one
  have hm' : 3 < (m : ℝ) := by exact_mod_cast hm
  have h₁ : 0 < (m : ℝ)-3 := by linarith
  have hpos : 0 ≤ coeff m + 1 := by unfold coeff; positivity
  apply (finiteJHeight ((coeff m + 1)*B+C)).subset
  intro z hz
  obtain ⟨ha,hb,hc⟩ := hz.1
  exact ⟨hz.1, (hC _ _ ha hb hc).trans
    (add_le_add_left (mul_le_mul_of_nonneg_left hz.2 hpos) C)⟩

theorem finiteTameJValues (abc : RationalABC) {m : ℕ} (hm : 3 < m) (B : ℝ) :
    (rationalJ '' {z : ℕ × ℕ | primitive z ∧
      tameCost m (z.1*z.2*(z.1+z.2)) ≤ B}).Finite :=
  (finiteTameCost abc hm B).image rationalJ

/-- An unconditional reduction for the bounded-cost problem. Every
nonexceptional prime whose valuation is not a multiple of m has
logarithm at most twice the cost bound. -/
theorem visiblePrime {m n p : ℕ} (hm : 0 < m) (hp : p ∈ n.primeFactors)
    (hpe : ¬p ∣ 2*m) (hv : ¬m ∣ n.factorization p) :
    log p ≤ 2*tameCost m n := by
  let g := m.gcd (n.factorization p)
  have hdiv : g ∣ m := Nat.gcd_dvd_left _ _
  have hne : m ≠ g := by
    intro h
    exact hv (h.symm ▸ (show g ∣ n.factorization p from Nat.gcd_dvd_right _ _))
  have hhalf : 2*g ≤ m := by
    obtain ⟨k,hk⟩ := hdiv
    have h₂ : 2 ≤ k := by
      by_contra! h
      have : k=0 ∨ k=1 := by omega
      rcases this with rfl | rfl <;> simp_all
    rw [hk, mul_comm g]
    exact Nat.mul_le_mul_right _ h₂
  have hg : (g:ℝ) / m ≤ 1/2 := by
    rw [div_le_div_iff₀ (by positivity : (0:ℝ)<m) (by norm_num : (0:ℝ)<2)]
    have : 2*(g:ℝ) ≤ (m:ℝ) := by exact_mod_cast hhalf
    linarith
  have hs : weight m n p ≤ tameCost m n := by
    apply Finset.single_le_sum
    · intro q hq
      exact (weightBounds hm (Finset.mem_filter.mp hq).1).1
    · exact Finset.mem_filter.mpr ⟨hp,hpe⟩
  change (1-(g:ℝ)/m)*log p ≤ tameCost m n at hs
  nlinarith [mul_le_mul_of_nonneg_right hg (log_natCast_nonneg p)]

theorem boundedExceptionalSupport {m : ℕ} (hm : 0 < m) (B : ℝ) :
    ∃ N : ℕ, ∀ n : ℕ, tameCost m n ≤ B → ∀ p : ℕ, N < p → m ∣ n.factorization p := by
  obtain ⟨K,hK⟩ := exists_nat_gt (exp (2*B))
  refine ⟨max K (2*m), ?_⟩
  intro n hn p hp
  by_contra hv
  have hp' : p ∈ n.primeFactors := by
    change p ∈ n.factorization.support
    exact Finsupp.mem_support_iff.mpr (fun e => hv (e.symm ▸ dvd_zero m))
  have hpe : ¬p ∣ 2*m := fun h => by
    have := Nat.le_of_dvd (by positivity : 0 < 2*m) h
    omega
  have hv' := visiblePrime hm hp' hpe hv
  have pos : 0 < p := by omega
  have h : (p:ℝ) ≤ exp (2*B) :=
    (log_le_iff_le_exp (by positivity : (0:ℝ)<p)).mp (by linarith)
  have : p < K := by exact_mod_cast h.trans_lt hK
  omega

end
end Frey
