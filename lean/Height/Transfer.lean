module

public import Height.AllLevels

/-!
# What a degree bound on new factors permits

This is a numerical obstruction to one rational-map transfer strategy.
The geometric input is a list of multiplicities satisfying the two numerical
constraints in `Profile`.  No result about the existence of a map is assumed.
-/
@[expose] public section
namespace Frey.Transfer
noncomputable section
open Real

inductive Rule where
  | gcd
  | residue

def score (k : Rule) : ℕ → ℕ → ℝ :=
  match k with
  | .gcd => tameCost
  | .residue => residueCost

/-- Charge of one prime of valuation v, in units of log p. -/
def charge (k : Rule) (m v : ℕ) : ℝ :=
  match k with
  | .gcd => 1 - (Nat.gcd m v : ℝ) / m
  | .residue => if m ∣ v then 0 else 1 - (↑(v % m) : ℝ) / m

variable {m n v e : ℕ}

theorem score_sum (k : Rule) (m n : ℕ) :
    score k m n = ∑ p ∈ n.primeFactors with ¬p ∣ 2*m,
      charge k m (n.factorization p) * log p := by
  cases k with
  | gcd => rfl
  | residue =>
    simp only [score,residueCost]
    apply Finset.sum_congr rfl
    intro p _
    simp only [charge, residueWeight, ite_mul, zero_mul]

def roundUp (m v : ℕ) : ℕ := v / m + if m ∣ v then 0 else 1

theorem roundUp_iff (hm : 0 < m) (v q : ℕ) : roundUp m v ≤ q ↔ v ≤ q*m := by
  unfold roundUp
  by_cases h : m ∣ v
  · rw [ite_eq_left h, Nat.add_zero]
    constructor
    · intro hle
      exact (Nat.div_mul_cancel h).symm.le.trans (Nat.mul_le_mul_right _ hle)
    · intro hle
      exact Nat.div_le_of_le_mul (by rwa [Nat.mul_comm])
  · rw [ite_eq_right h, Nat.succ_le_iff, Nat.div_lt_iff_lt_mul hm]
    exact ⟨Nat.le_of_lt, fun hle => lt_of_le_of_ne hle
      (fun eq => h (eq.symm ▸ Nat.dvd_mul_left m q))⟩

theorem residue_formula (hm : 0 < m) (v : ℕ) :
    charge .residue m v = (roundUp m v : ℝ) - v / (m:ℝ) := by
  have hp : 0 < (m:ℝ) := by positivity
  have id : (↑(v%m) : ℝ) + (m:ℝ)*↑(v/m) = v := by
    exact_mod_cast Nat.mod_add_div v m
  unfold roundUp charge
  by_cases h : m ∣ v
  · rw [ite_eq_left h, ite_eq_left h, Nat.add_zero]
    rw [Nat.mod_eq_zero_of_dvd h, Nat.cast_zero, zero_add] at id
    field_simp
    linarith
  · rw [ite_eq_right h, ite_eq_right h, Nat.cast_add, Nat.cast_one]
    field_simp
    linarith

theorem charge_lower (k : Rule) (hm : 0 < m) (hv : 0 < v) :
    1 - (v : ℝ) / m ≤ charge k m v := by
  cases k with
  | gcd =>
    exact sub_le_sub_left (div_le_div_of_nonneg_right
      (by exact_mod_cast Nat.le_of_dvd hv (Nat.gcd_dvd_right m v) :
        (Nat.gcd m v : ℝ) ≤ v) (by positivity : (0:ℝ) ≤ m)) _
  | residue =>
    rw [residue_formula hm]
    have h : 0 < roundUp m v := by
      by_contra! h
      have := (roundUp_iff hm v 0).mp h
      omega
    have h1 : (1:ℝ) ≤ roundUp m v := by exact_mod_cast h
    linarith only [h1]

theorem charge_nonneg (k : Rule) (hm : 0 < m) (v : ℕ) : 0 ≤ charge k m v := by
  have hp : 0 < (m:ℝ) := by positivity
  cases k with
  | gcd =>
    apply sub_nonneg.mpr
    exact (div_le_one hp).mpr (by exact_mod_cast Nat.le_of_dvd hm (Nat.gcd_dvd_left m v))
  | residue =>
    rw [residue_formula hm]
    apply sub_nonneg.mpr
    exact (div_le_iff₀ hp).mpr (by exact_mod_cast (roundUp_iff hm v _).mp le_rfl)

/-- Rescaling an old valuation can lose at most (e−1)v/m. -/
theorem charge_loss (k : Rule) (hm : 0 < m) (he : 0 < e) (hv : 0 < v) :
    charge k m v - ((e:ℝ)-1) / m * v ≤ charge k m (e*v) := by
  have hp : 0 < (m:ℝ) := by positivity
  cases k with
  | residue =>
    have h : roundUp m v ≤ roundUp m (e*v) :=
      (roundUp_iff hm v _).mpr ((Nat.le_mul_of_pos_left v he).trans
        ((roundUp_iff hm (e*v) _).mp le_rfl))
    rw [residue_formula hm, residue_formula hm, Nat.cast_mul]
    have hh : (roundUp m v : ℝ) ≤ roundUp m (e*v) := by exact_mod_cast h
    simp only [div_eq_mul_inv]
    linarith only [hh]
  | gcd =>
    have hd : Nat.gcd m (e*v) ∣ e * Nat.gcd m v := by
      rw [← Nat.gcd_mul_left]
      exact Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (Nat.dvd_mul_left m e))
        (Nat.gcd_dvd_right _ _)
    have hx : (Nat.gcd m (e*v) : ℝ) ≤ e * (Nat.gcd m v : ℝ) := by
      exact_mod_cast Nat.le_of_dvd (Nat.mul_pos he (Nat.gcd_pos_of_pos_left _ hm)) hd
    have hy : (Nat.gcd m v : ℝ) ≤ v := by
      exact_mod_cast Nat.le_of_dvd hv (Nat.gcd_dvd_right _ _)
    have hz : (1:ℝ) ≤ e := by exact_mod_cast he
    simp only [charge]
    field_simp
    nlinarith only [hx, mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr hy)]

/-- Charging a new factor by the full logarithm of its value costs at most
the unit-valuation charge of its multiplicity. This handles e > m as well. -/
theorem charge_upper (k : Rule) (hm : 0 < m) (e : ℕ) (hv : 0 < v) :
    charge k m (e*v) ≤ charge k m e * v := by
  cases k with
  | residue =>
    have h : roundUp m (e*v) ≤ roundUp m e * v := by
      rw [roundUp_iff hm]
      exact (Nat.mul_le_mul_right v ((roundUp_iff hm e _).mp le_rfl)).trans_eq
        (by ring)
    have hh : (roundUp m (e*v) : ℝ) ≤ (roundUp m e : ℝ) * v := by exact_mod_cast h
    rw [residue_formula hm, residue_formula hm, Nat.cast_mul]
    simp only [div_eq_mul_inv]
    linarith only [hh]
  | gcd =>
    have hd : Nat.gcd m e ∣ Nat.gcd m (e*v) :=
      Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) v)
    have h : (Nat.gcd m e : ℝ) ≤ Nat.gcd m (e*v) := by
      exact_mod_cast Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hm) hd
    apply le_trans (b := charge .gcd m e)
    · exact sub_le_sub_left (div_le_div_of_nonneg_right h (by positivity : (0:ℝ) ≤ m)) 1
    · exact le_mul_of_one_le_right (charge_nonneg _ hm _) (by exact_mod_cast hv)

theorem score_nonneg (k : Rule) (hm : 0 < m) (n : ℕ) : 0 ≤ score k m n := by
  rw [score_sum]
  exact Finset.sum_nonneg fun p _ =>
    mul_nonneg (charge_nonneg _ hm _) (log_natCast_nonneg p)

/-- The full logarithm includes the omitted primes. It can only enlarge
the budget for either comparison in `power_score`. -/
theorem retained_log_le (m : ℕ) (hn : 0 < n) :
    (∑ p ∈ n.primeFactors with ¬p ∣ 2*m, (n.factorization p : ℝ) * log p) ≤ log n := by
  rw [← logFact hn.ne']
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun p _ _ => mul_nonneg (by positivity) (log_natCast_nonneg p))

theorem power_score (k : Rule) (hm : 0 < m) (hn : 0 < n) (he : 0 < e) :
    score k m n - ((e:ℝ)-1)/m * log n ≤ score k m (n^e) ∧
      score k m (n^e) ≤ charge k m e * log n := by
  have lt := retained_log_le m hn
  have ep : (1:ℝ) ≤ e := by exact_mod_cast he
  have hpos (p : ℕ) (h : p ∈ n.primeFactors.filter (fun p => ¬p ∣ 2*m)) :
      0 < n.factorization p := by
    obtain ⟨pr,d,ne⟩ := Nat.mem_primeFactors.mp (Finset.mem_filter.mp h).1
    exact pr.factorization_pos_of_dvd ne d
  rw [score_sum, score_sum, Nat.primeFactors_pow n he.ne']
  simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  constructor
  · have hnneg : 0 ≤ ((e:ℝ)-1)/m := div_nonneg (sub_nonneg.mpr ep) (by positivity)
    refine le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_left lt hnneg) _) ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro p h
    rw [← mul_assoc, ← sub_mul]
    exact mul_le_mul_of_nonneg_right (charge_loss k hm he (hpos p h)) (log_natCast_nonneg _)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left lt (charge_nonneg k hm e))
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p h
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (charge_upper k hm e (hpos p h)) (log_natCast_nonneg _)

theorem score_coprime (k : Rule) {x y : ℕ}
    (hx : 0 < x) (hy : 0 < y) (h : x.Coprime y) :
    score k m (x*y) = score k m x + score k m y := by
  cases k with
  | gcd => exact tameCoprime hx hy h
  | residue => exact residueCoprime hx hy h

variable {a b : ℕ}

theorem score_three (k : Rule) (m : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b)
    (x y z : ℕ) :
    score k m (a^x*b^y*(a+b)^z) =
      score k m (a^x) + score k m (b^y) + score k m ((a+b)^z) := by
  have ac : a.Coprime (a+b) := Nat.coprime_self_add_right.mpr hc
  have bc : b.Coprime (a+b) := Nat.coprime_add_self_right.mpr hc.symm
  rw [score_coprime k (by positivity) (by positivity)
    (((ac.pow_left x).mul_left (bc.pow_left y)).pow_right z),
    score_coprime k (by positivity) (by positivity) ((hc.pow_left x).pow_right y)]

/-- Numerical data for the three fibres over 0, 1 and ∞ of a degree-d map.
A zero among x, y, z means that the corresponding original marked point
is absent from these fibres. The other geometric points are listed in
`extra`, with conjugates counted separately. The field `rh` is the
numerical Riemann–Hurwitz inequality, taken here as an explicit input. -/
structure Profile (ι : Type*) where
  d : ℕ
  degree_pos : 0 < d
  x : ℕ
  y : ℕ
  z : ℕ
  extra : Finset ι
  r : ι → ℕ
  local_pos : ∀ i ∈ extra, 0 < r i
  degree_total : x + y + z + (∑ i ∈ extra, r i) = 3*d
  rh : d + 2 ≤ extra.card + (if x = 0 then 0 else 1) +
    (if y = 0 then 0 else 1) + (if z = 0 then 0 else 1)

variable {ι : Type*}

def baseline (m : ℕ) : ℝ := 1 - 3 / (m:ℝ)

/-- Coefficient left for the original primes after charging every new
factor by its degree times the original height. -/
def remaining (k : Rule) (m : ℕ) (P : Profile ι) : ℝ :=
  baseline m * P.d - ∑ i ∈ P.extra, charge k m (P.r i)

/-- The part of the gap caused by ramification and the new factors. -/
def slack (k : Rule) (m : ℕ) (P : Profile ι) : ℝ :=
  1 - ((P.x:ℝ) + P.y + P.z)/m - remaining k m P

/-- Even the sharp uniform price of a new factor contributes at least
1−e/m. Summing uses the total multiplicity over the three fibres. -/
theorem remaining_bound (k : Rule) (hm : 0 < m) (P : Profile ι) :
    remaining k m P ≤ (P.d:ℝ) - P.extra.card - ((P.x:ℝ) + P.y + P.z)/m := by
  have total : (P.x:ℝ) + P.y + P.z + (∑ i ∈ P.extra, (P.r i:ℝ)) = 3*P.d := by
    exact_mod_cast P.degree_total
  have price := Finset.sum_le_sum (s := P.extra) (fun i hi =>
    charge_lower k hm (P.local_pos i hi))
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at price
  simp only [div_eq_mul_inv, ← Finset.sum_mul] at price
  unfold remaining baseline
  refine le_trans (sub_le_sub_left price _) ?_
  simp only [div_eq_mul_inv]
  have w : ((P.x:ℝ) + P.y + P.z + (∑ i ∈ P.extra, (P.r i:ℝ))) * (m:ℝ)⁻¹ =
      (3*(P.d:ℝ)) * (m:ℝ)⁻¹ := congrArg (fun t : ℝ => t * (m:ℝ)⁻¹) total
  linarith only [w]

theorem slack_nonneg (k : Rule) (hm : 0 < m) (P : Profile ι) :
    0 ≤ slack k m P := by
  have h := P.rh
  have hcard : (P.d:ℝ) ≤ P.extra.card + 1 := by
    exact_mod_cast (show P.d ≤ P.extra.card + 1 by split_ifs at h <;> omega)
  unfold slack
  linarith only [remaining_bound k hm P, hcard]

/-- Positive remaining coefficient forces the three original points to
survive and every available unit of ramification to lie over the target
triple. It also forces the sum of the three old indices to be below m. -/
theorem positive_remaining (k : Rule) (hm : 0 < m) (P : Profile ι)
    (h : 0 < remaining k m P) :
    0 < P.x ∧ 0 < P.y ∧ 0 < P.z ∧ P.extra.card + 1 = P.d ∧
      P.x + P.y + P.z < m := by
  have bound := remaining_bound k hm P
  have hp : 0 ≤ ((P.x:ℝ) + P.y + P.z)/m := by positivity
  have hd : P.extra.card < P.d := by
    exact_mod_cast (show (P.extra.card:ℝ) < P.d by linarith only [h, bound, hp])
  have hrh := P.rh
  have hv : 0 < P.x ∧ 0 < P.y ∧ 0 < P.z ∧ P.extra.card + 1 = P.d := by
    split_ifs at hrh <;> omega
  have lt : ((P.x:ℝ) + P.y + P.z)/m < 1 := by
    have hs := slack_nonneg k hm P
    unfold slack at hs
    linarith only [hs,h]
  have sm := (div_lt_one (by positivity : (0:ℝ) < m)).mp lt
  exact ⟨hv.1,hv.2.1,hv.2.2.1,hv.2.2.2,by exact_mod_cast sm⟩

/-- The surplus at the identity and the one left by a numerical profile
are both normalized by the given logarithmic height L. -/
def original (k : Rule) (m a b : ℕ) (L : ℝ) : ℝ :=
  score k m (a*b*(a+b)) - baseline m * L

def transferred (k : Rule) (m a b : ℕ) (P : Profile ι) (L : ℝ) : ℝ :=
  score k m (a^P.x*b^P.y*(a+b)^P.z) - remaining k m P * L

def loss (m n e : ℕ) (L : ℝ) : ℝ := ((e:ℝ)-1)/m * (L - log n)

/-- A pointwise comparison before dropping any geometric or height loss.
For applications L is log(a+b). -/
theorem compare_full (k : Rule) (hm : 0 < m) (ha : 0 < a) (hb : 0 < b)
    (hc : a.Coprime b) (P : Profile ι) (hx : 0 < P.x) (hy : 0 < P.y)
    (hz : 0 < P.z) (L : ℝ) :
    original k m a b L + slack k m P * L +
      loss m a P.x L + loss m b P.y L + loss m (a+b) P.z L ≤
        transferred k m a b P L := by
  have orig := score_three k m ha hb hc 1 1 1
  simp only [pow_one] at orig
  unfold original transferred
  rw [orig, score_three k m ha hb hc P.x P.y P.z]
  unfold slack loss baseline
  have u := (power_score k hm ha hx).1
  have v := (power_score k hm hb hy).1
  have w := (power_score k hm (Nat.add_pos_left ha b) hz).1
  simp only [div_eq_mul_inv] at u v w ⊢
  linarith only [u, v, w]

theorem loss_nonneg (hm : 0 < m) (he : 0 < e) {L : ℝ} (hl : log n ≤ L) :
    0 ≤ loss m n e L := by
  have he' : (1:ℝ) ≤ e := by exact_mod_cast he
  exact mul_nonneg (div_nonneg (sub_nonneg.mpr he') (by positivity)) (sub_nonneg.mpr hl)

theorem no_gain (k : Rule) (hm : 0 < m) (ha : 0 < a) (hb : 0 < b)
    (hc : a.Coprime b) (P : Profile ι) {L : ℝ} (hl : log ((a+b:ℕ):ℝ) ≤ L)
    (h : 0 < remaining k m P) :
    original k m a b L ≤ transferred k m a b P L := by
  obtain ⟨hx,hy,hz,_⟩ := positive_remaining k hm P h
  have h0 := (log_natCast_nonneg (a+b)).trans hl
  have la : log a ≤ L := (log_le_log (by positivity : 0 < (a:ℝ))
    (by exact_mod_cast (Nat.le_add_right a b) : (a:ℝ) ≤ ((a+b:ℕ):ℝ))).trans hl
  have lb : log b ≤ L := (log_le_log (by positivity : 0 < (b:ℝ))
    (by exact_mod_cast (Nat.le_add_left b a) : (b:ℝ) ≤ ((a+b:ℕ):ℝ))).trans hl
  linarith only [compare_full k hm ha hb hc P hx hy hz L,
    mul_nonneg (slack_nonneg k hm P) h0, loss_nonneg hm hx la,
    loss_nonneg hm hy lb, loss_nonneg hm hz hl]

/-- With nonpositive coefficient, the putative new inequality is automatic.
With positive coefficient, it follows pointwise from the original one. -/
theorem transfer_limit (k : Rule) (hm : 0 < m) (ha : 0 < a) (hb : 0 < b)
    (hc : a.Coprime b) (P : Profile ι) {L : ℝ} (hl : log ((a+b:ℕ):ℝ) ≤ L) :
    (remaining k m P ≤ 0 ∧ 0 ≤ transferred k m a b P L) ∨
    (0 < remaining k m P ∧ original k m a b L ≤ transferred k m a b P L) := by
  rcases le_or_gt (remaining k m P) 0 with h | h
  · have h0 := (log_natCast_nonneg (a+b)).trans hl
    exact Or.inl ⟨h, sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg h h0).trans
      (score_nonneg k hm _))⟩
  · exact Or.inr ⟨h, no_gain k hm ha hb hc P hl h⟩

/-- A degree-one map realizes the original surplus exactly. -/
def identityProfile (ι : Type*) : Profile ι where
  d := 1
  degree_pos := by decide
  x := 1
  y := 1
  z := 1
  extra := ∅
  r := fun _ => 1
  local_pos := by simp
  degree_total := by simp
  rh := by simp

theorem identity_value (k : Rule) (m a b : ℕ) (L : ℝ) :
    transferred k m a b (identityProfile ι) L = original k m a b L := by
  simp [transferred, original, remaining, identityProfile]

/-- With any nonnegative error allowance, imposing all the inequalities
obtained this way is equivalent to imposing just the original inequality. -/
theorem all_profiles_iff (ι : Type*) (k : Rule) (hm : 0 < m) (ha : 0 < a) (hb : 0 < b)
    (hc : a.Coprime b) {L E : ℝ} (hl : log ((a+b:ℕ):ℝ) ≤ L) (he : 0 ≤ E) :
    (∀ P : Profile ι, -E ≤ transferred k m a b P L) ↔
      -E ≤ original k m a b L := by
  constructor
  · intro h
    simpa only [identity_value] using h (identityProfile ι)
  · intro h P
    rcases transfer_limit k hm ha hb hc P hl with hP | hP
    · exact (neg_nonpos.mpr he).trans hP.2
    · exact h.trans hP.2

/-- A nonnegative linear combination retains at least one copy of the
original surplus per unit of weight on profiles of positive coefficient. -/
theorem combination_limit {J : Type*} (k : Rule) (hm : 0 < m) (ha : 0 < a) (hb : 0 < b)
    (hc : a.Coprime b) {L : ℝ} (hl : log ((a+b:ℕ):ℝ) ≤ L)
    (s : Finset J) (P : J → Profile ι) (w : J → ℝ) (hw : ∀ j ∈ s, 0 ≤ w j) :
    (∑ j ∈ s with 0 < remaining k m (P j), w j) * original k m a b L ≤
      ∑ j ∈ s, w j * transferred k m a b (P j) L := by
  rw [Finset.sum_mul, Finset.sum_filter]
  apply Finset.sum_le_sum
  intro j hj
  rcases transfer_limit k hm ha hb hc (P j) hl with h | h
  · rw [ite_eq_right (not_lt.mpr h.1)]
    exact mul_nonneg (hw j hj) h.2
  · rw [ite_eq_left h.1]
    exact mul_le_mul_of_nonneg_left h.2 (hw j hj)

/-- Group conjugate points into irreducible factors. A factor of degree q
with value n and multiplicity e costs at most q·charge(e) per unit height,
plus its explicit error. Only its logarithmic size estimate is required. -/
theorem factor_budget (k : Rule) (hm : 0 < m) (s : Finset ι)
    (q e n : ι → ℕ) (b : ι → ℝ) (L : ℝ)
    (hn : ∀ i ∈ s, 0 < n i) (he : ∀ i ∈ s, 0 < e i)
    (bound : ∀ i ∈ s, log (n i) ≤ q i * L + b i) :
    (∑ i ∈ s, score k m (n i ^ e i)) ≤
      (∑ i ∈ s, charge k m (e i) * q i) * L +
      ∑ i ∈ s, charge k m (e i) * b i := by
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  rw [mul_assoc, ← mul_add]
  exact (power_score k hm (hn i hi) (he i hi)).2.trans
    (mul_le_mul_of_nonneg_left (bound i hi) (charge_nonneg k hm _))

end
end Frey.Transfer
