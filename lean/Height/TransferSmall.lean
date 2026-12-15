module

public import Height.Transfer

/-!
# An exact integer test for surviving transfers

The nontrivial profiles have a fixed fibre cardinality. Their remaining
coefficient is 1 minus an integer divided by m. At level four it is forced
to equal the original coefficient and all old multiplicities equal one.
-/
@[expose] public section
namespace Frey.Transfer
noncomputable section

variable {m v : ℕ} {ι : Type*}

/-- The integer excess in m times the charge over m−v. -/
def defect (k : Rule) (m v : ℕ) : ℕ :=
  match k with
  | .gcd => v - Nat.gcd m v
  | .residue => if m ∣ v then v - m else v - v%m

theorem charge_units (k : Rule) (hm : 0 < m) (hv : 0 < v) :
    (m:ℝ) * charge k m v = (m:ℝ) - v + defect k m v := by
  have hp : 0 < (m:ℝ) := by positivity
  cases k with
  | gcd =>
    have hh := Nat.le_of_dvd hv (Nat.gcd_dvd_right m v)
    simp only [charge, defect, Nat.cast_sub hh]
    field_simp
    ring
  | residue =>
    simp only [charge, defect]
    by_cases hd : m ∣ v
    · rw [ite_eq_left hd, ite_eq_left hd, Nat.cast_sub (Nat.le_of_dvd hv hd)]
      ring
    · rw [ite_eq_right hd, ite_eq_right hd, Nat.cast_sub (Nat.mod_le _ _)]
      field_simp
      ring

theorem defect_large (k : Rule) (hm : 0 < m) (hv : m < v) :
    m ≤ defect k m v := by
  have hp : 0 < v-m := by omega
  cases k with
  | gcd =>
    have hd : Nat.gcd m v ∣ v-m :=
      Nat.dvd_sub (Nat.gcd_dvd_right m v) (Nat.gcd_dvd_left m v)
    have h := Nat.le_of_dvd hp hd
    simp only [defect]
    omega
  | residue =>
    simp only [defect]
    split
    next h => exact Nat.le_of_dvd hp (Nat.dvd_sub h (dvd_refl m))
    next _ =>
      have e := Nat.mod_add_div v m
      have hd : 0 < v/m := Nat.div_pos hv.le hm
      have := Nat.le_mul_of_pos_right m hd
      omega

def totalDefect (k : Rule) (m : ℕ) (P : Profile ι) : ℕ :=
  ∑ i ∈ P.extra, defect k m (P.r i)

def used (k : Rule) (m : ℕ) (P : Profile ι) : ℕ :=
  P.x + P.y + P.z + totalDefect k m P

theorem coefficient_units (k : Rule) (hm : 0 < m) (P : Profile ι)
    (hc : P.extra.card + 1 = P.d) :
    (m:ℝ) * remaining k m P = (m:ℝ) - used k m P := by
  have hp : 0 < (m:ℝ) := by positivity
  have deg : (P.x:ℝ) + P.y + P.z + (∑ i ∈ P.extra, (P.r i:ℝ)) = 3 * P.d := by
    exact_mod_cast P.degree_total
  have card : (P.extra.card:ℝ) + 1 = P.d := by exact_mod_cast hc
  have sum := Finset.sum_congr (s₁ := P.extra) (s₂ := P.extra) rfl
    (fun i hi => charge_units k hm (P.local_pos i hi))
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, nsmul_eq_mul] at sum
  have base : (m:ℝ) * baseline m = (m:ℝ)-3 := by
    unfold baseline
    field_simp
  unfold remaining used totalDefect
  rw [mul_sub, ← mul_assoc, base, sum]
  simp only [Nat.cast_add,Nat.cast_sum]
  linarith only [deg, congrArg (fun z : ℝ => z * m) card]

theorem positive_iff (k : Rule) (hm : 0 < m) (P : Profile ι) :
    0 < remaining k m P ↔ P.extra.card + 1 = P.d ∧ used k m P < m := by
  have hp : 0 < (m:ℝ) := by positivity
  constructor
  · intro h
    have hc := (positive_remaining k hm P h).2.2.2.1
    have pos := mul_pos hp h
    rw [coefficient_units k hm P hc] at pos
    exact ⟨hc, by exact_mod_cast (sub_pos.mp pos)⟩
  · rintro ⟨hc,hu⟩
    apply pos_of_mul_pos_right _ hp.le
    rw [coefficient_units k hm P hc]
    exact sub_pos.mpr (by exact_mod_cast hu)

theorem new_indices_le (k : Rule) (hm : 0 < m) (P : Profile ι)
    (h : 0 < remaining k m P) (i : ι) (hi : i ∈ P.extra) : P.r i ≤ m := by
  have hu := ((positive_iff k hm P).mp h).2
  have hsum : defect k m (P.r i) ≤ totalDefect k m P :=
    Finset.single_le_sum (f := fun j => defect k m (P.r j)) (fun _ _ => Nat.zero_le _) hi
  by_contra! hl
  have hbig := defect_large k hm hl
  unfold used at hu
  omega

theorem residue_coefficient (hm : 0 < m) (P : Profile ι)
    (h : 0 < remaining .residue m P) :
    (m:ℝ)*remaining .residue m P = (m:ℝ) - ((P.x:ℝ)+P.y+P.z) := by
  have zero : totalDefect .residue m P = 0 := by
    unfold totalDefect
    apply Finset.sum_eq_zero
    intro i hi
    have le := new_indices_le _ hm P h i hi
    simp only [defect]
    split
    · exact Nat.sub_eq_zero_of_le le
    next hd =>
      have lt : P.r i < m := lt_of_le_of_ne le (fun he => hd (by rw [he]))
      rw [Nat.mod_eq_of_lt lt, Nat.sub_self]
  rw [coefficient_units _ hm P ((positive_iff _ hm P).mp h).1, used, zero]
  simp

/-- At level four all nonvacuous profiles reproduce the original
inequality exactly, including its coefficient, at every input. -/
theorem four_exact (k : Rule) (P : Profile ι) (h : 0 < remaining k 4 P) :
    P.x = 1 ∧ P.y = 1 ∧ P.z = 1 ∧ totalDefect k 4 P = 0 ∧
    remaining k 4 P = (1:ℝ)/4 ∧
    ∀ a b : ℕ, ∀ L : ℝ, transferred k 4 a b P L = original k 4 a b L := by
  obtain ⟨hx,hy,hz,hc,_⟩ := positive_remaining k (by decide : 0 < 4) P h
  have hu := ((positive_iff k (by decide : 0 < 4) P).mp h).2
  unfold used at hu
  have he : P.x = 1 ∧ P.y = 1 ∧ P.z = 1 ∧ totalDefect k 4 P = 0 := by omega
  obtain ⟨x,y,z,t⟩ := he
  have hcoeff := coefficient_units k (by decide : 0 < 4) P hc
  rw [used,x,y,z,t] at hcoeff
  norm_num at hcoeff
  have eq : remaining k 4 P = (1:ℝ)/4 := by linarith only [hcoeff]
  refine ⟨x,y,z,t,eq,?_⟩
  intro a b L
  have hbase : baseline 4 = (1:ℝ)/4 := by norm_num [baseline]
  simp [transferred,original,x,y,z,eq,hbase]

/-- The only possible positive coefficients at level six. -/
theorem six_choices (k : Rule) (P : Profile ι) (h : 0 < remaining k 6 P) :
    remaining k 6 P = (1:ℝ)/6 ∨ remaining k 6 P = (1:ℝ)/3 ∨
      remaining k 6 P = (1:ℝ)/2 := by
  obtain ⟨hx,hy,hz,hc,_⟩ := positive_remaining k (by decide : 0 < 6) P h
  have hu := ((positive_iff k (by decide : 0 < 6) P).mp h).2
  have cases' : used k 6 P = 5 ∨ used k 6 P = 4 ∨ used k 6 P = 3 := by
    unfold used at *
    omega
  have eq := coefficient_units k (by decide : 0 < 6) P hc
  rcases cases' with hh | hh | hh
  · left
    rw [hh] at eq
    norm_num at eq
    linarith only [eq]
  · right; left
    rw [hh] at eq
    norm_num at eq
    linarith only [eq]
  · right; right
    rw [hh] at eq
    norm_num at eq
    linarith only [eq]

end
end Frey.Transfer
