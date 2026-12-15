module

public import Height.AllSharp

/-! A common estimate for the two prime sums, using the exponents 1, 2 and 5. -/
@[expose] public section
namespace Frey
open Real

structure TenRule (m : ℕ) (W : ℕ → ℝ) : Prop where
  add : ∀ {x y : ℕ}, 0 < x → 0 < y → x.Coprime y → W (x*y) = W x + W y
  power : ∀ {e D u R : ℕ}, (e = 1 ∨ e = 2 ∨ e = 5) → 0 < D → 0 < u → 0 < R →
    (∀ p : ℕ, p.Prime → p ∣ D → p ∣ R) →
      W (D*u^e) ≤ log R + (1-(e:ℝ)/m)*log u

variable {m : ℕ} {W : ℕ → ℝ}

theorem tenResidueRule (hm : 5 ≤ m) : TenRule m (residueCost m) := by
  refine ⟨fun hx hy h => residueCoprime hx hy h, ?_⟩
  intro e D u R he
  exact residueExceptionCost (by omega) (by omega)

theorem tenGcdRule (hm : 5 ≤ m) (hd : 10 ∣ m) : TenRule m (tameCost m) := by
  refine ⟨fun hx hy h => tameCoprime hx hy h, ?_⟩
  intro e D u R he
  apply exceptionCost (by omega : 0 < m)
  exact dvd_trans (by rcases he with rfl|rfl|rfl <;> decide : e ∣ 10) hd

theorem tenCost (rule : TenRule m W) (hm : 5 ≤ m)
    {X Y U w c N : ℕ} (hX : 0 < X) (hY : 0 < Y) (hU : 0 < U) (hw : 0 < w)
    (he : ((X*Y)^5).Coprime ((2*U)*(1661*w^2))) (hc : (2*U).Coprime (1661*w^2))
    (hdiv : 3^N ∣ U) (hs : U ≤ max X Y) (hw' : w ≤ (max X Y)^2)
    (hb : max (X^5) (Y^5) ≤ c) :
    W ((X*Y)^5*((2*U)*(1661*w^2))) ≤
      (1-3/(m:ℝ))*log c - (1-1/(m:ℝ))*N*log 3 + log 9966 := by
  let A := max X Y
  have hA : 0 < A := lt_of_lt_of_le hX (le_max_left _ _)
  have hAc : A^5 ≤ c := by
    unfold A
    rcases le_total X Y with h|h
    · rw [max_eq_right h]; exact le_trans (le_max_right _ _) hb
    · rw [max_eq_left h]; exact le_trans (le_max_left _ _) hb
  have hxy : X*Y ≤ A^2 := by rw [sq]; exact Nat.mul_le_mul (le_max_left _ _) (le_max_right _ _)
  have lc := Real.log_le_log (by positivity : (0:ℝ) < ((A^5:ℕ):ℝ)) (Nat.cast_le.mpr hAc)
  have lx := Real.log_le_log (by positivity : (0:ℝ) < ((X*Y:ℕ):ℝ)) (Nat.cast_le.mpr hxy)
  have lw := Real.log_le_log (by positivity : (0:ℝ) < w) (Nat.cast_le.mpr hw')
  change log (w:ℝ) ≤ log ((A^2:ℕ):ℝ) at lw
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at lc lx lw
  have p5 := rule.power (Or.inr (Or.inr rfl) : 5 = 1 ∨ 5 = 2 ∨ (5:ℕ) = 5)
    (by decide : 0 < 1) (by positivity : 0 < X*Y) (by decide : 0 < 1) (fun _ _ h => h)
  have p2 := rule.power (Or.inr (Or.inl rfl) : 2 = 1 ∨ 2 = 2 ∨ (2:ℕ) = 5)
    (by decide : 0 < 1661) hw (by decide : 0 < 1661) (fun _ _ h => h)
  obtain ⟨V,hV⟩ := hdiv
  have hpV : 0 < V := Nat.pos_of_mul_pos_left (hV ▸ hU : 0 < 3^N*V)
  have p1 := rule.power (Or.inl rfl : 1 = 1 ∨ 1 = 2 ∨ (1:ℕ) = 5)
    (by positivity : 0 < 2*3^N) hpV (by decide : 0 < 6) (by
      intro p pr h
      rcases pr.dvd_mul.mp h with h|h
      · exact h.trans (by decide)
      · exact (pr.dvd_of_dvd_pow h).trans (by decide))
  have lv := Real.log_le_log (by positivity : (0:ℝ) < U) (Nat.cast_le.mpr hs)
  change log (U:ℝ) ≤ log (A:ℝ) at lv
  rw [hV, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Real.log_mul (by positivity)
    (by positivity), Real.log_pow] at lv
  rw [pow_one, mul_assoc, ← hV] at p1
  rw [rule.add (by positivity) (by positivity) he, rule.add (by positivity) (by positivity) hc]
  norm_num only [one_mul, Nat.cast_one, Real.log_one, zero_add, Nat.cast_ofNat] at p1 p2 p5
  have logconst : log 9966 = log 6 + log 1661 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  rw [logconst]
  have m5 : (5:ℝ) ≤ m := by exact_mod_cast hm
  have mp : 0 < (m:ℝ) := by linarith
  have z1 := sub_nonneg.mpr ((div_le_one mp).mpr (by linarith : (1:ℝ) ≤ m))
  have z2 := sub_nonneg.mpr ((div_le_one mp).mpr (by linarith : (2:ℝ) ≤ m))
  have z3 := sub_nonneg.mpr ((div_le_one mp).mpr (by linarith : (3:ℝ) ≤ m))
  have z5 := sub_nonneg.mpr ((div_le_one mp).mpr m5)
  simp only [div_eq_mul_inv] at p1 p2 p5 z1 z2 z3 z5 ⊢
  linarith only [p1,p2,p5,mul_le_mul_of_nonneg_left lv z1,
    mul_le_mul_of_nonneg_left lw z2,mul_le_mul_of_nonneg_left lc z3,
    mul_le_mul_of_nonneg_left lx z5]

end Frey
