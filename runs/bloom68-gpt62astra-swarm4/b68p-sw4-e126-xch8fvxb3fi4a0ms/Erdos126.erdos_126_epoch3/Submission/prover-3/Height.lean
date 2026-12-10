import Submission.Base

/-! # The projective height of a pair of positive integers

The normalized sum `(a+b)/gcd(a,b)` controls the corresponding normalized difference,
and is submultiplicative along paths through a third positive integer.
-/

namespace E126

private theorem gcd_dvd_sum (a b : ℕ) : a.gcd b ∣ a+b :=
  Nat.dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)

private theorem gcd_dvd_dist (a b : ℕ) : a.gcd b ∣ a.dist b := by
  rcases le_total a b with hab | hba
  · rw [Nat.dist_eq_sub_of_le hab]
    exact Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
  · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le hba]
    exact Nat.dvd_sub (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)

private theorem gcd_mul_gcd_le {x y z : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    x.gcd y * y.gcd z ≤ y * x.gcd z := by
  have h₁ : (x.gcd y).gcd (y.gcd z) ∣ x.gcd z := Nat.dvd_gcd
    ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _))
    ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _))
  have h₂ : (x.gcd y).lcm (y.gcd z) ∣ y :=
    Nat.lcm_dvd (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
  rw [← Nat.gcd_mul_lcm, mul_comm y _]
  exact Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_left z hx.bot_lt) hy.bot_lt)
    (Nat.mul_dvd_mul h₁ h₂)

/-- The logarithmic height satisfies a triangle inequality for positive inputs. -/
theorem E_triangle {x y z : ℕ} (hx : x≠0) (hy : y≠0) (hz : z≠0) : E x z ≤ E x y + E y z := by
  have hx' : (0 : ℝ) < x := Nat.cast_pos.mpr hx.bot_lt
  have hy' : (0 : ℝ) < y := Nat.cast_pos.mpr hy.bot_lt
  have hz' : (0 : ℝ) < z := Nat.cast_pos.mpr hz.bot_lt
  have gxy : (0 : ℝ) < x.gcd y := Nat.cast_pos.mpr (Nat.gcd_pos_of_pos_left _ hx.bot_lt)
  have gyz : (0 : ℝ) < y.gcd z := Nat.cast_pos.mpr (Nat.gcd_pos_of_pos_left _ hy.bot_lt)
  have gxz : (0 : ℝ) < x.gcd z := Nat.cast_pos.mpr (Nat.gcd_pos_of_pos_left _ hx.bot_lt)
  have hgg : (x.gcd y : ℝ) * y.gcd z ≤ y * (x.gcd z : ℝ) := by
    exact_mod_cast gcd_mul_gcd_le (z:=z) hx hy
  unfold E
  rw [← Real.log_mul (by positivity) (by positivity), div_mul_div_comm]
  refine Real.log_le_log (by positivity) ((div_le_div_iff₀ gxz (mul_pos gxy gyz)).mpr ?_)
  calc
    (x + z : ℝ) * (↑(x.gcd y) * ↑(y.gcd z)) ≤ (x+z) * (y * ↑(x.gcd z)) := by gcongr
    _ ≤ (x + y) * (y + z) * ↑(x.gcd z) := by
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ gxz.le
      nlinarith [mul_nonneg hx'.le hz'.le, sq_nonneg (y : ℝ)]

private theorem E_eq_log_quot {a b : ℕ} (ha : a ≠ 0) :
    E a b = Real.log (((a+b)/a.gcd b : ℕ) : ℝ) := by
  rw [E, Nat.cast_div (gcd_dvd_sum _ _) (by exact_mod_cast (Nat.gcd_pos_of_pos_left _ ha.bot_lt).ne'), Nat.cast_add]

private theorem quotient_pos {m d : ℕ} (hm : m ≠ 0) (hd : d ∣ m) : 0 < m / d := by
  exact Nat.div_pos (Nat.le_of_dvd hm.bot_lt hd) (Nat.pos_of_dvd_of_pos hd hm.bot_lt)

private theorem logeq_valuation_sum (m : ℕ) (S : Finset ℕ) (hs : m.primeFactors ⊆ S) :
    ∑ p ∈ S, (m.factorization p : ℝ) * Real.log p = Real.log m := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  symm
  apply Finset.sum_subset hs
  intro p _ hp
  have : m.factorization p = 0 := Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
  simp [this]

/-- The sum of the positive (sum-collision) weights exactly accounts for the height. -/
theorem sum_lam {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (S : Finset ℕ)
    (hs : (a+b).primeFactors ⊆ S) : ∑ p ∈ S, lam p a b = E a b := by
  rw [E_eq_log_quot ha, ← logeq_valuation_sum _ S ((Nat.primeFactors_mono
    (Nat.div_dvd_of_dvd (gcd_dvd_sum a b)) (by omega)).trans hs)]
  simp [lam, ep, Nat.factorization_div (gcd_dvd_sum a b), Nat.factorization_gcd ha hb,
        Finsupp.tsub_apply, Finsupp.inf_apply ]

/-- The sum of the (difference-collision) weights is bounded by the height. -/
theorem sum_del_le {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (S : Finset ℕ) :
    ∑ p ∈ S, del p a b ≤ E a b := by
  set m := a.dist b / a.gcd b with hm
  have hpos : 0 < m := quotient_pos (Nat.dist_pos_of_ne hab).ne' (gcd_dvd_dist _ _)
  have hfac (p : ℕ) : del p a b = (m.factorization p : ℝ) * Real.log p := by
    simp [hm, del, ed, Nat.factorization_div (gcd_dvd_dist a b), Nat.factorization_gcd ha hb,
      Finsupp.tsub_apply, Finsupp.inf_apply ]
  simp only [hfac]
  calc
    _ ≤ ∑ p ∈ S ∪ m.primeFactors, (m.factorization p : ℝ) * Real.log p := by
      exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
        (fun p _ _ ↦ mul_nonneg (by positivity) (Real.log_natCast_nonneg p))
    _ = Real.log m := logeq_valuation_sum _ _ Finset.subset_union_right
    _ ≤ E a b := by
      rw [E_eq_log_quot ha]
      apply Real.log_le_log (by exact_mod_cast hpos)
      exact_mod_cast Nat.div_le_div_right (c:=a.gcd b) (show a.dist b ≤ a+b by
        simp only [Nat.dist]; omega)

/-- Bounded height permits only a bounded number of positive ratios to any fixed member. -/
theorem small_E_card (A : Finset ℕ) (hA : ∀ x ∈ A, x ≠ 0)
    (h : ∀ x ∈ A, ∀ y ∈ A, E x y ≤ 4*Real.log 2) : A.card ≤ 1024 := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  set f : ℕ → ℕ × ℕ := fun y ↦ (x/x.gcd y, y/x.gcd y)
  have hlog : (4 : ℝ) * Real.log 2 = Real.log 16 := by
    convert (Real.log_pow (2:ℝ) 4).symm using 1 <;> norm_num
  have hbound (y : ℕ) (hy : y ∈ A) : x/x.gcd y + y/x.gcd y ≤ 16 := by
    have hyr := h x hx y hy
    rw [hlog, E_eq_log_quot (hA _ hx)] at hyr
    have hpos := quotient_pos (m:=x+y) (by have := hA _ hx; omega) (gcd_dvd_sum x y)
    have := (Real.log_le_log_iff (by exact_mod_cast hpos) (by norm_num : 0<(16:ℝ))).mp hyr
    rw [← Nat.add_div_of_dvd_right (Nat.gcd_dvd_left _ _)]
    exact_mod_cast this
  have cardle : A.card ≤ (Finset.range 17 ×ˢ Finset.range 17).card := by
    apply Finset.card_le_card_of_injOn f
    · intro y hy
      simpa [f, Finset.mem_product, Finset.mem_range] using
        (show x/x.gcd y < 17 ∧ y/x.gcd y < 17 from
          ⟨Nat.lt_succ_of_le ((Nat.le_add_right _ _).trans (hbound y hy)),
           Nat.lt_succ_of_le ((Nat.le_add_left _ _).trans (hbound y hy))⟩)
    · intro y hy z hz heq
      change (x/x.gcd y, y/x.gcd y) = (x/x.gcd z, z/x.gcd z) at heq
      have h₁ := congrArg Prod.fst heq
      have h₂ := congrArg Prod.snd heq
      dsimp at h₁ h₂
      have hx' := hA x hx
      have hgy : x/x.gcd y * x.gcd y = x := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
      have hgz : x/x.gcd z * x.gcd z = x := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
      have hg : x.gcd y = x.gcd z := Nat.eq_of_mul_eq_mul_left
        (quotient_pos hx' (Nat.gcd_dvd_left _ _)) (hgy.trans (by rw [h₁, hgz]))
      calc
        y = y/x.gcd y * x.gcd y := (Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)).symm
        _ = z/x.gcd z * x.gcd z := by rw [h₂,hg]
        _ = z := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  simp at cardle
  omega

end E126
