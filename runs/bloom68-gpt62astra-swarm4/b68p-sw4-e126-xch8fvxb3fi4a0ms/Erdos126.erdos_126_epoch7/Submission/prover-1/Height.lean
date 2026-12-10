import Submission.Core

/-!
# Projective height of pairs of positive natural numbers

The logarithm of the normalized sum satisfies a triangle inequality. As a result,
the sets of points far from the two endpoints of a maximizing pair cover the set,
apart from the endpoints themselves.
-/

namespace Erdos126

theorem normSum_mul_gcd (a b : ℕ) : normSum a b * a.gcd b = a+b :=
  Nat.div_mul_cancel <| dvd_add (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b)

theorem normSum_comm (a b : ℕ) : normSum a b = normSum b a := by
  simp only [normSum, add_comm a b, Nat.gcd_comm a b]

theorem two_le_normSum {a b : ℕ} (ha : 0<a) (hb : 0<b) : 2 ≤ normSum a b := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.gcd_pos_of_pos_left b ha)
  rw [normSum_mul_gcd, two_mul]
  exact Nat.add_le_add (Nat.gcd_le_left b ha) (Nat.gcd_le_right a hb)

theorem three_le_normSum {a b : ℕ} (ha : 0<a) (hb : 0<b) (hne : a≠b) : 3 ≤ normSum a b := by
  by_contra! h
  have e := Nat.mul_le_mul_right (a.gcd b) (show normSum a b ≤ 2 by omega)
  rw [normSum_mul_gcd, two_mul] at e
  have hga := Nat.gcd_le_left b ha
  have hgb := Nat.gcd_le_right a hb
  omega

theorem normSum_triangle {a b c : ℕ} (ha : 0<a) (hb : 0<b) :
    normSum a c ≤ normSum a b * normSum b c := by
  have hd : a.gcd b * b.gcd c ∣ b * a.gcd c := by
    rw [← Nat.gcd_mul_left b a c]
    apply Nat.dvd_gcd
    · rw [mul_comm b a]
      exact mul_dvd_mul (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_left b c)
    · exact mul_dvd_mul (Nat.gcd_dvd_right a b) (Nat.gcd_dvd_right b c)
  have hden := Nat.mul_pos hb (Nat.gcd_pos_of_pos_left c ha)
  apply Nat.le_of_mul_le_mul_right _ hden
  calc normSum a c * (b * a.gcd c) = b*(a+c) := by
         rw [← normSum_mul_gcd a c]; ring
       _ ≤ (a+b)*(b+c) := by nlinarith only [Nat.zero_le (a*c), Nat.zero_le (b*b)]
       _ = normSum a b * normSum b c * (a.gcd b * b.gcd c) := by
         rw [← normSum_mul_gcd a b, ← normSum_mul_gcd b c]; ring
       _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_of_dvd hden hd)

theorem log_normSum_triangle {a b c : ℕ} (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    Real.log (normSum a c : ℝ) ≤ Real.log (normSum a b : ℝ) + Real.log (normSum b c : ℝ) := by
  have hpos {s t : ℕ} (hs : 0<s) (ht' : 0<t) : 0 < (normSum s t : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) (two_le_normSum hs ht')
  rw [← Real.log_mul (hpos ha hb).ne' (hpos hb hc).ne']
  apply Real.log_le_log (hpos ha hc)
  exact_mod_cast normSum_triangle (c := c) ha hb

/-- A degree bound for points far from each fixed anchor gives a global bound. -/
theorem card_le_two_far_bounds (A : Finset ℕ) (K : ℕ) (hpos : ∀ a∈A, 0<a)
    (hfar : ∀ T x : ℕ, x∈A → (∀ a∈A, ∀ b∈A, normSum a b ≤ T) → 1<T →
      (A.filter fun b => b≠x ∧ Real.log (T:ℝ)/2 ≤ Real.log (normSum x b:ℝ)).card ≤ K) :
    A.card ≤ 2*K+2 := by
  classical
  obtain he | hA := A.eq_empty_or_nonempty
  · simp [he]
  obtain ⟨⟨x,y⟩, hxy, hmax⟩ := (A ×ˢ A).exists_max_image
    (fun z => normSum z.1 z.2) (hA.product hA)
  obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
  let T := normSum x y
  have hcap (a) (ha : a∈A) (b) (hb : b∈A) : normSum a b ≤ T :=
    hmax (a,b) (Finset.mem_product.mpr ⟨ha,hb⟩)
  have hT : 1 < T := two_le_normSum (hpos x hx) (hpos y hy)
  let F (a : ℕ) := A.filter (fun b => b ≠ a ∧ Real.log (T:ℝ)/2 ≤ Real.log (normSum a b:ℝ))
  have cover : A ⊆ insert x (insert y (F x ∪ F y)) := by
    intro b hb
    by_cases he : b = x
    · simp [he]
    by_cases he' : b = y
    · simp [he']
    apply Finset.mem_insert_of_mem
    apply Finset.mem_insert_of_mem
    apply Finset.mem_union.mpr
    have h := log_normSum_triangle (hpos x hx) (hpos b hb) (hpos y hy)
    rw [normSum_comm b y] at h
    change Real.log (T : ℝ) ≤ _ at h
    by_cases h' : Real.log (T:ℝ)/2 ≤ Real.log (normSum x b:ℝ)
    · exact Or.inl (Finset.mem_filter.mpr ⟨hb,he,h'⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨hb,he',by linarith⟩)
  have hcx : (F x).card ≤ K := hfar T x hx hcap hT
  have hcy : (F y).card ≤ K := hfar T y hy hcap hT
  have h0 := Finset.card_le_card cover
  have h1 := Finset.card_insert_le x (insert y (F x ∪ F y))
  have h2 := Finset.card_insert_le y (F x ∪ F y)
  have h3 := Finset.card_union_le (F x) (F y)
  omega

end Erdos126
