import Submission.NonFano.StarLawDef

/-! # Finite sums for the star law

`mass` is just a filtered sum, not a measure-theoretic probability. The product
identities below are valid even for signed or unnormalised weights. In particular
there is no need for a default vertex or for division by a zero degree.
-/
namespace NonFano.StarTest
open Finset

set_option linter.unusedSectionVars false

section Products
variable {X I : Type*} [Fintype X] [Fintype I]

open scoped Classical in
noncomputable def mass (w : X → ℝ) (P : X → Prop) := ∑ x with P x, w x

theorem mass_true (w : X → ℝ) : mass w (fun _ => True) = ∑ x, w x := by simp [mass]

section Pi
variable [DecidableEq I]

/-- Exact rectangular-event identity for independent, possibly different coordinates. -/
theorem mass_pi (w : I → X → ℝ) (P : I → X → Prop) :
    mass (fun a : I → X => ∏ i, w i (a i)) (fun a => ∀ i, P i (a i)) =
      ∏ i, mass (w i) (P i) := by
  classical
  simp only [mass, sum_filter, Fintype.prod_sum, Fintype.prod_ite_zero]

theorem mass_pi_one (w : I → X → ℝ) (hw : ∀ i, ∑ x, w i x = 1)
    (i : I) (P : X → Prop) :
    mass (fun a : I → X => ∏ j, w j (a j)) (fun a => P (a i)) = mass (w i) P := by
  classical
  let A (j : I) (x : X) := j = i → P x
  have he : (fun a : I → X => P (a i)) = (fun a => ∀ j, A j (a j)) := by simp [A]
  rw [he, mass_pi]
  calc
    _ = ∏ j : I, if j = i then mass (w i) P else 1 := by
      apply prod_congr rfl; intro j _; by_cases h : j = i
      · subst j; simp [A]
      · simp [A, h, mass_true, hw]
    _ = _ := by simp

theorem mass_pi_two (w : I → X → ℝ) (hw : ∀ i, ∑ x, w i x = 1)
    {i j : I} (hij : i ≠ j) (P Q : X → Prop) :
    mass (fun a : I → X => ∏ t, w t (a t)) (fun a => P (a i) ∧ Q (a j)) =
      mass (w i) P * mass (w j) Q := by
  classical
  let A (t : I) (x : X) := (t = i → P x) ∧ (t = j → Q x)
  have he : (fun a : I → X => P (a i) ∧ Q (a j)) = (fun a => ∀ t, A t (a t)) := by
    simp [A, forall_and]
  rw [he, mass_pi]
  calc
    _ = ∏ t : I, (if t = i then mass (w i) P else 1) *
                 (if t = j then mass (w j) Q else 1) := by
      apply prod_congr rfl; intro t _; by_cases hi : t = i
      · subst t; simp [A, hij]
      · by_cases hj : t = j
        · subst t; simp [A, hi]
        · simp [A, hi, hj, mass_true, hw]
    _ = _ := by rw [prod_mul_distrib]; simp

end Pi

/-- Finite union bound for arbitrary nonnegative weights. -/
theorem mass_exists_le (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (P : I → X → Prop) :
    mass w (fun x => ∃ i, P i x) ≤ ∑ i, mass w (P i) := by
  classical
  simp only [mass, sum_filter]; rw [sum_comm]
  apply sum_le_sum; intro x _; split_ifs with h
  · obtain ⟨i, hi⟩ := h
    simpa [hi] using (single_le_sum (f := fun j => if P j x then w x else 0)
      (fun j _ => by split_ifs <;> simp [hw]) (mem_univ i))
  · exact sum_nonneg fun j _ => by split_ifs <;> simp [hw]

theorem mass_mono (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) {P Q : X → Prop}
    (h : ∀ x, P x → Q x) : mass w P ≤ mass w Q := by
  classical
  unfold mass
  apply sum_le_sum_of_subset_of_nonneg _ (fun x _ _ => hw x)
  intro x hx; exact mem_filter.mpr ⟨mem_univ _, h _ (mem_filter.mp hx).2⟩

theorem exists_of_mass_pos (w : X → ℝ) {P : X → Prop} (h : 0 < mass w P) :
    ∃ x, P x ∧ 0 < w x := by
  classical
  by_contra! hn
  exact h.not_ge (sum_nonpos fun x hx => hn x (mem_filter.mp hx).2)

end Products

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {r b : ℕ}

theorem Z_nonneg : 0 ≤ Z G := sum_nonneg fun _ _ => sq_nonneg _
theorem rootWt_nonneg (y : V) : 0 ≤ rootWt G y := div_nonneg (sq_nonneg _) (Z_nonneg G)
theorem leafWt_nonneg (y v : V) : 0 ≤ leafWt G y v := by unfold leafWt; split_ifs <;> positivity

theorem starWt_nonneg (s : Star b V) : 0 ≤ starWt G s :=
  mul_nonneg (mul_nonneg (rootWt_nonneg ..) (leafWt_nonneg ..))
    (prod_nonneg fun _ _ => leafWt_nonneg ..)

theorem sampleWt_nonneg (a : Sample r b V) : 0 ≤ sampleWt G a :=
  prod_nonneg fun _ _ => starWt_nonneg ..

theorem sum_rootWt (hZ : 0 < Z G) : ∑ y, rootWt G y = 1 := by
  simp only [rootWt, ← sum_div]; exact div_self hZ.ne'

theorem sum_leafWt (y : V) (hy : 0 < G.degree y) : ∑ v, leafWt G y v = 1 := by
  classical
  have h : univ.filter (G.Adj y) = G.neighborFinset y := by ext; simp
  have hd : (G.degree y : ℝ) ≠ 0 := by exact_mod_cast hy.ne'
  simp only [leafWt, ← sum_filter, h, sum_const, nsmul_eq_mul,
    SimpleGraph.card_neighborFinset_eq_degree, mul_inv_cancel₀ hd]

/-- Coordinates of a star, with the red leaf indexed by `none`. -/
def starCoords : Star b V ≃ V × (Option (Fin b) → V) where
  toFun s := (s.center, s.leaf)
  invFun p := ⟨p.1, p.2 none, fun j => p.2 (some j)⟩
  left_inv _ := rfl
  right_inv p := by ext j; rfl; cases j <;> rfl

theorem starWt_eq_prod_leaf (s : Star b V) :
    starWt G s = rootWt G s.center * ∏ p, leafWt G s.center (s.leaf p) := by
  simp [starWt, Fintype.prod_option, Star.leaf, mul_assoc]

/-- Disintegrate over the center. Isolated centers have root weight zero. -/
theorem probStar_slice (P : V → (Option (Fin b) → V) → Prop) :
    probStar G (fun s => P s.center s.leaf) =
    ∑ y, rootWt G y * mass (fun f => ∏ p, leafWt G y (f p)) (P y) := by
  classical
  unfold probStar
  simp only [sum_filter, starWt_eq_prod_leaf]
  calc
    _ = ∑ u : V × (Option (Fin b) → V), if P u.1 u.2 then
        rootWt G u.1 * ∏ p, leafWt G u.1 (u.2 p) else 0 :=
      Fintype.sum_equiv starCoords _ _ fun _ => rfl
    _ = _ := by simp [Fintype.sum_prod_type, mass, sum_filter, mul_sum, mul_ite]

theorem probStar_center (v : V) : probStar G (fun s : Star b V => s.center = v) = rootWt G v := by
  classical
  rw [probStar_slice G (fun y _ => y = v)]
  simp only [mass, sum_filter]
  by_cases hv : 0 < G.degree v
  · simp [-Fintype.prod_option, ← Fintype.prod_sum, sum_leafWt G v hv]
  · simp [rootWt, Nat.eq_zero_of_not_pos hv]

theorem sum_starWt (hZ : 0 < Z G) : ∑ s : Star b V, starWt G s = 1 := by
  classical
  calc
    _ = probStar G (fun _ : Star b V => True) := by simp [probStar]
    _ = _ := by
      rw [probStar_slice G (fun _ _ => True), ← sum_rootWt G hZ]
      apply sum_congr rfl; intro y _
      by_cases hy : 0 < G.degree y
      · simp only [mass_true, ← Fintype.prod_sum, sum_leafWt G y hy, prod_const_one, mul_one]
      · simp [rootWt, Nat.eq_zero_of_not_pos hy]

theorem sum_sampleWt (hZ : 0 < Z G) : ∑ a : Sample r b V, sampleWt G a = 1 := by
  simp [sampleWt, ← Fintype.prod_sum, sum_starWt G hZ]

theorem prob_forall (P : Fin r → Star b V → Prop) :
    prob G (fun a => ∀ i, P i (a i)) = ∏ i, probStar G (P i) :=
  mass_pi (fun _ => starWt G) P

theorem prob_one (hZ : 0 < Z G) (i : Fin r) (P : Star b V → Prop) :
    prob G (fun a => P (a i)) = probStar G P :=
  mass_pi_one (fun _ => starWt G) (fun _ => sum_starWt G hZ) i P

theorem prob_two (hZ : 0 < Z G) {i j : Fin r} (hij : i ≠ j) (P Q : Star b V → Prop) :
    prob G (fun a => P (a i) ∧ Q (a j)) = probStar G P * probStar G Q :=
  mass_pi_two (fun _ => starWt G) (fun _ => sum_starWt G hZ) hij P Q

theorem prob_mono {P Q : Sample r b V → Prop} (h : ∀ a, P a → Q a) : prob G P ≤ prob G Q :=
  mass_mono _ (sampleWt_nonneg G) h

theorem prob_exists_le {ι : Type*} [Fintype ι] (P : ι → Sample r b V → Prop) :
    prob G (fun a => ∃ i, P i a) ≤ ∑ i, prob G (P i) :=
  mass_exists_le _ (sampleWt_nonneg G) P

theorem exists_of_prob_pos {P : Sample r b V → Prop} (h : 0 < prob G P) : ∃ a, P a ∧ 0 < sampleWt G a :=
  exists_of_mass_pos _ h

end NonFano.StarTest
