import Submission.HN.CollarGeometry

/-! # Finite pinch menus for three pairs of contacts -/

open Set Metric Function
open scoped ComplexConjugate

namespace HN.Collar

noncomputable section

/-- Possible unit centres through the origin and a given anchor. -/
def menu (w : ℂ) : Set Circle := {a | dist (a : ℂ) w = 1}

theorem finite_menu {w : ℂ} (hw : w ≠ 0) : (menu w).Finite := by
  have h := (finite_two_centers hw.symm).preimage (f := ((↑) : Circle → ℂ)) Circle.coe_injective.injOn
  exact h.subset (fun a ha => ⟨by simp [Circle.norm_coe (a : Circle)], ha⟩)

private theorem eq_of_three_menu {w : ℂ} (hw : w ≠ 0) {x y z : Circle} (hxy : x ≠ y)
    (hx : x ∈ menu w) (hy : y ∈ menu w) (hz : z ∈ menu w) : z = x ∨ z = y := by
  have h : (z : ℂ) = (x : ℂ) ∨ (z : ℂ) = (y : ℂ) :=
    two_centers hw.symm (Circle.coe_injective.ne hxy)
      ⟨by simp [x.norm_coe], hx⟩ ⟨by simp [y.norm_coe], hy⟩ ⟨by simp [z.norm_coe], hz⟩
  exact h.imp (fun h => Circle.coe_injective h) (fun h => Circle.coe_injective h)

private theorem hex_primitive : IsPrimitiveRoot (hex : ℂ) 6 := by
  have h := Complex.isPrimitiveRoot_exp 6 (by decide)
  rwa [show 2 * (Real.pi : ℂ) * Complex.I / ((6 : ℕ) : ℂ) = (↑(Real.pi / 3) : ℂ) * Complex.I by
    push_cast; ring, ← Circle.coe_exp] at h

private theorem hex_six : hex ^ 6 = 1 := Circle.ext (by simpa using hex_primitive.pow_eq_one)

private theorem slot_injective (a : Circle) : Injective (fun j : Fin 6 => slot j a) := by
  intro i j h
  apply Fin.ext
  apply hex_primitive.pow_inj i.isLt j.isLt
  have he : hex ^ i.val = hex ^ j.val := mul_right_cancel h
  simpa only [Circle.coe_pow] using congrArg (fun a : Circle => (a : ℂ)) he

private theorem slot_add_three (j : ℕ) (a : Circle) : slot (j + 3) a = -slot j a := by
  rw [slot, add_comm j 3, pow_add, hex_cube, mul_assoc]
  apply Circle.ext
  simp [slot]

private theorem slot_wrap (a : Circle) : hex * slot 5 a = a := by
  rw [← slot_succ, slot, hex_six, one_mul]

private theorem dist_sub_sq (a b : Circle) (h : dist (a : ℂ) (b : ℂ) = 1) :
    Complex.normSq ((a : ℂ) - (b : ℂ)) = 1 := by
  rw [Complex.normSq_eq_norm_sq, ← dist_eq_norm, h]
  norm_num

private theorem no_adjacent_menu {w : ℂ} (hw : w ≠ 0) (hw₁ : ‖w‖ ≤ 1) {a b : Circle}
    (hab : dist (a : ℂ) (b : ℂ) = 1) (ha : a ∈ menu w) (hb : b ∈ menu w) : False := by
  have hne : (a : ℂ) ≠ (b : ℂ) := by intro he; rw [he, dist_self] at hab; norm_num at hab
  have hsum : Complex.normSq ((a : ℂ) + (b : ℂ)) = 3 := by
    linarith [Complex.normSq_add (a : ℂ) (b : ℂ), Complex.normSq_sub (a : ℂ) (b : ℂ),
      Circle.normSq_coe a, Circle.normSq_coe b, dist_sub_sq a b hab]
  have hn : (0 : ℂ) ≠ (a : ℂ) + (b : ℂ) := by
    intro he
    rw [← he, Complex.normSq_zero] at hsum
    norm_num at hsum
  have h₁ : dist ((a : ℂ) + (b : ℂ)) (a : ℂ) = 1 := by
    rw [dist_eq_norm, add_sub_cancel_left, b.norm_coe]
  have h₂ : dist ((a : ℂ) + (b : ℂ)) (b : ℂ) = 1 := by
    rw [dist_eq_norm, add_sub_cancel_right, a.norm_coe]
  have h₃ : dist w (a : ℂ) = 1 := (dist_comm _ _).trans ha
  have h₄ : dist w (b : ℂ) = 1 := (dist_comm _ _).trans hb
  rcases two_centers hne hn ⟨by simp [a.norm_coe], by simp [b.norm_coe]⟩ ⟨h₁, h₂⟩ ⟨h₃, h₄⟩ with he | he
  · exact hw he
  · rw [← he, Complex.normSq_eq_norm_sq] at hsum
    nlinarith [norm_nonneg w]

private theorem no_opposite_menu {w : ℂ} (hw : w ≠ 0) {a : Circle}
    (ha : a ∈ menu w) (hb : -a ∈ menu w) : False := by
  change dist (a : ℂ) w = 1 at ha
  change dist (-(a : ℂ)) w = 1 at hb
  have hA : Complex.normSq (w - (a : ℂ)) = 1 := by
    rw [Complex.normSq_eq_norm_sq, ← dist_eq_norm, dist_comm, ha]; norm_num
  have hB : Complex.normSq (w + (a : ℂ)) = 1 := by
    rw [← sub_neg_eq_add, Complex.normSq_eq_norm_sq, ← dist_eq_norm, dist_comm, hb]; norm_num
  apply hw
  apply Complex.normSq_eq_zero.mp
  linarith [Complex.normSq_sub w (a : ℂ), Complex.normSq_add w (a : ℂ), Circle.normSq_coe a]

/-- On any regular hexagon, an individual two-centre menu stays in one parity.
An adjacent pair would force the nonzero anchor to be the sum of the two
vertices, of length `√3`, and an opposite pair would force it to be zero. -/
private theorem menu_parity {w : ℂ} (hw : w ≠ 0) (hw₁ : ‖w‖ ≤ 1)
    (a : Circle) {i j : Fin 6} (hi : slot i a ∈ menu w) (hj : slot j a ∈ menu w) :
    i.val % 2 = j.val % 2 := by
  by_contra hn
  have h : j.val = i.val + 1 ∨ i.val = j.val + 1 ∨ j.val = i.val + 3 ∨ i.val = j.val + 3 ∨
      (i.val = 0 ∧ j.val = 5) ∨ (j.val = 0 ∧ i.val = 5) := by omega
  have hwrap : dist (slot 5 a : ℂ) (a : ℂ) = 1 := by
    simpa only [slot_wrap] using circle_dist_hex (slot 5 a)
  rcases h with h | h | h | h | ⟨h₀,h₅⟩ | ⟨h₀,h₅⟩
  · rw [h, slot_succ] at hj
    exact no_adjacent_menu hw hw₁ (circle_dist_hex (slot i a)) hi hj
  · rw [h, slot_succ] at hi
    exact no_adjacent_menu hw hw₁ (circle_dist_hex (slot j a)) hj hi
  · rw [h, slot_add_three] at hj
    exact no_opposite_menu hw hi hj
  · rw [h, slot_add_three] at hi
    exact no_opposite_menu hw hj hi
  · rw [h₀, slot_zero] at hi
    rw [h₅] at hj
    exact no_adjacent_menu hw hw₁ hwrap hj hi
  · rw [h₀, slot_zero] at hj
    rw [h₅] at hi
    exact no_adjacent_menu hw hw₁ hwrap hi hj

/-- Three two-centre menus cannot cover a sixfold orbit. Each parity has
three vertices and needs at least two distinct menus; the two parities
cannot share a menu. -/
theorem some_slot_outside_three_menus (w : Fin 3 → ℂ) (hw : ∀ i, w i ≠ 0)
    (hw₁ : ∀ i, ‖w i‖ ≤ 1) (a : Circle) :
    ∃ j : Fin 6, slot j a ∉ ⋃ i, menu (w i) := by
  classical
  by_contra! h
  choose f hf using fun j => mem_iUnion.mp (h j)
  have hpar (i j : Fin 6) (hij : f i = f j) : i.val % 2 = j.val % 2 := by
    exact menu_parity (hw (f i)) (hw₁ (f i)) a (hf i) (hij.symm ▸ hf j)
  have hthree {i j k : Fin 6} (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j)
      (h₁ : f i = f j) (h₂ : f i = f k) : False := by
    rcases eq_of_three_menu (hw (f i)) ((slot_injective a).ne hij)
      (hf i) (h₁.symm ▸ hf j) (h₂.symm ▸ hf k) with he | he
    · exact hki (slot_injective a he)
    · exact hkj (slot_injective a he)
  have he : ∃ j : Fin 6, j.val % 2 = 0 ∧ f 0 ≠ f j := by
    by_cases h02 : f 0 = f 2
    · exact ⟨4, rfl, fun h04 => hthree (by decide) (by decide) (by decide) h02 h04⟩
    · exact ⟨2, rfl, h02⟩
  have ho : ∃ j : Fin 6, j.val % 2 = 1 ∧ f 1 ≠ f j := by
    by_cases h13 : f 1 = f 3
    · exact ⟨5, rfl, fun h15 => hthree (by decide) (by decide) (by decide) h13 h15⟩
    · exact ⟨3, rfl, h13⟩
  obtain ⟨e, he, h₀e⟩ := he
  obtain ⟨o, ho, h₁o⟩ := ho
  have h₀₁ : f 0 ≠ f 1 := fun h => by
    have this : (0 : ℕ) = 1 := hpar 0 1 h
    omega
  have he₁ : f e ≠ f 1 := fun h => by have := hpar e 1 h; omega
  have h₀o : f 0 ≠ f o := fun h => by have := hpar 0 o h; omega
  have heo : f e ≠ f o := fun h => by have := hpar e o h; omega
  have hval {x y : Fin 3} (hn : x ≠ y) : x.val ≠ y.val := fun h => hn (Fin.ext h)
  have := hval h₀e; have := hval h₁o; have := hval h₀₁
  have := hval he₁; have := hval h₀o; have := hval heo
  omega

end
end HN.Collar
