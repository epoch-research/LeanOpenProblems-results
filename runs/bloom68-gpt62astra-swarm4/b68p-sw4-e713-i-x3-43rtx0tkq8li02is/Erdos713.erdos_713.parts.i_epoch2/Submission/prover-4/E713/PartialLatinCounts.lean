import Submission.E713.PartialLatinDefs
import Submission.E713.RowAverage

/-! Counting genuine entries in a padded completion; no scaling or density hypotheses. -/
open Finset
open scoped BigOperators Classical
namespace E713.Latin.PartialRows
noncomputable section
open RowRounding
variable {R C S X : Type*} [Fintype C]
variable (L : R → C → Option S) (e : C ↪ X) (f : S ↪ X) (p : R → Equiv.Perm X)

/-- All columns outside the padded image are charged as failures too. -/
def bad (n : ℝ) (r s : R) : ℝ := 1 - ((plPassCols L r s).card : ℝ) / n

/-- Padded positions corresponding to occupied entries. -/
def genuine (r : R) : Finset X := (plFilled L r).map e

@[simp] theorem card_genuine (r : R) : (genuine L e r).card = (plFilled L r).card := card_map _

variable (hp : ∀ (r : R) {c u}, L r c = some u → p r (e c) = f u)

include hp

/-- Two distinct rows cannot have equal outputs at a genuine position in both. -/
theorem inj_genuine (hL : PLatin L) {r s : R} {x : X}
    (hr : x ∈ genuine L e r) (hs : x ∈ genuine L e s) (he : p r x = p s x) : r = s := by
  obtain ⟨c,hc,rfl⟩ := mem_map.mp hr
  obtain ⟨c',hc',he'⟩ := mem_map.mp hs
  obtain rfl := e.injective he'
  obtain ⟨u,hu⟩ := (mem_filter.mp hc).2
  obtain ⟨v,hv⟩ := (mem_filter.mp hc').2
  rw [hp r hu, hp s hv] at he
  obtain rfl := f.injective he
  exact hL.col_inj hu hv

omit [Fintype C] in
/-- A genuine passing triple gives a fixed point of the squared row quotient. -/
theorem fixed_of_pass {r s : R} {c : C} (h : PLPass L r s c) :
    (((p s)⁻¹ * p r)^2) (e c) = e c := by
  obtain ⟨c',u,v,hru,hsu,hrv,hsv⟩ := h
  have step₁ : ((p s)⁻¹ * p r) (e c) = e c' :=
    (p s).symm_apply_eq.mpr ((hp r hru).trans (hp s hsu).symm)
  have step₂ : ((p s)⁻¹ * p r) (e c') = e c :=
    (p s).symm_apply_eq.mpr ((hp r hrv).trans (hp s hsv).symm)
  rw [pow_two, Equiv.Perm.mul_apply, step₁, step₂]

variable [Fintype X]

/-- On the common completion, failing positions are contained in the complement
of the embedded passing columns (including padded columns in that charge). -/
theorem quotient_le_bad [Nonempty X] (r s : R) :
    dh (((p s)⁻¹ * p r)^2) 1 ≤ bad L (sz X) r s := by
  let A := (plPassCols L r s).map e
  let D := univ.filter fun x : X => (((p s)⁻¹ * p r)^2) x ≠ (1 : Equiv.Perm X) x
  have hsub : D ⊆ Aᶜ := by
    intro x hx
    apply mem_compl.mpr
    intro h
    obtain ⟨c,hc,rfl⟩ := mem_map.mp h
    exact (mem_filter.mp hx).2 (fixed_of_pass L e f p hp (mem_filter.mp hc).2)
  have count : D.card + (plPassCols L r s).card ≤ Fintype.card X := by
    have h₁ := card_le_card hsub
    have h₂ := card_le_univ A
    simp only [card_compl, A, card_map] at h₁ h₂
    omega
  have hc : (D.card : ℝ) + (plPassCols L r s).card ≤ sz X := by exact_mod_cast count
  change (D.card : ℝ) / sz X ≤ 1 - (plPassCols L r s).card / sz X
  rw [le_sub_iff_add_le, ← add_div, div_le_one (sz_pos X)]
  exact hc

/-- The uniform separation bound resulting from two row-occupancy bounds. -/
theorem separation_of_filled [Nonempty X] (hL : PLatin L) {t : ℝ} {r s : R} (hn : r ≠ s)
    (hr : (1-t)*sz X ≤ (plFilled L r).card) (hs : (1-t)*sz X ≤ (plFilled L s).card) :
    1-2*t ≤ dh (p r) (p s) := by
  let D := univ.filter fun x : X => p r x ≠ p s x
  have hi : genuine L e r ∩ genuine L e s ⊆ D := by
    intro x hx
    obtain ⟨hx,hy⟩ := mem_inter.mp hx
    exact mem_filter.mpr ⟨mem_univ _, fun h => hn (inj_genuine L e f p hp hL hx hy h)⟩
  have hncard : (plFilled L r).card + (plFilled L s).card ≤ Fintype.card X + D.card := by
    rw [← card_genuine L e r, ← card_genuine L e s, ← card_union_add_card_inter]
    exact Nat.add_le_add (card_le_univ _) (card_le_card hi)
  have hreal : ((plFilled L r).card : ℝ) + (plFilled L s).card ≤ sz X + D.card := by
    exact_mod_cast hncard
  apply (le_div_iff₀ (sz_pos X)).mpr
  linarith only [hr,hs,hreal]

/-- Genuine row-column pairs inject columnwise into distinct observed outputs. -/
theorem coverage_of_genuine (hL : PLatin L) (T : Finset R) :
    (∑ r : T, ((plFilled L r.val).card : ℝ)) ≤ ∑ x, (imageCard (fun r : T => p r.val) x : ℝ) := by
  let A (x : X) := univ.filter (fun r : T => x ∈ genuine L e r.val)
  have hx (x : X) : (A x).card ≤ imageCard (fun r : T => p r.val) x := by
    apply card_le_card_of_injOn (fun r : T => p r.val x)
      (fun r _ => mem_image_of_mem _ (mem_univ r))
    intro r hr s hs h
    exact Subtype.ext (inj_genuine L e f p hp hL (mem_filter.mp hr).2 (mem_filter.mp hs).2 h)
  calc
    _ = ∑ r : T, ∑ x : X, (if x ∈ genuine L e r.val then (1:ℝ) else 0) := by
      simp only [sum_boole, filter_mem_eq_inter, univ_inter, card_genuine]
    _ = ∑ x : X, ((A x).card : ℝ) := by rw [sum_comm]; simp only [sum_boole, A]
    _ ≤ _ := sum_le_sum fun x _ => by exact_mod_cast hx x

end
end E713.Latin.PartialRows
