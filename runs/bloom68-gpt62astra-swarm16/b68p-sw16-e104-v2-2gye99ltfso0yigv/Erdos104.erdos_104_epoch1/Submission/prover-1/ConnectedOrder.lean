import Mathlib
namespace Erdos104.ConnectedOrder
open Function Set
noncomputable section
attribute [local instance low] Classical.propDecidable
section Clamps
variable {X : Type*} [TopologicalSpace X] {x y : X → ℝ}
  (hx : Continuous x) (ix : Injective x)
def lower (x : X → ℝ) (u w : X) : X := if x w ≤ x u then w else u
def upper (x : X → ℝ) (u w : X) : X := if x u ≤ x w then w else u
include hx ix in
theorem continuous_lower (u : X) : Continuous (lower x u) :=
  Continuous.if_le continuous_id continuous_const hx continuous_const (fun _ e => ix e)
include hx ix in
theorem continuous_upper (u : X) : Continuous (upper x u) :=
  Continuous.if_le continuous_id continuous_const continuous_const hx (fun _ e => (ix e).symm)
omit [TopologicalSpace X] in
theorem lower_le (u w : X) : x (lower x u w) ≤ x u := by unfold lower; split <;> simp_all
omit [TopologicalSpace X] in
theorem upper_ge (u w : X) : x u ≤ x (upper x u w) := by unfold upper; split <;> simp_all
variable [PreconnectedSpace X] (hy : Continuous y) (iy : Injective y)
include hx ix hy iy
theorem ordered_between {a u v b : X} (hau : x a ≤ x u) (huv : x u < x v) (hvb : x v ≤ x b)
    (hab : y a ≤ y b) : y u < y v := by
  by_contra! h
  by_cases hc : y a ≤ y v
  · have hm := intermediate_value_univ a u (hy.comp (continuous_lower hx ix u))
    have ht : y v ∈ Set.Icc ((y ∘ lower x u) a) ((y ∘ lower x u) u) := by simpa [lower,hau] using And.intro hc h
    obtain ⟨w,he⟩ := hm ht
    have hw := lower_le (x := x) u w
    rw [iy he] at hw
    exact huv.not_ge hw
  · have hm := intermediate_value_univ v b (hy.comp (continuous_upper hx ix v))
    have ht : y a ∈ Set.Icc ((y ∘ upper x v) v) ((y ∘ upper x v) b) := by
      simpa [upper,hvb] using And.intro (le_of_not_ge hc) hab
    obtain ⟨w,he⟩ := hm ht
    have hw := upper_ge (x := x) v w
    rw [iy he] at hw
    exact huv.not_ge (hw.trans hau)
theorem sample_order {Y : Type*} (S : Finset Y) (p : Y → X) :
    (∀ i ∈ S, ∀ j ∈ S, x (p i) < x (p j) → y (p i) < y (p j)) ∨
    (∀ i ∈ S, ∀ j ∈ S, x (p i) < x (p j) → y (p j) < y (p i)) := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  obtain ⟨a,_,ha⟩ := S.exists_min_image (x ∘ p) hS
  obtain ⟨b,_,hb⟩ := S.exists_max_image (x ∘ p) hS
  rcases le_total (y (p a)) (y (p b)) with hab | hab
  · exact Or.inl (fun i hi j hj hij => ordered_between hx ix hy iy (ha i hi) hij (hb j hj) hab)
  · have hneg : Injective (fun i => - y i) := neg_injective.comp iy
    exact Or.inr (fun i hi j hj hij => neg_lt_neg_iff.mp (ordered_between hx ix hy.neg hneg (ha i hi) hij
      (hb j hj) (neg_le_neg hab)))
end Clamps
end
end Erdos104.ConnectedOrder
