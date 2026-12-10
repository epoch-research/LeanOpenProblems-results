import Submission.RootRadii

/-! # Ambiguous label pairs at a fixed sum

On each of the two twist classes, all normalized root pairs have the same center and
use the same scale.  An order-color certificate therefore bounds each class separately.
-/

namespace Erdos66.RootHue

open Finset RootOrder

/-- At most `4*m` distinct left labels can have two roots with the same normalized hue. -/
theorem mirror_bound {ι : Type} [Fintype ι] {U σ : ι → ℤ} {η : ℤ}
    (d : RootOrder.Data (RootOrder.rad U σ η)) {p : ℕ} [Fact p.Prime]
    (ρ : d.O →+* ZMod p) {N m : ℕ} (hue : ZMod p → Fin N)
    (hcert : ∀ (I : Finset (ι × ι)) (z R : ZMod p), R ≠ 0 →
      Set.InjOn (fun a ↦ ρ (RootOrder.mult d a)) (I : Set _) →
      (∀ a ∈ I, ρ (RootOrder.mult d a) ≠ 0) →
      (∀ a ∈ I, hue (z + ρ (RootOrder.mult d a) * R) = hue (z - ρ (RootOrder.mult d a) * R)) →
      I.card ≤ 2 * m)
    (hu : ∀ i, (U i : ZMod p) ≠ 0) (hh : (RootOrder.common U σ η : ZMod p) ≠ 0)
    (X Y w : ZMod p) (hw : w ≠ 0) (g : ι → ι) (I : Finset ι)
    (hs : ∀ i ∈ I, (U i : ZMod p) + (U (g i) : ZMod p) = w)
    (hinj : Set.InjOn (fun i ↦ (U i : ZMod p)) (I : Set ι))
    (hamb : ∀ i ∈ I, ∃ x x' : ZMod p, x ≠ x' ∧
      RootOrder.rootAt (U i : ZMod p) (U (g i)) X Y x ∧
      RootOrder.rootAt (U i : ZMod p) (U (g i)) X Y x' ∧
      hue (x / (U i : ZMod p)) = hue (x' / (U i : ZMod p))) : I.card ≤ 4 * m := by
  classical
  let pair : ι ↪ ι × ι := ⟨fun i ↦ (i, g i), fun _ _ h ↦ congrArg Prod.fst h⟩
  have class_bound (J : Finset ι) (hJ : J ⊆ I) (l : ZMod p)
      (ht : ∀ i ∈ J, (twist σ η (i, g i) : ZMod p) = l) : J.card ≤ 2 * m := by
    rcases J.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
    · simp
    obtain ⟨R, hmir⟩ := common_mirrors d ρ hu hh X Y w l hw
    have endpoints (i : ι) (hi : i ∈ J) :
        X / w + ρ (mult d (i, g i)) * R ≠ X / w - ρ (mult d (i, g i)) * R ∧
        hue (X / w + ρ (mult d (i, g i)) * R) = hue (X / w - ρ (mult d (i, g i)) * R) := by
      obtain ⟨x, y, hxy, hx, hy, hcolor⟩ := hamb i (hJ hi)
      have hne : x / (U i : ZMod p) ≠ y / (U i : ZMod p) := fun h ↦ hxy ((div_left_inj' (hu i)).mp h)
      have hr := hmir (i, g i) (hs i (hJ hi)) (ht i hi)
      rcases align_two hne (hr x hx) (hr y hy) with ⟨hp, hm⟩ | ⟨hp, hm⟩
      · rw [← hp, ← hm]
        exact ⟨hne, hcolor⟩
      · rw [← hp, ← hm]
        exact ⟨hne.symm, hcolor.symm⟩
    have hR : R ≠ 0 := by
      intro h
      have hn := (endpoints i₀ hi₀).1
      simp [h] at hn
    rw [← card_map (s := J) pair]
    apply hcert _ (X / w) R hR
    · intro a ha b hb he
      obtain ⟨i, hi, rfl⟩ := mem_map.mp ha
      obtain ⟨j, hj, rfl⟩ := mem_map.mp hb
      apply congrArg pair
      apply hinj (hJ hi) (hJ hj)
      exact radius_injective hw hh (ht i hi ▸ red_mult_equation d ρ (i, g i))
        (ht j hj ▸ red_mult_equation d ρ (j, g j)) (hs i (hJ hi)) (hs j (hJ hj)) he
    · intro a _ h0
      have h := red_mult_equation d ρ a
      simp [h0, hh, hu] at h
    · intro a ha
      obtain ⟨i, hi, rfl⟩ := mem_map.mp ha
      exact (endpoints i hi).2
  let P (i : ι) := σ i = σ (g i)
  have h₁ := class_bound (I.filter P) (filter_subset _ _) 1 (fun i hi ↦ by
    have h : σ i = σ (g i) := (mem_filter.mp hi).2
    simp [twist, h])
  have h₂ := class_bound (I.filter fun i ↦ ¬ P i) (filter_subset _ _) (η : ZMod p) (fun i hi ↦ by
    have h : σ i ≠ σ (g i) := (mem_filter.mp hi).2
    simp [twist, h])
  have hcard := I.card_filter_add_card_filter_not P
  omega

end Erdos66.RootHue
