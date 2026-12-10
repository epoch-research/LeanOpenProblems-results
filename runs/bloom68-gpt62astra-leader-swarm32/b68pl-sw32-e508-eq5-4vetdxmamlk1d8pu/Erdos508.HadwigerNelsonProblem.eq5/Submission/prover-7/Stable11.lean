import Mathlib

open scoped Topology ENNReal
open Filter Set MeasureTheory Metric

namespace HN

/-- From the absence of a common open subset of three distinct closed supports,
produce the input lists for the two-palette proper re-coloring step. -/
theorem stableLists11 {ι X : Type*} [Fintype ι] [TopologicalSpace X] [BaireSpace X]
    (c : X → ι) (F : ι → Set X) (hF : ∀ i, IsClosed (F i))
    (hmem : ∀ x, x ∈ F (c x)) (hcl : ∀ i, F i ⊆ closure {y | c y = i})
    (h3 : ∀ ⦃a b d : ι⦄, a ≠ b → b ≠ d → d ≠ a →
      interior (F a) ∩ interior (F b) ∩ interior (F d) = ∅) :
    ∃ (G : Set X) (L : X → Finset ι), IsOpen G ∧ Dense G ∧
      (∀ x ∈ G, ∀ᶠ y in 𝓝 x, L y = L x) ∧
      (∀ x ∈ G, (L x).card ≤ 2) ∧
      (∀ x ∈ G, c x ∈ L x) ∧ (∀ x ∈ G, ∀ i ∈ L x, x ∈ closure {y | c y = i}) := by
  classical
  let G := ⋂ i, (frontier (F i))ᶜ
  let L (x : X) := Finset.univ.filter fun i ↦ x ∈ F i
  have hG (x : X) (hx : x ∈ G) (i : ι) : x ∉ frontier (F i) := mem_iInter.mp hx i
  have hin (x : X) (hx : x ∈ G) {i : ι} (hi : x ∈ F i) : x ∈ interior (F i) :=
    self_sdiff_frontier (F i) ▸ ⟨hi, hG x hx i⟩
  refine ⟨G, L, isOpen_iInter_of_finite fun _ ↦ isClosed_frontier.isOpen_compl,
    dense_iInter_of_isOpen (fun _ ↦ isClosed_frontier.isOpen_compl) <| fun i ↦
      interior_eq_empty_iff_dense_compl.mp (interior_frontier (hF i)), ?_, ?_, ?_, ?_⟩
  · intro x hx
    have h (i : ι) : ∀ᶠ y in 𝓝 x, (y ∈ F i ↔ x ∈ F i) := by
      by_cases hf : x ∈ F i
      · filter_upwards [mem_interior_iff_mem_nhds.mp (hin x hx hf)] with y hy
        exact iff_of_true hy hf
      · filter_upwards [(hF i).isOpen_compl.mem_nhds hf] with y hy
        exact iff_of_false hy hf
    filter_upwards [eventually_all.mpr h] with y hy
    ext i; simp [L, hy]
  · intro x hx
    by_contra! hs
    obtain ⟨a, ha, b, hb, d, hd, hab, had, hbd⟩ := Finset.two_lt_card.mp hs
    simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb hd
    have : x ∈ interior (F a) ∩ interior (F b) ∩ interior (F d) :=
      ⟨⟨hin x hx ha, hin x hx hb⟩, hin x hx hd⟩
    simpa [h3 hab hbd had.symm] using this
  · intro x _; simpa [L] using hmem x
  · intro x _ i hi; exact hcl i (by simpa [L] using hi)

/-- Almost-equal colorings give the same restricted measure, so the support of an old
color class lies in the topological closure of its exact representative. -/
theorem support_color_subset_closure11 {c c' : ℂ → Fin 5}
    (h : c' =ᵐ[volume] c) (i : Fin 5) :
    (volume.restrict {z | c z = i}).support ⊆ closure {z | c' z = i} := by
  have he : {z | c z = i} =ᵐ[volume] {z | c' z = i} := by
    filter_upwards [h] with z hz; change (c z = i) = (c' z = i); rw [hz]
  rw [Measure.restrict_congr_set he]
  exact Measure.support_restrict_subset.trans inter_subset_left

end HN
