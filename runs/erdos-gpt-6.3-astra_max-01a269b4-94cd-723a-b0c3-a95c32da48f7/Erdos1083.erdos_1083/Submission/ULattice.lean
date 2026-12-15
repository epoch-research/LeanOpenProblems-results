import Submission.Ultra

/-! # Lattice operations, annihilators, and spans of ultrafilter limits of subspaces -/

noncomputable section
namespace Erdos1083
open Filter Module
variable {J I E : Type} [Fintype I]

lemma ul_inf (V : Ultrafilter J) (A C : J → Plane I ℝ) :
    ulPlane V (fun j => A j ⊓ C j) = ulPlane V A ⊓ ulPlane V C := by
  ext x
  obtain ⟨u, rfl⟩ := vec_exists x
  simp only [mem_ul, Submodule.mem_inf, eventually_and]

lemma ul_sup (V : Ultrafilter J) (A C : J → Plane I ℝ) :
    ulPlane V (fun j => A j ⊔ C j) = ulPlane V A ⊔ ulPlane V C := by
  refine le_antisymm ?_ (sup_le ((ul_le ..).mpr (Eventually.of_forall fun _ => le_sup_left))
    ((ul_le ..).mpr (Eventually.of_forall fun _ => le_sup_right)))
  intro x hx
  obtain ⟨u, rfl⟩ := vec_exists x
  have h := ((mem_ul ..).mp hx).mono fun j hj => Submodule.mem_sup.mp hj
  obtain ⟨a, ha⟩ := h.choice
  obtain ⟨c, hc⟩ := (ha.mono fun j hj => hj.2).choice
  refine Submodule.mem_sup.mpr ⟨vec V a, (mem_ul ..).mpr (ha.mono fun j hj => hj.1),
    vec V c, (mem_ul ..).mpr (hc.mono fun j hj => hj.1), ?_⟩
  exact (vec_eq V (a + c) u).mpr (hc.mono fun j hj => hj.2)

lemma ul_bot (V : Ultrafilter J) : ulPlane V (fun _ => (⊥ : Plane I ℝ)) = ⊥ := by
  ext x
  obtain ⟨u, rfl⟩ := vec_exists x
  simp only [mem_ul, Submodule.mem_bot, vec_zero]

lemma ul_disjoint (V : Ultrafilter J) (A C : J → Plane I ℝ) :
    Disjoint (ulPlane V A) (ulPlane V C) ↔ ∀ᶠ j in (V : Filter J), Disjoint (A j) (C j) := by
  rw [disjoint_iff, ← ul_inf, ← ul_bot V, ul_eq]
  simp only [disjoint_iff]

lemma ul_ann (V : Ultrafilter J) (B : LinearMap.BilinForm ℝ (I → ℝ)) (A : J → Plane I ℝ) :
    ulPlane V (fun j => ann B (A j)) = ann (sform V B) (ulPlane V A) := by
  ext x
  obtain ⟨u, rfl⟩ := vec_exists x
  rw [mem_ul, mem_ann]
  constructor
  · intro hu y hy
    obtain ⟨v, rfl⟩ := vec_exists y
    rw [sform_apply, star_zero]
    exact (hu.and ((mem_ul ..).mp hy)).mono fun j hj => mem_ann.mp hj.1 _ hj.2
  · intro hu
    by_contra h
    have hw : ∀ᶠ j in (V : Filter J), ∃ y ∈ A j, B (u j) y ≠ 0 := by
      filter_upwards [Ultrafilter.eventually_not.mpr h] with j hj
      by_contra! he
      exact hj (mem_ann.mpr he)
    obtain ⟨v, hv⟩ := hw.choice
    have hz := hu (vec V v) ((mem_ul ..).mpr (hv.mono fun j hj => hj.1))
    rw [sform_apply, star_zero] at hz
    obtain ⟨j, hj, he⟩ := (hv.and hz).exists
    exact hj.2 he

lemma ul_perp (V : Ultrafilter J) (B : LinearMap.BilinForm ℝ (I → ℝ)) (A C : J → Plane I ℝ) :
    Perp (sform V B) (ulPlane V A) (ulPlane V C) ↔ ∀ᶠ j in (V : Filter J), Perp B (A j) (C j) := by
  change ulPlane V A ≤ ann (sform V B) (ulPlane V C) ↔ _
  rw [← ul_ann]
  exact ul_le V A (fun j => ann B (C j))

lemma ul_iso (V : Ultrafilter J) (B : LinearMap.BilinForm ℝ (I → ℝ)) (A : J → Plane I ℝ) :
    IsoPlane (sform V B) (ulPlane V A) ↔ ∀ᶠ j in (V : Filter J), IsoPlane B (A j) := by
  exact ul_perp V B A A

lemma ul_span (V : Ultrafilter J) {T : Type} [Fintype T] (u : J → T → I → ℝ) :
    ulPlane V (fun j => Submodule.span ℝ (Set.range (u j))) =
      Submodule.span (Star V) (Set.range fun t => vec V fun j => u j t) := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · intro x hx
    obtain ⟨v, rfl⟩ := vec_exists x
    have h := ((mem_ul ..).mp hx).mono fun j hj =>
      (Submodule.mem_span_range_iff_exists_fun ℝ).mp hj
    obtain ⟨c, hc⟩ := h.choice
    apply (Submodule.mem_span_range_iff_exists_fun (Star V)).mpr
    refine ⟨vec V c, ?_⟩
    rw [← vec_sum]
    exact (vec_eq ..).mpr hc
  · rintro _ ⟨t, rfl⟩
    exact (mem_ul ..).mpr (Eventually.of_forall fun j => Submodule.subset_span ⟨t, rfl⟩)

lemma ul_of_def {V : Ultrafilter (ℕ × E)} {A : Plane I (Star V)} (h : DefOver (base V) A) :
    ∃ a : ℕ → Plane I ℝ, ulPlane V (fun j => a j.1) = A := by
  obtain ⟨p⟩ := exists_chart A (Fintype.card_fin _)
  choose u hu using fun t => vec_of_base (p.def_iff.mp h t)
  refine ⟨fun n => Submodule.span ℝ (Set.range fun t => u t n), ?_⟩
  rw [ul_span V (fun j t => u t j.1), funext hu, p.span]

end Erdos1083
