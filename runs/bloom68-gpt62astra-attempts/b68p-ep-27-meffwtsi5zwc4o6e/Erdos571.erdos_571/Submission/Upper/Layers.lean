import Submission.Upper.Goals

/-! Count the colorings which give the vertices of a path their prescribed
colors, then take largest fibers for the coloring and for the two pivots. -/
namespace TuranLift
namespace LayerProof
open Finset Function
open scoped Classical

private def fits {I V : Type} (p : I → V) (col : V → I) := ∀ i, col (p i) = i

/-- Repaint the path and save its old colors. These data recover the original
coloring, and the saved colors are completely unrestricted. -/
private theorem color_count {I V : Type} [Fintype I] [Fintype V] {p : I → V} (hp : Injective p) :
    Fintype.card (V → I) = (univ.bipartiteAbove fits p).card * Fintype.card (I → I) := by
  let C := univ.bipartiteAbove fits p
  let e : (V → I) ≃ C × (I → I) := {
    toFun := fun col => (⟨extend p id col, mem_filter.mpr ⟨mem_univ _, hp.extend_apply id col⟩⟩, col ∘ p)
    invFun := fun t => extend p t.2 t.1.val
    left_inv := by
      intro col
      funext v
      by_cases hv : ∃ i, p i = v
      · obtain ⟨i,rfl⟩ := hv
        exact hp.extend_apply _ _ _
      · simp only [extend_apply' _ _ _ hv]
    right_inv := by
      rintro ⟨⟨col,hcol⟩,old⟩
      apply Prod.ext
      · apply Subtype.ext
        funext v
        by_cases hv : ∃ i, p i = v
        · obtain ⟨i,rfl⟩ := hv
          exact (hp.extend_apply id _ i).trans (((mem_filter.mp hcol).2 : fits p col) i).symm
        · simp only [extend_apply' _ _ _ hv]
      · exact extend_comp hp old col }
  simpa only [Fintype.card_prod, Fintype.card_coe] using Fintype.card_congr e

/-- In the path/coloring incidence relation, all the path degrees are known;
at least one coloring has at least the average degree. -/
private theorem select_color {I V : Type} [Fintype I] [Nonempty I] [Fintype V]
    (A : Finset (I → V)) (hA : ∀ p ∈ A, Injective p) :
    ∃ col : V → I, A.card ≤ Fintype.card (I → I) * (A.bipartiteBelow fits col).card := by
  obtain ⟨col, _, hmax⟩ := univ.exists_max_image (fun c : V → I => (A.bipartiteBelow fits c).card) univ_nonempty
  let K := Fintype.card (I → I)
  have h := calc
    Fintype.card (V → I) * A.card = ∑ _p ∈ A, Fintype.card (V → I) := by simp [mul_comm]
    _ = ∑ p ∈ A, (univ.bipartiteAbove fits p).card * K := sum_congr rfl fun p hp => color_count (hA p hp)
    _ = (∑ c : V → I, (A.bipartiteBelow fits c).card) * K := by
      rw [← sum_mul, sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow]
    _ ≤ (∑ _c : V → I, (A.bipartiteBelow fits col).card) * K := Nat.mul_le_mul_right _ (sum_le_sum hmax)
    _ = Fintype.card (V → I) * (K * (A.bipartiteBelow fits col).card) := by simp [mul_left_comm, mul_comm]
  exact ⟨col, Nat.le_of_mul_le_mul_left h Fintype.card_pos⟩

end LayerProof

open LayerProof Finset in
/-- A fixed coloring and a fixed ordered pair of pivots suffice, at a loss
of at most `(h+4)^(h+4)` times the number of ordered vertex pairs. -/
protected theorem layerSelection : TuranLift.LayerSelection := by
  classical
  intro h
  refine ⟨(h+4)^(h+4), ?_⟩
  intro V _ _ G M
  let I := Fin (h+4)
  let A := goodPaths G (h+1) M
  have hg (p : I → V) (hp : p ∈ A) : GoodPath G (h+1) M p := (mem_filter.mp hp).2
  obtain ⟨col, hcol⟩ := select_color A (fun p hp => (hg p hp).2.1)
  let B := A.bipartiteBelow fits col
  let ends (p : I → V) := (p 0, p (Fin.last _))
  let fiber (a : V × V) := B.filter fun p => ends p = a
  obtain ⟨a, _, ha⟩ := univ.exists_max_image (fun a => (fiber a).card) univ_nonempty
  have hb : B.card ≤ (fiber a).card * (univ : Finset (V × V)).card :=
    card_le_mul_card_image_of_maps_to (f := ends) (fun _ _ => mem_univ _) _ ha
  refine ⟨fiber a, ⟨fun p hp => hg p (mem_filter.mp (mem_filter.mp hp).1).1, a.1, a.2, col, ?_⟩, ?_⟩
  · intro p hp
    obtain ⟨hb, he⟩ := mem_filter.mp hp
    exact ⟨congrArg Prod.fst he, congrArg Prod.snd he, (mem_filter.mp hb).2⟩
  · calc
      A.card ≤ Fintype.card (I → I) * B.card := by simpa only [I, Fintype.card_fun, Fintype.card_fin] using hcol
      _ ≤ _ := Nat.mul_le_mul_left _ hb
      _ = _ := by simp only [I, Fintype.card_fun, Fintype.card_fin, card_univ, Fintype.card_prod, sq]; ac_rfl

end TuranLift

theorem layerSelection : TuranLift.LayerSelection := TuranLift.layerSelection
