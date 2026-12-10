import Submission.BipTriangle
import Submission.BipPathLoop
import Submission.BipSchedule
import Submission.BipOrbits

/-!
# A linear-size partition into simple paths

Project the scheduled trails of a lower–upper triangular grid, ordered increasingly on low
endpoints and decreasingly on high endpoints. Between consecutive descents the edge intervals
shrink strictly, so the corresponding path visits distinct vertices. Edges outside the even-fiber
subgrid give single-edge paths.
-/

namespace Erdos184.Bip

private abbrev projectCell {V : Type*} (e : V × Vᵒᵈ) : Sym2 V := s(e.1, OrderDual.ofDual e.2)

private theorem path_orbits {V : Type*} [LinearOrder V] (F : Multiset (List (V × Vᵒᵈ)))
    (hne : ∀ L ∈ F, L ≠ []) (hn : (F.map gridEdges).sum.Nodup)
    (hlt : ∀ e ∈ (F.map gridEdges).sum, e.1 < OrderDual.ofDual e.2) :
    ∃ P : Multiset (List V), (∀ p ∈ P, goodPath p) ∧
      (P.map pathMulti).sum = (F.map gridEdges).sum.map projectCell ∧
      P.card ≤ 4 * (F.map gridWind).sum := by
  induction F using Multiset.induction_on with
  | empty => exact ⟨0, by simp, by simp, by simp⟩
  | cons L R ih =>
    rw [Multiset.map_cons, Multiset.sum_cons] at hn hlt ⊢
    rw [Multiset.nodup_add] at hn
    obtain ⟨G, hsG, heG, hcG⟩ := grid_loop_to_paths L (hne _ (Multiset.mem_cons_self _ _)) hn.1
      (fun e he => hlt e (Multiset.mem_add.mpr (.inl he)))
    obtain ⟨P, hsP, heP, hcP⟩ := ih (fun l hl => hne l (Multiset.mem_cons_of_mem hl)) hn.2.1
      (fun e he => hlt e (Multiset.mem_add.mpr (.inr he)))
    refine ⟨G + P, fun p hm => (Multiset.mem_add.mp hm).elim (hsG p) (hsP p), ?_, ?_⟩
    · rw [Multiset.map_add, Multiset.sum_add, heG, heP, Multiset.map_add]
    · rw [Multiset.card_add, Multiset.map_cons, Multiset.sum_cons]
      omega

private theorem even_triangle_paths {V : Type*} [Fintype V] [LinearOrder V]
    (X : Finset (V × Vᵒᵈ)) (hEven : fiberEven X) (hlt : ∀ e ∈ X, e.1 < OrderDual.ofDual e.2) :
    ∃ P : Multiset (List V), (∀ p ∈ P, goodPath p) ∧
      (P.map pathMulti).sum = X.val.map projectCell ∧ P.card ≤ 8 * Fintype.card V := by
  classical
  obtain ⟨R, p, _, hpartition, hcost⟩ := @grid_schedule V Vᵒᵈ _ _ ‹LinearOrder V› (OrderDual.instLinearOrder V) X hEven
  let blue (i : R) : V × Vᵒᵈ := ((p i).1.1, i.1.2)
  change Finset.univ.val.map blue + R.val = X.val at hpartition
  have hfix (i : R) : p i ≠ i := by
    intro hi
    have hn : (Finset.univ.val.map blue + R.val).Nodup := hpartition.symm ▸ X.nodup
    have hb : i.val ∈ Finset.univ.val.map blue :=
      Multiset.mem_map.mpr ⟨i, Finset.mem_univ _, by simp [blue, hi]⟩
    exact Multiset.disjoint_left.mp (Multiset.disjoint_of_nodup_add hn) hb i.property
  obtain ⟨F, hne, he, hw⟩ := grid_orbits (A := V) (B := Vᵒᵈ) p (fun i => i.1.1) (fun i => i.1.2) hfix
  change (F.map gridEdges).sum = Finset.univ.val.map (fun i : R => i.val) + Finset.univ.val.map blue at he
  have coe_red : Finset.univ.val.map (fun i : R => i.val) = R.val := by
    rw [Finset.univ_eq_attach, Finset.attach_val]
    exact Multiset.attach_map_val R.val
  rw [coe_red] at he
  have he' : (F.map gridEdges).sum = X.val := he.trans ((add_comm _ _).trans hpartition)
  obtain ⟨P, hp, hpe, hwP⟩ := path_orbits F hne (he'.symm ▸ X.nodup) (he'.symm ▸ hlt)
  refine ⟨P, hp, he' ▸ hpe, ?_⟩
  rw [hw] at hwP
  change _ ≤ Fintype.card V + Fintype.card V at hcost
  omega

private theorem triangle_paths {V : Type*} [Fintype V] [LinearOrder V]
    (X : Finset (V × Vᵒᵈ)) (hlt : ∀ e ∈ X, e.1 < OrderDual.ofDual e.2) :
    ∃ P : Multiset (List V), (∀ p ∈ P, goodPath p) ∧
      (P.map pathMulti).sum = X.val.map projectCell ∧ P.card ≤ 10 * Fintype.card V := by
  classical
  obtain ⟨T, hTX, heven, hrest⟩ := parity_trim X
  obtain ⟨P, hP, hpart, hCard⟩ := even_triangle_paths T heven (fun e he => hlt e (hTX he))
  let one (e : V × Vᵒᵈ) := [e.1, OrderDual.ofDual e.2]
  let R := X \ T
  have hr : R.card ≤ Fintype.card V + Fintype.card V := hrest
  have hpiece (e) (he : e ∈ R.val) : goodPath (one e) := by
    have h := hlt e (Finset.mem_sdiff.mp he).1
    simp [one, goodPath, h.ne]
  refine ⟨P + R.val.map one, ?_, ?_, ?_⟩
  · intro l hl
    rcases Multiset.mem_add.mp hl with hl | hl
    · exact hP l hl
    · obtain ⟨e, he, rfl⟩ := Multiset.mem_map.mp hl
      exact hpiece e he
  · have hrpart : T.val + R.val = X.val := by
      rw [show R = X \ T from rfl, Finset.sdiff_val]
      exact add_tsub_cancel_of_le (Finset.val_le_iff.mpr hTX)
    rw [Multiset.map_add, Multiset.sum_add, hpart, Multiset.map_map]
    change _ + (R.val.map (fun e => ({projectCell e} : Multiset (Sym2 V)))).sum = _
    have hsum := Multiset.sum_map_singleton (R.val.map projectCell)
    rw [Multiset.map_map] at hsum
    rw [← hrpart, Multiset.map_add]
    exact congrArg (T.val.map projectCell + ·) hsum
  · rw [Multiset.card_add, Multiset.card_map, Finset.card_val]
    omega

/-- A finite graph supported by `S` has an edge partition into at most `10 * |S|` nonempty
simple paths. Paths take values in the support subtype, so this result does not require the
ambient type `U` to be finite. -/
theorem paths_on_support {U : Type*} (S : Finset U) (E : EG.Edges U)
    (hLoop : EG.Loopless E) (hs : EG.Supported E S) :
    ∃ P : Multiset (List (↥S)), (∀ p ∈ P, goodPath p) ∧
      ((P.map pathMulti).sum).map (Sym2.map Subtype.val) = E.val ∧ P.card ≤ 10*S.card := by
  classical
  let : LinearOrder (↥S) := LinearOrder.lift' (Fintype.equivFin (↥S)) (Fintype.equivFin (↥S)).injective
  obtain ⟨X, hlt, he⟩ := triangle_grid S E hLoop hs
  obtain ⟨P, hp, hpe, hc⟩ := triangle_paths X hlt
  refine ⟨P, hp, ?_, by simpa using hc⟩
  rw [hpe, Multiset.map_map]
  exact he

/-- Version with paths valued in the ambient vertex type. -/
theorem paths_of_edges {U : Type*} (S : Finset U) (E : EG.Edges U)
    (hLoop : EG.Loopless E) (hs : EG.Supported E S) :
    ∃ P : Multiset (List U), (∀ p ∈ P, goodPath p ∧ ∀ v ∈ p, v ∈ S) ∧
      (P.map pathMulti).sum = E.val ∧ P.card ≤ 10*S.card := by
  classical
  obtain ⟨P, hp, he, hc⟩ := paths_on_support S E hLoop hs
  refine ⟨P.map (List.map Subtype.val), ?_, ?_, by simpa using hc⟩
  · intro p h
    obtain ⟨l, hl, rfl⟩ := Multiset.mem_map.mp h
    refine ⟨goodPath_map _ Subtype.val_injective (hp l hl), ?_⟩
    rintro v hv
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hv
    exact w.property
  · rw [Multiset.map_map]
    simp only [Function.comp_def, pathMulti_map]
    change P.bind (fun l => (pathMulti l).map (Sym2.map Subtype.val)) = _
    rw [← Multiset.map_bind]
    exact he

end Erdos184.Bip
