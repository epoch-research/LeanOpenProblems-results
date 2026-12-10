import Submission.Bounds
import Submission.Layering
import Submission.CapColor
import Submission.CapCuts
import Submission.CapProfile

/-!
# Finite witnesses and local three-colorability

Induction on a global cut budget produces a bounded finite obstruction to a
smaller cut budget in every non-three-colorable finite graph. A clean cap lowers
the induction budget; otherwise the rooted prefix supplies a bounded-radius
witness. The induction is uniform over the vertex type, since passing to a cap
changes that type.

The function `counterFunction` lies below the obstruction budget on its bounded
witness. Consequently its local cut bounds force three-colorability, first for
finite graphs and then, by finite-subgraph compactness, for arbitrary graphs.
-/

namespace Erdos74Finite

open SimpleGraph

universe u
variable {V : Type u}

/-- A non-three-colorable finite graph with a cut of budget `t` has a bounded
induced obstruction to some smaller cut budget, at a positive index at most `t`.
-/
theorem finite_witness [Finite V] (G : SimpleGraph V) {t : ℕ}
    (hc : ¬G.Colorable 3) (hcut : Cuts G t) :
    ∃ k, 1 ≤ k ∧ k ≤ t ∧ ∃ T : Finset V,
      T.card ≤ witnessBound k ∧ ¬Cuts (G.induce (↑T : Set V)) (k - 1) := by
  classical
  induction t generalizing V with
  | zero =>
      exact (hc (Colorable.mono (by decide : 2 ≤ 3) ((cuts_zero_iff G).mp hcut))).elim
  | succ t ih =>
      let m := witnessBound t
      let R := m + 4 * (t + 1)
      obtain ⟨l, hlev, hroot⟩ := layering G (R := R) hcut
      by_cases hpref : Cuts (initialGraph G l R) t
      · obtain ⟨r, hmr, _, hcap⟩ :=
          cap_reduce G l hlev (m := m) (b := t) (witnessBound_two_le t) hpref
        have hr : 2 ≤ r := (witnessBound_two_le t).trans hmr
        have hnc : ¬(cap G l r).Colorable 3 := fun hcol =>
          hc (cap_colorable G l hlev hr hcol)
        obtain ⟨k, hk, hkt, S, hS, hnot⟩ := ih (cap G l r) hnc hcap
        have hSm : S.card ≤ m := hS.trans (witnessBound_mono hkt)
        obtain ⟨T, hT, htransfer⟩ :=
          cap_small_transfer G l hlev hr S (hSm.trans hmr)
        exact ⟨k, hk, hkt.trans (Nat.le_succ t), T, hT.trans hS,
          fun h => hnot (htransfer (k - 1) h)⟩
      · obtain ⟨S, hS, hnot⟩ := radius_witness (initialGraph G l R)
          (k := t + 1) (by omega) hroot (by simpa only [Nat.add_sub_cancel] using hpref)
        refine ⟨t + 1, by omega, le_rfl,
          flattenFinset (S := {v | l v ≤ R}) S, ?_, ?_⟩
        · rw [card_flattenFinset]
          exact hS.trans (by
            simpa only [Nat.add_sub_cancel] using
              (radiusBound_le_witnessBound (k := t + 1) (by omega)))
        · intro h
          exact hnot ((cuts_induce_flattenFinset G {v | l v ≤ R} S (t + 1 - 1)).mpr h)

/-- For a finite graph, the cut bounds prescribed by `counterFunction` on every
finite induced subgraph force three-colorability. -/
theorem finite_local_bound_colorable [Finite V] (G : SimpleGraph V)
    (h : ∀ T : Finset V,
      Cuts (G.induce (↑T : Set V)) (counterFunction T.card)) :
    G.Colorable 3 := by
  classical
  by_contra hc
  have hcut : Cuts G (badEdges G (fun _ => false)).card := ⟨fun _ => false, le_rfl⟩
  obtain ⟨k, hk, _, T, hT, hnot⟩ := finite_witness G hc hcut
  have hf := counterFunction_lt hk hT
  exact hnot (cuts_mono (h T) (by omega))

/-- Local cut bounds prescribed by `counterFunction` imply three-colorability,
without any finiteness assumption on the ambient vertex type. -/
theorem local_bound_colorable (G : SimpleGraph V)
    (h : ∀ T : Finset V,
      Cuts (G.induce (↑T : Set V)) (counterFunction T.card)) :
    G.Colorable 3 := by
  classical
  change Nonempty (G →g completeGraph (Fin 3))
  apply nonempty_hom_of_forall_finite_subgraph_hom
  intro H hH
  letI : Fintype H.verts := hH.fintype
  have hcol : (G.induce H.verts).Colorable 3 := by
    apply finite_local_bound_colorable
    intro T
    apply (cuts_induce_flattenFinset G H.verts T (counterFunction T.card)).mpr
    simpa only [card_flattenFinset] using h (flattenFinset T)
  exact hcol.some.comp (Hom.ofLE (fun _ _ hxy => H.adj_sub hxy))

end Erdos74Finite
