import Submission.KST
import Submission.CleanPatch

/-!
# Star base for the tagged subdivision family

The center of a star is a common root. Labeling its leaves by `P × Fin q`
gives each patch its own `q` leaves and its own `q` edges. For `P = Fin s`,
the Kővári–Sós–Turán bound for `K_{1,s*q}` gives the linear upper bound.
-/

open Asymptotics Filter Function SimpleGraph

namespace Erdos571

/-- Transport both vertex and edge labels along an injective graph homomorphism. -/
def CleanPatch.mapCopy {V W P : Type} {G : SimpleGraph V} {H : SimpleGraph W} {a b r : ℕ}
    (T : CleanPatch G P a b r) (f : G.Copy H) : CleanPatch H P a b r where
  root := f.toHom ∘ T.root
  petal := fun p => f.toHom ∘ T.petal p
  petal_inj := by
    intro p p' h
    exact T.petal_inj (funext fun i => f.injective (congrFun h i))
  petal_global := f.injective.comp T.petal_global
  fst := T.fst
  snd := T.snd
  edge := by
    intro z
    simpa only [← Sum.comp_elim, comp_apply] using f.toHom.map_adj (T.edge z)
  edge_inj := by
    intro z z' h
    apply T.edge_inj
    apply Sym2.map.injective f.injective
    simpa only [← Sum.comp_elim, comp_apply, Sym2.map_mk] using h

/-- A star with `q` leaves per patch. The center is in the left summand, and
all petal vertices, not just the ones in a given patch, have different labels. -/
def starPatch {P : Type} {q : ℕ} (hq : 0 < q) :
    CleanPatch (completeBipartiteGraph (Fin 1) (P × Fin q)) P q q 1 where
  root := Sum.inl
  petal := fun p i => Sum.inr (p, i)
  petal_inj := by
    intro p p' h
    exact congrArg Prod.fst (Sum.inr.inj (congrFun h ⟨0, hq⟩))
  petal_global := Sum.inr_injective
  fst := fun _ => Sum.inl 0
  snd := fun z => Sum.inr z.2
  edge := fun _ => Or.inl ⟨rfl, rfl⟩
  edge_inj := by
    intro z z' h
    change s(Sum.inl (0 : Fin 1), Sum.inr z) = s(Sum.inl 0, Sum.inr z') at h
    rcases Sym2.eq_iff.mp h with ⟨_, h⟩ | ⟨h, _⟩
    · exact Sum.inr.inj h
    · cases h

/-- No petal vertex of the star is its common root. -/
theorem starPatch_root_ne_petal {P : Type} {q : ℕ} (hq : 0 < q) (r : Fin 1) (p : P) (i : Fin q) :
    (starPatch (P := P) hq).root r ≠ (starPatch hq).petal p i := Sum.inl_ne_inr

private theorem star_connected (L : Type*) : (completeBipartiteGraph (Fin 1) L).Connected := by
  apply (connected_iff_exists_forall_reachable _).2
  refine ⟨Sum.inl 0, ?_⟩
  rintro (u | v)
  · obtain rfl := Fin.eq_zero u
    exact Reachable.rfl
  · exact Adj.reachable (Or.inl ⟨rfl, rfl⟩)

/-- The product labels can be enumerated as `Fin (s*q)` in the KST upper bound. -/
theorem star_upper (q s : ℕ) :
    (fun n : ℕ => (extremalNumber n (completeBipartiteGraph (Fin 1) (Fin s × Fin q)) : ℝ))
      =O[atTop] (fun n : ℕ => (n : ℝ) ^ (1 : ℝ)) := by
  let e := completeBipartiteGraphCongr (Equiv.refl (Fin 1)) (@finProdFinEquiv s q)
  simpa only [extremalNumber_congr_right e, Nat.cast_one, inv_one,
    show (2 : ℝ) - 1 = 1 by norm_num] using completeBipartite_upper 1 (s * q) (by decide)

/-- Base of the recursive family, on exactly `1+s*q` vertices before the existential packaging. -/
theorem starBase (q s : ℕ) (hq : 0 < q) (hs : 0 < s) :
    ∃ n : ℕ, ∃ H : SimpleGraph (Fin n), Nonempty (CleanPatch H (Fin s) q q 1) ∧
      H.Connected ∧ H.IsBipartite ∧ Nonempty H.edgeSet ∧
      IsBigO atTop (fun n : ℕ => (extremalNumber n H : ℝ)) (fun n : ℕ => (n : ℝ) ^ (1 : ℝ)) := by
  let H := completeBipartiteGraph (Fin 1) (Fin s × Fin q)
  have hc : Fintype.card (Fin 1 ⊕ (Fin s × Fin q)) = 1 + s * q := by simp
  let e := H.overFinIso hc
  let T := (starPatch (P := Fin s) hq).mapCopy e.toCopy
  have hb : H.IsBipartite := by
    simpa [H] using (CompleteBipartiteGraph.bicoloring (Fin 1) (Fin s × Fin q)).colorable
  refine ⟨1 + s * q, H.overFin hc, ⟨T⟩, e.connected_iff.mp (star_connected _),
    Colorable.of_hom e.symm.toHom hb, ?_, ?_⟩
  · exact ⟨⟨_, (H.overFin hc).mem_edgeSet.mpr (T.edge (⟨0, hs⟩, ⟨0, hq⟩))⟩⟩
  · simpa only [← extremalNumber_congr_right e] using star_upper q s

/-- Any proper Boolean coloring of a graph with an edge uses both colors. -/
theorem boolColoring_surjective_of_edge {V : Type*} {G : SimpleGraph V} {χ : V → Bool}
    (hχ : ∀ ⦃v w : V⦄, G.Adj v w → χ v ≠ χ w) (he : Nonempty G.edgeSet) : Surjective χ := by
  obtain ⟨v, w, hvw⟩ := ne_bot_iff_exists_adj.mp (edgeSet_nonempty.mp (Set.nonempty_coe_sort.mp he))
  intro b
  rcases Bool.eq_or_eq_not (χ v) b with h | h
  · exact ⟨v, h⟩
  rcases Bool.eq_or_eq_not (χ w) b with h' | h'
  · exact ⟨w, h'⟩
  · exact (hχ hvw (h.trans h'.symm)).elim

/-- A bipartite graph admits a proper Boolean coloring, surjective if there is an edge.
No finiteness or connectivity assumption is needed. -/
theorem exists_bool_coloring {V : Type*} {G : SimpleGraph V} (hG : G.IsBipartite) :
    ∃ χ : V → Bool, (∀ ⦃v w : V⦄, G.Adj v w → χ v ≠ χ w) ∧ (Nonempty G.edgeSet → Surjective χ) := by
  obtain ⟨c⟩ := hG
  let χ := G.recolorOfEquiv finTwoEquiv c
  have valid : ∀ ⦃v w : V⦄, G.Adj v w → χ v ≠ χ w := fun {_ _} h => χ.valid h
  exact ⟨χ, valid, boolColoring_surjective_of_edge (G := G) valid⟩

end Erdos571
