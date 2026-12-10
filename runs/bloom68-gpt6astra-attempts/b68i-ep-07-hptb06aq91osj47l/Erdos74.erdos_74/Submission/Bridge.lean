import Submission.Basic

/-!
# Bridges for finite witnesses

Edge deletions bound the ordered monochromatic-edge minimum, witnesses transfer along
injective graph homomorphisms, and coloring compactness extends finite witness results
to arbitrary graphs. No conjectural statements are used.
-/

namespace E74

open SimpleGraph

universe u v
variable {V : Type u} {W : Type v}

/-- Deleting `E` to make a finite subgraph bipartite costs at most two ordered
monochromatic edges for each member of `E`. The set `E` may contain nonedges. -/
theorem beta_le_twice_deletion {G : SimpleGraph V} (A : G.Subgraph)
    (hA : A.verts.Finite) (E : Set (Sym2 V)) (hE : E.Finite)
    (hb : (A.deleteEdges E).coe.IsBipartite) : beta A.coe ≤ 2 * E.ncard := by
  classical
  let := hA.fintype
  obtain ⟨c⟩ := hb
  let p : A.verts → Bool := fun x => finTwoEquiv (c x)
  have hmem (e : A.verts × A.verts) (he : e ∈ defects A.coe p) :
      s(e.1.val, e.2.val) ∈ E := by
    by_contra hn
    exact c.valid ⟨he.1, hn⟩ (finTwoEquiv.injective he.2)
  choose r hr using (Sym2.mk_surjective (α := V))
  let F : A.verts × A.verts → V × V := fun e => (e.1.val, e.2.val)
  have hF : Function.Injective F := by
    intro a b hab
    exact Prod.ext (Subtype.ext (congrArg Prod.fst hab))
      (Subtype.ext (congrArg Prod.snd hab))
  calc
    beta A.coe ≤ cost A.coe p := beta_le_cost _ _
    _ = (F '' defects A.coe p).ncard :=
      ((Set.ncard_image_iff (Set.toFinite _)).mpr hF.injOn).symm
    _ ≤ (r '' E ∪ (Prod.swap ∘ r) '' E).ncard := by
      apply Set.ncard_le_ncard _ ((hE.image r).union (hE.image (Prod.swap ∘ r)))
      rintro _ ⟨e, he, rfl⟩
      have hrep : s((F e).1, (F e).2) =
          s((r s(e.1.val, e.2.val)).1, (r s(e.1.val, e.2.val)).2) :=
        (hr _).symm
      rcases Sym2.mk_eq_mk_iff.mp hrep with h | h
      · exact Or.inl ⟨s(e.1.val, e.2.val), hmem e he, h.symm⟩
      · exact Or.inr ⟨s(e.1.val, e.2.val), hmem e he, h.symm⟩
    _ ≤ (r '' E).ncard + ((Prod.swap ∘ r) '' E).ncard := Set.ncard_union_le _ _
    _ ≤ E.ncard + E.ncard :=
      Nat.add_le_add (Set.ncard_image_le hE) (Set.ncard_image_le hE)
    _ = 2 * E.ncard := (two_mul _).symm

/-- The deletion bound for the induced graph on a finite set of ambient vertices. -/
theorem beta_le_twice_induced_deletion {G : SimpleGraph V} (S : Finset V)
    (E : Set (Sym2 V)) (hE : E.Finite)
    (hb : (((⊤ : G.Subgraph).induce (S : Set V)).deleteEdges E).coe.IsBipartite) :
    beta (G.induce (S : Set V)) ≤ 2 * E.ncard := by
  rw [SimpleGraph.induce_eq_coe_induce_top]
  exact beta_le_twice_deletion _ S.finite_toSet E hE hb

/-- A witness transfers along any injective adjacency-preserving map, without
finiteness assumptions on either ambient vertex type. -/
theorem Witness.map {G : SimpleGraph V} {H : SimpleGraph W} {k N : ℕ}
    (h : Witness G k N) (f : V → W) (hf : Function.Injective f)
    (hGH : ∀ ⦃x y⦄, G.Adj x y → H.Adj (f x) (f y)) : Witness H k N := by
  classical
  obtain ⟨S, hS, hk⟩ := h
  let T : Finset W := S.image f
  let : Finite (T : Set W) := T.finite_toSet.to_subtype
  let g : ↥(S : Set V) → ↥(T : Set W) := fun x =>
    ⟨f x.val, Finset.mem_image.mpr ⟨x.val, x.property, rfl⟩⟩
  have hg : Function.Injective g := by
    intro x y hxy
    exact Subtype.ext (hf (congrArg (fun z : (T : Set W) => z.val) hxy))
  refine ⟨T, Finset.card_image_le.trans hS, hk.trans ?_⟩
  exact beta_map_le _ _ g hg (fun {_ _} hxy => hGH hxy)

/-- A witness schedule valid for every finite non-3-colorable graph is valid for
all non-3-colorable graphs, by compactness of coloring by `Fin 3`. -/
theorem global_witness (N : ℕ → ℕ)
    (hfinite : ∀ {W : Type u} [Finite W] (H : SimpleGraph W),
      ¬ H.Colorable 3 → ∃ k, 0 < k ∧ Witness H k (N k))
    (G : SimpleGraph V) (hG : ¬ G.Colorable 3) :
    ∃ k, 0 < k ∧ Witness G k (N k) := by
  classical
  have hsub : ∃ A : G.Subgraph, A.verts.Finite ∧ ¬ A.coe.Colorable 3 := by
    by_contra! h
    exact hG (SimpleGraph.nonempty_hom_of_forall_finite_subgraph_hom
      (fun A hA => (h A hA).some))
  obtain ⟨A, hA, hnon⟩ := hsub
  let : Finite A.verts := hA.to_subtype
  obtain ⟨k, hk, hw⟩ := hfinite A.coe hnon
  exact ⟨k, hk, hw.map Subtype.val Subtype.val_injective (fun {_ _} hxy => A.adj_sub hxy)⟩

end E74
