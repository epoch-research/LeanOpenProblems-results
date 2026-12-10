import Submission.Basic

/-!
# Finite cut bounds

Basic properties of `Cuts`, restriction along injective graph homomorphisms, and
transport across graph isomorphisms. All finiteness assumptions are `Finite`, so
restriction to subtypes does not require choosing any `Fintype` instances.
-/

namespace Erdos74Finite

open SimpleGraph

universe u v

variable {V : Type u} {W : Type v}

section Finite

variable [Finite V]

@[simp] lemma mem_badEdges_iff (G : SimpleGraph V) (c : V → Bool) (e : Sym2 V) :
    e ∈ badEdges G c ↔ e ∈ G.edgeSet ∧ (e.map c).IsDiag := by
  classical
  simp [badEdges]

@[simp] lemma mem_badEdges (G : SimpleGraph V) (c : V → Bool) (u v : V) :
    s(u, v) ∈ badEdges G c ↔ G.Adj u v ∧ c u = c v := by
  classical
  simp [badEdges]

lemma cuts_zero_iff (G : SimpleGraph V) : Cuts G 0 ↔ G.IsBipartite := by
  classical
  constructor
  · rintro ⟨c, hc⟩
    have hz : badEdges G c = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hc)
    have color : G.Coloring Bool := Coloring.mk c (by
      intro u v huv heq
      have hh := (mem_badEdges G c u v).mpr ⟨huv, heq⟩
      simp [hz] at hh)
    simpa using color.colorable
  · intro h
    let c : G.Coloring Bool := h.toColoring (by simp)
    refine ⟨c, ?_⟩
    have hz : badEdges G c = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro e he
      induction e using Sym2.ind with
      | h u v =>
        obtain ⟨huv, hc⟩ := (mem_badEdges G c u v).mp he
        exact c.valid huv hc
    simp [hz]

lemma cuts_mono {G : SimpleGraph V} {k l : ℕ} (h : Cuts G k) (hle : k ≤ l) :
    Cuts G l := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, hc.trans hle⟩

lemma cuts_delete_lift (G : SimpleGraph V) (D : Finset (Sym2 V)) (k : ℕ) :
    Cuts (G.deleteEdges D) k → Cuts G (k + D.card) := by
  classical
  rintro ⟨c, hc⟩
  refine ⟨c, ?_⟩
  have hsub : badEdges G c ⊆ badEdges (G.deleteEdges D) c ∪ D := by
    intro e he
    by_cases hD : e ∈ D
    · exact Finset.mem_union_right _ hD
    · apply Finset.mem_union_left
      induction e using Sym2.ind with
      | h u v =>
        obtain ⟨huv, hcv⟩ := (mem_badEdges G c u v).mp he
        exact (mem_badEdges (G.deleteEdges D) c u v).mpr
          ⟨SimpleGraph.deleteEdges_adj.mpr ⟨huv, hD⟩, hcv⟩
  exact (Finset.card_le_card hsub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_right hc _))

/-- An injective graph homomorphism does not increase the cost of a pulled-back cut. -/
lemma badEdges_card_comp_le [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (f : H →g G) (hf : Function.Injective f) (c : V → Bool) :
    (badEdges H (c ∘ f)).card ≤ (badEdges G c).card := by
  classical
  calc
    (badEdges H (c ∘ f)).card =
        ((badEdges H (c ∘ f)).image (Sym2.map f)).card :=
      (Finset.card_image_of_injective _ (Sym2.map.injective hf)).symm
    _ ≤ (badEdges G c).card := Finset.card_le_card (by
      intro e he_image
      obtain ⟨e, he_bad, rfl⟩ := Finset.mem_image.mp he_image
      induction e using Sym2.ind with
      | h u v =>
        obtain ⟨huv, hcv⟩ := (mem_badEdges H (c ∘ f) u v).mp he_bad
        exact (mem_badEdges G c (f u) (f v)).mpr ⟨f.map_adj huv, hcv⟩)

lemma cuts_of_injective_hom [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    {k : ℕ} (f : H →g G) (hf : Function.Injective f) (h : Cuts G k) : Cuts H k := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c ∘ f, (badEdges_card_comp_le f hf c).trans hc⟩

/-- Cut bounds pass to graphs obtained by removing edges. -/
lemma cuts_of_le {G H : SimpleGraph V} {k : ℕ} (hHG : H ≤ G) (h : Cuts G k) :
    Cuts H k :=
  cuts_of_injective_hom (Hom.ofLE hHG) Function.injective_id h

lemma cuts_induce {G : SimpleGraph V} {k : ℕ} (h : Cuts G k) (S : Set V) :
    Cuts (G.induce S) k :=
  cuts_of_injective_hom (SimpleGraph.Embedding.induce S).toHom Subtype.val_injective h

/-- Cut bounds are invariant under graph isomorphisms. -/
lemma cuts_congr [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (k : ℕ) : Cuts G k ↔ Cuts H k :=
  ⟨cuts_of_injective_hom f.symm.toHom f.symm.injective,
    cuts_of_injective_hom f.toHom f.injective⟩

end Finite

/- ## Nested finite restrictions -/

/-- A finite subset of a subtype, regarded as a finite subset of the ambient type. -/
def flattenFinset {S : Set V} (T : Finset S) : Finset V :=
  T.map (Function.Embedding.subtype _)

@[simp] lemma card_flattenFinset {S : Set V} (T : Finset S) :
    (flattenFinset T).card = T.card := Finset.card_map _

lemma flattenFinset_subset {S : Set V} (T : Finset S) :
    (↑(flattenFinset T) : Set V) ⊆ S := by
  intro v hv
  obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp hv
  exact w.property

/-- Flattening a nested finite restriction preserves its induced graph. -/
noncomputable def induceFlattenFinsetIso (G : SimpleGraph V) (S : Set V) (T : Finset S) :
    (G.induce S).induce (↑T : Set S) ≃g G.induce (↑(flattenFinset T) : Set V) where
  toEquiv := Finset.equivMap (Function.Embedding.subtype _) T
  map_rel_iff' := by intro a b; rfl

lemma cuts_induce_flattenFinset (G : SimpleGraph V) (S : Set V) (T : Finset S) (k : ℕ) :
    Cuts ((G.induce S).induce (↑T : Set S)) k ↔
      Cuts (G.induce (↑(flattenFinset T) : Set V)) k :=
  cuts_congr (induceFlattenFinsetIso G S T) k

/- ## Finite edge certificates

The ambient type need not be finite: only the vertex set on which the graph is
induced is finite. A coloring of that set extends to the ambient graph by giving
all other vertices the color `false`.
-/

/-- A finite edge certificate remains a lower bound on any finite induced graph
containing all its endpoints. -/
lemma edge_certificate_le_badEdges (G : SimpleGraph V) (F : Finset (Sym2 V))
    (T : Finset V) {k : ℕ}
    (hF : (↑F : Set (Sym2 V)) ⊆ G.edgeSet)
    (hT : ∀ e ∈ F, ∀ v ∈ e, v ∈ T)
    (hcost : ∀ c : V → Bool, k ≤ (F.filter fun e => (e.map c).IsDiag).card)
    (c : (↑T : Set V) → Bool) :
    k ≤ (badEdges (G.induce (↑T : Set V)) c).card := by
  classical
  let d : V → Bool := fun v => if hv : v ∈ T then c ⟨v, hv⟩ else false
  have hsub : F.filter (fun e => (e.map d).IsDiag) ⊆
      (badEdges (G.induce (↑T : Set V)) c).image
        (Sym2.map (Subtype.val : (↑T : Set V) → V)) := by
    intro e he
    obtain ⟨heF, hec⟩ := Finset.mem_filter.mp he
    induction e using Sym2.ind with
    | h u v =>
      have hu : u ∈ T := hT _ heF u (Sym2.mem_mk_left u v)
      have hv : v ∈ T := hT _ heF v (Sym2.mem_mk_right u v)
      refine Finset.mem_image.mpr
        ⟨s((⟨u, hu⟩ : (↑T : Set V)), (⟨v, hv⟩ : (↑T : Set V))), ?_, rfl⟩
      apply (mem_badEdges (G.induce (↑T : Set V)) c _ _).mpr
      refine ⟨hF heF, ?_⟩
      simpa [d, hu, hv] using hec
  calc
    k ≤ (F.filter fun e => (e.map d).IsDiag).card := hcost d
    _ ≤ ((badEdges (G.induce (↑T : Set V)) c).image
        (Sym2.map (Subtype.val : (↑T : Set V) → V))).card := Finset.card_le_card hsub
    _ = (badEdges (G.induce (↑T : Set V)) c).card :=
      Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)

/-- A positive certificate forbids a cut of cost at most `k - 1` on any finite
vertex set containing all certificate endpoints. -/
lemma not_cuts_induce_of_edge_certificate (G : SimpleGraph V) (F : Finset (Sym2 V))
    (T : Finset V) {k : ℕ}
    (hF : (↑F : Set (Sym2 V)) ⊆ G.edgeSet)
    (hT : ∀ e ∈ F, ∀ v ∈ e, v ∈ T)
    (hcost : ∀ c : V → Bool, k ≤ (F.filter fun e => (e.map c).IsDiag).card)
    (hk : 1 ≤ k) : ¬Cuts (G.induce (↑T : Set V)) (k - 1) := by
  rintro ⟨c, hc⟩
  have hle := (edge_certificate_le_badEdges G F T hF hT hcost c).trans hc
  omega

/-- Extract a finite induced obstruction using exactly the endpoints of a finite
edge certificate. No finiteness assumption is required on the ambient graph. -/
lemma not_cuts_induce_endpoints [DecidableEq V] (G : SimpleGraph V)
    (F : Finset (Sym2 V)) {k : ℕ}
    (hF : (↑F : Set (Sym2 V)) ⊆ G.edgeSet)
    (hcost : ∀ c : V → Bool, k ≤ (F.filter fun e => (e.map c).IsDiag).card)
    (hk : 1 ≤ k) :
    ¬Cuts (G.induce (↑(F.biUnion Sym2.toFinset) : Set V)) (k - 1) := by
  apply not_cuts_induce_of_edge_certificate G F _ hF ?_ hcost hk
  intro e he v hv
  exact Finset.mem_biUnion.mpr ⟨e, he, Sym2.mem_toFinset.mpr hv⟩

/-- The finite obstruction uses at most two vertices per certificate edge. -/
lemma card_edge_endpoints_le [DecidableEq V] (F : Finset (Sym2 V)) :
    (F.biUnion Sym2.toFinset).card ≤ 2 * F.card := by
  have h := Finset.card_biUnion_le_card_mul F Sym2.toFinset 2 (by
    intro e _
    rw [Sym2.card_toFinset]
    split_ifs <;> omega)
  simpa [Nat.mul_comm] using h

end Erdos74Finite
