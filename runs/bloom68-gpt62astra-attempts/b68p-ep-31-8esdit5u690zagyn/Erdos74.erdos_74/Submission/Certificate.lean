import Submission.Basic

/-! # Finite certificates for removing short odd walks -/

namespace E74

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

private theorem shortEven_of_le {H : SimpleGraph V} {L : ℕ} (hle : H ≤ G)
    (h : shortEven G L) : shortEven H L := by
  intro x p hp
  simpa only [Walk.length_mapLe] using
    h x (p.mapLe hle) (by simpa only [Walk.length_mapLe] using hp)

/-- A deletion set making `U` two-colorable must hit every odd closed walk in `U`. -/
private theorem hits_walk {x : V} (p : G.Walk x x) (hodd : ¬ Even p.length)
    {U : Finset V} (hU : ∀ v ∈ p.support, v ∈ U) {T : Finset (Sym2 V)}
    (hc : ((G.deleteEdges (T : Set (Sym2 V))).induce (U : Set V)).Colorable 2) :
    ∃ e ∈ p.edges, e ∈ T := by
  by_contra! havoid
  let q := p.toDeleteEdges (T : Set (Sym2 V)) havoid
  have hq : ∀ v ∈ q.support, v ∈ (U : Set V) := by
    simpa only [q, Walk.toDeleteEdges, Walk.support_transfer, Finset.mem_coe] using hU
  have hlen : (q.induce _ hq).length = q.length := by
    simpa only [Walk.map_induce] using!
      (Walk.length_map (Embedding.induce (U : Set V)).toHom (q.induce _ hq)).symm
  have heven := two_colorable_iff_forall_loop_even.mp hc _ (q.induce _ hq)
  rw [hlen] at heven
  exact hodd (by simpa only [q, Walk.toDeleteEdges, Walk.length_transfer] using heven)

private theorem delete_erase_eq (G : SimpleGraph V) [DecidableEq (Sym2 V)]
    {T : Finset (Sym2 V)} {e : Sym2 V} (he : e ∈ T) :
    (G.deleteEdges {e}).deleteEdges (T.erase e : Set (Sym2 V)) = G.deleteEdges T := by
  rw [deleteEdges_deleteEdges, Set.singleton_union, ← Finset.coe_insert, Finset.insert_erase he]

/-- A walk contributes at most `L + 1` vertices and has at most `L` branches,
corresponding to the possible first deletions. -/
def certSize (k L : ℕ) : ℕ :=
  match k with
  | 0 => L + 1
  | k + 1 => L + 1 + L * certSize k L

/-- Every deletion set of size at most `k` that bipartizes this certificate
eliminates all short odd walks in the ambient graph. -/
private theorem shortCertificate (G : SimpleGraph V) (k L : ℕ) :
    ∃ U : Finset V, U.card ≤ certSize k L ∧
      ∀ T : Finset (Sym2 V), T.card ≤ k →
        ((G.deleteEdges (T : Set (Sym2 V))).induce (U : Set V)).Colorable 2 →
        shortEven (G.deleteEdges (T : Set (Sym2 V))) L := by
  classical
  by_cases heven : shortEven G L
  · exact ⟨∅, by simp, fun T _ _ ↦ shortEven_of_le (G.deleteEdges_le T) heven⟩
  obtain ⟨x, p, hp, hodd⟩ : ∃ (x : V) (p : G.Walk x x), p.length ≤ L ∧ ¬ Even p.length := by
    simpa only [shortEven, not_forall, exists_prop] using heven
  let S := p.support.toFinset
  have hS : S.card ≤ L + 1 := p.support.toFinset_card_le.trans (by rw [p.length_support]; omega)
  have hmem : ∀ v ∈ p.support, v ∈ S := fun _ hv ↦ List.mem_toFinset.mpr hv
  match k with
  | 0 =>
    refine ⟨S, hS, ?_⟩
    intro T hT hc
    obtain ⟨e, _, he⟩ := hits_walk p hodd hmem hc
    exact False.elim ((Nat.not_lt_of_ge hT) (Finset.card_pos.mpr ⟨e, he⟩))
  | k + 1 =>
    choose W hW hcert using fun e : Sym2 V ↦ shortCertificate (G.deleteEdges {e}) k L
    let E := p.edges.toFinset
    let U := S ∪ E.biUnion W
    have hE : E.card ≤ L := p.edges.toFinset_card_le.trans (by rwa [p.length_edges])
    have hcard : U.card ≤ certSize (k + 1) L := calc
      U.card ≤ S.card + (E.biUnion W).card := Finset.card_union_le _ _
      _ ≤ L + 1 + E.card * certSize k L := Nat.add_le_add hS
        (Finset.card_biUnion_le_card_mul E W _ fun e _ ↦ hW e)
      _ ≤ certSize (k + 1) L := Nat.add_le_add_left (Nat.mul_le_mul_right _ hE) _
    refine ⟨U, hcard, ?_⟩
    intro T hT hc
    have hSU : ∀ v ∈ p.support, v ∈ U := fun v hv ↦ Finset.mem_union_left _ (hmem v hv)
    obtain ⟨e, hep, heT⟩ := hits_walk p hodd hSU hc
    have heE : e ∈ E := List.mem_toFinset.mpr hep
    have hWU : W e ⊆ U := (Finset.subset_biUnion_of_mem W heE).trans Finset.subset_union_right
    have hT' : (T.erase e).card ≤ k := by rw [Finset.card_erase_of_mem heT]; omega
    have hc' : ((G.deleteEdges T).induce (W e : Set V)).Colorable 2 :=
      hc.of_hom ((G.deleteEdges T).induceHomOfLE (Finset.coe_subset.mpr hWU)).toHom
    rw [← delete_erase_eq G heT] at hc' ⊢
    exact hcert e (T.erase e) hT' hc'
termination_by structural k

/-- Local bipartization on uniformly bounded vertex sets gives one ambient
set of deletions which eliminates every odd closed walk of length at most `L`. -/
theorem extractShort {V : Type*} (G : SimpleGraph V) (k L : ℕ)
    (h : ∀ U : Finset V, U.card ≤ certSize k L → localBudget G U k) :
    ∃ T : Finset (Sym2 V), T.card ≤ k ∧ shortEven (G.deleteEdges (T : Set (Sym2 V))) L := by
  obtain ⟨U, hsize, hcert⟩ := shortCertificate G k L
  obtain ⟨T, hT, hc⟩ := h U hsize
  exact ⟨T, hT, hcert T hT hc⟩

end E74
