import Submission.ConstraintKernel
import Submission.SignedPotential

/-! # Bounded finite witnesses for sparse short-cycle parity signatures -/

open SimpleGraph

namespace Erdos74

universe u
variable {V : Type u} {G : SimpleGraph V}

open Classical in
/-- The mod-two edge indicator of a finite signature. -/
noncomputable def edgeIndicator (D : Finset (Sym2 V)) : Sym2 V → ZMod 2 :=
  fun e => if e ∈ D then 1 else 0

lemma cycle_parity_eq_finset_parity [DecidableEq V] (D : Finset (Sym2 V))
    {v : V} {p : G.Walk v v} (hp : p.IsCycle) :
    signedWalkSum (edgeIndicator D) p = ConstraintKernel.parity D p.edges.toFinset := by
  classical
  unfold signedWalkSum ConstraintKernel.parity
  rw [← List.sum_toFinset (edgeIndicator D) hp.isTrail.edges_nodup]
  apply Finset.sum_congr rfl
  intro e he
  by_cases heD : e ∈ D <;> simp [edgeIndicator, heD]

open Classical in
lemma endpoints_card_le_twice (X : Finset (Sym2 V)) :
    (X.biUnion Sym2.toFinset).card ≤ 2 * X.card := by
  classical
  calc
    _ ≤ ∑ e ∈ X, e.toFinset.card := Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ X, 2 := Finset.sum_le_sum (by
      intro e _
      rw [Sym2.card_toFinset]
      split_ifs <;> omega)
    _ = _ := by simp [Nat.mul_comm]

/-- If no signature of fewer than `d` edges realizes the parity of all cycles
of length at most `L`, a bounded finite subgraph requires at least `d` edge
removals to become bipartite. -/
theorem exists_finite_parity_kernel {L d : ℕ}
    (h_no : ∀ D : Finset (Sym2 V), D.card < d →
      ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ p.length ≤ L ∧
        signedWalkSum (edgeIndicator D) p ≠ (p.length : ZMod 2)) :
    ∃ A : G.Subgraph, A.verts.Finite ∧
      A.verts.ncard ≤ 2 * (∑ i ∈ Finset.range d, L ^ (i + 1)) ∧
      ∀ E : Set (Sym2 V), E.Finite → (A.deleteEdges E).coe.IsBipartite → d ≤ E.ncard := by
  classical
  let I := {q : (Σ v : V, G.Walk v v) // q.2.IsCycle ∧ q.2.length ≤ L}
  let supp : I → Finset (Sym2 V) := fun i => i.val.2.edges.toFinset
  let rhs : I → ZMod 2 := fun i => i.val.2.length
  have hrank (i : I) : (supp i).card ≤ L := by
    exact (List.toFinset_card_le _).trans (by simpa using i.property.2)
  have hn : ∀ D : Finset (Sym2 V), D.card < d →
      ∃ i : I, ConstraintKernel.parity D (supp i) ≠ rhs i := by
    intro D hD
    obtain ⟨v, p, hp, hpL, hpar⟩ := h_no D hD
    refine ⟨⟨⟨v, p⟩, hp, hpL⟩, ?_⟩
    exact fun he => hpar ((cycle_parity_eq_finset_parity D hp).trans he)
  obtain ⟨X, hXcard, hX⟩ := ConstraintKernel.exists_parity_ground supp rhs hrank hn
  let Y := X.biUnion Sym2.toFinset
  let A : G.Subgraph := (⊤ : G.Subgraph).induce (↑Y : Set V)
  have hverts : A.verts = (↑Y : Set V) := rfl
  have hAX (e : Sym2 V) (heX : e ∈ X) (heG : e ∈ G.edgeSet) : e ∈ A.edgeSet := by
    induction e using Sym2.ind with
    | h v w =>
      change v ∈ (↑Y : Set V) ∧ w ∈ (↑Y : Set V) ∧ G.Adj v w
      refine ⟨?_, ?_, heG⟩
      · exact Finset.mem_biUnion.mpr ⟨s(v,w), heX, Sym2.mem_toFinset.mpr (by simp)⟩
      · exact Finset.mem_biUnion.mpr ⟨s(v,w), heX, Sym2.mem_toFinset.mpr (by simp)⟩
  refine ⟨A, Y.finite_toSet, ?_, ?_⟩
  · change (↑Y : Set V).ncard ≤ _
    rw [Set.ncard_coe_finset]
    exact (endpoints_card_le_twice X).trans (Nat.mul_le_mul_left 2 hXcard)
  · intro E hE hb
    by_contra hd
    let c : (A.deleteEdges E).coe.Coloring (Fin 2) := hb.some
    let b : V → ZMod 2 := fun v => if hv : v ∈ A.verts then
      (ZMod.finEquiv 2) (c ⟨v, hv⟩) else 0
    let T := X.filter (fun e => e ∈ G.edgeSet ∧ binaryCutSignature b e = 1)
    have hTE : (↑T : Set (Sym2 V)) ⊆ E := by
      intro e heT
      obtain ⟨heX, heG, heone⟩ := Finset.mem_filter.mp heT
      have heA := hAX e heX heG
      induction e using Sym2.ind with
      | h v w =>
        by_contra heE
        have hv : v ∈ A.verts := A.edge_vert heA
        have hw : w ∈ A.verts := A.edge_vert heA.symm
        have hvw : (A.deleteEdges E).coe.Adj ⟨v, hv⟩ ⟨w, hw⟩ := ⟨heA, heE⟩
        have hne := c.valid hvw
        have heq : b v = b w := (binaryCutSignature_eq_one_iff b v w).mp heone
        have hfin : (ZMod.finEquiv 2) (c ⟨v, hv⟩) =
            (ZMod.finEquiv 2) (c ⟨w, hw⟩) := by simpa only [b, dif_pos hv, dif_pos hw] using heq
        exact hne ((ZMod.finEquiv 2).injective hfin)
    have hTcard : T.card < d := by
      have hle : T.card ≤ hE.toFinset.card := Finset.card_le_card (by
        intro e he
        exact hE.mem_toFinset.mpr (hTE he))
      rw [← Set.ncard_eq_toFinset_card E hE] at hle
      omega
    obtain ⟨i, hiX, hiBad⟩ := hX T hTcard
    have hsig : signedWalkSum (edgeIndicator T) i.val.2 =
        signedWalkSum (binaryCutSignature b) i.val.2 := by
      unfold signedWalkSum
      congr 1
      apply List.map_congr_left
      intro e he
      have heX : e ∈ X := hiX (List.mem_toFinset.mpr he)
      have heG : e ∈ G.edgeSet := i.val.2.edges_subset_edgeSet he
      have hz : binaryCutSignature b e = 0 ∨ binaryCutSignature b e = 1 := by
        have : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
        exact this _
      rcases hz with hz | hz <;> simp [edgeIndicator, T, heX, heG, hz]
    apply hiBad
    change ConstraintKernel.parity T i.val.2.edges.toFinset = (i.val.2.length : ZMod 2)
    rw [← cycle_parity_eq_finset_parity T i.property.1, hsig]
    exact signedWalkSum_binaryCutSignature_closed b _ _

end Erdos74

namespace Erdos74

open SimpleGraph
universe u
variable {V : Type u} {G : SimpleGraph V}

/-- Uniform bipartization of the bounded finite witnesses yields one small
signature realizing the parity of every short cycle of the ambient graph. -/
theorem exists_short_parity_signature {L d : ℕ}
    (h_local : ∀ A : G.Subgraph, A.verts.Finite →
      A.verts.ncard ≤ 2 * (∑ i ∈ Finset.range d, L ^ (i + 1)) →
      ∃ E : Set (Sym2 V), E.Finite ∧ (A.deleteEdges E).coe.IsBipartite ∧ E.ncard < d) :
    ∃ D : Finset (Sym2 V), (↑D : Set (Sym2 V)) ⊆ G.edgeSet ∧ D.card < d ∧
      ∀ (v : V) (p : G.Walk v v), p.IsCycle → p.length ≤ L →
        signedWalkSum (edgeIndicator D) p = (p.length : ZMod 2) := by
  classical
  have hex : ∃ D : Finset (Sym2 V), D.card < d ∧
      ∀ (v : V) (p : G.Walk v v), p.IsCycle → p.length ≤ L →
        signedWalkSum (edgeIndicator D) p = (p.length : ZMod 2) := by
    by_contra hn
    push Not at hn
    obtain ⟨A, hAfin, hAc, hAK⟩ := exists_finite_parity_kernel hn
    obtain ⟨E, hEfin, hEbip, hEd⟩ := h_local A hAfin hAc
    exact (not_lt_of_ge (hAK E hEfin hEbip)) hEd
  obtain ⟨D, hDcard, hD⟩ := hex
  let D' := D.filter (fun e => e ∈ G.edgeSet)
  refine ⟨D', ?_, (Finset.card_filter_le _ _).trans_lt hDcard, ?_⟩
  · intro e he
    exact (Finset.mem_filter.mp he).2
  · intro v p hp hpL
    have heq : signedWalkSum (edgeIndicator D') p = signedWalkSum (edgeIndicator D) p := by
      unfold signedWalkSum
      congr 1
      apply List.map_congr_left
      intro e he
      have heG := p.edges_subset_edgeSet he
      simp [edgeIndicator, D', heG]
    exact heq.trans (hD v p hp hpL)

end Erdos74

