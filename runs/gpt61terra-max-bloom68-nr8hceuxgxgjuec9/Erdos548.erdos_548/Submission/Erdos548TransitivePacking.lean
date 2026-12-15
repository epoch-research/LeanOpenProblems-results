import Mathlib

/-!
Finite transitive-action packing and its graph application.  If two finite
sets in a transitive G-set have product of cardinalities below the size of
that G-set, a group element moves one away from the other.  Applied to vertex
permutations acting on unordered pairs, this is the elementary first-moment
packing argument for dense graphs.
-/

namespace Erdos548TransitivePacking

variable {Γ X : Type*} [Group Γ] [Fintype Γ] [Fintype X] [MulAction Γ X]
  [MulAction.IsPretransitive Γ X]

/-- Transporters are cosets of a point stabilizer. -/
noncomputable def transporterEquivStabilizer (x y : X) (g₀ : Γ) (hg₀ : g₀ • x = y) :
    {g : Γ // g • x = y} ≃ MulAction.stabilizer Γ x where
  toFun g := ⟨g₀⁻¹ * g.1, by
    apply MulAction.mem_stabilizer_iff.mpr
    rw [← smul_smul, g.2, ← hg₀, inv_smul_smul]⟩
  invFun h := ⟨g₀ * h.1, by
    rw [← smul_smul, MulAction.mem_stabilizer_iff.mp h.2, hg₀]⟩
  left_inv g := by apply Subtype.ext; simp
  right_inv h := by apply Subtype.ext; simp

/-- A basic first-moment packing lemma for any finite transitive group action. -/
theorem exists_translate_avoiding (A B : Finset X)
    (hsize : A.card * B.card < Fintype.card X) :
    ∃ g : Γ, ∀ x ∈ A, g • x ∉ B := by
  classical
  have hXpos : 0 < Fintype.card X := by omega
  let x₀ : X := Classical.choice (Fintype.card_pos_iff.mp hXpos)
  let c := Fintype.card (MulAction.stabilizer Γ x₀)
  have hcpos : 0 < c := Fintype.card_pos
  have horbit (x : X) :
      Fintype.card X * Fintype.card (MulAction.stabilizer Γ x) = Fintype.card Γ := by
    have h := MulAction.card_orbit_mul_card_stabilizer_eq_card_group Γ x
    rw [MulAction.orbit_eq_univ] at h
    simpa using h
  have hstab (x : X) : Fintype.card (MulAction.stabilizer Γ x) = c := by
    apply Nat.eq_of_mul_eq_mul_left hXpos
    exact (horbit x).trans (horbit x₀).symm
  let Bad (x y : X) : Finset Γ := Finset.univ.filter (fun g : Γ => g • x = y)
  have hbad (x y : X) : (Bad x y).card = c := by
    obtain ⟨g₀, hg₀⟩ := MulAction.exists_smul_eq Γ x y
    have h : Fintype.card {g : Γ // g • x = y} = c :=
      (Fintype.card_congr (transporterEquivStabilizer x y g₀ hg₀)).trans (hstab x)
    rw [Fintype.card_subtype] at h
    simpa [Bad] using h
  by_contra hn
  push Not at hn
  let U : Finset Γ := A.biUnion fun x => B.biUnion fun y => Bad x y
  have hcover : (Finset.univ : Finset Γ) ⊆ U := by
    intro g hg
    obtain ⟨x, hx, hgx⟩ := hn g
    apply Finset.mem_biUnion.mpr
    refine ⟨x, hx, ?_⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨g • x, hgx, ?_⟩
    simp [Bad]
  have hbound : U.card ≤ A.card * B.card * c := by
    calc
      U.card ≤ ∑ x ∈ A, (B.biUnion fun y => Bad x y).card := Finset.card_biUnion_le
      _ ≤ ∑ x ∈ A, ∑ y ∈ B, (Bad x y).card := by
        apply Finset.sum_le_sum
        intro x hx
        exact Finset.card_biUnion_le
      _ = A.card * B.card * c := by
        simp [hbad, Finset.sum_const, Nat.mul_assoc]
  have hGle : Fintype.card Γ ≤ A.card * B.card * c := by
    have h := Finset.card_le_card hcover
    simpa using h.trans hbound
  have hG : Fintype.card Γ = Fintype.card X * c := (horbit x₀).symm
  have hlt := Nat.mul_lt_mul_of_pos_right hsize hcpos
  omega

open SimpleGraph
open scoped Pointwise

section GraphPacking

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Represent a graph edge by its underlying two-element vertex set. -/
def edgePairEmbedding (G : SimpleGraph V) [DecidableRel G.Adj] :
    ↥G.edgeFinset ↪ ↥(Set.powersetCard V 2) where
  toFun e := ⟨e.1.toFinset, SimpleGraph.card_toFinset_mem_edgeFinset e⟩
  inj' := by
    intro e f h
    apply Subtype.ext
    apply Sym2.ext
    intro x
    have hs : e.1.toFinset = f.1.toFinset := congrArg Subtype.val h
    rw [← Sym2.mem_toFinset, ← Sym2.mem_toFinset, hs]

/-- The finite family of two-vertex sets corresponding to graph edges. -/
def edgeFamily (G : SimpleGraph V) [DecidableRel G.Adj] : Finset ↥(Set.powersetCard V 2) :=
  G.edgeFinset.attach.map (edgePairEmbedding G)

theorem edgeFamily_card (G : SimpleGraph V) [DecidableRel G.Adj] :
    (edgeFamily G).card = G.edgeFinset.card := by
  simp [edgeFamily]

theorem edgePairEmbedding_mem (G : SimpleGraph V) [DecidableRel G.Adj]
    (e : ↥G.edgeFinset) : edgePairEmbedding G e ∈ edgeFamily G := by
  exact Finset.mem_map.mpr ⟨e, Finset.mem_attach _ _, rfl⟩

/-- Permuting an unordered edge permutes its underlying two-element set. -/
theorem sym2_toFinset_perm (p : Equiv.Perm V) (e : Sym2 V) :
    (Sym2.map p e).toFinset = p • e.toFinset := by
  induction e using Sym2.ind with
  | _ x y =>
    simp [Sym2.toFinset_mk_eq, Finset.smul_finset_def, Equiv.Perm.smul_def]

theorem edgePairEmbedding_perm (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (p : Equiv.Perm V) (e : ↥G.edgeFinset) (f : ↥H.edgeFinset)
    (heq : Sym2.map p e.1 = f.1) :
    p • edgePairEmbedding G e = edgePairEmbedding H f := by
  apply Subtype.ext
  rw [Set.powersetCard.coe_smul]
  change p • e.1.toFinset = f.1.toFinset
  rw [← sym2_toFinset_perm, heq]

/-- General graph packing: if the number of target edges times the number
    of missing host edges is less than the number of vertex pairs, then a
    permutation embeds the target graph in the host.  No tree assumption is
    needed. -/
theorem graph_packing_by_edge_product (T G : SimpleGraph V)
    [DecidableRel T.Adj] [DecidableRel G.Adj]
    (hsize : T.edgeFinset.card * Gᶜ.edgeFinset.card < (Fintype.card V).choose 2) :
    T.IsContained G := by
  classical
  let X := ↥(Set.powersetCard V 2)
  haveI : MulAction.IsPretransitive (Equiv.Perm V) X := Set.powersetCard.isPretransitive
  have hX : Fintype.card X = (Fintype.card V).choose 2 := by
    have h := Set.powersetCard.card V 2
    simp only [Nat.card_eq_fintype_card] at h
    exact h
  have hsmall : (edgeFamily T).card * (edgeFamily Gᶜ).card < Fintype.card X := by
    simpa [edgeFamily_card, hX] using hsize
  obtain ⟨p, hp⟩ := exists_translate_avoiding (Γ := Equiv.Perm V)
    (edgeFamily T) (edgeFamily Gᶜ) hsmall
  refine ⟨⟨⟨p, ?_⟩, p.injective⟩⟩
  intro x y hxy
  by_contra hnot
  have hcomp : Gᶜ.Adj (p x) (p y) :=
    (SimpleGraph.compl_adj G _ _).mpr ⟨p.injective.ne hxy.ne, hnot⟩
  let e : ↥T.edgeFinset := ⟨s(x, y), by simpa using hxy⟩
  let f : ↥Gᶜ.edgeFinset := ⟨s(p x, p y), by simpa using hcomp⟩
  have hmap : p • edgePairEmbedding T e = edgePairEmbedding Gᶜ f := by
    apply edgePairEmbedding_perm T Gᶜ p e f
    rfl
  have hbad : p • edgePairEmbedding T e ∈ edgeFamily Gᶜ := by
    rw [hmap]
    exact edgePairEmbedding_mem Gᶜ f
  exact (hp (edgePairEmbedding T e) (edgePairEmbedding_mem T e)) hbad

/-- The same packing theorem for targets with at most n vertices, by padding
    them with isolated vertices. -/
theorem graph_packing_of_smaller_order (a n : ℕ) (ha : a ≤ n)
    (T : SimpleGraph (Fin a)) (G : SimpleGraph (Fin n))
    (hsize : T.edgeSet.ncard * Gᶜ.edgeSet.ncard < n.choose 2) : T.IsContained G := by
  classical
  let e : Fin a ↪ Fin n := Fin.castLEEmb ha
  let P : SimpleGraph (Fin n) := T.map e
  have hpad : P.edgeSet.ncard = T.edgeSet.ncard := by
    have h := congrArg Finset.card (edgeFinset_map e T)
    simp only [Finset.card_map, edgeFinset_card, Set.fintypeCard_eq_ncard] at h
    exact h
  have hsize' : P.edgeFinset.card * Gᶜ.edgeFinset.card < (Fintype.card (Fin n)).choose 2 := by
    rw [edgeFinset_card, edgeFinset_card, Set.fintypeCard_eq_ncard,
      Set.fintypeCard_eq_ncard, hpad, Fintype.card_fin]
    exact hsize
  have hcontain : P.IsContained G := graph_packing_by_edge_product P G hsize'
  exact SimpleGraph.IsContained.trans ⟨(SimpleGraph.Embedding.map e T).toCopy⟩ hcontain

/-- The edges and nonedges partition the edges of the complete graph. -/
theorem edge_and_complement_card (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.edgeFinset.card + Gᶜ.edgeFinset.card = (Fintype.card V).choose 2 := by
  classical
  have hd : Disjoint G.edgeFinset Gᶜ.edgeFinset :=
    SimpleGraph.disjoint_edgeFinset.mpr disjoint_compl_right
  have hu : G.edgeFinset ∪ Gᶜ.edgeFinset = (⊤ : SimpleGraph V).edgeFinset := by
    apply Finset.coe_injective
    rw [Finset.coe_union]
    simp only [SimpleGraph.coe_edgeFinset, ← SimpleGraph.edgeSet_sup, sup_compl_eq_top]
  have hc := Finset.card_union_of_disjoint hd
  rw [hu, SimpleGraph.card_edgeFinset_top_eq_card_choose_two] at hc
  exact hc.symm

/-- On exactly k+1 host vertices, the strict Erdős--Sós edge hypothesis
    embeds every graph with k edges, not just trees. -/
theorem spanning_k_edge_graph_strict (k : ℕ)
    (G T : SimpleGraph (Fin (k + 1))) [DecidableRel G.Adj] [DecidableRel T.Adj]
    (hT : T.edgeFinset.card = k)
    (hG : ((k : ℚ) - 1) / 2 * (k + 1) < (G.edgeSet.ncard : ℚ)) :
    T.IsContained G := by
  classical
  by_cases hk0 : k = 0
  · subst k
    change SimpleGraph (Fin 1) at T G
    have hbot : T = ⊥ := Subsingleton.elim _ _
    rw [hbot, bot_isContained_iff_card_le]
  · have hk : 0 < k := by omega
    have hsum : G.edgeFinset.card + Gᶜ.edgeFinset.card = (k + 1).choose 2 := by
      simpa using edge_and_complement_card G
    have heven : (k * (k + 1)) % 2 = 0 := Nat.even_iff.mp (Nat.even_mul_succ_self k)
    have hchoose : 2 * (k + 1).choose 2 = k * (k + 1) := by
      have hsub : k + 1 - 1 = k := by omega
      have hc : (k + 1).choose 2 = k * (k + 1) / 2 := by
        rw [Nat.choose_two_right, hsub, Nat.mul_comm (k + 1) k]
      rw [hc]
      omega
    have hsum2 : 2 * (G.edgeFinset.card + Gᶜ.edgeFinset.card) = k * (k + 1) := by
      rw [hsum, hchoose]
    have hGc : G.edgeFinset.card = G.edgeSet.ncard := by
      rw [edgeFinset_card, Set.fintypeCard_eq_ncard]
    have hsumQ : (2 : ℚ) * ((G.edgeFinset.card : ℚ) + Gᶜ.edgeFinset.card) =
        (k : ℚ) * ((k : ℚ) + 1) := by exact_mod_cast hsum2
    have hdense : ((k : ℚ) - 1) * ((k : ℚ) + 1) <
        2 * (G.edgeFinset.card : ℚ) := by
      rw [hGc]
      linarith
    have hcompQ : (2 : ℚ) * (Gᶜ.edgeFinset.card : ℚ) < (k : ℚ) + 1 := by
      nlinarith
    have hcomp : 2 * Gᶜ.edgeFinset.card < k + 1 := by exact_mod_cast hcompQ
    have hmul := Nat.mul_lt_mul_of_pos_left hcomp hk
    have hdouble : 2 * (k * Gᶜ.edgeFinset.card) < 2 * (k + 1).choose 2 := by
      calc
        2 * (k * Gᶜ.edgeFinset.card) = k * (2 * Gᶜ.edgeFinset.card) := by ring
        _ < k * (k + 1) := hmul
        _ = 2 * (k + 1).choose 2 := hchoose.symm
    apply graph_packing_by_edge_product T G
    rw [hT]
    simpa using (show k * Gᶜ.edgeFinset.card < (k + 1).choose 2 by omega)

/-- The spanning-tree case of the unrestricted strict conjecture. -/
theorem spanning_tree_strict (k : ℕ)
    (G T : SimpleGraph (Fin (k + 1))) [DecidableRel G.Adj] [DecidableRel T.Adj]
    (hT : T.IsTree)
    (hG : ((k : ℚ) - 1) / 2 * (k + 1) < (G.edgeSet.ncard : ℚ)) :
    T.IsContained G := by
  have hedges := hT.card_edgeFinset
  have hcard : T.edgeFinset.card = k := by simpa using hedges
  exact spanning_k_edge_graph_strict k G T hcard hG

end GraphPacking

#print axioms transporterEquivStabilizer
#print axioms exists_translate_avoiding
#print axioms graph_packing_by_edge_product
#print axioms graph_packing_of_smaller_order
#print axioms edge_and_complement_card
#print axioms spanning_k_edge_graph_strict
#print axioms spanning_tree_strict

end Erdos548TransitivePacking
