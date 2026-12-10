import FormalConjecturesUtil

/-!
# Transversals for short odd walks

At scale `i` the edge budget is `i`, and the walk length cutoff is `r i`.
Failure of a global transversal of size at most `i` would already be witnessed
on at most `N i` vertices, by branching on the edges of a walk that still
needs to be hit. We choose `slow` so that the local budget on that many
vertices is at most `i`.
-/

open Filter SimpleGraph

namespace Erdos74Bounds

/-- Cutoff for odd walk length. -/
def r (i : ℕ) := 8 * (i + 2)^3
/-- Upper bound on the number of vertices of a branching certificate. -/
def N (i : ℕ) := (r i + 1)^(i+1)

private theorem Nmono : Monotone N := by
  intro i j hij
  exact (Nat.pow_le_pow_left (by dsimp [r]; gcongr) (i+1)).trans <|
    Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)

private theorem exists_index (n : ℕ) : ∃ i, 1 ≤ i ∧ n ≤ N i := by
  refine ⟨n+1, by omega, ?_⟩
  calc n ≤ (r (n+1) + 1)^1 := by simp [r]; ring_nf; omega
       _ ≤ N (n+1) := Nat.pow_le_pow_right (by omega) (by omega)

/-- A strictly positive witness against Erdős 74. -/
noncomputable def slow (n : ℕ) := Nat.find (exists_index n)

theorem slow_le {n i : ℕ} (hi : 1 ≤ i) (h : n ≤ N i) : slow n ≤ i :=
  Nat.find_min' (exists_index n) ⟨hi, h⟩

theorem slow_tendsto : Tendsto slow atTop atTop := by
  refine tendsto_atTop_atTop.2 fun b => ⟨N b + 1, ?_⟩
  intro n hn
  have h : n ≤ N (slow n) := (Nat.find_spec (exists_index n)).2
  by_contra! h'
  exact (by omega : ¬ n ≤ N b) (h.trans (Nmono h'.le))

/-- An index `a` describes a walk, and `e a` is its set of edges. If no set of `k` edges
hits all walks, a bounded finite collection witnesses this fact. This proof works with any
family of finite sets (not necessarily graph walks). -/
theorem smallHittingCertificate {I E : Type*} [DecidableEq I] [DecidableEq E]
    (P : I → Prop) (e : I → Finset E) (r : ℕ) (hr : ∀ a, P a → (e a).card ≤ r)
    (k : ℕ) (hn : ∀ F : Finset E, F.card ≤ k → ∃ a, P a ∧ Disjoint F (e a)) :
    ∃ A : Finset I, A.card ≤ (r+1)^k ∧ (∀ a ∈ A, P a) ∧
      ∀ F : Finset E, F.card ≤ k → ∃ a ∈ A, Disjoint F (e a) := by
  classical
  induction k generalizing P with
  | zero =>
    obtain ⟨a, ha, _⟩ := hn ∅ (by simp)
    refine ⟨{a}, by simp, by simpa, ?_⟩
    intro F h
    have : F = ∅ := Finset.card_eq_zero.mp (by omega)
    exact ⟨a, by simp, by simp [this]⟩
  | succ k ih =>
    obtain ⟨a, ha, _⟩ := hn ∅ (by simp)
    have branch (x : E) : ∃ A : Finset I, A.card ≤ (r+1)^k ∧
        (∀ a ∈ A, P a ∧ x ∉ e a) ∧ ∀ F : Finset E, F.card ≤ k → ∃ a ∈ A, Disjoint F (e a) := by
      apply ih (fun a => P a ∧ x ∉ e a) (fun a h => hr a h.1)
      intro F hF
      obtain ⟨b, hb, hd⟩ := hn (insert x F) (le_trans (Finset.card_insert_le ..) (by omega))
      have hh := Finset.disjoint_insert_left.mp hd
      exact ⟨b, ⟨hb, hh.1⟩, hh.2⟩
    choose A hcard hP hsp using branch
    refine ⟨insert a ((e a).biUnion A), ?_, ?_, ?_⟩
    · have hb : ((e a).biUnion A).card ≤ (e a).card * (r+1)^k :=
        Finset.card_biUnion_le.trans <| by
          simpa using Finset.sum_le_card_nsmul (e a) (fun x => (A x).card) ((r+1)^k) (fun x _ => hcard x)
      have ha' := hr a ha
      have h1 := Finset.card_insert_le a ((e a).biUnion A)
      rw [pow_succ]
      have hpos : 0 < (r+1)^k := pow_pos (by omega) _
      nlinarith [Nat.mul_le_mul_right ((r+1)^k) ha']
    · intro b hb
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact ha
      · obtain ⟨x, _, hx⟩ := Finset.mem_biUnion.mp hb
        exact (hP x b hx).1
    · intro F hF
      by_cases hd : Disjoint F (e a)
      · exact ⟨a, Finset.mem_insert_self .., hd⟩
      obtain ⟨x, hxF, hxe⟩ := Finset.not_disjoint_iff.mp hd
      have hf' : (F.erase x).card ≤ k := by rw [Finset.card_erase_of_mem hxF]; omega
      obtain ⟨b, hb, hsep⟩ := hsp x (F.erase x) hf'
      refine ⟨b, Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨x, hxe, hb⟩), ?_⟩
      rw [← Finset.insert_erase hxF]
      exact Finset.disjoint_insert_left.mpr ⟨(hP x b hb).2, hsep⟩


universe u
variable {V : Type u} {G : SimpleGraph V}

/-- On every finite subgraph one can delete at most `f n` edges to obtain a
bipartite graph, where `n` is the vertex count of the subgraph. -/
def LocalDeletion (G : SimpleGraph V) (f : ℕ → ℕ) : Prop :=
  ∀ (A : G.Subgraph), A.verts.Finite →
    ∃ E : Set (Sym2 V), E.Finite ∧ E ⊆ A.edgeSet ∧ E.ncard ≤ f A.verts.ncard ∧
      (A.deleteEdges E).coe.IsBipartite

/-- All closed walks up to a length bound are even. -/
def ShortEven (G : SimpleGraph V) (b : ℕ) : Prop :=
  ∀ (v : V) (p : G.Walk v v), p.length ≤ b → Even p.length

private lemma good_of_disj (S : Finset V) (D : Set (Sym2 V))
    (hc : ((((⊤ : G.Subgraph).induce (S : Set V)).deleteEdges D).coe).IsBipartite)
    {v : V} (p : G.Walk v v) (hs : ∀ x ∈ p.support, x ∈ S) (hd : ∀ e ∈ p.edges, e ∉ D) :
    Even p.length := by
  let H := G.deleteEdges D
  let A := ((⊤ : G.Subgraph).induce (S : Set V)).deleteEdges D
  let φ : H.induce (S : Set V) →g A.coe := {
    toFun := fun x => x
    map_rel' := fun {x y} hh => ⟨⟨x.property,y.property,(deleteEdges_adj.mp hh).1⟩,
                                   (deleteEdges_adj.mp hh).2⟩ }
  have hc' : (H.induce (S : Set V)).Colorable 2 := hc.of_hom φ
  let q := p.toDeleteEdges D hd
  have hsq : ∀ x ∈ q.support, x ∈ (S : Set V) := by simpa [q, Walk.toDeleteEdges] using hs
  have ev := two_colorable_iff_forall_loop_even.mp hc' _ (q.induce (S : Set V) hsq)
  have heq := congrArg Walk.length (Walk.map_induce (s := (S : Set V)) q hsq)
  rw [Walk.length_map] at heq
  rw [heq] at ev
  simpa [q, Walk.toDeleteEdges] using ev

/-- At scale `r i`, at most `i` globally chosen edges kill every short odd walk. -/
theorem shortEven_exists (hg : LocalDeletion G slow)
    (i : ℕ) (hi : 1 ≤ i) :
    ∃ F : Finset (Sym2 V), F.card ≤ i ∧ ShortEven (G.deleteEdges F) (r i) := by
  classical
  by_contra! hn
  let I := (v : V) × G.Walk v v
  let P (a : I) : Prop := a.2.length ≤ r i ∧ ¬Even a.2.length
  let e (a : I) := a.2.edges.toFinset
  have hr (a : I) (h : P a) : (e a).card ≤ r i :=
    (List.toFinset_card_le _).trans <| a.2.length_edges ▸ h.1
  have hh (F : Finset (Sym2 V)) (hF : F.card ≤ i) : ∃ a, P a ∧ Disjoint F (e a) := by
    have hn' := hn F hF
    simp only [ShortEven, not_forall] at hn'
    rcases hn' with ⟨v,p,hb,ho⟩
    let p' := p.mapLe (G.deleteEdges_le (F : Set _))
    refine ⟨⟨v,p'⟩, ⟨?_,?_⟩,?_⟩
    · simpa [p', Walk.mapLe] using hb
    · simpa [p', Walk.mapLe] using ho
    · refine Finset.disjoint_left.mpr fun z hz he => ?_
      have hz' : z ∈ p.edges := by simpa [e,p'] using he
      have := p.edges_subset_edgeSet hz'
      rw [edgeSet_deleteEdges] at this
      exact this.2 hz
  obtain ⟨A,hAc,hAP,hcut⟩ := smallHittingCertificate P e (r i) hr i hh
  let S := A.biUnion fun a => a.2.support.toFinset
  have hSc : S.card ≤ N i := calc
    S.card ≤ ∑ a ∈ A, a.2.support.toFinset.card := Finset.card_biUnion_le
    _ ≤ A.card * (r i + 1) := by
        simpa using Finset.sum_le_card_nsmul A (fun a => a.2.support.toFinset.card) (r i + 1)
          (fun a ha => (List.toFinset_card_le _).trans (a.2.length_support ▸ Nat.add_le_add_right (hAP a ha).1 1))
    _ ≤ (r i + 1)^i * (r i + 1) := Nat.mul_le_mul_right _ hAc
    _ = N i := by rw [N, pow_succ]
  let B := (⊤ : G.Subgraph).induce (S : Set V)
  obtain ⟨D,hDf,_,hDc,hbi⟩ := hg B S.finite_toSet
  have hDc' : hDf.toFinset.card ≤ i := by
    rw [←Set.ncard_eq_toFinset_card D hDf]
    exact hDc.trans <| slow_le hi (by simpa [B] using hSc)
  obtain ⟨a,ha,hd⟩ := hcut hDf.toFinset hDc'
  apply (hAP a ha).2
  apply good_of_disj S D hbi a.2
  · intro x hx
    exact Finset.mem_biUnion.mpr ⟨a, ha, List.mem_toFinset.mpr hx⟩
  · intro z hz hzD
    exact Finset.disjoint_left.mp hd (hDf.mem_toFinset.mpr hzD) (List.mem_toFinset.mpr hz)

end Erdos74Bounds
