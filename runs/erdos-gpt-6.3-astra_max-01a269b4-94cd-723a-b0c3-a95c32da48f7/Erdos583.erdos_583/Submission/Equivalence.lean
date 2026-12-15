import Submission.Leaf

/-! ## Equivalence with the endpoint formulation -/

namespace Erdos583
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V} {u v : V}

theorem walk_data (p : G.Walk u v) :
    p.support.head? = some u ∧ p.support.getLast? = some v ∧
    links p.support = (p.edges : Multiset (Sym2 V)) := by
  induction p with
  | nil => simp
  | @cons u v w ha p ih =>
    rw [Walk.support_cons,Walk.edges_cons]
    obtain ⟨hh,hl,he⟩ := ih
    cases h : p.support with
    | nil => simp [h] at hh
    | cons a L =>
      rw [h] at hh hl he
      have : a = v := by simpa using hh
      subst a
      exact ⟨rfl,List.getLast?_cons_cons.trans hl,by rw [links,he]; rfl⟩

theorem pack_family (D : Finset G.Subgraph)
    (hp : ∀ H ∈ D, ∃ a b, ∃ p : G.Walk a b, p.IsPath ∧ H = p.toSubgraph)
    (hd : Set.PairwiseDisjoint (D : Set G.Subgraph) (fun H => H.edgeSet)) :
    ∃ E t, Pack E t ∧ E.Nodup ∧ (∀ e, e ∈ E ↔ ∃ H ∈ D, e ∈ H.edgeSet) ∧
      t.card = D.card * 2 := by
  classical
  induction D using Finset.induction_on with
  | empty => exact ⟨0,0,.nil,by simp,by simp,by simp⟩
  | @insert H D h ih =>
    obtain ⟨a,b,p,pp,rfl⟩ := hp H (Finset.mem_insert_self _ _)
    have hd' : Set.PairwiseDisjoint (D : Set G.Subgraph) (fun H => H.edgeSet) :=
      fun _ hA _ hB => hd (Finset.mem_insert_of_mem hA) (Finset.mem_insert_of_mem hB)
    obtain ⟨E,t,d,nd,he,hc⟩ := ih (fun K hK => hp _ (Finset.mem_insert_of_mem hK)) hd'
    obtain ⟨hf,hl,hlk⟩ := walk_data p
    have path : Line a b p.support := ⟨p.isPath_def.mp pp,hf,hl⟩
    refine ⟨_,_,Pack.step path d,?_,?_,?_⟩
    · rw [hlk,Multiset.nodup_add]
      refine ⟨Multiset.coe_nodup.mpr pp.isTrail.edges_nodup,nd,Multiset.disjoint_left.mpr ?_⟩
      intro e h1 h2
      obtain ⟨K,hK,hKe⟩ := (he e).mp h2
      have hne : p.toSubgraph ≠ K := fun heq => h (heq.symm ▸ hK)
      have hds := hd (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hK) hne
      exact Set.disjoint_left.mp hds (p.mem_edges_toSubgraph.mpr (by simpa using h1)) hKe
    · intro e; simp [hlk,he]
    · rw [Finset.card_insert_of_notMem h,Multiset.card_cons,Multiset.card_cons,hc]; omega

theorem pack_iff [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet] :
    (∃ D : Finset G.Subgraph,
      (∀ H ∈ D, ∃ u v, ∃ p : G.Walk u v, p.IsPath ∧ H = p.toSubgraph) ∧
      IsDecomposition G D ∧ D.card ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊) ↔
    ∃ t, Pack G.edgeFinset.val t ∧ t.card ≤ Fintype.card V + 1 := by
  constructor
  · rintro ⟨D,hp,⟨hd,he⟩,hc⟩
    obtain ⟨E,t,d,hE,hmem,ht⟩ := pack_family D hp hd
    have eq : E = G.edgeFinset.val := by
      apply (hE.ext G.edgeFinset.nodup).mpr
      intro e
      rw [hmem,Finset.mem_val,mem_edgeFinset,← he]
      simp only [Set.mem_iUnion,exists_prop]
    refine ⟨t,eq ▸ d,?_⟩
    have hb := Nat.ceil_lt_add_one (show (0 : ℚ) ≤ Fintype.card V / 2 by positivity)
    have hq : (D.card : ℚ) < (Fintype.card V : ℚ) / 2 + 1 :=
      lt_of_le_of_lt (by exact_mod_cast hc) hb
    have h' : (D.card : ℚ) * 2 < Fintype.card V + 2 := by linarith
    have : D.card * 2 < Fintype.card V + 2 := by exact_mod_cast h'
    omega
  · rintro ⟨t,d,h⟩
    exact d.solution G h

end Erdos583
