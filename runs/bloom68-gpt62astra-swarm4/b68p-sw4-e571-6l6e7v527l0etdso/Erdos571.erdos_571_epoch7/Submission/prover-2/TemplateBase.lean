import Submission.Template
import Mathlib.Combinatorics.Hall.Finite

/-! # The length-two rooted path and the linear extremal bound for all its powers

The forbidden graph is a spider: its common root has one length-two arm for each copy.
In a graph of minimum degree `≥ 2t+1`, use any center, reserve `t` neighbors, and pick a
different fresh neighbor for each of them. Vertex deletion proves a bound for arbitrary hosts. -/

namespace E571.Template
open SimpleGraph Function Finset Filter Asymptotics

/-- Powers have exactly the expected number of *unordered* edges, because no edge lies
entirely in the roots. -/
theorem power_card_edges (F : Template) (t : ℕ) : Nat.card (F.power t).edgeSet = t * F.b := by
  let p (z : Fin t × F.Edge) := (pasteEmb z.1 (F.l z.2), pasteEmb z.1 (F.r z.2))
  have hc : Catalogues p (F.power t) := by
    intro v w
    constructor
    · intro h
      obtain ⟨i,x,y,hxy,rfl,rfl⟩ := F.power_adj_iff.mp h
      obtain ⟨e,he|he⟩ := (F.edge_catalogue _ _).mp hxy
      · exact ⟨(i,e), .inl (Prod.ext (congrArg (pasteEmb i) (congrArg Prod.fst he))
          (congrArg (pasteEmb i) (congrArg Prod.snd he)))⟩
      · exact ⟨(i,e), .inr (Prod.ext (congrArg (pasteEmb i) (congrArg Prod.fst he))
          (congrArg (pasteEmb i) (congrArg Prod.snd he)))⟩
    · rintro ⟨z,hz|hz⟩
      · have h : (F.power t).Adj (p z).1 (p z).2 := paste_adj F.graph t z.1 z.2.2.1
        simpa only [hz] using! h
      · have h : (F.power t).Adj (p z).2 (p z).1 := (paste_adj F.graph t z.1 z.2.2.1).symm
        simpa only [hz] using! h
  rw [hc.card, Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_fin,F.card_Edge]
  rintro i j (h|h)
  · exact F.pasteEnds_injective h
  · have h₁ : pasteEmb i.1 (F.l i.2) = pasteEmb j.1 (F.r j.2) := congrArg Prod.fst h
    simpa only [F.pcolor_paste,F.color_l,F.color_r,Bool.false_eq_true] using congrArg (F.pcolor t) h₁

private def baseEnds : Bool → (Unit ⊕ Bool) × (Unit ⊕ Bool)
  | false => (.inl (), .inr true)
  | true => (.inr false, .inr true)

private def baseGraph : SimpleGraph (Unit ⊕ Bool) := pairGraph baseEnds (by rintro (_|_) <;> decide)
private theorem baseGraph_card : Nat.card baseGraph.edgeSet = 2 := by
  have h : Catalogues baseEnds baseGraph := fun _ _ => Iff.rfl
  rw [h.card, Nat.card_eq_fintype_card,Fintype.card_bool]
  rintro (_|_) (_|_) (h|h) <;> simp_all [baseEnds]

/-- A single length-two path rooted at one end (the two unshared vertices are `true` in the
middle and `false` at the other end). -/
def base : Template where
  Root := Unit
  Free := Bool
  graph := baseGraph
  color := Sum.elim (fun _ => false) id
  proper := by
    rintro v w ⟨e,h|h⟩ <;> cases e <;> simp only [baseEnds,Prod.mk.injEq] at h <;>
      obtain ⟨rfl,rfl⟩ := h <;> decide
  roots_indep := by rintro ⟨⟩ ⟨⟩; exact baseGraph.irrefl
  root_nonempty := ⟨()⟩
  both c := ⟨c,rfl⟩
  connected := by
    apply (connected_iff_exists_forall_reachable _).mpr
    refine ⟨.inr true, ?_⟩
    rintro (⟨⟩|(_|_))
    · exact (pairGraph_adj baseEnds _ false).symm.reachable
    · exact (pairGraph_adj baseEnds _ true).symm.reachable
    · exact .rfl
  budget := by rw [baseGraph_card,Fintype.card_bool]

@[simp] theorem base_u : base.u = 2 := Fintype.card_bool
@[simp] theorem base_b : base.b = 2 := baseGraph_card
@[simp] theorem base_offset : base.offset = 0 := by
  rw [offset,base_u,base_b]; norm_num

/-- Every spider is in fact a tree, including the one-vertex zero power. -/
theorem base_power_tree (t : ℕ) : (base.power t).IsTree := by
  rw [isTree_iff_connected_and_card]
  refine ⟨?_,?_⟩
  · rcases Nat.eq_zero_or_pos t with rfl|ht
    · apply (connected_iff_exists_forall_reachable _).mpr
      refine ⟨.inl (), ?_⟩
      rintro (⟨⟩|⟨i,_⟩)
      · exact .rfl
      · exact i.elim0
    · exact base.power_connected ht
  · rw [base.power_card_edges,base_b,Nat.card_eq_fintype_card]
    change t*2+1 = Fintype.card (Unit ⊕ Fin t × Bool)
    simp [add_comm]

/-- Degree threshold for a single power. The leaf candidates exclude the center and *all*
reserved middle vertices. Hall's theorem is used only with `t` sets each of size at least `t`. -/
theorem base_power_of_degree {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (t : ℕ) (hδ : ∀ v, 2*t < G.degree v) : base.power t ⊑ G := by
  classical
  let x : V := Classical.arbitrary V
  obtain ⟨M⟩ : Nonempty (Fin t ↪ G.neighborSet x) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fin,card_neighborSet_eq_degree]
    have := hδ x; omega
  let m : Fin t ↪ V := M.trans (Function.Embedding.subtype _)
  have adjM (i : Fin t) : G.Adj x (m i) := (M i).property
  let W := insert x (univ.image m)
  have hW : W.card ≤ t+1 := (card_insert_le ..).trans (Nat.succ_le_succ (by
    simpa only [card_univ,Fintype.card_fin] using (card_image_le (s := univ) (f := m))))
  let A (i : Fin t) := G.neighborFinset (m i) \ W
  have sizes (i : Fin t) : t ≤ (A i).card := by
    have h := le_card_sdiff W (G.neighborFinset (m i))
    rw [card_neighborFinset_eq_degree] at h
    have := hδ (m i)
    exact (show t ≤ G.degree (m i) - W.card by omega).trans h
  obtain ⟨y,hy,hyA⟩ := (all_card_le_biUnion_card_iff_existsInjective' A).mp (by
    intro U
    rcases U.eq_empty_or_nonempty with rfl|⟨i,hi⟩
    · simp
    · exact (show U.card ≤ t by simpa only [Fintype.card_fin] using card_le_univ U).trans
        ((sizes i).trans (card_le_card (subset_biUnion_of_mem A hi))))
  have adjY (i : Fin t) : G.Adj (m i) (y i) := by simpa using (mem_sdiff.mp (hyA i)).1
  have avoid (i : Fin t) : y i ∉ W := (mem_sdiff.mp (hyA i)).2
  have hxy (i : Fin t) : x ≠ y i := fun eq => avoid i (eq ▸ mem_insert_self ..)
  have hmy (i j : Fin t) : m i ≠ y j := fun eq => avoid j
    (eq ▸ mem_insert_of_mem (mem_image_of_mem m (mem_univ i)))
  let g : Unit ⊕ Fin t × Bool → V := Sum.elim (fun _ => x) (fun z => if z.2 then m z.1 else y z.1)
  have hgi : Injective g := by
    apply Injective.sumElim
    · exact fun _ _ _ => Subsingleton.elim ..
    · rintro ⟨i,(_|_)⟩ ⟨j,(_|_)⟩ he
      · exact Prod.ext (hy he) rfl
      · exact (hmy j i he.symm).elim
      · exact (hmy i j he).elim
      · exact Prod.ext (m.injective he) rfl
    · rintro _ ⟨i,(_|_)⟩
      · exact hxy i
      · exact (adjM i).ne
  have edges (i : Fin t) (e : Bool) : G.Adj (g (pasteEmb i (baseEnds e).1)) (g (pasteEmb i (baseEnds e).2)) := by
    cases e with
    | false => exact adjM i
    | true => exact (adjY i).symm
  refine ⟨⟨⟨g,?_⟩,hgi⟩⟩
  intro v w h
  obtain ⟨i,a,b,hab,rfl,rfl⟩ := base.power_adj_iff.mp h
  rcases hab with ⟨e,he|he⟩
  · simpa only [he] using! edges i e
  · simpa only [he] using! (edges i e).symm

/-- Deleting a vertex of degree at most `2t` yields the usual degeneracy bound. -/
theorem base_power_extremal_le (t n : ℕ) : extremalNumber n (base.power t) ≤ 2*t*n := by
  classical
  induction n with
  | zero =>
    conv_lhs => rw [← Fintype.card_fin 0]
    apply (extremalNumber_le_iff _ _).mpr
    intro G _ _
    simpa only [Fintype.card_fin, Nat.choose_zero_succ,Nat.mul_zero] using
      (card_edgeFinset_le_card_choose_two (G := G))
  | succ n ih =>
    conv_lhs => rw [← Fintype.card_fin (n+1)]
    apply (extremalNumber_le_iff _ _).mpr
    intro G _ hf
    obtain ⟨x,hx⟩ : ∃ x, G.degree x ≤ 2*t := by
      by_contra! hn
      exact hf (base_power_of_degree G t hn)
    have h := card_edgeFinset_deleteIncidenceSet_le_extremalNumber hf x
    rw [card_edgeFinset_deleteIncidenceSet,Fintype.card_fin,Nat.add_one_sub_one] at h
    rw [Nat.mul_succ]
    omega

/-- `O(n)` as a bound with a real exponent, in the exact form used for offset zero. -/
theorem base_power_upper (t : ℕ) : IsBigO atTop
    (fun n : ℕ => (extremalNumber n (base.power t) : ℝ)) (fun n : ℕ => (n : ℝ) ^ (1 : ℝ)) := by
  refine IsBigO.of_bound (2*t : ℝ) (Filter.Eventually.of_forall (fun n => ?_))
  have h : (extremalNumber n (base.power t) : ℝ) ≤ 2*t*n := by exact_mod_cast base_power_extremal_le t n
  simp only [Real.rpow_one,Real.norm_eq_abs,Nat.abs_cast]
  exact h

end E571.Template
