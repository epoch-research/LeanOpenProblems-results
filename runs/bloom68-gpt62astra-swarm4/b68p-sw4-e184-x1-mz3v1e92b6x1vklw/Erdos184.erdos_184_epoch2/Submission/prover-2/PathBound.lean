import Submission.WindInitial
import Submission.Preparation
import Submission.NestedPaths

/-! A linear simple-path partition via the lower/upper lift and nested intervals. -/

namespace Erdos184.PathBound
open SimpleGraph Equiv NestedPaths
open scoped Classical
variable {V : Type*}

def Lift (G : SimpleGraph V) (r : V → ℕ) : SimpleGraph (Bool × V) where
  Adj x y := G.Adj x.2 y.2 ∧ ((x.1 = false ∧ y.1 = true ∧ r x.2 < r y.2) ∨
    (y.1 = false ∧ x.1 = true ∧ r y.2 < r x.2))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1.ne rfl⟩

abbrev foldEdge : Sym2 (Bool × V) → Sym2 V := Sym2.map Prod.snd

lemma fold_injOn (G : SimpleGraph V) (r : V → ℕ) : Set.InjOn foldEdge (Lift G r).edgeSet := by
  intro e he f hf h
  induction e using Sym2.ind with
  | h x y => induction f using Sym2.ind with
    | h u v =>
      change (Lift G r).Adj x y at he
      change (Lift G r).Adj u v at hf
      obtain ⟨_, he⟩ := he
      obtain ⟨_, hf⟩ := hf
      change s(x.2,y.2) = s(u.2,v.2) at h
      rw [Sym2.eq_iff] at h ⊢
      grind [Prod.ext]

lemma image_fold (G : SimpleGraph V) (r : V ↪ ℕ) : foldEdge '' (Lift G r).edgeSet = G.edgeSet := by
  ext e
  induction e using Sym2.ind with
  | h u v =>
    constructor
    · rintro ⟨x,hx,he⟩
      induction x using Sym2.ind with
      | h a b =>
        change s(a.2,b.2) = s(u,v) at he
        rw [← he]
        exact ((Lift G r).mem_edgeSet.mp hx).1
    · intro h
      have ha := G.mem_edgeSet.mp h
      rcases lt_or_gt_of_ne (r.injective.ne ha.ne) with hl | hl
      · exact ⟨s((false,u),(true,v)), ⟨ha,Or.inl ⟨rfl,rfl,hl⟩⟩, rfl⟩
      · exact ⟨s((true,u),(false,v)), ⟨ha,Or.inr ⟨rfl,rfl,hl⟩⟩, rfl⟩

/-- A rank for the FIFO successor: low copies ascend, high copies descend. -/
def doubledRank (r : V ↪ ℕ) (N : ℕ) (hr : ∀ v, r v < N) : Bool × V ↪ ℕ where
  toFun x := if x.1 then 2*N-r x.2 else r x.2
  inj' := by
    rintro ⟨a,x⟩ ⟨b,y⟩ h
    have hx := hr x
    have hy := hr y
    cases a <;> cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at h <;> try omega
    all_goals simp [r.injective (show r x = r y by omega)]

lemma turn_of_adj {G : SimpleGraph V} {r : V → ℕ} {a b d : Bool × V}
    (h1 : (Lift G r).Adj a b) (h2 : (Lift G r).Adj b d) :
    Extremum (r a.2) (r b.2) (r d.2) := by
  obtain ⟨_, h1 | h1⟩ := h1 <;> obtain ⟨_, h2 | h2⟩ := h2 <;> grind [Extremum]

lemma bad_of_adj {G : SimpleGraph V} {r : V ↪ ℕ} {a b d : Bool × V} {N : ℕ} (hr : ∀ v, r v < N)
    (h1 : (Lift G r).Adj a b) (h2 : (Lift G r).Adj b d)
    (h : Nat.dist (r a.2) (r b.2) ≤ Nat.dist (r b.2) (r d.2)) :
    doubledRank r N hr d ≤ doubledRank r N hr a := by
  have ha := hr a.2
  have hb := hr b.2
  have hd := hr d.2
  simp only [Nat.dist_eq_max_sub_min] at h
  change (if d.1 then 2*N-r d.2 else r d.2) ≤ (if a.1 then 2*N-r a.2 else r a.2)
  obtain ⟨_, h1 | h1⟩ := h1 <;> obtain ⟨_, h2 | h2⟩ := h2 <;> grind

variable [Fintype V]

lemma even_fold_paths (G : SimpleGraph V) (r : V ↪ ℕ) {N : ℕ} (hr : ∀ v, r v < N)
    (H : SimpleGraph (Bool × V)) (hle : H ≤ Lift G r) (he : ∀ v, Even (H.degree v)) :
    ∃ k ≤ 2 * Fintype.card V, ∃ p : Fin k → PackedPath G,
      IsPathPartition (foldEdge '' H.edgeSet) p := by
  let kr := doubledRank r N hr
  obtain ⟨O, σ, -, hi, hw⟩ := WindInitial.exists_initial H he kr
  let u (e : O.DirectedEdge) := e.val.fst
  let v (e : O.DirectedEdge) := e.val.snd
  let tail (e) := (u e).2
  let head (e) := (v e).2
  have hσ (e) : u (σ e) = v e := hi e
  have hadj (e : O.DirectedEdge) : (Lift G r).Adj (u e) (v e) := hle e.val.adj
  have hnext (e : O.DirectedEdge) : (Lift G r).Adj (v e) (v (σ e)) := hσ e ▸ hadj (σ e)
  have hb : (bad (edgeLength r tail head) σ).card ≤ Fintype.card (Bool × V) := by
    apply le_trans _ hw
    rw [bad, Finset.card_filter]
    apply Finset.sum_le_sum
    intro e _
    by_cases h : edgeLength r tail head e ≤ edgeLength r tail head (σ e)
    · have h' : Nat.dist (r (u e).2) (r (v e).2) ≤ Nat.dist (r (v e).2) (r (v (σ e)).2) := by
        simpa only [edgeLength, tail, head, hσ] using h
      have ha : kr (v (σ e)) ≤ kr (u e) := bad_of_adj hr (hadj e) (hnext e) h'
      change (if _ then 1 else 0) ≤ ite (kr (v (σ e)) ≤ kr (u e)) 1 0
      simp [h, ha]
    · simp [h]
  have hinj : Function.Injective (fun e ↦ s(tail e, head e)) := by
    intro a b h
    apply O.edge_injective
    apply fold_injOn G r (edgeSet_mono hle a.val.edge_mem) (edgeSet_mono hle b.val.edge_mem)
    exact h
  obtain ⟨k, hk, p, hp⟩ := exists_path_partition G tail head r σ
    (fun e ↦ (hadj e).1) (fun e ↦ congrArg Prod.snd (hσ e))
    (fun e ↦ turn_of_adj (hadj e) (hnext e)) hinj hb
  refine ⟨k, by simpa using hk, p, ?_⟩
  suffices heq : Set.range (fun e ↦ s(tail e, head e)) = foldEdge '' H.edgeSet by rwa [← heq]
  ext x; constructor
  · rintro ⟨e,rfl⟩; exact ⟨e.val.edge, e.val.edge_mem, rfl⟩
  · rintro ⟨e,he,rfl⟩
    obtain ⟨q,hq⟩ := O.edgeEquiv.surjective ⟨e,he⟩
    exact ⟨q, congrArg (fun z : H.edgeSet ↦ foldEdge z.val) hq⟩

omit [Fintype V] in
lemma one_path {G : SimpleGraph V} {e : Sym2 V} (he : e ∈ G.edgeSet) :
    ∃ p : PackedPath G, 0 < p.2.2.val.length ∧ p.2.2.val.edgeSet = {e} := by
  induction e using Sym2.ind with
  | h u v =>
    have ha : G.Adj u v := he
    exact ⟨⟨u,v,ha.toWalk,ha.isPath_toWalk⟩, by simp, by simp [Adj.toWalk]⟩

lemma complete_paths (G : SimpleGraph V) {k : ℕ} (p : Fin k → PackedPath G) {S : Set (Sym2 V)}
    (hp : IsPathPartition S p) (_hs : S ⊆ G.edgeSet) :
    ∃ p' : Fin (k + (G.edgeSet \ S).ncard) → PackedPath G, IsPathPartition G.edgeSet p' := by
  let T := G.edgeSet \ S
  choose z hz hedge using fun e : T ↦ one_path (G := G) e.property.1
  let F : (Fin k ⊕ T) → PackedPath G := Sum.elim p z
  have hd (i : Fin k) (e : T) : Disjoint (p i).2.2.val.edgeSet (z e).2.2.val.edgeSet := by
    rw [hedge, Set.disjoint_singleton_right]
    exact fun hh ↦ e.property.2 (hp.2.2 ▸ Set.mem_iUnion_of_mem i hh)
  have hF : IsPathPartition G.edgeSet F := by
    refine ⟨?_, ?_, ?_⟩
    · rintro (i|x)
      · exact hp.1 i
      · exact hz x
    · intro x _ y _ hxy
      cases x with
      | inl i => cases y with
        | inl j => exact hp.2.1 (Set.mem_univ i) (Set.mem_univ j) (fun h ↦ hxy (congrArg Sum.inl h))
        | inr e => exact hd i e
      | inr e => cases y with
        | inl i => exact (hd i e).symm
        | inr f =>
          change Disjoint (z e).2.2.val.edgeSet (z f).2.2.val.edgeSet
          simpa only [hedge, Set.disjoint_singleton] using fun h ↦ hxy (congrArg Sum.inr (Subtype.ext h))
    · ext e
      constructor
      · rintro he
        obtain ⟨i,hi⟩ := Set.mem_iUnion.mp he
        exact (F i).2.2.val.edges_subset_edgeSet hi
      · intro he
        by_cases h : e ∈ S
        · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hp.2.2 ▸ h)
          exact Set.mem_iUnion_of_mem (.inl i) hi
        · let x : T := ⟨e,he,h⟩
          refine Set.mem_iUnion_of_mem (.inr x) ?_
          change e ∈ (z x).2.2.val.edgeSet
          simp [hedge,x]
  have heq : Fintype.card (Fin k ⊕ T) = k + (G.edgeSet \ S).ncard := by
    rw [Fintype.card_sum, Fintype.card_fin, Set.fintypeCard_eq_ncard]
  exact ⟨_, hF.reindex (Fintype.equivFinOfCardEq heq).symm⟩

/-- Any finite simple graph has a partition into at most `4 n` nonempty simple paths. -/
theorem path_partition (G : SimpleGraph V) :
    ∃ k ≤ 4 * Fintype.card V, ∃ p : Fin k → PackedPath G, IsPathPartition G.edgeSet p := by
  let r : V ↪ ℕ := (Fintype.equivFin V).toEmbedding.trans Fin.valEmbedding
  let L := Lift G r
  obtain ⟨H,hh,-,hf⟩ := Erdos184Preparation.exists_maximal_even_with_forest L
  have hle := hh.1.1
  obtain ⟨k,hk,p,hp⟩ := even_fold_paths G r (fun v ↦ ((Fintype.equivFin V) v).isLt) H hle hh.1.2
  have hS : foldEdge '' H.edgeSet ⊆ G.edgeSet := by
    rw [← image_fold G r]
    exact Set.image_mono (edgeSet_mono hle)
  obtain ⟨q,hq⟩ := complete_paths G p hp hS
  refine ⟨_, ?_, q, hq⟩
  have ht : G.edgeSet \ (foldEdge '' H.edgeSet) = foldEdge '' (L \ H).edgeSet := by
    rw [edgeSet_sdiff, (fold_injOn G r).image_sdiff, Set.inter_eq_right.mpr (edgeSet_mono hle), image_fold]
  have hsmall := Set.ncard_image_le (f := @foldEdge V) (s := (L \ H).edgeSet)
  rw [ht]
  simp only [SimpleGraph.edgeFinset_card, Set.fintypeCard_eq_ncard, Fintype.card_prod,
    Fintype.card_bool] at hf
  omega

end Erdos184.PathBound
