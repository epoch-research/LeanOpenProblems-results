import Submission.E713.PortUpperDefs

/-! # Local oriented matchings and path transversals

All the matchings here are matchings of *labels*: the two coordinate positions use the
same vertex type and a collision across the two positions counts as a collision.  No
bipartition, including a bipartition of a graph's neighborhoods, is assumed.
-/

open SimpleGraph Finset
open scoped Classical BigOperators
noncomputable section
namespace E713.Port

variable {V : Type*}

/-- An oriented matching, with an arbitrary predicate on admissible orientations. -/
structure PairMatching (R : V → V → Prop) (M : Finset (V × V)) : Prop where
  edge : ∀ p ∈ M, p.1 ≠ p.2 ∧ R p.1 p.2
  unique : ∀ p ∈ M, ∀ q ∈ M, (p.1 = q.1 ∨ p.1 = q.2 ∨ p.2 = q.1 ∨ p.2 = q.2) → p = q

/-- Labels covered in either position. -/
def matchedEnds (M : Finset (V × V)) : Finset V := M.image Prod.fst ∪ M.image Prod.snd

variable {R : V → V → Prop} {M : Finset (V × V)}

theorem fst_mem_matchedEnds {p : V × V} (h : p ∈ M) : p.1 ∈ matchedEnds M :=
  mem_union_left _ (mem_image_of_mem _ h)

theorem snd_mem_matchedEnds {p : V × V} (h : p ∈ M) : p.2 ∈ matchedEnds M :=
  mem_union_right _ (mem_image_of_mem _ h)

theorem PairMatching.card_matchedEnds (h : PairMatching R M) : (matchedEnds M).card = 2*M.card := by
  classical
  unfold matchedEnds
  have hd : Disjoint (M.image Prod.fst) (M.image Prod.snd) := by
    apply Finset.disjoint_left.mpr
    intro v hv hw
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
    obtain ⟨q,hq,he⟩ := mem_image.mp hw
    obtain rfl := h.unique _ hp _ hq (Or.inr (Or.inl he.symm))
    exact (h.edge _ hp).1 he.symm
  rw [card_union_of_disjoint hd, card_image_of_injOn (f := Prod.fst)
    (fun p hp q hq e => h.unique p hp q hq (Or.inl e)), card_image_of_injOn (f := Prod.snd)
    (fun p hp q hq e => h.unique p hp q hq (Or.inr (Or.inr (Or.inr e)))), two_mul]

private theorem PairMatching.insert_fresh (h : PairMatching R M) {a b : V} (hab : a ≠ b)
    (he : R a b) (ha : a ∉ matchedEnds M) (hb : b ∉ matchedEnds M) :
    PairMatching R (insert (a,b) M) := by
  classical
  have no (p : V×V) (hp : p ∈ M) : a ≠ p.1 ∧ a ≠ p.2 ∧ b ≠ p.1 ∧ b ≠ p.2 := by
    have hf := fst_mem_matchedEnds hp
    have hs := snd_mem_matchedEnds hp
    exact ⟨fun e => ha (e ▸ hf), fun e => ha (e ▸ hs), fun e => hb (e ▸ hf), fun e => hb (e ▸ hs)⟩
  constructor
  · intro p hp
    rcases mem_insert.mp hp with rfl | hp
    · exact ⟨hab, he⟩
    · exact h.edge _ hp
  · intro p hp q hq hov
    rcases mem_insert.mp hp with rfl | hp <;> rcases mem_insert.mp hq with rfl | hq
    · rfl
    · obtain ⟨h1,h2,h3,h4⟩ := no q hq
      rcases hov with e | e | e | e <;> contradiction
    · obtain ⟨h1,h2,h3,h4⟩ := no p hp
      rcases hov with e | e | e | e <;> symm at e <;> contradiction
    · exact h.unique _ hp _ hq hov

variable [Fintype V]

private theorem exists_maxPairMatching (R : V → V → Prop) :
    ∃ M : Finset (V×V), PairMatching R M ∧ ∀ N, PairMatching R N → N.card ≤ M.card := by
  classical
  let F := univ.filter (PairMatching R)
  have h0 : (∅ : Finset (V×V)) ∈ F := by simp [F, PairMatching.mk]
  obtain ⟨M,hM,hmax⟩ := exists_max_image F card ⟨_, h0⟩
  exact ⟨M,(mem_filter.mp hM).2,fun N hN => hmax _ (mem_filter.mpr ⟨mem_univ _, hN⟩)⟩

/-- A maximum-cardinality oriented disjoint matching; either valid orientation may be used. -/
def maxPairMatching (R : V → V → Prop) : Finset (V×V) := (exists_maxPairMatching R).choose

theorem maxPairMatching_spec (R : V → V → Prop) : PairMatching R (maxPairMatching R) :=
  (exists_maxPairMatching R).choose_spec.1

theorem maxPairMatching_max (R : V → V → Prop) (N : Finset (V×V)) (hN : PairMatching R N) :
    N.card ≤ (maxPairMatching R).card := (exists_maxPairMatching R).choose_spec.2 N hN

theorem maxPairMatching_hits {a b : V} (hab : a ≠ b) (hR : R a b) :
    a ∈ matchedEnds (maxPairMatching R) ∨ b ∈ matchedEnds (maxPairMatching R) := by
  classical
  by_contra! hm
  let M := maxPairMatching R
  have hn : (a,b) ∉ M := fun hp => hm.1 (fst_mem_matchedEnds hp)
  have h := maxPairMatching_max R _ ((maxPairMatching_spec R).insert_fresh hab hR hm.1 hm.2)
  rw [card_insert_of_notMem hn] at h
  change M.card + 1 ≤ M.card at h
  omega

/-- Admissible orientations on the square at ordered primary labels `y,z`. -/
def MatchRel (G : SimpleGraph V) (y z a b : V) : Prop :=
  y ≠ z ∧ G.Adj y a ∧ G.Adj z a ∧ G.Adj y b ∧ G.Adj z b ∧ Strong G a b

/-- Chosen maximum-cardinality oriented separator matching.  In particular, empty when `y=z`. -/
def matchF (G : SimpleGraph V) (y z : V) : Finset (V×V) := maxPairMatching (MatchRel G y z)

variable {G : SimpleGraph V} {y z a b c : V}

theorem matchF_max (G : SimpleGraph V) (y z : V) (N : Finset (V×V))
    (hN : PairMatching (MatchRel G y z) N) : N.card ≤ (matchF G y z).card :=
  maxPairMatching_max _ N hN

theorem matchF_spec (h : (a,b) ∈ matchF G y z) :
    y ≠ z ∧ a ≠ b ∧ G.Adj y a ∧ G.Adj z a ∧ G.Adj y b ∧ G.Adj z b ∧ Strong G a b := by
  obtain ⟨hne,hyz,rest⟩ := (maxPairMatching_spec _).edge _ h
  exact ⟨hyz,hne,rest⟩

theorem matchF_unique {p q : V × V} (hp : p ∈ matchF G y z) (hq : q ∈ matchF G y z)
    (hov : p.1 = q.1 ∨ p.1 = q.2 ∨ p.2 = q.1 ∨ p.2 = q.2) : p = q :=
  (maxPairMatching_spec _).unique _ hp _ hq hov

theorem matchF_eq_empty_diag (G : SimpleGraph V) (y : V) : matchF G y y = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro ⟨a,b⟩ hp
  exact (matchF_spec hp).1 rfl

/-- Common neighbors surviving removal of both sets of matched endpoints. -/
def unmatchedF (G : SimpleGraph V) (y z : V) : Finset V :=
  (G.neighborFinset y ∩ G.neighborFinset z) \ matchedEnds (matchF G y z)

def unmatched (G : SimpleGraph V) (y z : V) : ℕ := (unmatchedF G y z).card

theorem unmatchedF_spec (h : a ∈ unmatchedF G y z) :
    G.Adj y a ∧ G.Adj z a ∧ a ∉ matchedEnds (matchF G y z) := by
  have h' := mem_sdiff.mp h
  obtain ⟨h1,h2⟩ := mem_inter.mp h'.1
  exact ⟨(mem_neighborFinset _ _ _).mp h1, (mem_neighborFinset _ _ _).mp h2, h'.2⟩

theorem unmatched_add_matchF (G : SimpleGraph V) (y z : V) :
    unmatched G y z + 2*(matchF G y z).card = C G y z := by
  classical
  have hsub : matchedEnds (matchF G y z) ⊆ G.neighborFinset y ∩ G.neighborFinset z := by
    intro v hv
    rcases mem_union.mp hv with h | h <;> obtain ⟨⟨a,b⟩,hp,rfl⟩ := mem_image.mp h <;>
      obtain ⟨_,_,hya,hza,hyb,hzb,_⟩ := matchF_spec hp <;> simp_all
  simpa [unmatched, unmatchedF, C, (maxPairMatching_spec (MatchRel G y z)).card_matchedEnds,
    matchF] using card_sdiff_add_card_eq_card hsub

theorem unmatched_eq_sub (G : SimpleGraph V) (y z : V) :
    unmatched G y z = C G y z - 2*(matchF G y z).card := by
  have := unmatched_add_matchF G y z
  omega

theorem unmatched_not_strong (hyz : y ≠ z) (ha : a ∈ unmatchedF G y z)
    (hb : b ∈ unmatchedF G y z) (hab : a ≠ b) : ¬Strong G a b := by
  obtain ⟨hya,hza,hna⟩ := unmatchedF_spec ha
  obtain ⟨hyb,hzb,hnb⟩ := unmatchedF_spec hb
  intro hs
  have hr : MatchRel G y z a b := ⟨hyz,hya,hza,hyb,hzb,hs⟩
  exact (maxPairMatching_hits hab hr).elim hna hnb

/-- Absence of a `k`-packing gives a taboo of at most `2*k` actual labels hitting the
interiors of every simple three-path. The endpoints themselves need not be adjacent. -/
theorem pathPack_transversal {k : ℕ} (h : ¬PathPack G k b c) :
    ∃ W : Finset V, W.card ≤ 2*k ∧ ∀ z a, z ≠ b → z ≠ c → a ≠ b → a ≠ c →
      G.Adj b z → G.Adj z a → G.Adj a c → z ∈ W ∨ a ∈ W := by
  classical
  let R : V → V → Prop := fun z a => z ≠ b ∧ z ≠ c ∧ a ≠ b ∧ a ≠ c ∧
    G.Adj b z ∧ G.Adj z a ∧ G.Adj a c
  let M := maxPairMatching R
  have hM := maxPairMatching_spec R
  have hsmall : M.card < k := by
    by_contra! hk
    let e : Fin k ↪ ↥M := (Fin.castLEEmb hk).trans M.equivFin.symm.toEmbedding
    let p : Fin k → V×V := fun i => (e i).1
    have pm (i) : p i ∈ M := (e i).2
    have pinj : Function.Injective p := fun _ _ hp => e.injective (Subtype.ext hp)
    apply h
    refine ⟨fun i => (p i).1, fun i => (p i).2, ?_, fun i => (hM.edge _ (pm i)).2⟩
    rintro (i | i) (j | j) hij <;> simp only [Sum.elim_inl, Sum.elim_inr] at hij
    · exact congrArg Sum.inl (pinj (hM.unique _ (pm i) _ (pm j) (Or.inl hij)))
    · have he := hM.unique _ (pm i) _ (pm j) (Or.inr (Or.inl hij))
      rw [he] at hij
      exact ((hM.edge _ (pm j)).1 hij).elim
    · have he := hM.unique _ (pm i) _ (pm j) (Or.inr (Or.inr (Or.inl hij)))
      rw [he] at hij
      exact ((hM.edge _ (pm j)).1 hij.symm).elim
    · exact congrArg Sum.inr (pinj (hM.unique _ (pm i) _ (pm j) (Or.inr (Or.inr (Or.inr hij)))))
  refine ⟨matchedEnds M, hM.card_matchedEnds.le.trans (Nat.mul_le_mul_left _ hsmall.le), ?_⟩
  intro z a hzb hzc hab hac hbz hza hac'
  exact maxPairMatching_hits hza.ne (R := R) ⟨hzb,hzc,hab,hac,hbz,hza,hac'⟩

end E713.Port
