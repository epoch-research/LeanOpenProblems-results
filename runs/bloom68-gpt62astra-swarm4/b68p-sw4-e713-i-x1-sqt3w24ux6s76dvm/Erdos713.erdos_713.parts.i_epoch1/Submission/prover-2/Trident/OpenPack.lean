import Submission.Trident.OpenBase

/-! # Packing a capped fan into a clean family of open triples -/

namespace Trident.OpenTriple
open SimpleGraph Finset

variable {r b p : ℕ} {V : Type*}

private abbrev Index (T : Fan r b p) := Fin p ⊕ T.Point
private abbrev Family (T : Fan r b p) (V : Type*) := Index T → Block V

/-- The three points requested by a high line, in their prescribed order. -/
private def member (T : Fan r b p) (u : Fin p × Fin 3) : T.Point :=
  Fin.cases (.inl (T.owner u.1)) (fun t => .inr (T.leaf (u.1,t))) u.2

private theorem member_inj (T : Fan r b p) : Function.Injective (member T) := by
  rintro ⟨z,t⟩ ⟨z',t'⟩
  cases t using Fin.cases <;> cases t' using Fin.cases <;> simp [member]

open Classical in
/-- Use a high block when the point is specified by a high line; otherwise use
position zero in the block indexed by the point itself. -/
private noncomputable def pos (T : Fan r b p) (q : T.Point) : Index T × Fin 3 :=
  if h : ∃ u, member T u = q then (.inl h.choose.1, h.choose.2) else (.inr q, 0)

private theorem pos_member (T : Fan r b p) (z : Fin p) (t : Fin 3) :
    pos T (member T (z,t)) = (.inl z,t) := by
  let h : ∃ u, member T u = member T (z,t) := ⟨(z,t), rfl⟩
  simp only [pos, dif_pos h, member_inj T h.choose_spec]

@[simp] private theorem pos_owner (T : Fan r b p) (z : Fin p) :
    pos T (.inl (T.owner z)) = (.inl z,0) := pos_member T z 0

@[simp] private theorem pos_leaf (T : Fan r b p) (z : Fin p) (t : Fin 2) :
    pos T (.inr (T.leaf (z,t))) = (.inl z,t.succ) := by
  simpa [member] using pos_member T z t.succ

private def decode (T : Fan r b p) (u : Index T × Fin 3) : T.Point :=
  match u.1 with
  | .inl z => member T (z,u.2)
  | .inr q => q

private theorem decode_pos (T : Fan r b p) (q : T.Point) : decode T (pos T q) = q := by
  unfold pos
  split
  · rename_i h
    exact h.choose_spec
  · rfl

private theorem pos_inj (T : Fan r b p) : Function.Injective (pos T) :=
  Function.LeftInverse.injective (decode_pos T)

private theorem red_at_high (T : Fan r b p) {i : Fin r} {z : Fin p}
    (h : (pos T (.inl i)).1 = .inl z) : i = T.owner z := by
  have e := decode_pos T (.inl i)
  simp only [decode, h] at e
  generalize (pos T (.inl i)).2 = t at e
  cases t using Fin.cases <;> simp [member] at e
  exact e.symm

private theorem blue_at_high (T : Fan r b p) {j : Fin b} {z : Fin p}
    (h : (pos T (.inr j)).1 = .inl z) : ∃ t : Fin 2, j = T.leaf (z,t) := by
  have e := decode_pos T (.inr j)
  simp only [decode, h] at e
  generalize (pos T (.inr j)).2 = t at e
  cases t using Fin.cases with
  | zero => simp [member] at e
  | succ s => exact ⟨s, (Sum.inr.inj (by simpa only [member, Fin.cases_succ] using e)).symm⟩

private theorem at_singleton (T : Fan r b p) {q q' : T.Point}
    (h : (pos T q).1 = .inr q') : q' = q := by
  simpa only [decode, h] using decode_pos T q

/-- Distinct red points always use distinct blocks. -/
private theorem red_block_inj (T : Fan r b p) : Function.Injective
    (fun i : Fin r => (pos T (.inl i)).1) := by
  intro i j h
  change (pos T (.inl i)).1 = (pos T (.inl j)).1 at h
  cases e : (pos T (.inl i)).1 with
  | inl z => exact (red_at_high T e).trans (red_at_high T (h.symm.trans e)).symm
  | inr q => exact Sum.inl.inj ((at_singleton T e).symm.trans (at_singleton T (h.symm.trans e)))

private noncomputable abbrev label (T : Fan r b p) (f : Family T V) (q : T.Point) := pts f (pos T q)
private abbrev center (T : Fan r b p) (f : Family T V) (z : Fin p) := (f (.inl z)).1

variable [Fintype V]

/-- Two-list allocation: use the part exclusive to the first list first.
If it does not suffice, extend it to exactly the first demand. -/
private theorem two_pools {α : Type*} [DecidableEq α] (A B : Finset α) {m n : ℕ}
    (hm : m ≤ A.card) (hn : n ≤ B.card) (hu : m+n ≤ (A ∪ B).card) :
    ∃ X Y : Finset α, X ⊆ A ∧ Y ⊆ B ∧ m ≤ X.card ∧ n ≤ Y.card ∧ Disjoint X Y := by
  by_cases h : m ≤ (A \ B).card
  · obtain ⟨X,hX,hc⟩ := exists_subset_card_eq h
    exact ⟨X,B,hX.trans sdiff_subset,Subset.rfl,hc.ge,hn,sdiff_disjoint.mono_left hX⟩
  · obtain ⟨X,h₁,h₂,hc⟩ := exists_subsuperset_card_eq (sdiff_subset : A \ B ⊆ A) (by omega) hm
    refine ⟨X,(A ∪ B) \ X,h₂,?_,hc.ge,?_,sdiff_disjoint.symm⟩
    · intro x hx
      obtain ⟨hab,hx⟩ := mem_sdiff.mp hx
      by_contra hb
      exact hx (h₁ (mem_sdiff.mpr ⟨(mem_union.mp hab).resolve_right hb,hb⟩))
    · rw [card_sdiff_of_subset (h₂.trans subset_union_left), hc]
      omega

open Classical in
/-- The open-at-zero condition is exactly what pays for the common center:
removing it leaves two lists of size `k-1` with union of size at least `k`. -/
private theorem open_pools (G : SimpleGraph V) {e : Block V} {k : ℕ} (hk : 3 ≤ k)
    (he : IsBlock G k e) (n : Fin 2 → ℕ) (hn : ∀ t, n t ≤ (k+1)/2) (hs : n 0+n 1 ≤ k) :
    ∃ S : Fin 2 → Finset V,
      (∀ t, S t ⊆ (cn G (e.2 0) (e.2 t.succ)).erase e.1 ∧ n t ≤ (S t).card) ∧
      Disjoint (S 0) (S 1) := by
  classical
  let A := cn G (e.2 0) (e.2 1)
  let B := cn G (e.2 0) (e.2 2)
  have hA : A.card = k := he.2.2.1 0 1 (by decide)
  have hB : B.card = k := he.2.2.1 0 2 (by decide)
  have ha : e.1 ∈ A := mem_cn.mpr ⟨he.2.1 0,he.2.1 1⟩
  have hb : e.1 ∈ B := mem_cn.mpr ⟨he.2.1 0,he.2.1 2⟩
  have hc : k < (A ∪ B).card := by
    by_contra! h
    have h₁ := eq_of_subset_of_card_le (subset_union_left : A ⊆ A ∪ B) (h.trans hA.ge)
    have h₂ := eq_of_subset_of_card_le (subset_union_right : B ⊆ A ∪ B) (h.trans hB.ge)
    exact he.2.2.2 (h₁.trans h₂.symm)
  obtain ⟨X,Y,hX,hY,cX,cY,hXY⟩ := two_pools (A.erase e.1) (B.erase e.1)
    (m := n 0) (n := n 1)
    (by rw [card_erase_of_mem ha,hA]; have := hn 0; omega)
    (by rw [card_erase_of_mem hb,hB]; have := hn 1; omega)
    (by rw [← erase_union_distrib,card_erase_of_mem (mem_union_left B ha)]; omega)
  refine ⟨![X,Y],?_,hXY⟩
  intro t
  fin_cases t
  · exact ⟨hX,cX⟩
  · exact ⟨hY,cY⟩

private noncomputable abbrev pairList (T : Fan r b p) (G : SimpleGraph V) (f : Family T V)
    (i : Fin r) (j : Fin b) := cn G (label T f (.inl i)) (label T f (.inr j))

/-- Only pairs internal to a high block need their lists cut down. -/
private structure Stocks (T : Fan r b p) (G : SimpleGraph V) (f : Family T V)
    (S : Fin r → Fin b → Finset V) : Prop where
  list : ∀ i j, S i j ⊆ pairList T G f i j ∧ T.req i j ≤ (S i j).card
  fresh : ∀ z t, center T f z ∉ S (T.owner z) (T.leaf (z,t))
  apart : ∀ z s t, s ≠ t → Disjoint (S (T.owner z) (T.leaf (z,s))) (S (T.owner z) (T.leaf (z,t)))

private theorem make_stocks (T : Fan r b p) (G : SimpleGraph V) {k : ℕ} (hk : 3 ≤ k)
    (hcap : T.Capped k) (f : Family T V) (hf : Layout G k f) :
    ∃ S, Stocks T G f S := by
  classical
  have localPools (z : Fin p) := open_pools G hk (hf.good (.inl z))
    (fun t => T.req (T.owner z) (T.leaf (z,t))) (fun t => hcap.1 _ _) (hcap.2 z)
  choose L hL using localPools
  let S (i : Fin r) (j : Fin b) : Finset V :=
    if h : ∃ a : Fin p × Fin 2, T.owner a.1 = i ∧ T.leaf a = j then L h.choose.1 h.choose.2
    else pairList T G f i j
  have inner (z : Fin p) (t : Fin 2) : S (T.owner z) (T.leaf (z,t)) = L z t := by
    let h : ∃ a : Fin p × Fin 2, T.owner a.1 = T.owner z ∧ T.leaf a = T.leaf (z,t) :=
      ⟨(z,t),rfl,rfl⟩
    simp only [S, dif_pos h, T.leaf.injective h.choose_spec.2]
  refine ⟨S,?_,?_,?_⟩
  · intro i j
    by_cases h : ∃ a : Fin p × Fin 2, T.owner a.1 = i ∧ T.leaf a = j
    · obtain ⟨⟨z,t⟩,rfl,rfl⟩ := h
      rw [inner]
      refine ⟨?_,((hL z).1 t).2⟩
      simpa only [pairList,label,pos_owner,pos_leaf,pts] using
        (((hL z).1 t).1.trans (erase_subset _ _))
    · rw [show S i j = pairList T G f i j from dif_neg h]
      have hc : (pairList T G f i j).card = k :=
        hf.counts _ _ ((pos_inj T).ne (Sum.inl_ne_inr (a := i) (b := j)))
      refine ⟨Subset.rfl,?_⟩
      rw [hc]; have := hcap.1 i j; omega
  · intro z t
    rw [inner]
    exact fun h => (mem_erase.mp (((hL z).1 t).1 h)).1 rfl
  · intro z s t h
    rw [inner,inner]
    fin_cases s <;> fin_cases t <;> first | exact (h rfl).elim | exact (hL z).2 | exact (hL z).2.symm

/-- Any point adjacent to a center must come from the center's own block. -/
private theorem block_of_center {I : Type*} {G : SimpleGraph V} {k : ℕ} (f : I → Block V)
    (hf : Layout G k f) (z : I) {u : I × Fin 3} (h : G.Adj (pts f u) (f z).1) : u.1 = z := by
  by_cases h₀ : u = (z,0)
  · simp [h₀]
  by_cases h₁ : u = (z,1)
  · simp [h₁]
  exact (hf.mixed u (z,0) (z,1) (f z).1 h₀ (by simp) h₁ h
    ((hf.good z).2.1 0) ((hf.good z).2.1 1)).1

private theorem mixed_points (T : Fan r b p) (G : SimpleGraph V) {k : ℕ} (f : Family T V)
    (hf : Layout G k f) {a b c : T.Point} {l : V} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (ha : G.Adj (label T f a) l) (hb : G.Adj (label T f b) l) (hc : G.Adj (label T f c) l) :
    (pos T a).1 = (pos T b).1 ∧ (pos T b).1 = (pos T c).1 :=
  hf.mixed _ _ _ l ((pos_inj T).ne hab) ((pos_inj T).ne hbc) ((pos_inj T).ne hac) ha hb hc

private theorem center_inj (T : Fan r b p) {G : SimpleGraph V} {k : ℕ} (f : Family T V)
    (hf : Layout G k f) : Function.Injective (center T f) := by
  intro z z' e
  have h : G.Adj (pts f (.inl z,0)) (center T f z) := (hf.good (.inl z)).2.1 0
  rw [e] at h
  exact Sum.inl.inj (block_of_center f hf (.inl z') h)

private theorem center_notMem (T : Fan r b p) {G : SimpleGraph V} {k : ℕ} (f : Family T V)
    (hf : Layout G k f) {S : Fin r → Fin b → Finset V} (hs : Stocks T G f S)
    (z : Fin p) (i : Fin r) (j : Fin b) : center T f z ∉ S i j := by
  intro h
  obtain ⟨hr,hb⟩ := mem_cn.mp ((hs.list i j).1 h)
  have hi := red_at_high T (block_of_center f hf (.inl z) hr)
  obtain ⟨t,hj⟩ := blue_at_high T (block_of_center f hf (.inl z) hb)
  exact hs.fresh z t (by simpa only [hi,hj] using h)

/-- Different pairs have disjoint allocated stocks. For different reds this
uses a mixed triple immediately. For one red and two blues, overlap would put
all three in a high block, where the two stocks were already made disjoint. -/
private theorem pair_of_overlap (T : Fan r b p) {G : SimpleGraph V} {k : ℕ} (f : Family T V)
    (hf : Layout G k f) {S : Fin r → Fin b → Finset V} (hs : Stocks T G f S)
    {i i' : Fin r} {j j' : Fin b} {l : V} (h : l ∈ S i j) (h' : l ∈ S i' j') :
    i = i' ∧ j = j' := by
  obtain ⟨hr,hb⟩ := mem_cn.mp ((hs.list i j).1 h)
  obtain ⟨hr',hb'⟩ := mem_cn.mp ((hs.list i' j').1 h')
  have hi : i = i' := by
    by_contra hn
    have m := mixed_points T G f hf Sum.inl_ne_inr Sum.inr_ne_inl (Sum.inl_injective.ne hn)
      hr hb hr'
    exact hn (red_block_inj T (m.1.trans m.2))
  subst i'
  refine ⟨rfl,?_⟩
  by_contra hn
  have m := mixed_points T G f hf Sum.inl_ne_inr (Sum.inr_injective.ne hn) Sum.inl_ne_inr
    hr hb hb'
  cases e : (pos T (.inl i)).1 with
  | inr q => exact Sum.inl_ne_inr ((at_singleton T e).symm.trans (at_singleton T (m.1.symm.trans e)))
  | inl z =>
    have hi := red_at_high T e
    obtain ⟨s,hj⟩ := blue_at_high T (m.1.symm.trans e)
    obtain ⟨t,hj'⟩ := blue_at_high T ((m.1.trans m.2).symm.trans e)
    have hst : s ≠ t := by rintro rfl; exact hn (hj.trans hj'.symm)
    exact disjoint_left.mp (hs.apart z s t hst) (by simpa only [hi,hj] using h)
      (by simpa only [hi,hj'] using h')

/-- A clean layout of open triples realizes every fan capped at `k ≥ 3`. -/
theorem contains_of_layout {r b p : ℕ} (T : Fan r b p) {V : Type*} [Fintype V]
    (G : SimpleGraph V) {k : ℕ} (hk : 3 ≤ k) (hcap : T.Capped k)
    (f : (Fin p ⊕ T.Point) → Block V) (hf : Layout G k f) : T.graph ⊑ G := by
  classical
  obtain ⟨S,hs⟩ := make_stocks T G hk hcap f hf
  have enough (i : Fin r) (j : Fin b) : Nonempty (Fin (T.req i j) ↪ ↥(S i j)) :=
    Function.Embedding.nonempty_iff_card_le.mpr (by simpa using (hs.list i j).2)
  let pick (i : Fin r) (j : Fin b) := Classical.choice (enough i j)
  let low (a : T.Low) : V := (pick a.1 a.2.1 a.2.2).1
  have low_mem (a : T.Low) : low a ∈ S a.1 a.2.1 := (pick a.1 a.2.1 a.2.2).2
  have low_adj (a : T.Low) : G.Adj (label T f (.inl a.1)) (low a) ∧
      G.Adj (label T f (.inr a.2.1)) (low a) := mem_cn.mp ((hs.list _ _).1 (low_mem a))
  have low_inj : Function.Injective low := by
    rintro ⟨i,j,t⟩ ⟨i',j',t'⟩ e
    have h' : low ⟨i,j,t⟩ ∈ S i' j' := by rw [e]; exact low_mem ⟨i',j',t'⟩
    obtain ⟨rfl,rfl⟩ := pair_of_overlap T f hf hs (low_mem ⟨i,j,t⟩) h'
    have ht : t = t' := (pick i j).injective (Subtype.ext e)
    rw [ht]
  let lines : T.Line → V := Sum.elim (center T f) low
  have lines_inj : Function.Injective lines := (center_inj T f hf).sumElim low_inj (by
    intro z a e
    exact center_notMem T f hf hs z a.1 a.2.1 (e ▸ low_mem a))
  have owner_adj (z : Fin p) : G.Adj (label T f (.inl (T.owner z))) (center T f z) := by
    simpa only [label,pos_owner,pts,center] using (hf.good (.inl z)).2.1 0
  have leaf_adj (z : Fin p) (t : Fin 2) :
      G.Adj (label T f (.inr (T.leaf (z,t)))) (center T f z) := by
    simpa only [label,pos_leaf,pts,center] using (hf.good (.inl z)).2.1 t.succ
  have inc : ∀ q l, T.Inc q l → G.Adj (label T f q) (lines l) := by
    rintro (i|j) (z|a) h
    · change i = T.owner z at h; subst i; exact owner_adj z
    · change i = a.1 at h; subst i; exact (low_adj a).1
    · change j = T.leaf (z,0) ∨ j = T.leaf (z,1) at h
      rcases h with rfl|rfl <;> exact leaf_adj _ _
    · change j = a.2.1 at h; subst j; exact (low_adj a).2
  refine T.contains_of_inc (label T f) lines ((hf.inj.comp (pos_inj T)).sumElim lines_inj ?_) inc
  intro q l e
  have red : ∃ i : Fin r, T.Inc (.inl i) l := by
    cases l with
    | inl z => exact ⟨T.owner z,rfl⟩
    | inr a => exact ⟨a.1,rfl⟩
  obtain ⟨i,hi⟩ := red
  change label T f q = lines l at e
  apply hf.indep (pos T (.inl i)) (pos T q)
  change G.Adj (label T f (.inl i)) (label T f q)
  rw [e]
  exact inc (.inl i) l hi

end Trident.OpenTriple
