import Submission.BatchDefs

/-! # Grouping short paths of bounded incidence

First color path occurrences greedily and separate their ordered endpoint labels. Within
one resulting class, form pairs, reverse the second path in each pair, and cut the list
of pairs into batches. Thus only one path per entire class can require single-edge pieces.
-/

namespace EG184
open SimpleGraph

variable {V J : Type*} {G : SimpleGraph V}

namespace WeakGroups

/-- Greedy coloring of list *occurrences*. At `v` the forbidden colors are an image of
at most `Δ` occurrences, even if some demands or colors recur. -/
theorem color_occurrences [DecidableEq V] (P : List (Demand G)) (s Δ : ℕ)
    (hsize : ∀ p ∈ P, p.verts.card ≤ s)
    (hload : ∀ v : V, P.countP (fun p => decide (v ∈ p.verts)) ≤ Δ) :
    ∃ C : List (Demand G × Fin (s*Δ+1)), C.map Prod.fst = P ∧
      C.Pairwise (fun x y => x.2 = y.2 → Disjoint x.1.verts y.1.verts) := by
  induction P with
  | nil => exact ⟨[], rfl, .nil⟩
  | cons p P ih =>
    have ht (v : V) : P.countP (fun q => decide (v ∈ q.verts)) ≤ Δ := by
      have h := hload v
      rw [List.countP_cons] at h
      omega
    obtain ⟨C, hC, hc⟩ := ih (fun q hq => hsize q (by simp [hq])) ht
    let through (v : V) := C.filter (fun x => decide (v ∈ x.1.verts))
    let seen (v : V) := ((through v).map Prod.snd).toFinset
    have hs (v : V) : (seen v).card ≤ Δ := calc
      _ ≤ ((through v).map Prod.snd).length := List.toFinset_card_le _
      _ = (through v).length := List.length_map _
      _ = P.countP (fun q => decide (v ∈ q.verts)) := by
        rw [← hC, List.countP_map, List.countP_eq_length_filter]; rfl
      _ ≤ Δ := ht v
    let bad := p.verts.biUnion seen
    have hbad : bad.card ≤ s*Δ := calc
      _ ≤ ∑ v ∈ p.verts, (seen v).card := Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ p.verts, Δ := Finset.sum_le_sum (fun v _ => hs v)
      _ = p.verts.card * Δ := by simp
      _ ≤ s*Δ := Nat.mul_le_mul_right _ (hsize p (by simp))
    have ex : ∃ k : Fin (s*Δ+1), k ∉ bad := by
      by_contra! h
      have he : bad = Finset.univ := Finset.eq_univ_of_forall h
      simp [he] at hbad
    obtain ⟨k, hk⟩ := ex
    refine ⟨(p,k)::C, by simp [hC], List.pairwise_cons.mpr ⟨?_,hc⟩⟩
    intro x hx he
    apply Finset.disjoint_left.mpr
    intro v hv hv'
    apply hk
    apply Finset.mem_biUnion.mpr ⟨v, hv, ?_⟩
    change k = x.2 at he
    rw [he]
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨hx, decide_eq_true hv'⟩, rfl⟩)

/-- Partition a list by a finite list of possible keys, preserving all occurrences. -/
private theorem fibers {α K : Type*} (key : α → K) (keys : List K) (P : List α)
    (hk : ∀ x ∈ P, key x ∈ keys) :
    ∃ X : List (List α), X.flatten.Perm P ∧ X.length ≤ keys.length ∧
      ∀ B ∈ X, B.Sublist P ∧ ∃ k, ∀ x ∈ B, key x = k := by
  classical
  induction keys generalizing P with
  | nil =>
    cases P with
    | nil => exact ⟨[], .nil, le_rfl, by simp⟩
    | cons p P => exact (List.not_mem_nil (hk p (by simp))).elim
  | cons k ks ih =>
    let f (x : α) := decide (key x = k)
    let A := P.filter f
    let R := P.filter (fun x => !f x)
    have hR (x) (hx : x ∈ R) : key x ∈ ks := by
      obtain ⟨hm, hn⟩ := List.mem_filter.mp hx
      rcases List.mem_cons.mp (hk x hm) with h | h
      · simp [f, h] at hn
      · exact h
    obtain ⟨X, hX, hn, hF⟩ := ih R hR
    refine ⟨A :: X, (hX.append_left A).trans (List.filter_append_perm f P),
      Nat.succ_le_succ hn, ?_⟩
    intro B hB
    rcases List.mem_cons.mp hB with rfl | hm
    · exact ⟨List.filter_sublist, k, fun _ h => of_decide_eq_true (List.mem_filter.mp h).2⟩
    · obtain ⟨hs, hl⟩ := hF B hm
      exact ⟨hs.trans List.filter_sublist, hl⟩

/-- Split by color and both *ordered* endpoint labels. The resulting classes are
vertex-disjoint internally, and their concatenation is a permutation, not just a cover. -/
theorem color_classes [DecidableEq V] [Fintype J] (lab : V → J) (P : List (Demand G)) (s Δ : ℕ)
    (hsize : ∀ p ∈ P, p.verts.card ≤ s)
    (hload : ∀ v : V, P.countP (fun p => decide (v ∈ p.verts)) ≤ Δ) :
    ∃ X : List (List (Demand G)), X.flatten.Perm P ∧ X.length ≤ (s*Δ+1)*(Fintype.card J)^2 ∧
      ∀ B ∈ X, DisjointBatch B ∧ ∃ i j, ∀ p ∈ B, lab p.a = i ∧ lab p.b = j := by
  obtain ⟨C, hc, hd⟩ := color_occurrences P s Δ hsize hload
  let key (x : Demand G × Fin (s*Δ+1)) := (x.2, lab x.1.a, lab x.1.b)
  let keys := (Finset.univ : Finset (Fin (s*Δ+1) × J × J)).toList
  obtain ⟨X, hX, hn, hF⟩ := fibers key keys C (by simp [keys])
  refine ⟨X.map (List.map Prod.fst), ?_, ?_, ?_⟩
  · simpa only [← List.map_flatten, hc] using hX.map Prod.fst
  · simpa [keys, Finset.length_toList, pow_two] using hn
  · intro B hB
    obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hB
    obtain ⟨hsub, ⟨k,i,j⟩, hkey⟩ := hF A hA
    constructor
    · apply List.pairwise_map.mpr
      exact (hd.sublist hsub).imp_of_mem (fun {x y} hx hy h => h <|
        congrArg Prod.fst ((hkey x hx).trans (hkey y hy).symm))
    · refine ⟨i, j, fun p hp => ?_⟩
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
      exact ⟨congrArg (fun a => a.2.1) (hkey x hx), congrArg (fun a => a.2.2) (hkey x hx)⟩

/-- Orientations not yet changed: expand pairs to the original paths in list order. -/
private def plain {α : Type*} (Q : List (α × α)) := Q.flatMap (fun x => [x.1,x.2])

private theorem pair_up {α : Type*} : (P : List α) → ∃ (Q : List (α × α)) (R : List α),
    plain Q ++ R = P ∧ R.length ≤ 1
  | [] => ⟨[], [], rfl, by simp⟩
  | [p] => ⟨[], [p], rfl, le_rfl⟩
  | p :: q :: t => by
    obtain ⟨Q, R, he, hn⟩ := pair_up t
    exact ⟨(p,q)::Q, R, congrArg (p :: q :: ·) he, hn⟩

/-- Cut a list into consecutive *nonempty* chunks, of `b` items except possibly the last.
The multiplied count estimate is convenient for adding bounds without rounding losses. -/
private theorem cut {α : Type*} (b : ℕ) (hb : 0 < b) (Q : List α) :
    ∃ C : List (List α), C.flatten = Q ∧ C.length*b ≤ Q.length+b ∧
      ∀ B ∈ C, 0 < B.length ∧ B.length ≤ b := by
  by_cases he : Q = []
  · subst Q; exact ⟨[], rfl, by simp, by simp⟩
  by_cases hs : Q.length ≤ b
  · refine ⟨[Q], by simp, by simp, ?_⟩
    simpa using And.intro (List.length_pos_iff.mpr he) hs
  have hlt : (Q.drop b).length < Q.length := by rw [List.length_drop]; omega
  obtain ⟨C, hc, hn, hB⟩ := cut b hb (Q.drop b)
  refine ⟨Q.take b :: C, by simp [hc], ?_, ?_⟩
  · rw [List.length_cons, Nat.add_mul, Nat.one_mul]
    rw [List.length_drop] at hn
    omega
  · intro B h
    rcases List.mem_cons.mp h with rfl | hm
    · simpa only [List.length_take, min_eq_left (by omega : b ≤ Q.length)] using And.intro hb (le_refl b)
    · exact hB B hm
termination_by Q.length

/-- Expand each pair as a forward path followed by a reversed path. -/
private def turn (Q : List (Demand G × Demand G)) := Q.flatMap (fun x => [x.1, x.2.rev])

private theorem length_plain {α : Type*} (Q : List (α × α)) :
    (plain Q).length = 2*Q.length := by
  induction Q with
  | nil => rfl
  | cons x Q ih => change (plain Q).length + 1 + 1 = 2*(Q.length+1); omega

private theorem length_turn (Q : List (Demand G × Demand G)) :
    (turn Q).length = 2*Q.length := by
  induction Q with
  | nil => rfl
  | cons x Q ih => change (turn Q).length + 1 + 1 = 2*(Q.length+1); omega

private theorem turn_flatten (C : List (List (Demand G × Demand G))) :
    (C.map turn).flatten = turn C.flatten := by
  induction C with
  | nil => rfl
  | cons B C ih => simp only [List.map_cons, List.flatten_cons, ih, turn, List.flatMap_append]

private theorem map_turn {α : Type*} (f : Demand G → α) (hf : ∀ p, f p.rev = f p)
    (Q : List (Demand G × Demand G)) : (turn Q).map f = (plain Q).map f := by
  induction Q with
  | nil => rfl
  | cons x Q ih => simpa only [turn, plain, List.flatMap_cons, List.cons_append, List.nil_append,
      List.map_cons, hf, List.cons.injEq, true_and] using ih

private theorem pairwise_turn {α : Type*} (f : Demand G → α) (hf : ∀ p, f p.rev = f p)
    (r : α → α → Prop) (Q : List (Demand G × Demand G))
    (h : (plain Q).Pairwise (fun x y => r (f x) (f y))) :
    (turn Q).Pairwise (fun x y => r (f x) (f y)) := by
  apply (List.pairwise_map (R := r) (f := f)).mp
  rw [map_turn f hf Q]
  exact List.pairwise_map.mpr h

private theorem cover_turn (Q : List (Demand G × Demand G)) :
    demandCover (turn Q) = demandCover (plain Q) := by
  induction Q with
  | nil => rfl
  | cons x Q ih =>
    change demandCover (x.1 :: x.2.rev :: turn Q) = demandCover (x.1 :: x.2 :: plain Q)
    simp [ih]

private theorem load_turn (Q : List (Demand G × Demand G)) (v : V) :
    portLoad (turn Q) v = portLoad (plain Q) v := by
  classical
  induction Q with
  | nil => rfl
  | cons x Q ih =>
    change portLoad (x.1 :: x.2.rev :: turn Q) v = portLoad (x.1 :: x.2 :: plain Q) v
    simp [Demand.rev, ih, or_comm]

/-- Interior joins in a string of pairs, with prescribed initial/final label. -/
private theorem chain_turn (lab : V → J) (i j : J) (Q : List (Demand G × Demand G))
    (h : ∀ p ∈ plain Q, lab p.a = i ∧ lab p.b = j)
    (t e : Demand G) (ht : lab t.b = i) (he : lab e.a = i) :
    (t :: (turn Q ++ [e])).IsChain (fun x y => lab x.b = lab y.a) := by
  induction Q generalizing t with
  | nil => exact .cons_cons (ht.trans he.symm) (.singleton _)
  | cons x Q ih =>
    have hx := h x.1 (.head _)
    have hy := h x.2 (.tail _ (.head _))
    exact .cons_cons (ht.trans hx.1.symm) (.cons_cons (hx.2.trans hy.2.symm)
      (ih (fun p hp => h p (.tail _ (.tail _ hp))) x.2.rev hy.1))

private theorem cycle_turn (lab : V → J) (i j : J) (Q : List (Demand G × Demand G))
    (h : ∀ p ∈ plain Q, lab p.a = i ∧ lab p.b = j) : LabelCycle lab (turn Q) := by
  cases Q with
  | nil => exact .nil
  | cons x Q =>
    have hx := h x.1 (.head _)
    have hy := h x.2 (.tail _ (.head _))
    exact .cons_cons (hx.2.trans hy.2.symm) (chain_turn lab i j Q
      (fun p hp => h p (.tail _ (.tail _ hp))) x.2.rev x.1 hy.1 hx.1)

/-- Every leftover piece is literally a single edge. -/
def Singles (L : List (Piece G)) : Prop := ∀ z ∈ L, ∃ (x y : V) (h : G.Adj x y), z = .single h

open scoped Classical in
private theorem pay_walk {x y : V} (w : G.Walk x y) (hn : w.edges.Nodup) :
    ∃ L : List (Piece G), IsPack L ∧ covered L = w.edges.toFinset ∧
      L.length = w.length ∧ Singles L := by
  induction w with
  | nil => exact ⟨[], by simp, by simp, rfl, by simp [Singles]⟩
  | @cons x y z h w ih =>
    obtain ⟨hf,hn⟩ := List.nodup_cons.mp (Walk.edges_cons h w ▸ hn)
    obtain ⟨L, hp, hc, hl, hs⟩ := ih hn
    refine ⟨Piece.single h :: L, ?_, ?_, by simp [hl], ?_⟩
    · simpa [hp, hc] using hf
    · simp [hc, Walk.edges_cons]
    · intro p hm
      rcases List.mem_cons.mp hm with rfl | hmem
      · exact ⟨x,y,h,rfl⟩
      · exact hs p hmem

open scoped Classical in
/-- Simplicity turns the cardinality-based shortness bound into the edge budget. -/
theorem verts_card (p : Demand G) : p.verts.card = p.walk.length + 1 :=
  (List.toFinset_card_of_nodup p.simple.support_nodup).trans p.walk.length_support

private theorem pay_tail (R : List (Demand G)) (d : ℕ) (hn : R.length ≤ 1)
    (h : ∀ p ∈ R, p.verts.card ≤ d+1) :
    ∃ L : List (Piece G), IsPack L ∧ covered L = demandCover R ∧ L.length ≤ d ∧ Singles L := by
  cases R with
  | nil => exact ⟨[], by simp, by simp, by simp, by simp [Singles]⟩
  | cons p R =>
    have he : R = [] := List.length_eq_zero_iff.mp (by simpa using hn)
    subst R
    obtain ⟨L, hp, hc, hl, hs⟩ := pay_walk p.walk p.simple.isTrail.edges_nodup
    have hd := h p (by simp)
    rw [verts_card] at hd
    exact ⟨L, hp, by simpa [Demand.edges] using hc, by omega, hs⟩

open scoped Classical in
/-- Structural guarantees of a grouping, independent of its global count estimates. -/
structure Grouping (lab : V → J) (b : ℕ) (P : List (Demand G)) (D : List (List (Demand G)))
    (L : List (Piece G)) : Prop where
  pack : DemandPack D.flatten
  paid : IsPack L
  separate : Disjoint (covered L) (demandCover D.flatten)
  cover : covered L ∪ demandCover D.flatten = demandCover P
  batch : ∀ B ∈ D, DisjointBatch B ∧ LabelCycle lab B ∧ 0 < B.length ∧ Even B.length ∧ B.length ≤ 2*b
  paths : D.flatten.length ≤ P.length
  ports : ∀ v, portLoad D.flatten v ≤ portLoad P v
  origin : ∀ q ∈ D.flatten, ∃ p ∈ P, q = p ∨ q = p.rev
  singles : Singles L

/-- Express the cover identity using a caller-supplied equality decision procedure. -/
theorem Grouping.cover_eq [DecidableEq V] {lab : V → J} {b : ℕ} {P : List (Demand G)}
    {D : List (List (Demand G))} {L : List (Piece G)} (h : Grouping lab b P D L) :
    covered L ∪ demandCover D.flatten = demandCover P := by
  rw [← h.cover]
  ext e
  simp only [Finset.mem_union]

private theorem one_class (lab : V → J) (P : List (Demand G)) (d b : ℕ) (hb : 0 < b)
    (hp : DemandPack P) (hd : DisjointBatch P) (i j : J)
    (hl : ∀ p ∈ P, lab p.a = i ∧ lab p.b = j) (hs : ∀ p ∈ P, p.verts.card ≤ d+1) :
    ∃ (D : List (List (Demand G))) (L : List (Piece G)), Grouping lab b P D L ∧
      D.length*b ≤ P.length+b ∧ L.length ≤ d := by
  classical
  obtain ⟨Q, R, he, hnR⟩ := pair_up P
  have hQ : (plain Q).Sublist P := he ▸ List.sublist_append_left ..
  have hR : R.Sublist P := he ▸ List.sublist_append_right ..
  obtain ⟨hpQ, _, hsep⟩ := demandPack_append.mp (he.symm ▸ hp)
  obtain ⟨L, hpL, hcL, hnL, hsingle⟩ := pay_tail R d hnR (fun p h => hs p (hR.subset h))
  obtain ⟨C, hc, hnC, hB⟩ := cut b hb Q
  let D := C.map turn
  have hf : D.flatten = turn Q := (turn_flatten C).trans (congrArg turn hc)
  have hlen := hQ.length_le
  rw [length_plain] at hlen
  refine ⟨D, L, ?_, ?_, hnL⟩
  · constructor
    · rw [hf]; exact pairwise_turn Demand.edges Demand.edges_rev Disjoint Q hpQ
    · exact hpL
    · rw [hcL, hf, cover_turn]; exact hsep.symm
    · rw [hcL, hf, cover_turn, ← he, demandCover_append, Finset.union_comm]
    · intro B hm
      obtain ⟨A, ha, rfl⟩ := List.mem_map.mp hm
      have hsub : (plain A).Sublist P := ((hc ▸ List.sublist_flatten_of_mem ha).flatMap _).trans hQ
      obtain ⟨hpos, hcap⟩ := hB A ha
      refine ⟨pairwise_turn Demand.verts Demand.verts_rev Disjoint A (hd.sublist hsub),
        cycle_turn lab i j A (fun p hm => hl p (hsub.subset hm)), ?_⟩
      rw [length_turn]
      exact ⟨by omega, ⟨A.length, two_mul _⟩, Nat.mul_le_mul_left 2 hcap⟩
    · simpa only [hf, length_turn] using hlen
    · intro v
      rw [hf, load_turn]
      exact hQ.countP_le
    · intro q hq
      rw [hf] at hq
      obtain ⟨x, hx, hmem⟩ := List.mem_flatMap.mp hq
      rcases List.mem_cons.mp hmem with rfl | h2
      · exact ⟨_, hQ.subset (List.mem_flatMap.mpr ⟨x, hx, .head _⟩), Or.inl rfl⟩
      · have e := List.mem_singleton.mp h2
        exact ⟨x.2, hQ.subset (List.mem_flatMap.mpr ⟨x, hx, .tail _ (.head _)⟩), Or.inr e⟩
    · exact hsingle
  · simpa only [D, List.length_map] using hnC.trans (Nat.add_le_add_right (by omega) b)

/-- Exact groupings compose along an edge-disjoint split of the input. -/
private theorem append {lab : V → J} {b : ℕ} {P Q : List (Demand G)}
    {D E : List (List (Demand G))} {L M : List (Piece G)}
    (a : Grouping lab b P D L) (c : Grouping lab b Q E M)
    (h : Disjoint (demandCover P) (demandCover Q)) : Grouping lab b (P++Q) (D++E) (L++M) := by
  classical
  rw [← a.cover, ← c.cover, Finset.disjoint_union_left, Finset.disjoint_union_right,
    Finset.disjoint_union_right] at h
  constructor
  · rw [List.flatten_append]; exact demandPack_append.mpr ⟨a.pack,c.pack,h.2.2⟩
  · exact isPack_append.mpr ⟨a.paid,c.paid,h.1.1⟩
  · simp only [List.flatten_append, demandCover_append, covered_append, Finset.disjoint_union_left,
      Finset.disjoint_union_right]
    exact ⟨⟨a.separate,h.2.1.symm⟩,⟨h.1.2,c.separate⟩⟩
  · rw [List.flatten_append, demandCover_append, covered_append, demandCover_append, ← a.cover, ← c.cover]
    ac_rfl
  · intro B hm
    exact (List.mem_append.mp hm).elim (a.batch B) (c.batch B)
  · simpa only [List.flatten_append, List.length_append] using Nat.add_le_add a.paths c.paths
  · intro v
    simpa only [List.flatten_append, portLoad_append] using Nat.add_le_add (a.ports v) (c.ports v)
  · intro q hq
    rw [List.flatten_append] at hq
    rcases List.mem_append.mp hq with hm | hm
    · obtain ⟨p, hp, hz⟩ := a.origin q hm
      exact ⟨p,List.mem_append_left _ hp,hz⟩
    · obtain ⟨p, hp, hz⟩ := c.origin q hm
      exact ⟨p,List.mem_append_right _ hp,hz⟩
  · intro l hl
    exact (List.mem_append.mp hl).elim (a.singles l) (c.singles l)

private theorem many_classes (lab : V → J) (X : List (List (Demand G))) (d b : ℕ) (hb : 0 < b)
    (hp : DemandPack X.flatten) (hclass : ∀ B ∈ X, DisjointBatch B ∧
      ∃ i j, ∀ p ∈ B, lab p.a = i ∧ lab p.b = j)
    (hs : ∀ p ∈ X.flatten, p.verts.card ≤ d+1) :
    ∃ (D : List (List (Demand G))) (L : List (Piece G)), Grouping lab b X.flatten D L ∧
      D.length*b ≤ X.flatten.length + X.length*b ∧ L.length ≤ d*X.length := by
  induction X with
  | nil =>
    refine ⟨[], [], ?_, by simp, by simp⟩
    constructor <;> simp [Singles]
  | cons B X ih =>
    obtain ⟨hpB,hpX,hsep⟩ := demandPack_append.mp hp
    obtain ⟨hd,i,j,hl⟩ := hclass B (.head _)
    obtain ⟨D,L,hA,hD,hL⟩ := one_class lab B d b hb hpB hd i j hl
      (fun p h => hs p (List.mem_append_left _ h))
    obtain ⟨E,M,hC,hE,hM⟩ := ih hpX (fun B h => hclass B (.tail _ h))
      (fun p h => hs p (List.mem_append_right _ h))
    refine ⟨D++E,L++M,append hA hC hsep, ?_, ?_⟩
    · simp only [List.length_append, List.flatten_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
    · rw [List.length_append, List.length_cons, Nat.mul_add, Nat.mul_one]
      omega

private theorem perm_input {lab : V → J} {b : ℕ} {P Q : List (Demand G)}
    {D : List (List (Demand G))} {L : List (Piece G)} (h : Grouping lab b P D L) (e : P.Perm Q) :
    Grouping lab b Q D L := by
  refine ⟨h.pack,h.paid,h.separate,?_,h.batch,e.length_eq ▸ h.paths,?_,?_,h.singles⟩
  · rw [h.cover]; ext x; simp only [mem_demandCover,e.mem_iff]
  · intro v
    exact (h.ports v).trans_eq (e.countP_eq _)
  · intro q hq
    obtain ⟨p,hp,hz⟩ := h.origin q hq
    exact ⟨p,e.mem_iff.mp hp,hz⟩

/-- Counting ports is no more expensive than counting all path occurrences through `v`. -/
theorem portLoad_le_incidence [DecidableEq V] (P : List (Demand G)) (v : V) :
    portLoad P v ≤ P.countP (fun p => decide (v ∈ p.verts)) := by
  apply List.countP_mono_left
  intro p _ hp
  apply decide_eq_true
  simp only [decide_eq_true_eq] at hp
  rcases hp with h | h
  · exact h ▸ p.mem_verts.mpr p.walk.start_mem_support
  · exact h ▸ p.mem_verts.mpr p.walk.end_mem_support

end WeakGroups

/-- Group short demands with bounded vertex load. In this strengthened form, every batch
is nonempty and even, every retained demand is an input demand up to reversal, and *actual*
port loads never increase. Only one short path per color/label class can be lost to singles. -/
theorem weak_groups_exact [DecidableEq V] [Fintype J] (lab : V → J) (P : List (Demand G)) (d Δ b : ℕ)
    (hP : DemandPack P) (hshort : ∀ p ∈ P, p.verts.card ≤ d+1)
    (hload : ∀ v : V, P.countP (fun p => decide (v ∈ p.verts)) ≤ Δ) (hb : 0 < b) :
    ∃ (D : List (List (Demand G))) (L : List (Piece G)), WeakGroups.Grouping lab b P D L ∧
      D.length ≤ ((d+1)*Δ+1)*(Fintype.card J)^2 + P.length/b ∧
      L.length ≤ d * (((d+1)*Δ+1)*(Fintype.card J)^2) := by
  obtain ⟨X, hX, hn, hC⟩ := WeakGroups.color_classes lab P (d+1) Δ hshort hload
  have hpX : DemandPack X.flatten := (hX.pairwise_iff (fun h => Disjoint.symm h)).mpr hP
  obtain ⟨D,L,h,hd,hl⟩ := WeakGroups.many_classes lab X d b hb hpX hC
    (fun p hm => hshort p (hX.mem_iff.mp hm))
  have hcount := (Nat.le_div_iff_mul_le hb).mpr hd
  rw [Nat.add_mul_div_right _ _ hb, hX.length_eq, Nat.add_comm] at hcount
  exact ⟨D,L,WeakGroups.perm_input h hX,hcount.trans (Nat.add_le_add_right hn _),
    hl.trans (Nat.mul_le_mul_left d hn)⟩

/-- Flat client interface: exact disjoint covers, matching end labels, size at most `2*b`,
and at most one path paid singly per color and ordered label pair. -/
theorem weak_groups [DecidableEq V] [Fintype J] (lab : V → J) (P : List (Demand G)) (d Δ b : ℕ)
    (hP : DemandPack P) (hshort : ∀ p ∈ P, p.verts.card ≤ d+1)
    (hload : ∀ v : V, P.countP (fun p => decide (v ∈ p.verts)) ≤ Δ) (hb : 0 < b) :
    ∃ (D : List (List (Demand G))) (L : List (Piece G)),
      DemandPack D.flatten ∧ (∀ B ∈ D, DisjointBatch B) ∧ (∀ B ∈ D, LabelCycle lab B) ∧
      (∀ B ∈ D, B.length ≤ 2*b) ∧ IsPack L ∧ Disjoint (covered L) (demandCover D.flatten) ∧
      covered L ∪ demandCover D.flatten = demandCover P ∧ D.flatten.length ≤ P.length ∧
      (∀ v, portLoad D.flatten v ≤ Δ) ∧ D.length ≤ ((d+1)*Δ+1)*(Fintype.card J)^2 + P.length/b ∧
      L.length ≤ d * (((d+1)*Δ+1)*(Fintype.card J)^2) ∧ WeakGroups.Singles L := by
  obtain ⟨D,L,h,hd,hl⟩ := weak_groups_exact lab P d Δ b hP hshort hload hb
  exact ⟨D,L,h.pack,fun _ hm => (h.batch _ hm).1, fun _ hm => (h.batch _ hm).2.1,
    fun _ hm => (h.batch _ hm).2.2.2.2, h.paid, h.separate, h.cover_eq, h.paths,
    fun v => (h.ports v).trans ((WeakGroups.portLoad_le_incidence P v).trans (hload v)), hd, hl, h.singles⟩

end EG184
