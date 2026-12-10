import Submission.Kernel
import Submission.PoolRoutes

/-!
# Routing a list of batched requests through robust small-path oracles

`EG.RouteBatch.route` returns one simple path per occurrence of a request, in
order. The oracle may use a different graph and retain a different predicate
`keep` for each label. Edges are globally disjoint. The middle of a path
avoids the prescribed set for that request, and the *whole* vertex list of
every earlier, related path. In particular the middle lists in a batch are
mutually disjoint. To forbid future endpoints or data-path vertices as well,
include them in the prescribed sets. Endpoints themselves are exempt from
vertex deletions, but **not** from edge deletions.

All finsets are finite supports, so the ambient types need not be finite.
Endpoint incidences and transit occurrences are counted with multiplicity.
The path format `x :: (t ++ [y])` is for distinct endpoints; the adapter from
`HasPoolPath` takes exactly this nondegeneracy assumption.
-/

namespace EG.RouteBatch
open Finset SimpleGraph

variable {I V : Type*}

/-- A route record is just `(label, middle)`. -/
def word (x y : I → V) (a : I × List V) : List V := x a.1 :: (a.2 ++ [y a.1])

/-- Ordered endpoints, counted with multiplicity, including repeated labels. -/
def ends (x y : I → V) (D : List I) : List V := D.flatMap fun i ↦ [x i, y i]

/-- Transit occurrences, with multiplicity across the partial route list. -/
def interiors (P : List (I × List V)) : List V := P.flatMap Prod.snd

/-- A nontrivial simple path presented as a list of internal vertices. -/
structure PathOK (H : SimpleGraph V) (x y : V) (L : ℕ) (t : List V) : Prop where
  simple : (x :: (t ++ [y])).Nodup
  adjacent : (x :: (t ++ [y])).IsChain H.Adj
  short : t.length + 1 ≤ L

variable [DecidableEq V]

/-- The actual (unoriented) graph edges of the route. -/
def edges (x y : I → V) (a : I × List V) : Finset (Sym2 V) := (links (word x y a)).toFinset

/-- All edges already consumed. No incident edge is exempt from deletion. -/
def usedEdges (x y : I → V) (P : List (I × List V)) : Finset (Sym2 V) :=
  (P.flatMap fun a ↦ links (word x y a)).toFinset

/-- Deleted degree on an edge finset, defined even for infinite ambient vertex types. -/
def edgeDegree (E : Finset (Sym2 V)) (v : V) : ℕ := (E.filter fun e ↦ v ∈ e).card

/-- Vertices that have exhausted their transit allowance. -/
def saturated (Λ : ℕ) (P : List (I × List V)) : Finset V :=
  (interiors P).toFinset.filter fun v ↦ Λ ≤ (interiors P).count v

/-- Vertices on the whole support (endpoints included) of an earlier related path. -/
def past (x y : I → V) (rel : I → I → Prop) [DecidableRel rel] (i : I)
    (P : List (I × List V)) : Finset V :=
  ((P.filter fun a ↦ decide (rel i a.1)).flatMap (word x y)).toFinset

/-- The vertex deletion set supplied to the next small-path call. -/
def blocked (x y : I → V) (Z : I → Finset V) (rel : I → I → Prop) [DecidableRel rel]
    (Λ : ℕ) (i : I) (P : List (I × List V)) : Finset V := Z i ∪ saturated Λ P ∪ past x y rel i P

/-- A certificate for the route of the *whole list*, with the same order and multiplicities. -/
structure Solution (D : List I) (x y : I → V) (G : I → SimpleGraph V) (Z : I → Finset V)
    (keep : I → List V → Prop) (rel : I → I → Prop) (L Λ R : ℕ) (P : List (I × List V)) : Prop where
  order : P.map Prod.fst = D
  paths : ∀ a ∈ P, PathOK (G a.1) (x a.1) (y a.1) L a.2 ∧ keep a.1 a.2 ∧
    Disjoint a.2.toFinset (Z a.1)
  separate : P.Pairwise fun a c ↦ Disjoint (edges x y a) (edges x y c) ∧
    (rel c.1 a.1 → Disjoint c.2.toFinset (word x y a).toFinset)
  load : ∀ v, (interiors P).count v ≤ Λ
  endpoint : ∀ v, (ends x y D).count v ≤ R

/-- Deleted degree in a core is bounded by deleted degree in its ambient edge finset. -/
theorem degreeOn_fromEdgeSet_le (E : Finset (Sym2 V)) (S : Finset V) (v : V) :
    degreeOn (fromEdgeSet (E : Set (Sym2 V))) S v ≤ edgeDegree E v := by
  apply card_le_card_of_injOn (fun w ↦ s(v,w))
  · intro w hw
    exact mem_filter.mpr ⟨((fromEdgeSet_adj _).mp (mem_filter.mp hw).2).1, Sym2.mem_iff.mpr (Or.inl rfl)⟩
  · intro w _ u _ he
    exact Sym2.congr_right.mp he

/-- Extra deleted edges from earlier phases can be charged separately. -/
theorem edgeDegree_union_le (E E' : Finset (Sym2 V)) (v : V) :
    edgeDegree (E ∪ E') v ≤ edgeDegree E v + edgeDegree E' v := by
  rw [edgeDegree, filter_union]
  exact card_union_le _ _

/-- A route contributes at most one used incidence per endpoint and two per
transit occurrence. This list inequality doesn't even require simplicity. -/
private theorem countP_links_le (v x y : V) (t : List V) :
    (links (x :: (t ++ [y]))).countP (fun e ↦ decide (v ∈ e)) ≤
      2 * t.count v + [x,y].count v := by
  have inc (a b : V) : (if v ∈ s(a,b) then 1 else 0 : ℕ) ≤
      (if a = v then 1 else 0) + (if b = v then 1 else 0) := by
    simp only [Sym2.mem_iff]
    split_ifs <;> grind
  induction t generalizing x with
  | nil =>
    change [s(x,y)].countP _ ≤ 2 * [].count v + [x,y].count v
    have h := inc x y
    simp only [List.countP_cons, List.countP_nil, decide_eq_true_eq, List.count_cons,
      beq_iff_eq, List.count_nil]
    omega
  | cons w t ih =>
    change (s(x,w) :: links (w :: (t ++ [y]))).countP _ ≤ _
    have h := ih w
    have hc := inc x w
    simp only [List.countP_cons, decide_eq_true_eq, List.count_cons, beq_iff_eq] at h ⊢
    omega

private theorem edgeDegree_toFinset_le (l : List (Sym2 V)) (v : V) :
    edgeDegree l.toFinset v ≤ l.countP (fun e ↦ decide (v ∈ e)) := by
  rw [edgeDegree, List.countP_eq_length_filter, List.filter_toFinset]
  exact (l.filter (fun e ↦ decide (v ∈ e))).toFinset_card_le

/-- Global degree accounting for a partial family. The right side counts
occurrences, not distinct requests or vertices. -/
theorem incidence_le (x y : I → V) (P : List (I × List V)) (v : V) :
    edgeDegree (usedEdges x y P) v ≤ 2 * (interiors P).count v + (ends x y (P.map Prod.fst)).count v := by
  apply (edgeDegree_toFinset_le _ v).trans
  induction P with
  | nil => simp [interiors, ends]
  | cons a P ih =>
    have ha := countP_links_le v (x a.1) (y a.1) a.2
    change (links (word x y a) ++ P.flatMap _).countP _ ≤
      2 * (a.2 ++ interiors P).count v + ([x a.1,y a.1] ++ ends x y (P.map Prod.fst)).count v
    simp only [List.countP_append, List.count_append]
    change (links (word x y a)).countP _ ≤ _ at ha
    omega

variable {D : List I} {x y : I → V} {G : I → SimpleGraph V} {Z : I → Finset V}
    {keep : I → List V → Prop} {rel : I → I → Prop} {L Λ R : ℕ} {P : List (I × List V)}

/-- The actual maximum degree budget of the consumed graph. -/
theorem Solution.degree (h : Solution D x y G Z keep rel L Λ R P) (v : V) :
    edgeDegree (usedEdges x y P) v ≤ 2*Λ + R := by
  have hi := incidence_le x y P v
  rw [h.order] at hi
  exact hi.trans (Nat.add_le_add (Nat.mul_le_mul_left _ (h.load v)) (h.endpoint v))

private theorem length_flatMap_le {α β : Type*} {Q : List α} {f : α → List β} {k : ℕ}
    (hf : ∀ a ∈ Q, (f a).length ≤ k) : (Q.flatMap f).length ≤ Q.length * k := by
  induction Q with
  | nil => simp
  | cons a Q ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have h := ih (fun b hb ↦ hf b (List.mem_cons_of_mem _ hb))
    have := hf a List.mem_cons_self
    omega

/-- Every saturated vertex pays for `Λ` distinct transit occurrences. -/
theorem saturated_card_le (hΛ : 0 < Λ) (hL : ∀ a ∈ P, a.2.length ≤ L) :
    (saturated Λ P).card ≤ P.length * L / Λ := by
  apply (Nat.le_div_iff_mul_le hΛ).mpr
  calc
    _ = ∑ _v ∈ saturated Λ P, Λ := by simp
    _ ≤ ∑ v ∈ saturated Λ P, (interiors P).count v :=
      sum_le_sum fun _ hv ↦ (mem_filter.mp hv).2
    _ ≤ ∑ v ∈ (interiors P).toFinset, (interiors P).count v :=
      sum_le_sum_of_subset (filter_subset _ _)
    _ = (interiors P).length := List.sum_toFinset_count_eq_length _
    _ ≤ P.length * L := length_flatMap_le hL

/-- A numerical bound on the actual finite saturation set of a solution. -/
theorem Solution.saturated_card (h : Solution D x y G Z keep rel L Λ R P) (hΛ : 0 < Λ) :
    (saturated Λ P).card ≤ D.length * L / Λ := by
  have hlen : P.length = D.length := by rw [← h.order, List.length_map]
  rw [← hlen]
  exact saturated_card_le hΛ (fun a ha ↦ Nat.le_of_succ_le (h.paths a ha).1.short)

/-- Cardinality budget at the next call, expressed in terms of the *actual*
number of preceding related labels and length of the partial list. -/
theorem blocked_card_le [DecidableRel rel] (i : I) (hΛ : 0 < Λ)
    (hL : ∀ a ∈ P, a.2.length + 1 ≤ L) :
    (blocked x y Z rel Λ i P).card ≤ (Z i).card + P.length*L/Λ +
      ((P.map Prod.fst).filter (fun j ↦ decide (rel i j))).length*(L+1) := by
  let Q := P.filter fun a ↦ decide (rel i a.1)
  have hQ : ((P.map Prod.fst).filter (fun j ↦ decide (rel i j))).length = Q.length := by
    rw [List.filter_map, List.length_map]; rfl
  have hpart : (past x y rel i P).card ≤ Q.length * (L+1) := by
    apply (Q.flatMap (word x y)).toFinset_card_le.trans
    apply length_flatMap_le
    intro a ha
    have := hL a (List.mem_filter.mp ha).1
    simp [word]; omega
  rw [hQ]
  exact (card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add_left
      (saturated_card_le hΛ (fun a ha ↦ Nat.le_of_succ_le (hL a ha))) _)) hpart)

/-- Membership in the saturation set is exactly the load test if `Λ > 0`. -/
theorem mem_saturated {v : V} (hΛ : 0 < Λ) :
    v ∈ saturated Λ P ↔ Λ ≤ (interiors P).count v :=
  ⟨fun hv ↦ (mem_filter.mp hv).2, fun hv ↦
    mem_filter.mpr ⟨List.mem_toFinset.mpr (List.count_pos_iff.mp (hΛ.trans_le hv)), hv⟩⟩

/-- In particular deleting `usedEdges` deletes *every* earlier route edge. -/
theorem edges_subset_used {a : I × List V} (ha : a ∈ P) : edges x y a ⊆ usedEdges x y P :=
  fun _ he ↦ List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨a, ha, List.mem_toFinset.mp he⟩)

/-- Earlier related routes contribute their full support, not just their middles. -/
theorem word_subset_past [DecidableRel rel] {a : I × List V} {i : I}
    (ha : a ∈ P) (hr : rel i a.1) : (word x y a).toFinset ⊆ past x y rel i P :=
  fun _ hv ↦ List.mem_toFinset.mpr (List.mem_flatMap.mpr
    ⟨a, List.mem_filter.mpr ⟨ha, decide_eq_true hr⟩, List.mem_toFinset.mp hv⟩)

/-- The induction's extension step. The cap applies only to transit load;
new endpoints may be previously saturated or lie on earlier paths. -/
theorem Solution.snoc [DecidableRel rel] (h : Solution D x y G Z keep rel L Λ R P)
    {i : I} {t : List V} (hΛ : 0 < Λ) (ht : PathOK (G i) (x i) (y i) L t) (hk : keep i t)
    (hclear : Disjoint t.toFinset (blocked x y Z rel Λ i P))
    (hed : Disjoint (edges x y (i,t)) (usedEdges x y P))
    (hend : ∀ v, (ends x y (D ++ [i])).count v ≤ R) :
    Solution (D ++ [i]) x y G Z keep rel L Λ R (P ++ [(i,t)]) := by
  obtain ⟨hu, hpast⟩ := disjoint_union_right.mp hclear
  obtain ⟨hz, hsat⟩ := disjoint_union_right.mp hu
  refine ⟨by simp [h.order], ?_, ?_, ?_, hend⟩
  · intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact h.paths a ha
    · obtain rfl := List.mem_singleton.mp ha
      exact ⟨ht, hk, hz⟩
  · apply List.pairwise_append.mpr ⟨h.separate, List.pairwise_singleton .., ?_⟩
    intro a ha c hc
    obtain rfl := List.mem_singleton.mp hc
    exact ⟨(hed.mono_right (edges_subset_used ha)).symm,
      fun hr ↦ hpast.mono_right (word_subset_past ha hr)⟩
  · intro v
    simp only [interiors, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.count_append]
    change (interiors P).count v + t.count v ≤ Λ
    by_cases hv : v ∈ t
    · have hlt : (interiors P).count v < Λ := lt_of_not_ge fun hge ↦
        disjoint_left.mp hsat (List.mem_toFinset.mpr hv) ((mem_saturated hΛ).mpr hge)
      have hn : t.Nodup := ht.simple.tail.of_append_left
      have h1 := List.nodup_iff_count_le_one.mp hn v
      omega
    · simpa [List.count_eq_zero_of_not_mem hv] using h.load v

/-- **Sequential routing for batched requests.** The relation is read
`rel later earlier`; for actual batches take equality of batch IDs. Neither
an equivalence relation nor a list of distinct request labels is required.
`keep` records any additional property that the small-path oracle guarantees. -/
theorem route (D : List I) (x y : I → V) (G : I → SimpleGraph V) (Z : I → Finset V)
    (keep : I → List V → Prop) (rel : I → I → Prop) [DecidableRel rel]
    {m L Λ R p b d0 z0 : ℕ}
    (hm : D.length ≤ m) (hΛ : 0 < Λ) (hend : ∀ v, (ends x y D).count v ≤ R)
    (hZ : ∀ i ∈ D, (Z i).card ≤ p)
    (hbatch : ∀ pre i post, D = pre ++ i :: post → (pre.filter (fun j ↦ decide (rel i j))).length ≤ b)
    (hd : 2*Λ + R ≤ d0) (hz : p + m*L/Λ + b*(L+1) ≤ z0)
    (oracle : ∀ i ∈ D, ∀ (E : Finset (Sym2 V)) (F : Finset V),
      (∀ v, edgeDegree E v ≤ d0) → F.card ≤ z0 →
      ∃ t : List V, PathOK (G i) (x i) (y i) L t ∧ keep i t ∧
        Disjoint t.toFinset F ∧ Disjoint (edges x y (i,t)) E) :
    ∃ P : List (I × List V), Solution D x y G Z keep rel L Λ R P := by
  induction D using List.reverseRecOn with
  | nil => exact ⟨[], rfl, by simp, by simp, by simp [interiors], hend⟩
  | append_singleton pre i ih =>
    have hm' : pre.length ≤ m := by simp at hm; omega
    have hin {j : I} (hj : j ∈ pre) : j ∈ pre ++ [i] := List.mem_append_left _ hj
    have hi : i ∈ pre ++ [i] := by simp
    have he' (v : V) : (ends x y pre).count v ≤ R := by
      have he := hend v
      simp only [ends, List.flatMap_append, List.count_append] at he
      exact (Nat.le_add_right ..).trans he
    obtain ⟨P, hP⟩ := ih hm' he' (fun j hj ↦ hZ j (hin hj)) (fun q j r he ↦
      hbatch q j (r ++ [i]) (by simp [he, List.append_assoc])) (fun j hj ↦ oracle j (hin hj))
    have hlen : P.length = pre.length := by rw [← hP.order, List.length_map]
    have hb := blocked_card_le (x := x) (y := y) (Z := Z) (rel := rel) i hΛ
      (fun a ha ↦ (hP.paths a ha).1.short)
    rw [hP.order, hlen] at hb
    have hroom : (blocked x y Z rel Λ i P).card ≤ z0 := hb.trans <| le_trans
      (Nat.add_le_add (Nat.add_le_add (hZ i hi) (Nat.div_le_div_right (Nat.mul_le_mul_right L hm')))
        (Nat.mul_le_mul_right (L+1) (hbatch pre i [] rfl))) hz
    obtain ⟨t, ht, hk, hv, he⟩ := oracle i hi _ _ (fun v ↦ (hP.degree v).trans hd) hroom
    exact ⟨P ++ [(i,t)], hP.snoc hΛ ht hk hv he hend⟩

/- Reading the certificate. -/

/-- For batch classes this discharges the prefix hypothesis directly from a
bound of `b + 1` total occurrences per class (the current request counts once). -/
theorem earlier_le_of_batch_size [DecidableRel rel] {b : ℕ}
    (hrefl : ∀ i ∈ D, rel i i)
    (hB : ∀ i ∈ D, (D.filter (fun j ↦ decide (rel i j))).length ≤ b + 1) :
    ∀ pre i post, D = pre ++ i :: post → (pre.filter (fun j ↦ decide (rel i j))).length ≤ b := by
  intro pre i post he
  have hi : i ∈ D := by simp [he]
  have h := hB i hi
  simp only [he, List.filter_append, List.filter_cons, decide_eq_true_eq, hrefl i hi,
    if_true, List.length_append, List.length_cons] at h
  omega

omit [DecidableEq V] in
/-- The path's own terminals are both absent from its middle, independently of any guard. -/
theorem PathOK.ne_ends {H : SimpleGraph V} {u w v : V} {t : List V}
    (h : PathOK H u w L t) (hv : v ∈ t) : v ≠ u ∧ v ≠ w := by
  refine ⟨fun he ↦ h.simple.notMem (he ▸ List.mem_append_left [w] hv), ?_⟩
  intro he
  exact List.disjoint_left.mp h.simple.tail.disjoint hv (List.mem_singleton.mpr he)

/-- The middle always lies inside the full vertex list. -/
theorem middle_subset_word (x y : I → V) (a : I × List V) :
    a.2.toFinset ⊆ (word x y a).toFinset := by
  intro v hv
  exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_toFinset.mp hv)))

/-- All edges are pairwise disjoint, without a batch restriction. -/
theorem Solution.edge_disjoint (h : Solution D x y G Z keep rel L Λ R P) :
    P.Pairwise fun a c ↦ Disjoint (edges x y a) (edges x y c) := h.separate.imp (·.1)

/-- Optional way to prepare the guards in advance: include both endpoints
of every related later label, even before its path is drawn. This conservative
version includes earlier related labels' endpoints too. -/
def withBatchEnds (D : List I) (x y : I → V) (Z : I → Finset V) (rel : I → I → Prop)
    [DecidableRel rel] (i : I) : Finset V :=
  Z i ∪ (ends x y (D.filter (fun j ↦ decide (rel j i)))).toFinset

/-- The optional endpoint guard keeps all originally prescribed deletions. -/
theorem subset_withBatchEnds [DecidableRel rel] (i : I) :
    Z i ⊆ withBatchEnds D x y Z rel i := subset_union_left

/-- Both endpoints of a related request are protected, without any distinctness assumption. -/
theorem mem_withBatchEnds [DecidableRel rel] {i j : I} (hj : j ∈ D) (hr : rel j i) :
    x j ∈ withBatchEnds D x y Z rel i ∧ y j ∈ withBatchEnds D x y Z rel i := by
  have hmem : j ∈ D.filter (fun k ↦ decide (rel k i)) := List.mem_filter.mpr ⟨hj, decide_eq_true hr⟩
  constructor <;> apply mem_union_right _ <| List.mem_toFinset.mpr <| List.mem_flatMap.mpr ⟨j, hmem, ?_⟩
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ List.mem_cons_self

/-- Cost of guarding all endpoints, useful if the input guards do not already do so. -/
theorem withBatchEnds_card [DecidableRel rel] (i : I) :
    (withBatchEnds D x y Z rel i).card ≤ (Z i).card +
      (D.filter (fun j ↦ decide (rel j i))).length * 2 := by
  let Q := D.filter (fun j ↦ decide (rel j i))
  apply (card_union_le _ _).trans <| Nat.add_le_add_left ?_ _
  exact (ends x y Q).toFinset_card_le.trans (length_flatMap_le (fun _ _ ↦ le_rfl))

/-- The output already has disjoint related middles without prescribing any endpoints. -/
theorem Solution.interiors_disjoint (h : Solution D x y G Z keep rel L Λ R P) :
    P.Pairwise fun a c ↦ rel c.1 a.1 → Disjoint a.2.toFinset c.2.toFinset :=
  h.separate.imp fun {a _} hh hr ↦ ((hh.2 hr).mono_right (middle_subset_word x y a)).symm

/-- A symmetric, whole-support guarantee once the future prescribed endpoints
are protected. Coincident endpoints of *different requests* cause no problem:
only interiors are claimed disjoint from the other path. The guards do not
need to explicitly include the request's own two endpoints. -/
theorem Solution.batch_separate (h : Solution D x y G Z keep rel L Λ R P)
    (guard : ∀ i ∈ D, ∀ j ∈ D, rel j i →
      x j ∈ Z i ∪ {x i, y i} ∧ y j ∈ Z i ∪ {x i, y i}) :
    P.Pairwise fun a c ↦ rel c.1 a.1 →
      Disjoint a.2.toFinset (word x y c).toFinset ∧ Disjoint c.2.toFinset (word x y a).toFinset := by
  apply h.separate.imp_of_mem
  intro a c ha hc hsep hr
  have hi {s : I × List V} (hs : s ∈ P) : s.1 ∈ D := h.order ▸ List.mem_map_of_mem hs
  obtain ⟨hx, hy⟩ := guard a.1 (hi ha) c.1 (hi hc) hr
  have hac := ((hsep.2 hr).mono_right (middle_subset_word x y a)).symm
  refine ⟨disjoint_left.mpr ?_, hsep.2 hr⟩
  intro v hv hw
  obtain ⟨pn, _, hz⟩ := h.paths a ha
  have hn := pn.ne_ends (List.mem_toFinset.mp hv)
  have hf : v ∉ Z a.1 ∪ {x a.1, y a.1} := by
    simp [disjoint_left.mp hz hv, hn.1, hn.2]
  simp only [List.mem_toFinset, word, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hw
  rcases hw with he | hm | he
  · exact hf (he ▸ hx)
  · exact disjoint_left.mp hac hv (List.mem_toFinset.mpr hm)
  · exact hf (he ▸ hy)

/-- Unique labels let a consumer use a function `I → List V` in place of the
zipped output, without changing the list or any edges. Not needed for `route`. -/
theorem Solution.exists_mid (h : Solution D x y G Z keep rel L Λ R P) (hd : D.Nodup) :
    ∃ mid : I → List V, P = D.map (fun i ↦ (i,mid i)) := by
  classical
  let mid (i : I) := if hi : ∃ t, (i,t) ∈ P then hi.choose else []
  have hij := List.inj_on_of_nodup_map (h.order.symm ▸ hd)
  refine ⟨mid, ?_⟩
  rw [← h.order, List.map_map]
  conv_lhs => rw [← List.map_id P]
  apply List.map_congr_left
  intro a ha
  have he : ∃ t, (a.1,t) ∈ P := ⟨a.2, ha⟩
  exact hij ha (show (a.1,mid a.1) ∈ P by simpa only [mid, dif_pos he] using he.choose_spec) rfl

/- Walk and edge-multiset interfaces. -/

omit [DecidableEq V] in
/-- Realize a certified list as a Mathlib simple walk, preserving its exact edges. -/
theorem PathOK.exists_walk {H : SimpleGraph V} {u w : V} {t : List V}
    (h : PathOK H u w L t) : ∃ q : H.Walk u w, q.IsPath ∧ q.length ≤ L ∧
      q.support = u :: (t ++ [w]) ∧ q.edges = links (u :: (t ++ [w])) := by
  let q := Walk.ofSupport (u :: (t ++ [w])) (by simp) h.adjacent
  let q' : H.Walk u w := q.copy rfl (by simp)
  have hs : q'.support = u :: (t ++ [w]) :=
    (Walk.support_copy q _ _).trans (Walk.support_ofSupport _ _)
  have hlen := q'.length_support
  rw [hs, List.length_cons, List.length_append, List.length_singleton] at hlen
  have hshort := h.short
  refine ⟨q', q'.isPath_def.mpr (hs ▸ h.simple), by omega, hs, ?_⟩
  rw [Walk.edges_eq_zipWith_support, hs]; rfl

/-- All edge occurrences are distinct *even as one concatenated list*. -/
theorem Solution.links_nodup (h : Solution D x y G Z keep rel L Λ R P) :
    (P.flatMap fun a ↦ links (word x y a)).Nodup := by
  apply List.nodup_flatMap.mpr
  constructor
  · intro a ha
    obtain ⟨q, hp, _, _, he⟩ := (h.paths a ha).1.exists_walk
    exact he ▸ hp.isTrail.edges_nodup
  · apply h.edge_disjoint.imp
    intro a c hd
    exact List.disjoint_left.mpr fun _ he he' ↦ disjoint_left.mp hd
      (List.mem_toFinset.mpr he) (List.mem_toFinset.mpr he')

/-- No multiplicities are lost by passing from the `EG.links` list to `usedEdges`. -/
theorem Solution.used_val (h : Solution D x y G Z keep rel L Λ R P) :
    (↑(P.flatMap fun a ↦ links (word x y a)) : Multiset (Sym2 V)) = (usedEdges x y P).val := by
  rw [usedEdges, List.toFinset_val, h.links_nodup.dedup]

/-- Every actual used edge belongs to the allowed graph of its request. -/
theorem Solution.usedEdges_subset (h : Solution D x y G Z keep rel L Λ R P) {E : Set (Sym2 V)}
    (hg : ∀ i ∈ D, (G i).edgeSet ⊆ E) : (usedEdges x y P : Set (Sym2 V)) ⊆ E := by
  intro e he
  obtain ⟨a, ha, he⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp he)
  obtain ⟨q, _, _, _, hq⟩ := (h.paths a ha).1.exists_walk
  exact hg a.1 (h.order ▸ List.mem_map_of_mem ha) (q.edges_subset_edgeSet (hq.symm ▸ he))

/-- The multiset bound consumed by exact edge-decomposition arguments. Only
edges of the actual routes need to be in the available edge finset. -/
theorem Solution.used_le (h : Solution D x y G Z keep rel L Λ R P) {E : Finset (Sym2 V)}
    (hg : ∀ a ∈ P, edges x y a ⊆ E) :
    (↑(P.flatMap fun a ↦ links (word x y a)) : Multiset (Sym2 V)) ≤ E.val := by
  rw [h.used_val, val_le_iff]
  intro e he
  obtain ⟨a, ha, he⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp he)
  exact hg a ha (List.mem_toFinset.mpr he)

/-- Total number of consumed edges, with no double counting. -/
theorem Solution.usedEdges_card (h : Solution D x y G Z keep rel L Λ R P) :
    (usedEdges x y P).card ≤ D.length * L := by
  rw [← h.order, List.length_map]
  apply (P.flatMap fun a ↦ links (word x y a)).toFinset_card_le.trans <| length_flatMap_le ?_
  intro a ha
  simpa [word, links] using (h.paths a ha).1.short

omit [DecidableEq V] in
/-- A Mathlib simple walk between distinct terminals yields exactly the list
representation used by the batch oracle. -/
theorem middle_of_walk {H : SimpleGraph V} {u w : V} (q : H.Walk u w) (hne : u ≠ w)
    (hp : q.IsPath) (hL : q.length ≤ L) : ∃ t, q.support = u :: (t ++ [w]) ∧
      q.edges = links (u :: (t ++ [w])) ∧ PathOK H u w L t := by
  obtain ⟨v, huv, q', rfl⟩ := Walk.exists_eq_cons_of_ne hne q
  let t := q'.support.dropLast
  have hs : (Walk.cons huv q').support = u :: (t ++ [w]) := by rw [Walk.support_cons, q'.dropLast_support_concat]
  have hl := (Walk.cons huv q').length_support
  rw [hs, List.length_cons, List.length_append, List.length_singleton] at hl
  refine ⟨t, hs, ?_, hs ▸ hp.support_nodup, hs ▸ (Walk.cons huv q').isChain_adj_support, by omega⟩
  rw [Walk.edges_eq_zipWith_support, hs]; rfl

/-- Use a small-path certificate from `EG.poolRouter` or `EG.cutDense_shortPath`
as an answer to `route`'s list oracle. Diagonal pairs in `E`, if supplied,
cannot occur in a graph path, so deleting `fromEdgeSet ↑E` suffices. -/
theorem oracle_of_hasPoolPath {i : I} {E : Finset (Sym2 V)} {B F : Finset V} {d : ℝ}
    (hne : x i ≠ y i) (hL : 2 * ⌈8 / d⌉₊ + 2 ≤ L)
    (h : HasPoolPath (G i) (fromEdgeSet (E : Set (Sym2 V))) B F d (x i) (y i)) :
    ∃ t : List V, PathOK (G i) (x i) (y i) L t ∧ (∀ v ∈ t, v ∈ B) ∧
      Disjoint t.toFinset F ∧ Disjoint (edges x y (i,t)) E := by
  obtain ⟨q, hp, hlen, hinner, hedge⟩ := h
  obtain ⟨t, hs, he, ht⟩ := middle_of_walk q hne hp (hlen.trans hL)
  have hin {v : V} (hv : v ∈ t) : v ∈ B ∧ v ∉ F := by
    have hv' : v ∈ q.support := hs.symm ▸ List.mem_cons_of_mem _ (List.mem_append_left _ hv)
    exact hinner v hv' (ht.ne_ends hv).1 (ht.ne_ends hv).2
  refine ⟨t, ht, fun _ hv ↦ (hin hv).1, disjoint_left.mpr (fun _ hv ↦ (hin (List.mem_toFinset.mp hv)).2),
    disjoint_left.mpr ?_⟩
  intro e her hE
  have heq : e ∈ q.edges := he.symm ▸ List.mem_toFinset.mp her
  apply Set.disjoint_left.mp hedge (Walk.mem_edgeSet.mpr heq)
  rw [edgeSet_fromEdgeSet]
  exact ⟨hE, (G i).not_isDiag_of_mem_edgeSet (q.edges_subset_edgeSet heq)⟩

/-- Ready-to-use deterministic oracle for a cut-dense core. The application
of `degreeOn_fromEdgeSet_le` is internal to this adapter. Pool routers use
`oracle_of_hasPoolPath` the same way, with their own test-hitting threshold. -/
theorem cutDense_oracle {i : I} [DecidableRel (G i).Adj] (S : Finset V) (d : ℝ)
    (hdense : CutDense (G i) S d) (hd : 0 < d) (hd1 : d ≤ 1) (hs : 2 ≤ S.card)
    (hx : x i ∈ S) (hy : y i ∈ S) (hne : x i ≠ y i) (hL : 2 * ⌈8 / d⌉₊ + 2 ≤ L)
    {d0 z0 : ℕ} (hroom : ((z0 + 2*d0 : ℕ) : ℝ) < d^2 * S.card / 4)
    (E : Finset (Sym2 V)) (F : Finset V) (hdeg : ∀ v, edgeDegree E v ≤ d0) (hF : F.card ≤ z0) :
    ∃ t : List V, PathOK (G i) (x i) (y i) L t ∧ (∀ v ∈ t, v ∈ S) ∧
      Disjoint t.toFinset F ∧ Disjoint (edges x y (i,t)) E := by
  apply oracle_of_hasPoolPath hne hL
  exact cutDense_shortPath (G i) S d hdense hd hd1 hs F _ d0
    (fun v _ ↦ (degreeOn_fromEdgeSet_le E S v).trans (hdeg v))
    ((Nat.cast_le (α := ℝ)).mpr (Nat.add_le_add_right hF _ ) |>.trans_lt hroom) _ hx _ hy

end EG.RouteBatch
