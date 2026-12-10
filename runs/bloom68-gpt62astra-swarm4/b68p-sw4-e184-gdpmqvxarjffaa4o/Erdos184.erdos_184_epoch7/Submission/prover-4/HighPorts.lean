import Submission.HighBase

/-!
# Reserving and assigning endpoint ports

`portSystem` reserves three contacts per source with bounded load in the reservoir.
The reservation does not depend on the primary paths. `PortSystem.lifts` then assigns
contacts to actual endpoint occurrences, never spending a reserved edge twice.
-/

namespace EG.High

open Finset SimpleGraph
open scoped BigOperators

universe u v w
variable {V : Type u} {I : Type v} {κ : Type w}

/-- A reservation for `S`, using only available neighbors in `R`. The incoming bound
counts sources, not paths: the latter will be assigned distinct slots later. -/
structure PortSystem (S R : Finset V) (N : V → Finset V) (B : ℕ) where
  K : V → Finset V
  disj : Disjoint S R
  subset_N : ∀ x, K x ⊆ N x
  subset_R : ∀ x, K x ⊆ R
  card_eq : ∀ x ∈ S, (K x).card = 3
  off : ∀ x ∉ S, K x = ∅
  incoming_le (y : V) [DecidablePred fun x => y ∈ K x] : (S.filter fun x => y ∈ K x).card ≤ B

variable {S R : Finset V} {N : V → Finset V} {B L : ℕ}

/-- A reservation for an empty source set, with no size or positivity hypotheses. -/
def PortSystem.empty (R : Finset V) (N : V → Finset V) (B : ℕ) : PortSystem ∅ R N B where
  K := fun _ => ∅
  disj := disjoint_bot_left
  subset_N := fun _ => empty_subset _
  subset_R := fun _ => empty_subset _
  card_eq := by simp
  off := by simp
  incoming_le := by simp

open scoped Classical in
/-- All reserved edges, including the slots that may never be assigned to a path. -/
noncomputable def PortSystem.reserved (P : PortSystem S R N B) : Finset (Sym2 V) :=
  S.biUnion fun x => (P.K x).image fun y => s(x,y)

theorem PortSystem.mem_reserved {P : PortSystem S R N B} {e : Sym2 V} :
    e ∈ P.reserved ↔ ∃ x ∈ S, ∃ y ∈ P.K x, s(x,y) = e := by
  classical simp [reserved]

/-- Unfold `reserved` with the caller's decision procedure. -/
theorem PortSystem.reserved_eq [DecidableEq (Sym2 V)] (P : PortSystem S R N B) :
    P.reserved = S.biUnion fun x => (P.K x).image fun y => s(x,y) := by
  ext e
  simp [reserved]

@[simp] theorem PortSystem.reserved_empty (P : PortSystem (∅ : Finset V) R N B) : P.reserved = ∅ := by
  simp [reserved]

theorem PortSystem.card_reserved_le (P : PortSystem S R N B) : P.reserved.card ≤ 3 * S.card := by
  classical
  rw [Nat.mul_comm]
  exact card_biUnion_le_card_mul _ _ _ fun x hx => card_image_le.trans (P.card_eq x hx).le

/-- The only possible orientations of a reserved edge. -/
theorem PortSystem.mk_mem_reserved (P : PortSystem S R N B) {x y : V} :
    s(x,y) ∈ P.reserved ↔ (x ∈ S ∧ y ∈ P.K x) ∨ (y ∈ S ∧ x ∈ P.K y) := by
  constructor
  · intro h
    obtain ⟨u, hu, v, hv, he⟩ := mem_reserved.mp h
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨hu, hv⟩
    · exact Or.inr ⟨hu, hv⟩
  · rintro (⟨hx, hy⟩ | ⟨hy, hx⟩)
    · exact mem_reserved.mpr ⟨x, hx, y, hy, rfl⟩
    · exact mem_reserved.mpr ⟨y, hy, x, hx, Sym2.eq_swap⟩

/-- Reserving these edges costs a router at most `max 3 B` used neighbors per vertex,
regardless of the pool `T` in which it tracks its used neighbors. -/
theorem PortSystem.card_reserved_neighbors_le (P : PortSystem S R N B) (T : Finset V) (x : V)
    [DecidablePred fun y => s(x,y) ∈ P.reserved] :
    (T.filter fun y => s(x,y) ∈ P.reserved).card ≤ max 3 B := by
  classical
  by_cases hx : x ∈ S
  · refine (card_le_card (t := P.K x) ?_).trans ((P.card_eq x hx).le.trans (le_max_left ..))
    intro y hy
    rcases P.mk_mem_reserved.mp (mem_filter.mp hy).2 with ⟨_, h⟩ | ⟨_, h⟩
    · exact h
    · exact (Finset.disjoint_left.mp P.disj hx (P.subset_R _ h)).elim
  · refine (card_le_card (t := S.filter fun y => x ∈ P.K y) ?_).trans ((P.incoming_le x).trans (le_max_right ..))
    intro y hy
    exact mem_filter.mpr ((P.mk_mem_reserved.mp (mem_filter.mp hy).2).resolve_left (fun h => hx h.1))

/-- Reserve three slots greedily. The multiplication-only room condition even allows
equality; in particular `3 * S.card / B + 3 < L` is more than sufficient. -/
theorem nonempty_portSystem (S R : Finset V) (N : V → Finset V) (hSR : Disjoint S R)
    (hNR : ∀ x ∈ S, N x ⊆ R) (hL : ∀ x ∈ S, L ≤ (N x).card) (hB : 0 < B)
    (hroom : 3 * S.card + 3 * B ≤ L * B) : Nonempty (PortSystem S R N B) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨PortSystem.empty R N B⟩
  | @insert x T hx ih =>
    have sub : T ⊆ insert x T := subset_insert _ _
    have hroomT : 3 * T.card + 3 * B ≤ L * B :=
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ (card_le_card sub)) _).trans hroom
    obtain ⟨P⟩ := ih (hSR.mono_left sub) (fun t ht => hNR t (sub ht))
      (fun t ht => hL t (sub ht)) hroomT
    -- Each saturated neighbor accounts for B previously reserved incidences.
    let A := (N x).filter fun y => B ≤ (T.filter fun t => y ∈ P.K t).card
    have hA : A.card * B ≤ T.card * 3 := by
      apply card_mul_le_card_mul (fun y t => y ∈ P.K t) (fun y hy => (mem_filter.mp hy).2)
      intro t ht
      refine (card_le_card (t := P.K t) ?_).trans (P.card_eq t ht).le
      exact fun y hy => (mem_filter.mp hy).2
    have hspace : A.card + 3 ≤ L := by
      apply Nat.le_of_mul_le_mul_right _ hB
      rw [Nat.add_mul]
      exact (Nat.add_le_add_right hA _).trans (by simpa [Nat.mul_comm] using hroomT)
    have have_three : 3 ≤ (N x \ A).card := by
      have := le_card_sdiff A (N x)
      have := hL x (mem_insert_self ..)
      omega
    obtain ⟨C, hC, hc⟩ := exists_subset_card_eq have_three
    let K (t : V) := if t = x then C else P.K t
    have cx : C ⊆ N x := hC.trans sdiff_subset
    refine ⟨{ K := K, disj := hSR, subset_N := ?_, subset_R := ?_, card_eq := ?_, off := ?_,
              incoming_le := ?_ }⟩
    · intro t
      by_cases h : t = x
      · simpa [K, h] using cx
      · simpa [K, h] using P.subset_N t
    · intro t
      by_cases h : t = x
      · simpa [K, h] using cx.trans (hNR x (mem_insert_self ..))
      · simpa [K, h] using P.subset_R t
    · intro t ht
      by_cases h : t = x
      · simpa [K, h] using hc
      · simpa [K, h] using P.card_eq t ((mem_insert.mp ht).resolve_left h)
    · intro t ht
      have h := not_or.mp (mt mem_insert.mpr ht)
      simp [K, h.1, P.off t h.2]
    · intro y d
      have eq : T.filter (fun t => y ∈ K t) = T.filter (fun t => y ∈ P.K t) := by
        apply filter_congr
        intro t ht
        simp [K, ne_of_mem_of_not_mem ht hx]
      rw [filter_insert, eq]
      by_cases hy : y ∈ C
      · have hlt : (T.filter fun t => y ∈ P.K t).card < B := by
          by_contra! h
          exact (mem_sdiff.mp (hC hy)).2 (mem_filter.mpr ⟨cx hy, h⟩)
        rw [if_pos (by simpa only [K, if_pos rfl] using hy), card_insert_of_notMem]
        · exact Nat.succ_le_of_lt hlt
        · exact fun h => hx (mem_filter.mp h).1
      · rw [if_neg (by simpa only [K, if_pos rfl] using hy)]
        exact P.incoming_le y

/-- A path-independent choice of the bounded-load reservation. -/
noncomputable def portSystem (S R : Finset V) (N : V → Finset V) (hSR : Disjoint S R)
    (hNR : ∀ x ∈ S, N x ⊆ R) (hL : ∀ x ∈ S, L ≤ (N x).card) (hB : 0 < B)
    (hroom : 3 * S.card + 3 * B ≤ L * B) : PortSystem S R N B :=
  Classical.choice (nonempty_portSystem S R N hSR hNR hL hB hroom)

/-- An oriented endpoint occurrence: `false` is the start, `true` the stop. -/
def pathEnd (p : I → OpPath V) (o : I × Bool) : V :=
  bif o.2 then (p o.1).stop else (p o.1).start

@[simp] theorem pathEnd_start (p : I → OpPath V) (i : I) : pathEnd p (i, false) = (p i).start := rfl
@[simp] theorem pathEnd_stop (p : I → OpPath V) (i : I) : pathEnd p (i, true) = (p i).stop := rfl

private theorem pathEnd_cases (p : I → OpPath V) (o : I × Bool) :
    (p o.1).start = pathEnd p o ∨ (p o.1).stop = pathEnd p o := by
  rcases o with ⟨i, _ | _⟩ <;> simp

variable [Fintype I]

/-- A simultaneous lift of all path ends. The slot `(old vertex, new vertex)` identifies
its occurrence whenever the old vertex is in `S`. The load counts *path indices*.
There is no requirement that the two lifted ends of one path be different. -/
structure Lifts (P : PortSystem S R N B) (p : I → OpPath V) where
  lift : I × Bool → V
  fixed : ∀ o, pathEnd p o ∉ S → lift o = pathEnd p o
  chosen : ∀ o, pathEnd p o ∈ S → lift o ∈ P.K (pathEnd p o)
  slot_unique : ∀ {o t}, pathEnd p o ∈ S → pathEnd p o = pathEnd p t → lift o = lift t → o = t
  ends_le (y : V) [DecidablePred fun i => lift (i, false) = y ∨ lift (i, true) = y] :
    (univ.filter fun i => lift (i, false) = y ∨ lift (i, true) = y).card ≤ B + 3

variable {p : I → OpPath V} {P : PortSystem S R N B}

/-- Lifted start. -/
abbrev Lifts.a (D : Lifts P p) (i : I) : V := D.lift (i, false)

/-- Lifted stop. -/
abbrev Lifts.b (D : Lifts P p) (i : I) : V := D.lift (i, true)

open scoped Classical in
private noncomputable def occurrences (p : I → OpPath V) (x : V) : Finset (I × Bool) :=
  univ.filter fun o => pathEnd p o = x

private theorem mem_occurrences {x : V} {o : I × Bool} : o ∈ occurrences p x ↔ pathEnd p o = x := by
  classical simp [occurrences]

/-- Nontriviality makes projection to path indices injective *within one vertex*. -/
private theorem card_occurrences (p : I → OpPath V) (hne : ∀ i, (p i).start ≠ (p i).stop) (x : V)
    {d : DecidablePred fun i => (p i).start = x ∨ (p i).stop = x}
    (h : (@filter I _ d univ).card ≤ 3) : (occurrences p x).card ≤ 3 := by
  apply le_trans _ h
  apply card_le_card_of_injOn Prod.fst
  · intro o ho
    exact mem_filter.mpr ⟨mem_univ _, mem_occurrences.mp ho ▸ pathEnd_cases p o⟩
  · rintro ⟨i, b⟩ ho ⟨j, c⟩ ht hij
    change i = j at hij
    subst j
    have he := (mem_occurrences.mp ho).trans (mem_occurrences.mp ht).symm
    cases b <;> cases c <;> first | rfl | exact (hne i he).elim | exact (hne i he.symm).elim

/-- Project the moved occurrences over `y` to their old vertices. Distinct such
occurrences have distinct old vertices, and only `B` old vertices reserved `y`.
The other paths were already counted at `y` by the old endpoint bound. -/
private theorem lifted_load (P : PortSystem S R N B) (p : I → OpPath V) (f : I × Bool → V)
    (fixed : ∀ o, pathEnd p o ∉ S → f o = pathEnd p o)
    (chosen : ∀ o, pathEnd p o ∈ S → f o ∈ P.K (pathEnd p o))
    (unique : ∀ {o t}, pathEnd p o ∈ S → pathEnd p o = pathEnd p t → f o = f t → o = t)
    (y : V) {d : DecidablePred fun i => (p i).start = y ∨ (p i).stop = y}
    (hy : (@filter I _ d univ).card ≤ 3)
    [DecidablePred fun i => f (i, false) = y ∨ f (i, true) = y] :
    (univ.filter fun i => f (i, false) = y ∨ f (i, true) = y).card ≤ B + 3 := by
  classical
  let old := @filter I _ d univ
  let moved := univ.filter fun o => pathEnd p o ∈ S ∧ f o = y
  have hm : moved.card ≤ (S.filter fun x => y ∈ P.K x).card := by
    apply card_le_card_of_injOn (pathEnd p)
    · intro o ho
      obtain ⟨hs, he⟩ := (mem_filter.mp ho).2
      exact mem_filter.mpr ⟨hs, he ▸ chosen o hs⟩
    · intro o ho t ht he
      obtain ⟨hs, eq⟩ := (mem_filter.mp ho).2
      exact unique hs he (eq.trans (mem_filter.mp ht).2.2.symm)
  have cover (o : I × Bool) (he : f o = y) : o.1 ∈ moved.image Prod.fst ∪ old := by
    by_cases hs : pathEnd p o ∈ S
    · exact mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ o, hs, he⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, (fixed o hs).symm.trans he ▸ pathEnd_cases p o⟩)
  calc
    _ ≤ (moved.image Prod.fst ∪ old).card := by
      apply card_le_card
      intro i hi
      exact (mem_filter.mp hi).2.elim (cover (i, false)) (cover (i, true))
    _ ≤ (moved.image Prod.fst).card + old.card := card_union_le ..
    _ ≤ B + 3 := Nat.add_le_add (card_image_le.trans (hm.trans (P.incoming_le y))) hy

/-- Assign the ports after the primary paths are known. The two hypotheses on `p`
are precisely `PathPartition.nontrivial` and `PathPartition.ends_le`.
No finiteness or decidable equality of the ambient vertex type is required. -/
noncomputable def PortSystem.lifts (P : PortSystem S R N B) (p : I → OpPath V)
    (hne : ∀ i, (p i).start ≠ (p i).stop)
    {d : (x : V) → DecidablePred fun i => (p i).start = x ∨ (p i).stop = x}
    (hends : ∀ x, (@filter I _ (d x) univ).card ≤ 3) : Lifts P p := by
  classical
  have room (x : V) (hx : x ∈ S) : Fintype.card (occurrences p x) ≤ Fintype.card (P.K x) := by
    simpa only [Fintype.card_coe, P.card_eq x hx] using card_occurrences p hne x (hends x)
  let emb (x : V) (hx : x ∈ S) : (occurrences p x) ↪ (P.K x) :=
    Classical.choice (Function.Embedding.nonempty_of_card_le (room x hx))
  let f (o : I × Bool) : V := if hs : pathEnd p o ∈ S then
    (emb _ hs ⟨o, mem_occurrences.mpr rfl⟩).val else pathEnd p o
  have fixed (o) (hs : pathEnd p o ∉ S) : f o = pathEnd p o := by simp [f, hs]
  have use_slot (x : V) (hx : x ∈ S) (o) (he : pathEnd p o = x) :
      f o = (emb x hx ⟨o, mem_occurrences.mpr he⟩).val := by subst x; simp [f, hx]
  have chosen (o) (hs : pathEnd p o ∈ S) : f o ∈ P.K (pathEnd p o) := by
    rw [use_slot _ hs o rfl]
    exact Subtype.property _
  have unique {o t} (hs : pathEnd p o ∈ S) (he : pathEnd p o = pathEnd p t) (hf : f o = f t) : o = t := by
    rw [use_slot _ hs o rfl, use_slot _ hs t he.symm] at hf
    exact congrArg Subtype.val ((emb _ hs).injective (Subtype.ext hf))
  exact ⟨f, fixed, chosen, unique, fun y _ => lifted_load P p f fixed chosen unique y (hends y)⟩

/-- The first-phase identity assignment: no source, no moved endpoint, no ports needed.
Even a trivial path is harmless in this case. -/
def Lifts.identity (P₀ : PortSystem (∅ : Finset V) R N B) (p : I → OpPath V)
    {d : (x : V) → DecidablePred fun i => (p i).start = x ∨ (p i).stop = x}
    (hends : ∀ x, (@filter I _ (d x) univ).card ≤ 3) : Lifts P₀ p where
  lift := pathEnd p
  fixed := fun _ _ => rfl
  chosen := by simp
  slot_unique := by simp
  ends_le := by
    intro y dy
    rw [@filter_congr_decidable I univ _ dy (d y)]
    exact (hends y).trans (Nat.le_add_left 3 B)

namespace Lifts

variable (D : Lifts P p)

theorem a_fixed (i : I) (h : (p i).start ∉ S) : D.a i = (p i).start := D.fixed (i, false) h
theorem b_fixed (i : I) (h : (p i).stop ∉ S) : D.b i = (p i).stop := D.fixed (i, true) h

theorem a_mem (i : I) (h : (p i).start ∈ S) : D.a i ∈ P.K (p i).start := D.chosen (i, false) h
theorem b_mem (i : I) (h : (p i).stop ∈ S) : D.b i ∈ P.K (p i).stop := D.chosen (i, true) h

theorem lift_notMem (o : I × Bool) : D.lift o ∉ S := by
  by_cases hs : pathEnd p o ∈ S
  · exact fun h => Finset.disjoint_left.mp P.disj h (P.subset_R _ (D.chosen o hs))
  · simpa only [D.fixed o hs] using hs

/-- Equal labels on available contacts suffice; labels need not form a finite type. -/
theorem labels (lab : V → κ) (hl : ∀ x ∈ S, ∀ y ∈ N x, lab y = lab x) (i : I) :
    lab (D.a i) = lab (p i).start ∧ lab (D.b i) = lab (p i).stop := by
  have eq (o : I × Bool) : lab (D.lift o) = lab (pathEnd p o) := by
    by_cases hs : pathEnd p o ∈ S
    · exact hl _ hs _ (P.subset_N _ (D.chosen o hs))
    · rw [D.fixed o hs]
  exact ⟨eq (i, false), eq (i, true)⟩

/-- Precisely the moved ends contribute an edge. -/
theorem mem_portEdges {i : I} {e : Sym2 V} : e ∈ portEdges (p i) (D.a i) (D.b i) ↔
    ∃ c : Bool, pathEnd p (i, c) ∈ S ∧ e = s(pathEnd p (i, c), D.lift (i, c)) := by
  classical
  have side (o : I × Bool) :
      e ∈ (if pathEnd p o = D.lift o then ∅ else {s(pathEnd p o, D.lift o)} : Finset (Sym2 V)) ↔
        pathEnd p o ∈ S ∧ e = s(pathEnd p o, D.lift o) := by
    by_cases hs : pathEnd p o ∈ S
    · have ne : pathEnd p o ≠ D.lift o := ne_of_mem_of_not_mem hs (D.lift_notMem o)
      simp [hs, ne]
    · simp [hs, D.fixed o hs]
  rw [portEdges, mem_union, Bool.exists_bool]
  exact or_congr (side (i, false)) (side (i, true))

/-- Port edges in an ambient graph give the two endpoint reaches in the orientations
needed to close the path, including stationary moves by reflexivity. -/
theorem reachable (i : I) (G : SimpleGraph V)
    (h : (↑(portEdges (p i) (D.a i) (D.b i)) : Set (Sym2 V)) ⊆ G.edgeSet) :
    G.Reachable (p i).start (D.a i) ∧ G.Reachable (D.b i) (p i).stop := by
  have reach (c : Bool) : G.Reachable (pathEnd p (i, c)) (D.lift (i, c)) := by
    by_cases hs : pathEnd p (i, c) ∈ S
    · exact (G.mem_edgeSet.mp (h (D.mem_portEdges.mpr ⟨c, hs, rfl⟩))).reachable
    · rw [D.fixed _ hs]
  exact ⟨reach false, (reach true).symm⟩

theorem subset_reserved (i : I) : portEdges (p i) (D.a i) (D.b i) ⊆ P.reserved := by
  intro e he
  obtain ⟨c, hs, rfl⟩ := D.mem_portEdges.mp he
  exact PortSystem.mem_reserved.mpr ⟨_, hs, _, D.chosen _ hs, rfl⟩

/-- Even as an *unordered* edge a used slot identifies its occurrence. Reversed
slots are impossible since they are oriented from `S` to the disjoint reservoir. -/
theorem edge_unique {o t : I × Bool} (ho : pathEnd p o ∈ S) (ht : pathEnd p t ∈ S)
    (he : s(pathEnd p o, D.lift o) = s(pathEnd p t, D.lift t)) : o = t := by
  rcases Sym2.eq_iff.mp he with ⟨hx, hy⟩ | ⟨hx, _⟩
  · exact D.slot_unique ho hx hy
  · exact (Finset.disjoint_left.mp P.disj (hx ▸ ho) (P.subset_R _ (D.chosen t ht))).elim

theorem disj {i j : I} (hij : i ≠ j) :
    Disjoint (portEdges (p i) (D.a i) (D.b i)) (portEdges (p j) (D.a j) (D.b j)) := by
  apply Finset.disjoint_left.mpr
  intro e hi hj
  obtain ⟨c, hc, rfl⟩ := D.mem_portEdges.mp hi
  obtain ⟨d, hd, he⟩ := D.mem_portEdges.mp hj
  exact hij (congrArg Prod.fst (D.edge_unique hc hd he))

theorem feet_subset [DecidableEq V] (i : I) :
    feet (portEdges (p i) (D.a i) (D.b i)) ⊆ {(p i).start, (p i).stop} ∪ R := by
  intro v hv
  obtain ⟨e, he, hv⟩ : ∃ e ∈ portEdges (p i) (D.a i) (D.b i), v ∈ e := by simpa [feet] using hv
  obtain ⟨c, hs, rfl⟩ := D.mem_portEdges.mp he
  rcases Sym2.mem_iff.mp hv with rfl | rfl
  · exact mem_union_left _ (by cases c <;> simp)
  · exact mem_union_right _ (P.subset_R _ (D.chosen _ hs))

theorem union_subset_reserved [DecidableEq (Sym2 V)] :
    (univ.biUnion fun i => portEdges (p i) (D.a i) (D.b i)) ⊆ P.reserved :=
  biUnion_subset.mpr fun i _ => D.subset_reserved i

theorem card_union_le [DecidableEq (Sym2 V)] :
    (univ.biUnion fun i => portEdges (p i) (D.a i) (D.b i)).card ≤ 3 * S.card :=
  (card_le_card D.union_subset_reserved).trans P.card_reserved_le

theorem sum_card_le : (∑ i, (portEdges (p i) (D.a i) (D.b i)).card) ≤ 3 * S.card := by
  classical
  rw [← card_biUnion (s := univ) (t := fun i => portEdges (p i) (D.a i) (D.b i)) (fun _ _ _ _ h => D.disj h)]
  exact D.card_union_le

@[simp] theorem portEdges_empty {P₀ : PortSystem (∅ : Finset V) R N B} (D₀ : Lifts P₀ p) (i : I) :
    portEdges (p i) (D₀.a i) (D₀.b i) = ∅ := by
  ext e
  simp [D₀.mem_portEdges]

end Lifts
end EG.High

/-- info: 'EG.High.portSystem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms EG.High.portSystem

/-- info: 'EG.High.PortSystem.lifts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms EG.High.PortSystem.lifts
