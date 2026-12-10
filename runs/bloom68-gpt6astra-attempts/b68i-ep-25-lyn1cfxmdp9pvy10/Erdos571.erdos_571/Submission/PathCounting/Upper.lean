import Submission.PathCounting.Basic

/-!
# Upper bounds for sequence paths

Counts use `Nat.card`, so predicates do not require decidability in the statements.
All objects being counted are finite when the vertex type is finite. The strongest
extension bound fixes both the subpath and its position. Counting all possible
positions introduces the necessary factor `L - l + 1`.
-/

namespace Erdos571Proof

open scoped BigOperators

variable {V : Type*}

/-- A union of finitely many indexed subfamilies has size at most the sum of their
sizes. Members, rather than their images or sets of vertices, are counted. -/
theorem sequence_card_exists_le_sum {α ι : Type*} [Finite α] [Fintype ι]
    (P : α → ι → Prop) :
    Nat.card {x : α // ∃ i, P x i} ≤ ∑ i, Nat.card {x : α // P x i} := by
  let f : (Σ i, {x : α // P x i}) → {x : α // ∃ i, P x i} :=
    fun x => ⟨x.2.1, x.1, x.2.2⟩
  have hf : Function.Surjective f := by
    rintro ⟨x, i, hi⟩
    exact ⟨⟨i, ⟨x, hi⟩⟩, rfl⟩
  simpa only [Nat.card_sigma] using Nat.card_le_card_of_surjective f hf

/-- An indexed preimage has size at most the number of permitted values times a
uniform bound on the fibers. -/
theorem sequence_card_preimage_le {α β : Type*} [Finite α] [Fintype β]
    (f : α → β) (P : β → Prop) (N : ℕ)
    (hf : ∀ y, Nat.card {x : α // f x = y} ≤ N) :
    Nat.card {x : α // P (f x)} ≤ Nat.card {y : β // P y} * N := by
  classical
  let g : {x : α // P (f x)} → (Σ y : {y : β // P y}, {x : α // f x = y.val}) :=
    fun x => ⟨⟨f x.1, x.2⟩, ⟨x.1, rfl⟩⟩
  have hg : Function.Injective g := by
    intro x z h
    apply Subtype.ext
    exact congrArg (fun u : Σ y : {y : β // P y}, {x : α // f x = y.val} => u.2.1) h
  calc
    Nat.card {x : α // P (f x)} ≤
        Nat.card (Σ y : {y : β // P y}, {x : α // f x = y.val}) :=
      Nat.card_le_card_of_injective g hg
    _ = ∑ y : {y : β // P y}, Nat.card {x : α // f x = y.val} := Nat.card_sigma
    _ ≤ ∑ _y : {y : β // P y}, N := Finset.sum_le_sum (fun y _ => hf y.val)
    _ = Nat.card {y : β // P y} * N := by simp

namespace WalkSeq

variable {G : SimpleGraph V}

/-- A walk is determined by three contiguous pieces covering its indices. The
pieces may have length zero. -/
theorem ext_of_subpath {L : ℕ} {p q : WalkSeq G L} (a l : ℕ) (h : a + l ≤ L)
    (hleft : p.subpath 0 a (by omega) = q.subpath 0 a (by omega))
    (hmiddle : p.subpath a l h = q.subpath a l h)
    (hright : p.subpath (a + l) (L - (a + l)) (by omega) =
      q.subpath (a + l) (L - (a + l)) (by omega)) : p = q := by
  ext i
  by_cases hi : i.val ≤ a
  · have hh := congrArg (fun r : WalkSeq G a => r ⟨i.val, by omega⟩) hleft
    simpa using hh
  · by_cases hi' : i.val ≤ a + l
    · have hh := congrArg (fun r : WalkSeq G l => r ⟨i.val - a, by omega⟩) hmiddle
      simpa only [subpath_apply, Nat.add_sub_of_le (by omega : a ≤ i.val)] using hh
    · have hh := congrArg (fun r : WalkSeq G (L - (a + l)) =>
        r ⟨i.val - (a + l), by omega⟩) hright
      simpa only [subpath_apply, Nat.add_sub_of_le (by omega : a + l ≤ i.val)] using hh

variable [Fintype V] [DecidableRel G.Adj]

/-- From a fixed initial vertex there are at most `D^l` walks of length `l`. -/
theorem card_from_le (D : ℕ) (hD : ∀ v, G.degree v ≤ D) (l : ℕ) (v : V) :
    Nat.card {p : WalkSeq G l // p.initial = v} ≤ D ^ l := by
  induction l generalizing v with
  | zero =>
    have h : Nat.card {p : WalkSeq G 0 // p.initial = v} = 1 := by
      apply Nat.card_eq_one_iff_exists.mpr
      refine ⟨⟨singleton G v, rfl⟩, ?_⟩
      intro p
      apply Subtype.ext
      ext i
      simpa [Fin.eq_zero i] using p.property
    simpa using h.le
  | succ l ih =>
    let f : {p : WalkSeq G (l + 1) // p.initial = v} →
        Σ w : G.neighborSet v, {p : WalkSeq G l // p.initial = w.val} := fun p =>
      ⟨⟨p.1.tail.initial, by
        change G.Adj v (p.1 (Fin.succ 0))
        have hp : G.Adj p.1.initial (p.1 (Fin.succ 0)) := p.1.adj 0
        simpa only [p.property] using hp⟩, ⟨p.1.tail, rfl⟩⟩
    have hf : Function.Injective f := by
      intro p q hpq
      have ht := congrArg (fun z : Σ w : G.neighborSet v,
          {p : WalkSeq G l // p.initial = w.val} => z.2.1) hpq
      apply Subtype.ext
      ext i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact p.property.trans q.property.symm
      · exact congrArg (fun r : WalkSeq G l => r j) ht
    calc
      Nat.card {p : WalkSeq G (l + 1) // p.initial = v}
          ≤ Nat.card (Σ w : G.neighborSet v,
              {p : WalkSeq G l // p.initial = w.val}) :=
        Nat.card_le_card_of_injective f hf
      _ = ∑ w : G.neighborSet v, Nat.card {p : WalkSeq G l // p.initial = w.val} :=
        Nat.card_sigma
      _ ≤ ∑ _w : G.neighborSet v, D ^ l := Finset.sum_le_sum (fun w _ => ih w.val)
      _ = G.degree v * D ^ l := by
        simp [G.card_neighborSet_eq_degree]
      _ ≤ D * D ^ l := Nat.mul_le_mul_right _ (hD v)
      _ = D ^ (l + 1) := by rw [pow_succ, Nat.mul_comm]

/-- The total number of oriented walks. -/
theorem card_le (D : ℕ) (hD : ∀ v, G.degree v ≤ D) (l : ℕ) :
    Nat.card (WalkSeq G l) ≤ Fintype.card V * D ^ l := by
  calc
    Nat.card (WalkSeq G l) =
        Nat.card (Σ v : V, {p : WalkSeq G l // p.initial = v}) :=
      (Nat.card_congr (Equiv.sigmaFiberEquiv (fun p : WalkSeq G l => p.initial))).symm
    _ = ∑ v : V, Nat.card {p : WalkSeq G l // p.initial = v} := Nat.card_sigma
    _ ≤ ∑ _v : V, D ^ l := Finset.sum_le_sum (fun v _ => card_from_le D hD l v)
    _ = Fintype.card V * D ^ l := by simp

/-- A fixed contiguous walk in a fixed position has at most `D^(L-l)`
extensions to a walk of length `L`. Grow its two ends independently. -/
theorem card_subpath_le (D : ℕ) (hD : ∀ v, G.degree v ≤ D) {L l : ℕ}
    (q : WalkSeq G l) (a : ℕ) (h : a + l ≤ L) :
    Nat.card {p : WalkSeq G L // p.subpath a l h = q} ≤ D ^ (L - l) := by
  let f : {p : WalkSeq G L // p.subpath a l h = q} →
      {r : WalkSeq G a // r.initial = q.initial} ×
      {r : WalkSeq G (L - (a + l)) // r.initial = q.terminal} := fun p =>
    ⟨⟨(p.1.subpath 0 a (by omega)).reverse, by
        have hp := congrArg (fun r : WalkSeq G l => r.initial) p.property
        simpa using hp⟩,
      ⟨p.1.subpath (a + l) (L - (a + l)) (by omega), by
        have hp := congrArg (fun r : WalkSeq G l => r.terminal) p.property
        simpa using hp⟩⟩
  have hf : Function.Injective f := by
    intro p r hpr
    apply Subtype.ext
    apply ext_of_subpath a l h
    · have hh := congrArg (fun z :
          {r : WalkSeq G a // r.initial = q.initial} ×
          {r : WalkSeq G (L - (a + l)) // r.initial = q.terminal} => z.1.1.reverse) hpr
      simpa [f] using hh
    · exact p.property.trans r.property.symm
    · exact congrArg (fun z :
        {r : WalkSeq G a // r.initial = q.initial} ×
        {r : WalkSeq G (L - (a + l)) // r.initial = q.terminal} => z.2.1) hpr
  calc
    Nat.card {p : WalkSeq G L // p.subpath a l h = q}
        ≤ Nat.card ({r : WalkSeq G a // r.initial = q.initial} ×
            {r : WalkSeq G (L - (a + l)) // r.initial = q.terminal}) :=
      Nat.card_le_card_of_injective f hf
    _ = Nat.card {r : WalkSeq G a // r.initial = q.initial} *
        Nat.card {r : WalkSeq G (L - (a + l)) // r.initial = q.terminal} := Nat.card_prod _ _
    _ ≤ D ^ a * D ^ (L - (a + l)) :=
      Nat.mul_le_mul (card_from_le D hD a q.initial)
        (card_from_le D hD (L - (a + l)) q.terminal)
    _ = D ^ (L - l) := by rw [← pow_add]; congr 1; omega

/-- A prescribed vertex in a prescribed position: split the walk at that position. -/
theorem card_at_le (D : ℕ) (hD : ∀ v, G.degree v ≤ D) (l : ℕ)
    (i : Fin (l + 1)) (v : V) :
    Nat.card {p : WalkSeq G l // p i = v} ≤ D ^ l := by
  let f : {p : WalkSeq G l // p i = v} →
      {p : WalkSeq G l // p.subpath i.val 0 (by omega) = singleton G v} := fun p =>
    ⟨p.1, by ext j; simpa [Fin.eq_zero j] using p.property⟩
  have hf : Function.Injective f := fun p q h => Subtype.ext (Subtype.mk.inj h)
  calc
    Nat.card {p : WalkSeq G l // p i = v} ≤
        Nat.card {p : WalkSeq G l // p.subpath i.val 0 (by omega) = singleton G v} :=
      Nat.card_le_card_of_injective f hf
    _ ≤ D ^ l := by simpa using card_subpath_le D hD (singleton G v) i.val (by omega)

/-- A walk through a fixed vertex: sum the bounds for its possible positions. -/
theorem card_containing_le (D : ℕ) (hD : ∀ v, G.degree v ≤ D) (l : ℕ) (v : V) :
    Nat.card {p : WalkSeq G l // ∃ i, p i = v} ≤ (l + 1) * D ^ l := by
  calc
    Nat.card {p : WalkSeq G l // ∃ i, p i = v}
        ≤ ∑ i : Fin (l + 1), Nat.card {p : WalkSeq G l // p i = v} :=
      sequence_card_exists_le_sum _
    _ ≤ ∑ _i : Fin (l + 1), D ^ l := Finset.sum_le_sum (fun i _ => card_at_le D hD l i v)
    _ = (l + 1) * D ^ l := by simp

/-- Version phrased using the maximum degree. -/
theorem card_from_le_of_maxDegree_le (D : ℕ) (hD : G.maxDegree ≤ D) (l : ℕ) (v : V) :
    Nat.card {p : WalkSeq G l // p.initial = v} ≤ D ^ l :=
  card_from_le D (fun w => (G.degree_le_maxDegree w).trans hD) l v

end WalkSeq

namespace Path

variable {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]

omit [DecidableRel G.Adj] in
/-- Forgetting injectivity embeds paths in walks. -/
theorem card_le_walkSeq (l : ℕ) : Nat.card (Path G l) ≤ Nat.card (WalkSeq G l) :=
  Nat.card_le_card_of_injective toWalkSeq toWalkSeq_injective

/-- The total number of oriented injective paths of length `l`. -/
theorem card_le (D : ℕ) (hD : ∀ v, G.degree v ≤ D) (l : ℕ) :
    Nat.card (Path G l) ≤ Fintype.card V * D ^ l :=
  (card_le_walkSeq l).trans (WalkSeq.card_le D hD l)

/-- The fixed-start upper bound for injective paths. -/
theorem card_from_le (D : ℕ) (hD : ∀ v, G.degree v ≤ D) (l : ℕ) (v : V) :
    Nat.card {p : Path G l // p.initial = v} ≤ D ^ l := by
  let f : {p : Path G l // p.initial = v} → {p : WalkSeq G l // p.initial = v} :=
    fun p => ⟨p.1.toWalkSeq, p.property⟩
  exact (Nat.card_le_card_of_injective f (fun p q h =>
    Subtype.ext (toWalkSeq_injective (congrArg Subtype.val h)))).trans
      (WalkSeq.card_from_le D hD l v)

/-- Extensions of a fixed contiguous path at a fixed position. -/
theorem card_subpath_le (D : ℕ) (hD : ∀ v, G.degree v ≤ D) {L l : ℕ}
    (q : Path G l) (a : ℕ) (h : a + l ≤ L) :
    Nat.card {p : Path G L // p.subpath a l h = q} ≤ D ^ (L - l) := by
  let f : {p : Path G L // p.subpath a l h = q} →
      {p : WalkSeq G L // p.subpath a l h = q.toWalkSeq} := fun p =>
    ⟨p.1.toWalkSeq, by simpa using congrArg toWalkSeq p.property⟩
  exact (Nat.card_le_card_of_injective f (fun p r hpr =>
    Subtype.ext (toWalkSeq_injective (congrArg Subtype.val hpr)))).trans
      (WalkSeq.card_subpath_le D hD q.toWalkSeq a h)

/-- A fixed vertex at a specified position in an injective path. -/
theorem card_at_le (D : ℕ) (hD : ∀ v, G.degree v ≤ D) (l : ℕ)
    (i : Fin (l + 1)) (v : V) :
    Nat.card {p : Path G l // p i = v} ≤ D ^ l := by
  let f : {p : Path G l // p i = v} → {p : WalkSeq G l // p i = v} :=
    fun p => ⟨p.1.toWalkSeq, p.property⟩
  exact (Nat.card_le_card_of_injective f (fun p q h =>
    Subtype.ext (toWalkSeq_injective (congrArg Subtype.val h)))).trans
      (WalkSeq.card_at_le D hD l i v)

/-- At most `(l+1)D^l` injective paths contain a specified vertex. -/
theorem card_containing_le (D : ℕ) (hD : ∀ v, G.degree v ≤ D) (l : ℕ) (v : V) :
    Nat.card {p : Path G l // ∃ i, p i = v} ≤ (l + 1) * D ^ l := by
  calc
    Nat.card {p : Path G l // ∃ i, p i = v}
        ≤ ∑ i : Fin (l + 1), Nat.card {p : Path G l // p i = v} :=
      sequence_card_exists_le_sum _
    _ ≤ ∑ _i : Fin (l + 1), D ^ l := Finset.sum_le_sum (fun i _ => card_at_le D hD l i v)
    _ = (l + 1) * D ^ l := by simp

/-- At a fixed position, each member of a subpath family has at most
`D^(L-l)` extensions. The family can be any predicate, for example bad paths. -/
theorem card_subpath_property_le (D : ℕ) (hD : ∀ v, G.degree v ≤ D) {L l : ℕ}
    (B : Path G l → Prop) (a : ℕ) (h : a + l ≤ L) :
    Nat.card {p : Path G L // B (p.subpath a l h)} ≤
      Nat.card {q : Path G l // B q} * D ^ (L - l) :=
  sequence_card_preimage_le (fun p : Path G L => p.subpath a l h) B _
    (fun q => card_subpath_le D hD q a h)

/-- Count extensions of a subpath family, allowing every possible starting
position. This is the union bound used when discarding paths with a bad subpath. -/
theorem card_has_subpath_property_le (D : ℕ) (hD : ∀ v, G.degree v ≤ D) {L l : ℕ}
    (B : Path G l → Prop) (hl : l ≤ L) :
    Nat.card {p : Path G L // ∃ (a : ℕ) (h : a + l ≤ L), B (p.subpath a l h)} ≤
      (L - l + 1) * Nat.card {q : Path G l // B q} * D ^ (L - l) := by
  let Q (p : Path G L) (a : Fin (L - l + 1)) : Prop :=
    B (p.subpath a.val l (by omega))
  have heq : Nat.card {p : Path G L // ∃ (a : ℕ) (h : a + l ≤ L), B (p.subpath a l h)} =
      Nat.card {p : Path G L // ∃ a : Fin (L - l + 1), Q p a} := by
    apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    intro p
    constructor
    · rintro ⟨a, h, hp⟩
      exact ⟨⟨a, by omega⟩, hp⟩
    · rintro ⟨a, hp⟩
      exact ⟨a.val, by omega, hp⟩
  rw [heq]
  calc
    Nat.card {p : Path G L // ∃ a : Fin (L - l + 1), Q p a} ≤
        ∑ a : Fin (L - l + 1), Nat.card {p : Path G L // Q p a} :=
      sequence_card_exists_le_sum Q
    _ ≤ ∑ _a : Fin (L - l + 1), Nat.card {q : Path G l // B q} * D ^ (L - l) :=
      Finset.sum_le_sum (fun a _ => card_subpath_property_le D hD B a.val (by omega))
    _ = (L - l + 1) * Nat.card {q : Path G l // B q} * D ^ (L - l) :=
      by simp [Nat.mul_assoc]

/-- A fixed contiguous path, with its position unspecified. -/
theorem card_has_subpath_le (D : ℕ) (hD : ∀ v, G.degree v ≤ D) {L l : ℕ}
    (q : Path G l) (hl : l ≤ L) :
    Nat.card {p : Path G L // ∃ (a : ℕ) (h : a + l ≤ L), p.subpath a l h = q} ≤
      (L - l + 1) * D ^ (L - l) := by
  classical
  simpa using card_has_subpath_property_le D hD (fun r => r = q) hl

/-- Finset version for an arbitrary family of contiguous subpaths. -/
theorem card_has_subpath_mem_le (D : ℕ) (hD : ∀ v, G.degree v ≤ D) {L l : ℕ}
    (S : Finset (Path G l)) (hl : l ≤ L) :
    Nat.card {p : Path G L // ∃ (a : ℕ) (h : a + l ≤ L), p.subpath a l h ∈ S} ≤
      (L - l + 1) * S.card * D ^ (L - l) := by
  simpa only [Nat.card_eq_finsetCard] using
    card_has_subpath_property_le D hD (fun q => q ∈ S) hl

/-- Discarding paths meeting a prescribed forbidden vertex set costs at most
`|S| (l+1) D^l` paths. Endpoints are included. -/
theorem card_meeting_le (D : ℕ) (hD : ∀ v, G.degree v ≤ D) (l : ℕ) (S : Finset V) :
    Nat.card {p : Path G l // ∃ v ∈ S, ∃ i, p i = v} ≤ S.card * (l + 1) * D ^ l := by
  have heq : Nat.card {p : Path G l // ∃ v ∈ S, ∃ i, p i = v} =
      Nat.card {p : Path G l // ∃ v : S, ∃ i, p i = v.val} := by
    apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    intro p
    constructor
    · rintro ⟨v, hv, i, hi⟩
      exact ⟨⟨v, hv⟩, i, hi⟩
    · rintro ⟨⟨v, hv⟩, i, hi⟩
      exact ⟨v, hv, i, hi⟩
  rw [heq]
  calc
    Nat.card {p : Path G l // ∃ v : S, ∃ i, p i = v.val} ≤
        ∑ v : S, Nat.card {p : Path G l // ∃ i, p i = v.val} :=
      sequence_card_exists_le_sum _
    _ ≤ ∑ _v : S, (l + 1) * D ^ l :=
      Finset.sum_le_sum (fun v _ => card_containing_le D hD l v.val)
    _ = S.card * (l + 1) * D ^ l := by simp [Nat.mul_assoc]

/-- The total-path upper bound using `Fintype.card`. -/
theorem fintype_card_le (D : ℕ) (hD : ∀ v, G.degree v ≤ D) (l : ℕ) :
    Fintype.card (Path G l) ≤ Fintype.card V * D ^ l := by
  simpa using card_le D hD l

/-- The fixed-position extension bound phrased using the maximum degree. -/
theorem card_subpath_le_of_maxDegree_le (D : ℕ) (hD : G.maxDegree ≤ D) {L l : ℕ}
    (q : Path G l) (a : ℕ) (h : a + l ≤ L) :
    Nat.card {p : Path G L // p.subpath a l h = q} ≤ D ^ (L - l) :=
  card_subpath_le D (fun w => (G.degree_le_maxDegree w).trans hD) q a h

/-- Version phrased using the maximum degree. -/
theorem card_le_of_maxDegree_le (D : ℕ) (hD : G.maxDegree ≤ D) (l : ℕ) :
    Nat.card (Path G l) ≤ Fintype.card V * D ^ l :=
  card_le D (fun w => (G.degree_le_maxDegree w).trans hD) l

/-- Version phrased using the maximum degree. -/
theorem card_containing_le_of_maxDegree_le (D : ℕ) (hD : G.maxDegree ≤ D) (l : ℕ) (v : V) :
    Nat.card {p : Path G l // ∃ i, p i = v} ≤ (l + 1) * D ^ l :=
  card_containing_le D (fun w => (G.degree_le_maxDegree w).trans hD) l v

end Path

end Erdos571Proof
