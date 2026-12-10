import FormalConjecturesUtil

/-!
# Concatenating equal-length segments and a final tail

The concatenation keeps each segment's half-open vertex interval and then all
vertices of the tail.  Thus shared endpoints occur only once.  Coordinate
lemmas are independent of graph structure; `concat_step` works for any binary
relation.  No path selection or reservoir hypotheses occur in this file.
-/

namespace Erdos571.PathConcatenation8

open Function

variable {V E : Type*} {m j r : ℕ}

/-- A vertex sequence with `n` edges. -/
abbrev Sequence (V : Type*) (n : ℕ) := Fin (n + 1) → V

/-- Half-open segment blocks, followed by the closed tail. -/
abbrev Source (m j r : ℕ) := (Fin m × Fin j) ⊕ Fin (r + 1)

/-- The requested block decomposition, without any positivity assumptions. -/
def blockEquiv (m j r : ℕ) : Fin (m * j + (r + 1)) ≃ Source m j r :=
  finSumFinEquiv.symm.trans (Equiv.sumCongr finProdFinEquiv.symm (Equiv.refl _))

/-- `blockEquiv` with the usual `Sequence` parenthesization. -/
def positionEquiv (m j r : ℕ) : Fin (m * j + r + 1) ≃ Source m j r :=
  (finCongr (Nat.add_assoc (m * j) r 1)).trans (blockEquiv m j r)

@[simp] theorem positionEquiv_symm_inl_val (a : Fin m) (b : Fin j) :
    ((positionEquiv m j r).symm (.inl (a, b))).val = a.val * j + b.val := by
  simp [positionEquiv, blockEquiv, finProdFinEquiv, Nat.mul_comm, Nat.add_comm]

@[simp] theorem positionEquiv_symm_inr_val (b : Fin (r + 1)) :
    ((positionEquiv m j r).symm (.inr b)).val = m * j + b.val := by
  simp [positionEquiv, blockEquiv]

/-- Position of a vertex in a half-open segment block. -/
def blockPosition (a : Fin m) (b : Fin j) : Fin (m * j + r + 1) :=
  (positionEquiv m j r).symm (.inl (a, b))

/-- Position of a tail vertex, including both endpoints of the tail. -/
def tailPosition (b : Fin (r + 1)) : Fin (m * j + r + 1) :=
  (positionEquiv m j r).symm (.inr b)

@[simp] theorem blockPosition_val (a : Fin m) (b : Fin j) :
    (blockPosition (r := r) a b).val = a.val * j + b.val :=
  positionEquiv_symm_inl_val a b

@[simp] theorem tailPosition_val (b : Fin (r + 1)) :
    (tailPosition (m := m) (j := j) b).val = m * j + b.val :=
  positionEquiv_symm_inr_val b

/-- The position of any segment vertex, including its last vertex.
The last vertex is represented by the next block or the tail. -/
def segmentPosition (a : Fin m) (b : Fin (j + 1)) : Fin (m * j + r + 1) :=
  ⟨a.val * j + b.val, by
    have h := Nat.mul_le_mul_right j a.is_lt
    rw [Nat.succ_mul] at h
    have hb := b.is_lt
    omega⟩

@[simp] theorem segmentPosition_val (a : Fin m) (b : Fin (j + 1)) :
    (segmentPosition (r := r) a b).val = a.val * j + b.val := rfl

@[simp] theorem segmentPosition_castSucc (a : Fin m) (b : Fin j) :
    segmentPosition (r := r) a b.castSucc = blockPosition a b := by
  apply Fin.ext
  simp

/-- Concatenate `m` segments of length `j` and a tail of length `r`.
No endpoint compatibility is needed to define the vertex sequence. -/
def concat (p : Fin m → Sequence V j) (t : Sequence V r) : Sequence V (m * j + r) :=
  fun i => Sum.elim (fun ab : Fin m × Fin j => p ab.1 ab.2.castSucc) t
    (positionEquiv m j r i)

@[simp] theorem concat_blockPosition (p : Fin m → Sequence V j) (t : Sequence V r)
    (a : Fin m) (b : Fin j) :
    concat p t (blockPosition a b) = p a b.castSucc := by
  simp [concat, blockPosition]

@[simp] theorem concat_tailPosition (p : Fin m → Sequence V j) (t : Sequence V r)
    (b : Fin (r + 1)) : concat p t (tailPosition b) = t b := by
  simp [concat, tailPosition]

/-- Compatibility at adjacent segment endpoints and at the segment-tail join. -/
structure Joins (p : Fin m → Sequence V j) (t : Sequence V r) : Prop where
  adjacent : ∀ a b : Fin m, a.val + 1 = b.val → p a (Fin.last j) = p b 0
  tail : ∀ a : Fin m, a.val + 1 = m → p a (Fin.last j) = t 0

/-- A specified list of junctions supplies all compatibility equalities. -/
theorem joins_of_junctions (p : Fin m → Sequence V j) (t : Sequence V r)
    (q : Fin (m + 1) → V)
    (hstart : ∀ a, p a 0 = q a.castSucc)
    (hend : ∀ a, p a (Fin.last j) = q a.succ)
    (htail : t 0 = q (Fin.last m)) : Joins p t := by
  constructor
  · intro a b hab
    rw [hend, hstart]
    congr 1
    exact Fin.ext hab
  · intro a ha
    rw [hend, htail]
    congr 1
    exact Fin.ext ha

/-- Every vertex of a closed segment occurs at its expected position. -/
theorem concat_segmentPosition (hj : 0 < j)
    (p : Fin m → Sequence V j) (t : Sequence V r) (h : Joins p t)
    (a : Fin m) (b : Fin (j + 1)) :
    concat p t (segmentPosition a b) = p a b := by
  by_cases hb : b.val < j
  · let b' : Fin j := ⟨b.val, hb⟩
    have hb' : b'.castSucc = b := Fin.ext rfl
    rw [← hb', segmentPosition_castSucc, concat_blockPosition]
  · have hb' : b = Fin.last j := Fin.ext (by have := b.is_lt; simp; omega)
    subst b
    by_cases ha : a.val + 1 < m
    · let a' : Fin m := ⟨a.val + 1, ha⟩
      let z : Fin j := ⟨0, hj⟩
      have heq : segmentPosition (r := r) a (Fin.last j) = blockPosition a' z := by
        apply Fin.ext
        simp [a', z, Nat.add_mul]
      rw [heq, concat_blockPosition]
      exact (h.adjacent a a' rfl).symm
    · have ha' : a.val + 1 = m := by have := a.is_lt; omega
      have heq : segmentPosition (r := r) a (Fin.last j) = tailPosition 0 := by
        apply Fin.ext
        simp only [segmentPosition_val, Fin.val_last, tailPosition_val, Fin.val_zero,
          Nat.add_zero]
        nlinarith
      rw [heq, concat_tailPosition]
      exact (h.tail a ha').symm

/-- The first output vertex is the first segment's first vertex. -/
theorem concat_first (hm : 0 < m) (hj : 0 < j)
    (p : Fin m → Sequence V j) (t : Sequence V r) :
    concat p t 0 = p ⟨0, hm⟩ 0 := by
  let a : Fin m := ⟨0, hm⟩
  let b : Fin j := ⟨0, hj⟩
  have heq : (0 : Fin (m * j + r + 1)) = blockPosition a b := by
    apply Fin.ext
    simp [a, b]
  rw [heq, concat_blockPosition]
  rfl

/-- The last output vertex is the last tail vertex, also when `r = 0`. -/
@[simp] theorem concat_last (p : Fin m → Sequence V j) (t : Sequence V r) :
    concat p t (Fin.last (m * j + r)) = t (Fin.last r) := by
  have heq : Fin.last (m * j + r) = tailPosition (m := m) (j := j) (Fin.last r) := by
    apply Fin.ext
    simp
  rw [heq, concat_tailPosition]

/-- Every output vertex belongs to a segment or to the tail. -/
theorem concat_mem (p : Fin m → Sequence V j) (t : Sequence V r)
    (i : Fin (m * j + r + 1)) :
    (∃ a : Fin m, ∃ b : Fin (j + 1), concat p t i = p a b) ∨
      ∃ b : Fin (r + 1), concat p t i = t b := by
  obtain ⟨s, rfl⟩ := (positionEquiv m j r).symm.surjective i
  rcases s with ⟨a, b⟩ | b
  · exact Or.inl ⟨a, b.castSucc, concat_blockPosition p t a b⟩
  · exact Or.inr ⟨b, concat_tailPosition p t b⟩

/-- Exact range formula in terms of the disjointly indexed source pieces. -/
theorem range_concat (p : Fin m → Sequence V j) (t : Sequence V r) :
    Set.range (concat p t) =
      Set.range (fun ab : Fin m × Fin j => p ab.1 ab.2.castSucc) ∪ Set.range t := by
  ext v
  constructor
  · rintro ⟨i, rfl⟩
    obtain ⟨s, rfl⟩ := (positionEquiv m j r).symm.surjective i
    rcases s with ab | b
    · exact Or.inl ⟨ab, (concat_blockPosition p t ab.1 ab.2).symm⟩
    · exact Or.inr ⟨b, (concat_tailPosition p t b).symm⟩
  · rintro (⟨⟨a, b⟩, rfl⟩ | ⟨b, rfl⟩)
    · exact ⟨blockPosition a b, concat_blockPosition p t a b⟩
    · exact ⟨tailPosition b, concat_tailPosition p t b⟩

/-- Concatenation preserves consecutive steps for any binary relation.
In particular, use `R := G.Adj` for graph paths. -/
theorem concat_step (hj : 0 < j) (R : V → V → Prop)
    (p : Fin m → Sequence V j) (t : Sequence V r) (h : Joins p t)
    (hp : ∀ a (b : Fin j), R (p a b.castSucc) (p a b.succ))
    (ht : ∀ b : Fin r, R (t b.castSucc) (t b.succ))
    (i : Fin (m * j + r)) : R (concat p t i.castSucc) (concat p t i.succ) := by
  obtain ⟨s, hs⟩ := (positionEquiv m j r).symm.surjective i.castSucc
  rcases s with ⟨a, b⟩ | b
  · have hi : i.val = a.val * j + b.val := by
      have hv := congrArg Fin.val hs
      simpa using hv.symm
    have hnext : i.succ = segmentPosition (r := r) a b.succ := by
      apply Fin.ext
      change i.val + 1 = a.val * j + (b.val + 1)
      omega
    rw [← hs, show (positionEquiv m j r).symm (.inl (a, b)) =
      blockPosition a b from rfl, concat_blockPosition, hnext,
      concat_segmentPosition hj p t h]
    exact hp a b
  · have hi : i.val = m * j + b.val := by
      have hv := congrArg Fin.val hs
      simpa using hv.symm
    have hb : b.val < r := by have := i.is_lt; omega
    let b' : Fin r := ⟨b.val, hb⟩
    have hcur : b'.castSucc = b := Fin.ext rfl
    have hnext : i.succ = tailPosition (m := m) (j := j) b'.succ := by
      apply Fin.ext
      simp [b', hi, Nat.add_assoc]
    rw [← hs, show (positionEquiv m j r).symm (.inr b) = tailPosition b from rfl,
      concat_tailPosition, hnext, concat_tailPosition, ← hcur]
    exact ht b'

/-- A whole concatenation is injective if its half-open blocks and tail are
injective and separated.  Shared segment endpoints are not duplicated. -/
theorem concat_injective_iff (p : Fin m → Sequence V j) (t : Sequence V r) :
    Injective (concat p t) ↔
      Injective (fun ab : Fin m × Fin j => p ab.1 ab.2.castSucc) ∧
      Injective t ∧ ∀ (ab : Fin m × Fin j) b, p ab.1 ab.2.castSucc ≠ t b := by
  change Injective ((Sum.elim (fun ab : Fin m × Fin j => p ab.1 ab.2.castSucc) t) ∘
    positionEquiv m j r) ↔ _
  rw [(positionEquiv m j r).injective_comp, Sum.elim_injective]

/-- The internal coordinates of a sequence with `n` edges.
This definition also behaves correctly for `n = 0` and `n = 1`. -/
abbrev Interior (n : ℕ) := {i : Fin (n + 1) // 0 < i.val ∧ i.val < n}

/-- Intermediate junctions after a positive number of segments.
The junction after the last segment is included exactly when the tail has
positive length; for a zero-length tail it is the final output vertex. -/
abbrev Junction (m r : ℕ) :=
  {a : Fin (m + 1) // 0 < a.val ∧ (a.val < m ∨ 0 < r)}

/-- Three non-overlapping kinds of internal source positions. -/
abbrev InternalSource (m j r : ℕ) :=
  (Fin m × Interior j) ⊕ (Junction m r ⊕ Interior r)

/-- Junction values use the next segment's start, or the tail's start at
junction `m`.  The definition includes junction `0` for convenience. -/
def junctionValue (p : Fin m → Sequence V j) (t : Sequence V r)
    (a : Fin (m + 1)) : V :=
  if ha : a.val < m then p ⟨a.val, ha⟩ 0 else t 0

/-- The value at a primitive internal source position. -/
def sourceValue (p : Fin m → Sequence V j) (t : Sequence V r) :
    InternalSource m j r → V
  | .inl (a, b) => p a b.val
  | .inr (.inl a) => junctionValue p t a.val
  | .inr (.inr b) => t b.val

/-- Embed the three internal source kinds into the half-open block
representation.  This map depends only on coordinates, not on path values. -/
def internalToSource (hj : 0 < j) : InternalSource m j r → Source m j r
  | .inl (a, b) => .inl (a, ⟨b.val.val, b.property.2⟩)
  | .inr (.inl a) =>
    if ha : a.val.val < m then .inl (⟨a.val.val, ha⟩, ⟨0, hj⟩) else .inr 0
  | .inr (.inr b) => .inr b.val

/-- Distinct primitive internal source positions remain distinct. -/
theorem internalToSource_injective (hj : 0 < j) :
    Injective (internalToSource (m := m) (r := r) hj) := by
  rintro (⟨a, b⟩ | (a | b)) (⟨c, d⟩ | (c | d)) h
  · simp only [internalToSource, Sum.inl.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, hbd⟩ := h
    have hbdval : b.val.val = d.val.val := congrArg (fun z : Fin j => z.val) hbd
    have hbd' : b = d := Subtype.ext (Fin.ext hbdval)
    subst d
    rfl
  · simp only [internalToSource] at h
    split at h
    · have hb := congrArg (fun z : Fin m × Fin j => z.2.val) (Sum.inl.inj h)
      have hbpos := b.property.1
      simp only at hb
      omega
    · cases h
  · cases h
  · simp only [internalToSource] at h
    split at h
    · have hd := congrArg (fun z : Fin m × Fin j => z.2.val) (Sum.inl.inj h)
      have hdpos := d.property.1
      simp only at hd
      omega
    · cases h
  · simp only [internalToSource] at h
    split at h <;> split at h
    · have hac := congrArg (fun z : Fin m × Fin j => z.1.val) (Sum.inl.inj h)
      have hac' : a = c := Subtype.ext (Fin.ext hac)
      subst c
      rfl
    · cases h
    · cases h
    · have ha := a.val.is_lt
      have hc := c.val.is_lt
      have hac : a = c := Subtype.ext (Fin.ext (by omega))
      subst c
      rfl
  · simp only [internalToSource] at h
    split at h
    · cases h
    · have hd := congrArg Fin.val (Sum.inr.inj h)
      have hdpos := d.property.1
      simp only [Fin.val_zero] at hd
      omega
  · cases h
  · simp only [internalToSource] at h
    split at h
    · cases h
    · have hb := congrArg Fin.val (Sum.inr.inj h)
      have hbpos := b.property.1
      simp only [Fin.val_zero] at hb
      omega
  · have hbd : b = d := Subtype.ext (Sum.inr.inj h)
    subst d
    rfl

/-- Output coordinate belonging to a primitive internal source position. -/
def sourcePosition (hj : 0 < j) (s : InternalSource m j r) :
    Fin (m * j + r + 1) :=
  (positionEquiv m j r).symm (internalToSource hj s)

/-- Source-position injectivity is purely arithmetic. -/
theorem sourcePosition_injective (hj : 0 < j) :
    Injective (sourcePosition (m := m) (r := r) hj) :=
  (positionEquiv m j r).symm.injective.comp (internalToSource_injective hj)

/-- Every primitive internal source gives a non-first, non-last output
coordinate.  In particular, a zero-length tail contributes no junction or
interior after the last segment. -/
theorem sourcePosition_internal (hj : 0 < j) (s : InternalSource m j r) :
    0 < (sourcePosition hj s).val ∧ (sourcePosition hj s).val < m * j + r := by
  rcases s with ⟨a, b⟩ | (a | b)
  · simp only [sourcePosition, internalToSource, positionEquiv_symm_inl_val]
    have hb := b.property
    have ha := Nat.mul_le_mul_right j a.is_lt
    rw [Nat.succ_mul] at ha
    omega
  · simp only [sourcePosition, internalToSource]
    split
    · rename_i ha
      simp only [positionEquiv_symm_inl_val, Nat.add_zero]
      exact ⟨Nat.mul_pos a.property.1 hj,
        (Nat.mul_lt_mul_of_pos_right ha hj).trans_le (Nat.le_add_right _ _)⟩
    · rename_i ha
      simp only [positionEquiv_symm_inr_val, Fin.val_zero, Nat.add_zero]
      have ham : a.val.val = m := by have := a.val.is_lt; omega
      have hm : 0 < m := by simpa [ham] using a.property.1
      have hr : 0 < r := a.property.2.resolve_left ha
      exact ⟨Nat.mul_pos hm hj, by omega⟩
  · simp only [sourcePosition, internalToSource, positionEquiv_symm_inr_val]
    have hb := b.property
    omega

/-- Every non-first, non-last output coordinate has a primitive internal
source.  Together with `sourcePosition_injective`, this is an exact and
unique classification by segment interior, junction, or tail interior. -/
theorem exists_internalSource (hm : 0 < m) (hj : 0 < j)
    (i : Interior (m * j + r)) :
    ∃ s : InternalSource m j r, sourcePosition hj s = i.val := by
  obtain ⟨s, hs⟩ := (positionEquiv m j r).symm.surjective i.val
  rcases s with ⟨a, b⟩ | b
  · have hi : i.val.val = a.val * j + b.val := by
      have hv := congrArg Fin.val hs
      simpa using hv.symm
    by_cases hb : 0 < b.val
    · refine ⟨.inl (a, ⟨b.castSucc, hb, b.is_lt⟩), ?_⟩
      exact hs
    · have hbzero : b.val = 0 := Nat.eq_zero_of_not_pos hb
      have ha : 0 < a.val := by
        have hipos := i.property.1
        by_contra han
        have hazero : a.val = 0 := Nat.eq_zero_of_not_pos han
        have hi0 : i.val.val = 0 := by rw [hi, hazero, hbzero]; simp
        exact (Nat.ne_of_gt hipos) hi0
      let a' : Junction m r := ⟨a.castSucc, ha, Or.inl a.is_lt⟩
      have heq : internalToSource hj (.inr (.inl a')) = .inl (a, b) := by
        simp only [internalToSource, a', Fin.val_castSucc, dif_pos a.is_lt]
        congr 2
        exact Fin.ext hbzero.symm
      refine ⟨.inr (.inl a'), ?_⟩
      rw [sourcePosition, heq]
      exact hs
  · have hi : i.val.val = m * j + b.val := by
      have hv := congrArg Fin.val hs
      simpa using hv.symm
    have hb : b.val < r := by have := i.property.2; omega
    by_cases hbpos : 0 < b.val
    · exact ⟨.inr (.inr ⟨b, hbpos, hb⟩), hs⟩
    · have hbzero : b = 0 := Fin.ext (Nat.eq_zero_of_not_pos hbpos)
      subst b
      have hr : 0 < r := by simpa using hb
      let a' : Junction m r := ⟨Fin.last m, hm, Or.inr hr⟩
      refine ⟨.inr (.inl a'), ?_⟩
      simpa [sourcePosition, internalToSource, a'] using hs

/-- The internal-source classification as an equivalence. -/
noncomputable def internalEquiv (hm : 0 < m) (hj : 0 < j) :
    Interior (m * j + r) ≃ InternalSource m j r :=
  (Equiv.ofBijective
    (fun s : InternalSource m j r =>
      (⟨sourcePosition hj s, sourcePosition_internal hj s⟩ : Interior (m * j + r)))
    ⟨fun s u h => sourcePosition_injective hj (congrArg Subtype.val h),
      fun i => by
        obtain ⟨s, hs⟩ := exists_internalSource hm hj i
        exact ⟨s, Subtype.ext hs⟩⟩).symm

/-- Evaluation at an internal source requires no endpoint compatibility. -/
theorem concat_sourcePosition (hj : 0 < j)
    (p : Fin m → Sequence V j) (t : Sequence V r) (s : InternalSource m j r) :
    concat p t (sourcePosition hj s) = sourceValue p t s := by
  rcases s with ⟨a, b⟩ | (a | b)
  · simp [sourcePosition, internalToSource, concat, sourceValue]
  · by_cases ha : a.val.val < m <;>
      simp [sourcePosition, internalToSource, concat, sourceValue, junctionValue, ha]
  · simp [sourcePosition, internalToSource, concat, sourceValue]

/-- Value-level classification of every internal output coordinate. -/
theorem concat_internal_cases (hm : 0 < m) (hj : 0 < j)
    (p : Fin m → Sequence V j) (t : Sequence V r) (i : Interior (m * j + r)) :
    (∃ a : Fin m, ∃ b : Interior j, concat p t i.val = p a b.val) ∨
    (∃ a : Junction m r, concat p t i.val = junctionValue p t a.val) ∨
    (∃ b : Interior r, concat p t i.val = t b.val) := by
  obtain ⟨s, hs⟩ := exists_internalSource hm hj i
  rw [← hs, concat_sourcePosition]
  rcases s with ⟨a, b⟩ | (a | b)
  · exact Or.inl ⟨a, b, rfl⟩
  · exact Or.inr (Or.inl ⟨a, rfl⟩)
  · exact Or.inr (Or.inr ⟨b, rfl⟩)

/-- Avoidance (or any unary property) reduces to the three primitive source
classes, not to an assumption on the concatenation itself. -/
theorem concat_internal_property (hm : 0 < m) (hj : 0 < j)
    (p : Fin m → Sequence V j) (t : Sequence V r) (P : V → Prop)
    (hp : ∀ (a : Fin m) (b : Interior j), P (p a b.val))
    (hq : ∀ a : Junction m r, P (junctionValue p t a.val))
    (ht : ∀ b : Interior r, P (t b.val))
    (i : Interior (m * j + r)) : P (concat p t i.val) := by
  rcases concat_internal_cases hm hj p t i with ⟨a, b, h⟩ | ⟨a, h⟩ | ⟨b, h⟩
  · simpa only [h] using hp a b
  · simpa only [h] using hq a
  · simpa only [h] using ht b

/-- The natural primitive hypotheses for a globally internally-disjoint
family.  The six fields mention only interiors of the selected segments,
intermediate junctions, and interiors of the selected tails.  They impose no
separation on the first and last vertices of different output paths. -/
structure InternallySeparated (p : E → Fin m → Sequence V j)
    (t : E → Sequence V r) : Prop where
  segment_injective : Injective (fun z : E × (Fin m × Interior j) =>
    p z.1 z.2.1 z.2.2.val)
  junction_injective : Injective (fun z : E × Junction m r =>
    junctionValue (p z.1) (t z.1) z.2.val)
  tail_injective : Injective (fun z : E × Interior r => t z.1 z.2.val)
  segment_junction : ∀ (e d : E) (a : Fin m) (b : Interior j) (c : Junction m r),
    p e a b.val ≠ junctionValue (p d) (t d) c.val
  segment_tail : ∀ (e d : E) (a : Fin m) (b : Interior j) (c : Interior r),
    p e a b.val ≠ t d c.val
  junction_tail : ∀ (e d : E) (a : Junction m r) (b : Interior r),
    junctionValue (p e) (t e) a.val ≠ t d b.val

/-- The primitive separation conditions imply injection on labelled internal
sources.  No concatenated-output injectivity is assumed. -/
theorem sourceValue_family_injective (p : E → Fin m → Sequence V j)
    (t : E → Sequence V r) (h : InternallySeparated p t) :
    Injective (fun z : E × InternalSource m j r => sourceValue (p z.1) (t z.1) z.2) := by
  rintro ⟨e, s⟩ ⟨d, u⟩ heq
  rcases s with ⟨a, b⟩ | (a | b) <;> rcases u with ⟨c, f⟩ | (c | f)
  · have h' : (e, (a, b)) = (d, (c, f)) := h.segment_injective heq
    exact congrArg (fun z : E × (Fin m × Interior j) =>
      (z.1, (Sum.inl z.2 : InternalSource m j r))) h'
  · exact False.elim (h.segment_junction e d a b c heq)
  · exact False.elim (h.segment_tail e d a b f heq)
  · exact False.elim (h.segment_junction d e c f a heq.symm)
  · have h' : (e, a) = (d, c) := h.junction_injective heq
    exact congrArg (fun z : E × Junction m r =>
      (z.1, (Sum.inr (Sum.inl z.2) : InternalSource m j r))) h'
  · exact False.elim (h.junction_tail e d a f heq)
  · exact False.elim (h.segment_tail d e c f b heq.symm)
  · exact False.elim (h.junction_tail d e c b heq.symm)
  · have h' : (e, b) = (d, f) := h.tail_injective heq
    exact congrArg (fun z : E × Interior r =>
      (z.1, (Sum.inr (Sum.inr z.2) : InternalSource m j r))) h'

/-- Main disjointness theorem: primitive piece-interior injection, junction
injection, and cross-piece separation give global internal injection for the
concatenated family.  Endpoint compatibility is needed for adjacency, but
not for this injectivity assertion. -/
theorem family_internal_injective (hm : 0 < m) (hj : 0 < j)
    (p : E → Fin m → Sequence V j) (t : E → Sequence V r)
    (h : InternallySeparated p t) :
    Injective (fun z : E × Interior (m * j + r) => concat (p z.1) (t z.1) z.2.val) := by
  rintro ⟨e, i⟩ ⟨d, k⟩ heq
  obtain ⟨s, hs⟩ := exists_internalSource hm hj i
  obtain ⟨u, hu⟩ := exists_internalSource hm hj k
  have heq' : sourceValue (p e) (t e) s = sourceValue (p d) (t d) u := by
    rw [← concat_sourcePosition hj, ← concat_sourcePosition hj, hs, hu]
    exact heq
  have hsu : (e, s) = (d, u) := sourceValue_family_injective p t h heq'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hsu
  exact Prod.ext rfl (Subtype.ext (hs.symm.trans hu))

/-- In particular, distinct family members have disjoint internal ranges. -/
theorem family_internal_disjoint (hm : 0 < m) (hj : 0 < j)
    (p : E → Fin m → Sequence V j) (t : E → Sequence V r)
    (h : InternallySeparated p t) :
    Pairwise (fun e d => Disjoint
      (Set.range (fun i : Interior (m * j + r) => concat (p e) (t e) i.val))
      (Set.range (fun i : Interior (m * j + r) => concat (p d) (t d) i.val))) := by
  intro e d hed
  rw [Set.disjoint_left]
  rintro v ⟨i, hi⟩ ⟨k, hk⟩
  have heq : (e, i) = (d, k) :=
    family_internal_injective hm hj p t h (hi.trans hk.symm)
  exact hed (congrArg Prod.fst heq)

/-- Identify canonical junction values with a separately selected junction
list.  Only segment starts and the tail start are used here. -/
theorem junctionValue_eq (p : Fin m → Sequence V j) (t : Sequence V r)
    (q : Fin (m + 1) → V)
    (hstart : ∀ a, p a 0 = q a.castSucc)
    (htail : t 0 = q (Fin.last m)) (a : Fin (m + 1)) :
    junctionValue p t a = q a := by
  unfold junctionValue
  split
  · rename_i ha
    rw [hstart]
    rfl
  · rename_i ha
    rw [htail]
    congr 1
    exact Fin.ext (by have := a.is_lt; simp; omega)

/-- Construct the primitive separation certificate using an externally
chosen list of junctions, as in a reservoir construction.  This theorem does
not select such a list or assume any graph structure. -/
theorem InternallySeparated.of_junctions
    (p : E → Fin m → Sequence V j) (t : E → Sequence V r)
    (q : E → Fin (m + 1) → V)
    (hstart : ∀ e a, p e a 0 = q e a.castSucc)
    (htail : ∀ e, t e 0 = q e (Fin.last m))
    (hp : Injective (fun z : E × (Fin m × Interior j) => p z.1 z.2.1 z.2.2.val))
    (hq : Injective (fun z : E × Junction m r => q z.1 z.2.val))
    (ht : Injective (fun z : E × Interior r => t z.1 z.2.val))
    (hpq : ∀ (e d : E) (a : Fin m) (b : Interior j) (c : Junction m r),
      p e a b.val ≠ q d c.val)
    (hpt : ∀ (e d : E) (a : Fin m) (b : Interior j) (c : Interior r),
      p e a b.val ≠ t d c.val)
    (hqt : ∀ (e d : E) (a : Junction m r) (b : Interior r), q e a.val ≠ t d b.val) :
    InternallySeparated p t := by
  have hval (e : E) (a : Fin (m + 1)) : junctionValue (p e) (t e) a = q e a :=
    junctionValue_eq (p e) (t e) (q e) (hstart e) (htail e) a
  refine ⟨hp, ?_, ht, ?_, hpt, ?_⟩
  · simpa only [hval] using hq
  · simpa only [hval] using hpq
  · simpa only [hval] using hqt

/-- Reindex the output along a length identity, for example
`m * j + r = k + 1` when a consumer expects `Fin (k + 2) → V`. -/
def concatOfLength {ℓ : ℕ} (hℓ : m * j + r = ℓ)
    (p : Fin m → Sequence V j) (t : Sequence V r) : Sequence V ℓ :=
  fun i => concat p t (Fin.cast (congrArg (fun n => n + 1) hℓ.symm) i)

theorem concatOfLength_first {ℓ : ℕ} (hℓ : m * j + r = ℓ)
    (hm : 0 < m) (hj : 0 < j) (p : Fin m → Sequence V j) (t : Sequence V r) :
    concatOfLength hℓ p t 0 = p ⟨0, hm⟩ 0 := by
  subst ℓ
  exact concat_first hm hj p t

@[simp] theorem concatOfLength_last {ℓ : ℕ} (hℓ : m * j + r = ℓ)
    (p : Fin m → Sequence V j) (t : Sequence V r) :
    concatOfLength hℓ p t (Fin.last ℓ) = t (Fin.last r) := by
  subst ℓ
  exact concat_last p t

theorem concatOfLength_step {ℓ : ℕ} (hℓ : m * j + r = ℓ)
    (hj : 0 < j) (R : V → V → Prop)
    (p : Fin m → Sequence V j) (t : Sequence V r) (h : Joins p t)
    (hp : ∀ a (b : Fin j), R (p a b.castSucc) (p a b.succ))
    (ht : ∀ b : Fin r, R (t b.castSucc) (t b.succ)) (i : Fin ℓ) :
    R (concatOfLength hℓ p t i.castSucc) (concatOfLength hℓ p t i.succ) := by
  subst ℓ
  exact concat_step hj R p t h hp ht i

theorem family_internal_injective_ofLength {ℓ : ℕ} (hℓ : m * j + r = ℓ)
    (hm : 0 < m) (hj : 0 < j)
    (p : E → Fin m → Sequence V j) (t : E → Sequence V r)
    (h : InternallySeparated p t) :
    Injective (fun z : E × Interior ℓ => concatOfLength hℓ (p z.1) (t z.1) z.2.val) := by
  subst ℓ
  exact family_internal_injective hm hj p t h

theorem concatOfLength_internal_property {ℓ : ℕ} (hℓ : m * j + r = ℓ)
    (hm : 0 < m) (hj : 0 < j)
    (p : Fin m → Sequence V j) (t : Sequence V r) (P : V → Prop)
    (hp : ∀ (a : Fin m) (b : Interior j), P (p a b.val))
    (hq : ∀ a : Junction m r, P (junctionValue p t a.val))
    (ht : ∀ b : Interior r, P (t b.val)) (i : Interior ℓ) :
    P (concatOfLength hℓ p t i.val) := by
  subst ℓ
  exact concat_internal_property hm hj p t P hp hq ht i

/-- The usual internal coordinates of a length-`k+1` path.
Its underlying position is definitionally `i.succ.castSucc`, matching
`Erdos571.AnchoredPaths.internalPosition` without importing that module. -/
def finInteriorEquiv (k : ℕ) : Fin k ≃ Interior (k + 1) where
  toFun i := ⟨i.succ.castSucc, Nat.zero_lt_succ _, Nat.succ_lt_succ i.is_lt⟩
  invFun i := ⟨i.val.val - 1, by have := i.property; omega⟩
  left_inv i := Fin.ext (by simp)
  right_inv i := Subtype.ext (Fin.ext (by have := i.property.1; dsimp; omega))

@[simp] theorem finInteriorEquiv_val {k : ℕ} (i : Fin k) :
    (finInteriorEquiv k i).val = i.succ.castSucc := rfl

/-- Directly usable as the `h_inj` argument of `AnchoredPaths.copyOfPaths`:
the target is a family on `Fin (k + 2)` with internal positions
`i.succ.castSucc`.  The assumptions remain primitive piece separation. -/
theorem family_internal_injective_fin {k : ℕ} (hk : m * j + r = k + 1)
    (hm : 0 < m) (hj : 0 < j)
    (p : E → Fin m → Sequence V j) (t : E → Sequence V r)
    (h : InternallySeparated p t) :
    Injective (fun z : E × Fin k =>
      concatOfLength hk (p z.1) (t z.1) z.2.succ.castSucc) := by
  rintro ⟨e, i⟩ ⟨d, b⟩ heq
  have heq' : (e, finInteriorEquiv k i) = (d, finInteriorEquiv k b) :=
    family_internal_injective_ofLength hk hm hj p t h heq
  obtain ⟨hed, hib⟩ := Prod.mk.inj heq'
  exact Prod.ext hed ((finInteriorEquiv k).injective hib)

/-- Transfer piecewise avoidance to the exact internal coordinates expected
by `AnchoredPaths.copyOfPaths`.  For example, take `P v := v ∉ forbidden`. -/
theorem concatOfLength_internal_property_fin {k : ℕ} (hk : m * j + r = k + 1)
    (hm : 0 < m) (hj : 0 < j)
    (p : Fin m → Sequence V j) (t : Sequence V r) (P : V → Prop)
    (hp : ∀ (a : Fin m) (b : Interior j), P (p a b.val))
    (hq : ∀ a : Junction m r, P (junctionValue p t a.val))
    (ht : ∀ b : Interior r, P (t b.val)) (i : Fin k) :
    P (concatOfLength hk p t i.succ.castSucc) :=
  concatOfLength_internal_property hk hm hj p t P hp hq ht (finInteriorEquiv k i)

end Erdos571.PathConcatenation8
