import Submission.WordDefs

/-!
# Reordering the marked prefix

Keep the marker fixed while inserting ordinary vertices in increasing label order.
If the newest vertex is not the desired root, put it last. If it is the root, put
it first and use its old parent as the root of the smaller prefix. Thus the
parent order and the matching of gap requests are constructed together.
-/

namespace Erdos548.Words

/-- Ordinary indices `0,...,n-1` and one distinguished label `t`. -/
private abbrev Labels (n t : ℕ) := {x : ℕ // x < n ∨ x = t}

private theorem belowOrLast {x n : ℕ} : x < n ∨ x = n ↔ x < n + 1 :=
  ⟨fun | .inl h => Nat.lt_succ_of_lt h | .inr rfl => Nat.lt_succ_self _,
   fun h => Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h)⟩

/-- Insert a fresh label `a` into an enumeration, with `none` as its index. -/
private def insertLabel {I : Type} {P Q : ℕ → Prop} (e : I ≃ {x // P x}) (a : ℕ)
    (fresh : ¬ P a) (range : ∀ x, Q x ↔ x = a ∨ P x) : Option I ≃ {x // Q x} where
  toFun
    | none => ⟨a, (range _).2 (.inl rfl)⟩
    | some i => ⟨(e i).val, (range _).2 (.inr (e i).property)⟩
  invFun x := if h : x.val = a then none
    else some (e.invFun ⟨x.val, ((range _).1 x.property).resolve_left h⟩)
  left_inv := by
    intro i
    cases i with
    | none => exact dif_pos rfl
    | some i =>
      have hi : (e i).val ≠ a := fun h => fresh (h ▸ (e i).property)
      dsimp only
      rw [dif_neg hi]
      exact congrArg some (e.left_inv i)
  right_inv := by
    intro x
    dsimp only
    refine if h : x.val = a then ?_ else ?_
    · rw [dif_pos h]
      exact Subtype.ext h.symm
    · rw [dif_neg h]
      exact Subtype.ext (congrArg (fun z : {x // P x} => z.val)
        (e.right_inv ⟨x.val, ((range _).1 x.property).resolve_left h⟩))

/-- Extend the ordinary range by one; the distinguished label is unchanged. -/
private def ordinary {I : Type} {n t : ℕ} (e : I ≃ Labels n t) (h : n < t) :
    Option I ≃ Labels (n + 1) t :=
  insertLabel e n (fun hn => hn.elim (Nat.lt_irrefl _) (Nat.ne_of_lt h)) (by
    intro x
    constructor
    · rintro (hx | hx)
      · rcases belowOrLast.2 hx with h' | h'
        · exact .inr (.inl h')
        · exact .inl h'
      · exact .inr (.inr hx)
    · rintro (rfl | hx)
      · exact .inl (Nat.lt_succ_self _)
      · exact hx.imp Nat.lt_succ_of_lt id)

/-- The old distinguished label `n` becomes ordinary; insert a new distinguished label. -/
private def extra {I : Type} {n t : ℕ} (e : I ≃ Labels n n) (h : n < t) :
    Option I ≃ Labels (n + 1) t :=
  insertLabel e t (fun ht => Nat.not_lt_of_ge h (belowOrLast.1 ht))
    (fun _ => ⟨fun | .inl hx => .inr (belowOrLast.2 hx) | .inr hx => .inl hx,
               fun | .inl hx => .inr hx | .inr hx => .inl (belowOrLast.1 hx)⟩)

private def first {n : ℕ} : Fin (n + 1) := ⟨0, Nat.zero_lt_succ n⟩

/-- Use `none` at the front. -/
private def front (n : ℕ) : Fin (n + 1) ≃ Option (Fin n) where
  toFun
    | ⟨0, _⟩ => none
    | ⟨i + 1, hi⟩ => some ⟨i, Nat.lt_of_succ_lt_succ hi⟩
  invFun
    | none => first
    | some i => i.succ
  left_inv
    | ⟨0, _⟩ => rfl
    | ⟨_ + 1, _⟩ => rfl
  right_inv
    | none => rfl
    | some _ => rfl

/-- Use `none` at the end. -/
private def back (n : ℕ) : Fin (n + 1) ≃ Option (Fin n) where
  toFun i := if h : i.val < n then some ⟨i.val, h⟩ else none
  invFun
    | none => Fin.last n
    | some i => i.castSucc
  left_inv := by
    intro i
    dsimp only
    refine if h : i.val < n then ?_ else ?_
    · rw [dif_pos h]
      rfl
    · rw [dif_neg h]
      exact Fin.ext (Nat.eq_of_lt_succ_of_not_lt i.isLt h).symm
  right_inv
    | none => dif_neg (Nat.lt_irrefl n)
    | some i => dif_pos i.isLt

/-- Append the new ordinary label to the end of the order. -/
private def appendOrd {m n t : ℕ} (e : Fin m ≃ Labels n t) (h : n < t) :
    Fin (m + 1) ≃ Labels (n + 1) t :=
  (back m).trans (ordinary e h)

private theorem appendOrd_old {m n t : ℕ} (e : Fin m ≃ Labels n t) (h : n < t) (i : Fin m) :
    (appendOrd e h i.castSucc).val = (e i).val := by
  have hi : back m i.castSucc = some i := dif_pos i.isLt
  change (ordinary e h (back m i.castSucc)).val = _
  rw [hi]
  rfl

private theorem appendOrd_last {m n t : ℕ} (e : Fin m ≃ Labels n t) (h : n < t) :
    (appendOrd e h (Fin.last m)).val = n := by
  have hi : back m (Fin.last m) = none := dif_neg (Nat.lt_irrefl m)
  change (ordinary e h (back m (Fin.last m))).val = _
  rw [hi]
  rfl

private def singletonOrder (t : ℕ) : Fin 1 ≃ Labels 0 t where
  toFun _ := ⟨t, .inr rfl⟩
  invFun _ := first
  left_inv i := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt)).symm
  right_inv x := Subtype.ext (x.property.resolve_left (Nat.not_lt_zero _)).symm

private def fullOrder (n : ℕ) : Labels n n ≃ Fin (n + 1) where
  toFun x := ⟨x.val, belowOrLast.1 x.property⟩
  invFun i := ⟨i.val, belowOrLast.2 i.isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Keep the final marker `s+1` fixed. Use just the first `k` ordinary edges and
one extra request with index `t`, rooting this smaller tree at `p t`. -/
private structure PrefixOrder (s : ℕ) (p : ℕ → ℕ) (k t : ℕ) where
  vert : Fin (k + 2) ≃ Labels (k + 1) (s + 1)
  gap : Fin (k + 1) ≃ Labels k t
  root : (vert first).val = p t
  step (i : Fin (k + 1)) : {b : Fin (k + 2) // b.val ≤ i.val ∧
    (vert b).val = p (gap i).val ∧ MarkAdj s p (vert b).val (vert i.succ).val}

/-- If the desired root is already present, append the leaf `k+1` using request `k`. -/
private def leafLast {s k t : ℕ} {p : ℕ → ℕ} (o : PrefixOrder s p k t)
    (hk : k < s) (hkt : k < t) (hpk : p k ≤ k) : PrefixOrder s p (k + 1) t := by
  let hv := Nat.succ_lt_succ hk
  refine { vert := appendOrd o.vert hv, gap := appendOrd o.gap hkt,
           root := (appendOrd_old o.vert hv first).trans o.root, step := ?_ }
  intro i
  refine if hi : i.val < k + 1 then ?_ else ?_
  · let j : Fin (k + 1) := ⟨i.val, hi⟩
    let a := o.step j
    refine ⟨a.val.castSucc, a.property.1, ?_, ?_⟩
    · change (appendOrd o.vert hv a.val.castSucc).val = p (appendOrd o.gap hkt j.castSucc).val
      rw [appendOrd_old, appendOrd_old]
      exact a.property.2.1
    · change MarkAdj s p (appendOrd o.vert hv a.val.castSucc).val
          (appendOrd o.vert hv j.succ.castSucc).val
      rw [appendOrd_old, appendOrd_old]
      exact a.property.2.2
  · have hil : i = Fin.last (k + 1) := Fin.ext (Nat.eq_of_lt_succ_of_not_lt i.isLt hi)
    subst i
    let b := o.vert.invFun ⟨p k, Or.inl (Nat.lt_succ_of_le hpk)⟩
    have hb : (o.vert b).val = p k := congrArg Subtype.val (o.vert.right_inv _)
    refine ⟨b.castSucc, Nat.le_of_lt_succ b.isLt, ?_, ?_⟩
    · rw [appendOrd_old, appendOrd_last, hb]
    · rw [appendOrd_old, Fin.succ_last, appendOrd_last, hb]
      exact Or.inr (Or.inr ⟨k, hk, Or.inl ⟨rfl, rfl⟩⟩)

/-- When `k+1` is the desired root, root the smaller tree at `p k` using `k` as
its extra request. Prepend `k+1`, using request `t` on the reversed edge to `p k`. -/
private def leafFirst {s k t : ℕ} {p : ℕ → ℕ} (o : PrefixOrder s p k k)
    (hk : k < s) (hkt : k < t) (ht : p t = k + 1) : PrefixOrder s p (k + 1) t := by
  refine { vert := (front _).trans (ordinary o.vert (Nat.succ_lt_succ hk)),
           gap := (front _).trans (extra o.gap hkt), root := ht.symm, step := ?_ }
  intro i
  match i with
  | ⟨0, _⟩ =>
    exact ⟨first, Nat.le_refl _, ht.symm, Or.inr (Or.inr ⟨k, hk, Or.inr ⟨o.root, rfl⟩⟩)⟩
  | ⟨j + 1, hj⟩ =>
    let a := o.step ⟨j, Nat.lt_of_succ_lt_succ hj⟩
    exact ⟨a.val.succ, Nat.succ_le_succ a.property.1, a.property.2⟩

private def prefixOrder (s : ℕ) (p : ℕ → ℕ) (hp : ∀ i ≤ s, p i ≤ i) :
    (k : ℕ) → k ≤ s → (t : ℕ) → k ≤ t → p t ≤ k → PrefixOrder s p k t
  | 0, _, t, _, ht =>
    let h := (Nat.eq_zero_of_le_zero ht).symm
    { vert := (front 1).trans (ordinary (singletonOrder (s + 1)) (Nat.zero_lt_succ s))
      gap := singletonOrder t
      root := h
      step := fun _ => ⟨first, Nat.zero_le _, h, Or.inl ⟨rfl, rfl⟩⟩ }
  | k + 1, hk, t, hkt, ht =>
    let hks : k ≤ s := Nat.le_of_lt hk
    if h : p t ≤ k then
      leafLast (prefixOrder s p hp k hks t (Nat.le_of_lt hkt) h) hk hkt (hp k hks)
    else
      leafFirst (prefixOrder s p hp k hks k (Nat.le_refl _) (hp k hks)) hk hkt
        (Nat.le_antisymm ht (Nat.lt_of_not_ge h))

theorem exists_reorder (s : ℕ) (p : ℕ → ℕ) (hp : ∀ i ≤ s, p i ≤ i) :
    Nonempty (Reorder s p) := by
  have hs := Nat.le_refl s
  let o := prefixOrder s p hp s hs s hs (hp s hs)
  exact ⟨{ vert := o.vert.trans (fullOrder (s + 1)), gap := o.gap.trans (fullOrder s),
           par := fun i => (o.step i).val, prev := fun i => (o.step i).property.1,
           same := fun i => (o.step i).property.2.1, edge := fun i => (o.step i).property.2.2 }⟩

end Erdos548.Words
