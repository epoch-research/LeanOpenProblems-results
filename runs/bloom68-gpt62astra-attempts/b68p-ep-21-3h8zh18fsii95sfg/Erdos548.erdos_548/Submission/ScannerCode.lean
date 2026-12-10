import Submission.TreeOrder

/-!
# Successful scanner codes

A code records the whole prefix consumed by a successful scan of a shape,
including the non-neighbors passed over at each graft.
-/

namespace TreeScanner

open TreeOrder

/-- A successful scan at `u`, indexed by its shape and exact consumed input. -/
inductive Code {V : Type*} (G : SimpleGraph V) : Shape → V → List V → Prop where
  | root (u : V) : Code G .root u []
  | graft {a b : Shape} {u w : V} {skip ca cb : List V}
      (hn : ∀ x ∈ skip, ¬ G.Adj u x) (ha : G.Adj u w)
      (hc : Code G a w ca) (hr : Code G b u cb) :
      Code G (.graft a b) u (skip ++ w :: (ca ++ cb))

variable {V : Type*} {G : SimpleGraph V}

/-- Cutting a word at its first neighbor of `u` determines all three pieces. -/
theorem seek_unique {u w w' : V} {skip skip' tail tail' : List V}
    (hn : ∀ x ∈ skip, ¬ G.Adj u x) (ha : G.Adj u w)
    (hn' : ∀ x ∈ skip', ¬ G.Adj u x) (ha' : G.Adj u w')
    (h : skip ++ w :: tail = skip' ++ w' :: tail') :
    skip = skip' ∧ w = w' ∧ tail = tail' := by
  classical
  let p (x : V) := decide (¬ G.Adj u x)
  have first {s t : List V} {v : V} (hs : ∀ x ∈ s, ¬ G.Adj u x) (hv : G.Adj u v) :
      (s ++ v :: t).takeWhile p = s := by
    rw [List.takeWhile_append_of_pos (p := p) (by simpa [p] using hs)]
    simp [List.takeWhile, p, hv]
  have he := congrArg (List.takeWhile p) h
  rw [first hn ha, first hn' ha'] at he
  subst skip'
  exact ⟨rfl, List.cons.inj (List.append_cancel_left h)⟩

/-- Two successful codes for the same shape and root cannot be distinct
prefixes of a common input. -/
theorem Code.unique {s u c d} (hc : Code G s u c) (hd : Code G s u d)
    {L M : List V} (h : c ++ L = d ++ M) : c = d := by
  induction hc generalizing d L M with
  | root u => cases hd; rfl
  | graft hn ha hc hr ia ib =>
    cases hd with
    | graft hn' ha' hc' hr' =>
      simp only [List.append_assoc, List.cons_append] at h
      obtain ⟨rfl, rfl, ht⟩ := seek_unique hn ha hn' ha' h
      obtain rfl := ia hc' ht
      rw [ib hr' (List.append_cancel_left ht)]

/-- A successful code on distinct input labels supplies a fitting labelled
pattern, using only its root and labels from the consumed prefix. -/
theorem Code.realize {s u c} (hc : Code G s u c) (hn : (u :: c).Nodup) :
    ∃ q : Pattern V, q.shape = s ∧ q.rootLabel = u ∧ q.labels.Nodup ∧ q.Fits G id ∧
      ∀ x ∈ q.labels, x ∈ u :: c := by
  induction hc with
  | root u => exact ⟨.root u, rfl, rfl, hn, trivial, fun _ hx => hx⟩
  | @graft a b u w skip ca cb _ ha _ _ ia ib =>
    -- Remove the skipped labels, then group each branch's root with its code.
    have keep := (List.sublist_append_right skip (w :: (ca ++ cb))).cons_cons u
    have split := List.perm_middle (a := u) (l₁ := w :: ca) (l₂ := cb)
    obtain ⟨hna, hnb, hd⟩ := List.nodup_append'.mp (split.nodup_iff.mpr (keep.nodup hn))
    obtain ⟨p, hp, hw, hnp, hfp, hmp⟩ := ia hna
    obtain ⟨q, hq, hu, hnq, hfq, hmq⟩ := ib hnb
    refine ⟨.graft p q, congrArg₂ Shape.graft hp hq, hu, hnp.append hnq ?_,
      ⟨hfp, hfq, ?_⟩, ?_⟩
    · intro x hx hy
      exact hd (hmp x hx) (hmq x hy)
    · simpa only [id_eq, hw, hu] using ha.symm
    · intro x hx
      apply keep.subset
      apply split.subset
      exact List.mem_append.mpr ((List.mem_append.mp hx).imp (hmp x) (hmq x))

end TreeScanner
