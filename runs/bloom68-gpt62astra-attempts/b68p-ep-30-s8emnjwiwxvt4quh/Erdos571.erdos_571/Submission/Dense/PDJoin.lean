import Submission.Construction.PBase

/-! The full opposite-side attachment `H(1)` (including the edge between
centers). An ordinary copy inside two opposite neighborhoods extends even
when its orientation was not prescribed in advance. -/
namespace PP.PD
open SimpleGraph Finset
noncomputable section
open Classical
variable {W V : Type}

/-- The label of a new root is the shade to which it attaches. -/
def join (H : SimpleGraph W) (c : W → Bool) : SimpleGraph (W ⊕ Bool) where
  Adj x y := match x,y with
    | .inl x,.inl y => H.Adj x y
    | .inl x,.inr b | .inr b,.inl x => c x = b
    | .inr b,.inr b' => b ≠ b'
  symm := ⟨by rintro (x|b) (y|b') h; exacts [h.symm,h,h,Ne.symm h]⟩
  loopless := ⟨by rintro (x|b); exacts [H.loopless.irrefl x,not_not_intro rfl]⟩

private theorem bool_step {a b c d : Bool} (hab : a ≠ b) (hcd : c ≠ d) : a=c ↔ b=d := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

/-- Equality of two proper shades propagates along any walk. -/
theorem shade_agreement {H : SimpleGraph W} {c k : W → Bool} (hc : Proper H c) (hk : Proper H k)
    {u v : W} (p : H.Reachable u v) : c u=k u ↔ c v=k v := by
  have h := (reachable_iff_reflTransGen u v).mp p
  clear p
  induction h with
  | refl => rfl
  | tail _ h ih => exact ih.trans (bool_step (hc h) (hk h))

/-- Two Boolean colorings on a connected graph differ by one global
permutation, not independently at the vertices of a copy. -/
theorem align {H : SimpleGraph W} (conn : H.Connected) {c k : W → Bool}
    (hc : Proper H c) (hk : Proper H k) : ∃ e : Equiv.Perm Bool, ∀ x, e (c x) = k x := by
  obtain ⟨u⟩ := conn.nonempty
  have all (x : W) : c u=k u ↔ c x=k x := shade_agreement hc hk (conn u x)
  by_cases h : c u=k u
  · exact ⟨Equiv.refl _,fun x => (all x).mp h⟩
  · refine ⟨Equiv.boolNot,fun x => ?_⟩
    have ne := (all x).not.mp h
    change (!c x)=k x
    revert ne; generalize c x = a, k x = b; cases a <;> cases b <;> decide

/-- Install the centers using a single global permutation of the shades.
This form also works for a disconnected but already aligned copy. -/
theorem extend_aligned {H : SimpleGraph W} {G : SimpleGraph V} {c : W → Bool} {col : V → Bool}
    (hcol : Proper G col) {u v : V} (huv : G.Adj u v) (f : Copy H G)
    (hf : ∀ x, (G.Adj u (f x) ∨ G.Adj v (f x)) ∧ f x ≠ u ∧ f x ≠ v)
    (e : Equiv.Perm Bool) (he : ∀ x, e (c x)=col (f x)) : join H c ⊑ G := by
  let root (b : Bool) := if e b = col u then v else u
  have diff (b b' : Bool) (h : b≠b') : (e b = col u) ↔ ¬(e b' = col u) := by
    have ne := (e.injective.ne h)
    revert ne; generalize e b = x, e b' = y, col u = z; cases x <;> cases y <;> cases z <;> decide
  have cross (b b' : Bool) (h : b ≠ b') : G.Adj (root b) (root b') := by
    dsimp [root]; by_cases h' : e b=col u
    · rw [if_pos h',if_neg ((diff b b' h).mp h')]; exact huv.symm
    · rw [if_neg h',if_pos (not_not.mp ((diff b b' h).not.mp h'))]; exact huv
  have hit (x : W) : G.Adj (root (c x)) (f x) := by
    dsimp [root]; rw [he]; split_ifs with h
    · exact (hf x).1.resolve_left (fun a => hcol a h.symm)
    · apply (hf x).1.resolve_right; intro a
      have h' := (bool_step (hcol huv) (hcol a).symm).mpr (rfl : col v=col v)
      exact h h'.symm
  let g := Sum.elim (⇑f) root
  refine ⟨⟨⟨g,?_⟩,?_⟩⟩
  · rintro (x|b) (y|b') h
    · exact f.toHom.map_adj (show H.Adj x y from h)
    · exact (show c x=b' from h) ▸ (hit x).symm
    · exact (show c y=b from h) ▸ hit y
    · exact cross b b' h
  · have avoid (x : W) (b : Bool) : f x ≠ root b := by
      dsimp [root]; split_ifs; exacts [(hf x).2.2,(hf x).2.1]
    rintro (x|b) (y|b') h
    · exact congrArg Sum.inl (f.injective h)
    · exact (avoid x b' h).elim
    · exact (avoid y b h.symm).elim
    · apply congrArg Sum.inr; by_contra ne; exact (cross b b' ne).ne h

/-- Given an ordinary `H`-copy into the union of the two neighborhoods,
avoiding the two centers, install the centers injectively. -/
theorem extend_copy {H : SimpleGraph W} {G : SimpleGraph V} {c : W → Bool} {col : V → Bool}
    (conn : H.Connected) (hc : Proper H c) (hcol : Proper G col) {u v : V} (huv : G.Adj u v)
    (f : Copy H G) (hf : ∀ x, (G.Adj u (f x) ∨ G.Adj v (f x)) ∧ f x ≠ u ∧ f x ≠ v) :
    join H c ⊑ G := by
  obtain ⟨e,he⟩ := align conn hc (k:=fun x => col (f x)) (fun _ _ h => hcol (f.toHom.map_adj h))
  exact extend_aligned hcol huv f hf e he

end
end PP.PD
