import Submission.E713.UAvg

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! A local affine-law error estimate. The reflected point is obtained by a word in
four row permutations; no assertion of exact closure, even on a trimmed set, is needed. -/

namespace Erdos713Partial.Prism.PRF

variable {X K : Type*} [Finite X] [AddCommGroup K]

private theorem rate_or4 (P Q R S : X → Prop) :
    rate (fun x ↦ P x ∨ Q x ∨ R x ∨ S x) ≤ rate P + (rate Q + (rate R + rate S)) := by
  linarith only [rate_or_le P (fun x ↦ Q x ∨ R x ∨ S x),
    rate_or_le Q (fun x ↦ R x ∨ S x), rate_or_le R S]

/-- If most table evaluations give a kept, correctly labeled answer, most
ordered pairs have a kept representative of the reflection `2 • f x - f y`. -/
theorem reflect_count (L : X → Equiv.Perm X) (f : X → K) (g : K)
    (keep : X → Prop) (E : X × X → Prop)
    (law : ∀ x y, E (x,y) → keep (L x y) ∧ f (L x y) = g - f x - f y) :
    num (fun p : X × X ↦ ¬∃ u, keep u ∧ f u = 2 • f p.1 - f p.2) ≤
      4 * num (fun p ↦ ¬E p) := by
  classical
  cases isEmpty_or_nonempty X with
  | inl h => simp [num, Nat.card_of_isEmpty]
  | inr h =>
    let B (p : X × X) := ¬E p
    let M (p : X × X) := ¬∃ u, keep u ∧ f u = 2 • f p.1 - f p.2
    obtain ⟨z,hz⟩ := exists_row_rate_le B
    let A (x : X) := B (z,x)
    let e := Equiv.prodCongrRight (fun _ : X ↦ L z)
    let e' := Equiv.prodShear (L z) (fun x ↦ (L z).trans (L x))
    have hit (p : X × X) (hm : M p) : A p.1 ∨ A p.2 ∨ B (e p) ∨ B (e' p) := by
      by_contra! hn
      rcases p with ⟨x,y⟩
      have hx : E (z,x) := not_not.mp hn.1
      have hy : E (z,y) := not_not.mp hn.2.1
      have hc : E (x,L z y) := not_not.mp hn.2.2.1
      have hd : E (L z x,L x (L z y)) := not_not.mp hn.2.2.2
      refine hm ⟨_, (law _ _ hd).1, ?_⟩
      rw [(law _ _ hd).2, (law _ _ hc).2, (law _ _ hx).2, (law _ _ hy).2]
      abel
    have hr : rate M ≤ 4 * rate B := calc
      rate M ≤ _ := rate_mono hit
      _ ≤ rate (fun p : X × X ↦ A p.1) + (rate (fun p : X × X ↦ A p.2) +
          (rate (fun p ↦ B (e p)) + rate (fun p ↦ B (e' p)))) :=
        rate_or4 (fun p : X × X ↦ A p.1) (fun p : X × X ↦ A p.2)
          (fun p ↦ B (e p)) (fun p ↦ B (e' p))
      _ ≤ _ := by
        rw [rate_fst_of_nonempty, rate_snd_of_nonempty, rate_comp_equiv e B, rate_comp_equiv e' B]
        change rate A ≤ rate B at hz
        linarith
    have hc := mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℝ) (Nat.card (X × X)))
    rw [card_mul_rate, mul_left_comm, card_mul_rate] at hc
    exact_mod_cast hc

/-- Restrict an involution to a set, fixing the points whose partners lie outside.
In particular all evaluations known to stay in the set agree with the old row. -/
noncomputable def cutRow {V : Type*} (S : Set V) (e : Equiv.Perm V)
    (inv : ∀ x, e (e x) = x) : Equiv.Perm S := by
  classical
  let F (x : S) : S := if hx : e x.val ∈ S then ⟨e x.val, hx⟩ else x
  have hi (x : S) : F (F x) = x := by
    by_cases hx : e x.val ∈ S
    · apply Subtype.ext; simp [F, hx, inv, x.property]
    · simp [F, hx]
  exact ⟨F, F, hi, hi⟩

theorem cutRow_of_mem {V : Type*} {S : Set V} (e : Equiv.Perm V)
    (inv : ∀ x, e (e x) = x) (x : S) (hx : e x.val ∈ S) :
    (cutRow S e inv x).val = e x.val := by classical simp [cutRow,hx]

end Erdos713Partial.Prism.PRF
