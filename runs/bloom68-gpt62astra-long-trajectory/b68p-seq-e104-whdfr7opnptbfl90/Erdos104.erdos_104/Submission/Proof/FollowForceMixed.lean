import Submission.Proof.FollowForceFrame

/-! # Transport of the ordinary hereditary one-place input

Swapping the field coordinates negates all three actual spoke orders;
permuting the slots preserves mixedness and the physical induced subtable.
No invariance of a place under a field operation is postulated.
-/
namespace Audit104.FollowForce.Frame
open Audit104.Height Audit104.PoleLayer Audit104.FollowLocal Finset
open scoped Classical
noncomputable section
variable {k F I E : Type*} [Field k] [Field F] [Algebra k F] [Fintype E] (D : Frame I E F)

def mixedWithin (v : Place k F) (B : Finset I) : Finset E := univ.filter fun e ↦
  D.T.Mixed (fun (w : Place k F) h i ↦ w.ord (spoke (D.pin i) (D.site h))) v e ∧
  D.T.p e ∈ B ∧ D.T.q e ∈ B ∧ D.T.r e ∈ B

/-- Counts sites at an individual place in a physical induced subtable, not
residue classes. The total pin budget may include unused labels. -/
def UniformMixed (k : Type*) [Field k] [Algebra k F] (f : ℕ → ℝ) : Prop :=
  ∀ (v : Place k F) B, B ⊆ D.pool → ((D.mixedWithin v B).card : ℝ) ≤ f B.card

theorem parent_bound {f : ℕ → ℝ} (h : D.UniformMixed k f) (v : Place k F) :
    (mixedSites D.T D.pin D.site v).card ≤ ⌊f D.n⌋₊ := by
  apply Nat.le_floor
  have he : D.mixedWithin v D.pool = mixedSites D.T D.pin D.site v := by
    ext e; simp [mixedWithin, mixedSites, D.p_in e, D.q_in e, D.r_in e]
  rw [← he]; exact h v D.pool Subset.rfl

private theorem swap_order (v : Place k F) {p h : Point F} (hb : Bar p h) :
    v.ord (spoke p.swap h.swap) = -v.ord (spoke p h) := by
  change v.ord (p.y-h.y) = _; rw [hb.recip,v.ord_inv]

private theorem model_mixedWithin (V : Finset (Place k F)) (β : ℝ) (a : Axis) (v : V) (B : Finset I) :
    (D.model V β a).mixedOn v B = D.mixedWithin v.1 B := by
  cases a with
  | direct => rfl
  | other =>
    apply Finset.ext; intro e
    unfold Model.mixedOn mixedWithin; rw [mem_filter,mem_filter]
    simp only [mem_univ,true_and]
    let o (i : I) := v.1.ord (spoke (D.pin i) (D.site e))
    let s (i : I) := v.1.ord (spoke (D.pin i).swap (D.site e).swap)
    change (¬(s (D.T.p e) = s (D.T.q e) ∧ s (D.T.q e) = s (D.T.r e)) ∧ _) ↔
      (¬(o (D.T.p e) = o (D.T.q e) ∧ o (D.T.q e) = o (D.T.r e)) ∧ _)
    simp only [s,swap_order v.1 (D.bars.hub e),swap_order v.1 (D.bars.left e),
      swap_order v.1 (D.bars.right e), neg_inj]; rfl

private theorem exchange_mixedWithin (v : Place k F) (B : Finset I) :
    D.exchange.mixedWithin v B = D.mixedWithin v B := by
  apply Finset.ext; intro e
  unfold mixedWithin; rw [mem_filter,mem_filter]; simp only [mem_univ,true_and]
  let o (i : I) := v.ord (spoke (D.pin i) (D.site e))
  let p := D.T.p e; let q := D.T.q e; let r := D.T.r e
  change (¬(o q = o p ∧ o p = o r) ∧ q ∈ B ∧ p ∈ B ∧ r ∈ B) ↔
    (¬(o p = o q ∧ o q = o r) ∧ p ∈ B ∧ q ∈ B ∧ r ∈ B)
  grind

theorem model_onePlace (V : Finset (Place k F)) (β : ℝ) (r : Hub) (a : Axis) {f : ℕ → ℝ}
    (h : D.UniformMixed k f) : ((D.nominate r).model V β a).OnePlace f := by
  intro v B hB
  rw [model_mixedWithin]
  have hsub := hB.trans (D.nominate r).within
  rw [nominate_pool] at hsub
  cases r with
  | first => exact h v.1 B hsub
  | second => simpa only [nominate,exchange_mixedWithin] using h v.1 B hsub

end
end Audit104.FollowForce.Frame
