import Submission.Upper.FareyWord
import Submission.Upper.FareyTransport

/-! # Farey hub templates: public hand-off

`Farey.checked hp hk` supplies the graph and gap data for the explicit,
computable word `Farey.terminals h p` (`m = h+1`, `m < p`, `2 ≤ k`). The gap
field is on the very `Hub.Interval` used by the counting lemmas.

`Farey.witness_of_upper hp hk` takes just the missing upper bound for its
positive clean powers at `1 + p/(k*p+m)`. It changes the exponent convention
and reindexes the private vertices to give the numerical `Densify.Witness`.
Neither the upper bound nor any batch-growth assumption is part of `checked`.
-/

namespace Erdos571.Hub.Farey
open SimpleGraph Alg Densify

/-- Fixed data that can be consumed independently of the extremal theorem. -/
structure Checked (h p k : ℕ) (a : Hubs h → ℕ) : Prop where
  degree : ∀ i, (incidentLinks a i).card = q h p i + 1
  links : Fintype.card (Link a) = p
  roots : Fintype.card (Root a) = p+1
  inner : Fintype.card (Inner a k) = (k-1)*p + (h+1)
  edges [Fintype (template a k).edgeSet] : (template a k).edgeFinset.card = k*p + (h+1)
  tree : (template a k).IsTree
  bipartite : (template a k).IsBipartite
  independent : ∀ r s : Root a, ¬ (template a k).Adj (.inl r) (.inl s)
  noIsolates : NoIsolates (template a k)
  gaps : ∀ B : Interval h, (h+1) * B.Y a ≤ p * B.u

variable {h p k : ℕ} {a : Hubs h → ℕ}

theorem checked (hp : h+1 < p) (hk : 2 ≤ k) : Checked h p k (terminals h p) where
  degree := core_degree hp
  links := card_link hp
  roots := by rw [card_root, card_link hp]
  inner := by rw [card_inner, card_link hp]
  edges := by intro _; rw [template_edges hk, Interval.b, card_link hp]
  tree := template_isTree hk
  bipartite := template_bipartite hk
  independent := template_independent
  noIsolates := template_no_isolates hk
  gaps := gap_Y_le hp

/-- With `m = h+1`, `b = k*p+m` and `u = (k-1)*p+m`, one has `u+p=b`. -/
theorem inner_add_p (hk : 2 ≤ k) : (k-1)*p+(h+1) + p = k*p+(h+1) := by
  obtain ⟨v, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  simp only [Nat.succ_eq_add_one, Nat.add_one_sub_one, Nat.add_mul, Nat.one_mul]; omega

theorem exponent_eq (hk : 2 ≤ k) :
    2 - (((k-1)*p+(h+1) : ℕ) : ℝ) / (k*p+(h+1) : ℕ) = 1 + (p:ℝ) / (k*p+(h+1) : ℕ) := by
  have hb : 0 < ((k*p+(h+1) : ℕ) : ℝ) := by positivity
  have he : (((k-1)*p+(h+1) : ℕ) : ℝ) + p = ((k*p+(h+1) : ℕ) : ℝ) := by exact_mod_cast inner_add_p hk
  rw [eq_sub_of_add_eq he, sub_div, div_self hb.ne']; ring

/-- Package a future power upper without changing its named graph. -/
theorem Checked.upperTemplate (d : Checked h p k a)
    (upper : PowerUpper (template a k) ((k-1)*p+(h+1)) (k*p+(h+1))) :
    UpperTemplate (template a k) (k*p+(h+1)) := by
  refine ⟨d.bipartite, d.independent, ?_, by rwa [d.inner]⟩
  simpa only [edgeFinset_card, ← Nat.card_eq_fintype_card] using d.edges

/-- Only the extremal estimate is conditional. All graph data, cardinalities,
gap bounds and the transport to `Fin` are supplied by this construction. -/
theorem witness_of_upper (hp : h+1 < p) (hk : 2 ≤ k)
    (upper : ∀ t : ℕ, 0 < t → Upper (cleanPower (template (terminals h p) k) t)
      (1 + (p:ℝ) / (k*p+(h+1) : ℕ))) :
    Witness ((k-1)*p+(h+1)) (k*p+(h+1)) := by
  let d := checked hp hk
  have up := d.upperTemplate (fun t ht ↦ by rw [exponent_eq hk]; exact upper t ht)
  simpa only [d.inner] using up.toWitness d.noIsolates

end Erdos571.Hub.Farey
