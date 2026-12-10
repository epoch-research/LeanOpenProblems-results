import Submission.WireTrace

/-! Turn per-original-label load bounds into the conditional incoming-dart bound.
The exposed labels of a dart can include its private decoration and its *source*
(the endpoint not already fixed). References can include both endpoints, decorations,
and an arbitrary private blocker. Only the former load is bounded. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos713.WireConflict.Net
universe u v w
variable {V : Type u} {E : Type v} {L : Type w} (G : Net V E)

/-- Labels referenced by a word of decorated darts. -/
def window (tag : E → Finset L) (l : List E) : Finset L := l.toFinset.biUnion tag

theorem window_card (tag : E → Finset L) {B : ℕ} (ht : ∀ e, (tag e).card ≤ B) (l : List E) :
    (window tag l).card ≤ l.length * B :=
  (Finset.card_biUnion_le_card_mul _ _ _ (fun e _ => ht e)).trans
    (Nat.mul_le_mul_right _ (List.toFinset_card_le l))

/-- Reference list from a known half-path versus the unknown part of an incoming dart. -/
def labelRule (k : ℕ) (cap : ∀ x y : V, Finset (G.Fibre x y))
    (unknown tag : E → Finset L) : G.Rule k := fun x y _ p =>
  (cap x y).filter fun e => ∃ a ∈ window tag p.1.1, a ∈ unknown e.val

variable [Fintype V]

theorem labelIncoming (k : ℕ) (cap : ∀ x y : V, Finset (G.Fibre x y))
    (unknown tag : E → Finset L) {B t : ℕ} (hB : ∀ e, (tag e).card ≤ B)
    (ht : ∀ y a, ∑ x, ((cap x y).filter fun e => a ∈ unknown e.val).card ≤ t)
    (y z : V) (p : G.Walk (k+1) y z) :
    ∑ x, (G.labelRule k cap unknown tag x y z p).card ≤ ((k+1)*B)*t := by
  let w := window tag p.1.1
  calc
    _ ≤ ∑ x, ∑ a ∈ w, ((cap x y).filter fun e => a ∈ unknown e.val).card := by
      apply sum_le_sum; intro x _
      apply le_trans _ Finset.card_biUnion_le
      apply Finset.card_le_card
      intro e he
      obtain ⟨hcap, a, ha, he'⟩ := Finset.mem_filter.mp he
      exact mem_biUnion.mpr ⟨a,ha,mem_filter.mpr ⟨hcap,he'⟩⟩
    _ = ∑ a ∈ w, ∑ x, ((cap x y).filter fun e => a ∈ unknown e.val).card := sum_comm
    _ ≤ ∑ _a ∈ w, t := sum_le_sum fun a _ => ht y a
    _ ≤ _ := by simpa [Nat.mul_comm t] using
        (Nat.mul_le_mul_right t (show w.card ≤ (k+1)*B by
          simpa only [p.1.2] using window_card tag hB p.1.1))

/-- Rooted estimate stated purely with degrees, cardinalities and per-label incidence bounds. -/
theorem labelBad_sq_le [Fintype E] [DecidableEq V] (k : ℕ) (cap : ∀ x y : V, Finset (G.Fibre x y))
    (unknown tag : E → Finset L) {D B t : ℕ} (hD : ∀ x, ∑ y, (cap x y).card ≤ D)
    (hB : ∀ e, (tag e).card ≤ B)
    (ht : ∀ y a, ∑ x, ((cap x y).filter fun e => a ∈ unknown e.val).card ≤ t) :
    (G.bad (G.labelRule k cap unknown tag) : ℝ)^2 ≤
      (D * halfTrace G.mult k) * (((k+1:ℕ)*B*t:ℕ) * halfTrace G.mult (k+1)) :=
  G.bad_sq_le _ cap (fun _ _ _ _ => filter_subset ..) hD
    (G.labelIncoming k cap unknown tag hB ht)

end Erdos713.WireConflict.Net
