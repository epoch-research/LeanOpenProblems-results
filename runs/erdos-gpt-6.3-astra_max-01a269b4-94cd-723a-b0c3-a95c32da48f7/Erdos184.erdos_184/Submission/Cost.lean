import Submission.Line

/-!
## Decomposition cost

All estimates in the proof will be for `cost E`, the least number of cycles
and individual edges into which `E` can be partitioned. `Reduce E k r` is an
intermediate estimate allowing an arbitrary remainder of at most `r` edges.
-/

namespace EG
open Finset
variable {V : Type*} [DecidableEq V]

inductive Pack : ES V → ℕ → Prop
  | empty : Pack ∅ 0
  | edge (e : Sym2 V) : Pack {e} 1
  | cycle {A : Finset V} {E : ES V} (c : Circuit A E) : Pack E 1
  | add {E F : ES V} {k l : ℕ} (p : Pack E k) (q : Pack F l) (h : Disjoint E F) :
      Pack (E ∪ F) (k + l)

variable {E F G L : ES V} {k l r s : ℕ}
lemma Pack.singles (E : ES V) : Pack E E.card := by
  induction E using Finset.induction_on with
  | empty => exact .empty
  | @insert e E h ih =>
    simpa [card_insert_of_notMem h] using ih.add (.edge e) (by simpa using h)

noncomputable def cost (E : ES V) : ℕ := by
  classical
  exact Nat.find (show ∃ k, Pack E k from ⟨_, .singles E⟩)

lemma pack_cost (E : ES V) : Pack E (cost E) := by
  classical
  exact Nat.find_spec (show ∃ k, Pack E k from ⟨_, .singles E⟩)
lemma Pack.bound (p : Pack E k) : cost E ≤ k := by
  classical
  exact Nat.find_min' (show ∃ k, Pack E k from ⟨_, .singles E⟩) p
lemma cost_le_card (E : ES V) : cost E ≤ E.card := (Pack.singles E).bound
@[simp] lemma cost_empty : cost (∅ : ES V) = 0 := Nat.eq_zero_of_le_zero Pack.empty.bound
lemma Circuit.cost_le {A : Finset V} (p : Circuit A E) : cost E ≤ 1 := (Pack.cycle p).bound
lemma cost_union (h : Disjoint E F) : cost (E ∪ F) ≤ cost E + cost F :=
  ((pack_cost E).add (pack_cost F) h).bound
lemma cost_split (h : F ⊆ E) : cost E ≤ cost F + cost (E \ F) := by
  have g := cost_union (show Disjoint F (E \ F) from disjoint_sdiff_self_right)
  rwa [union_sdiff_of_subset h] at g
lemma cost_drop (h : F ⊆ E) : cost E ≤ F.card + cost (E \ F) :=
  (cost_split h).trans (Nat.add_le_add_right (cost_le_card _) _)
lemma Circuit.pay {A : Finset V} (c : Circuit A F) (h : F ⊆ E) :
    cost E ≤ 1 + cost (E \ F) := (cost_split h).trans (Nat.add_le_add_right c.cost_le _)

/-- An approximate decomposition with a bounded remainder. -/
def Reduce (E : ES V) (k r : ℕ) := ∃ L ⊆ E, L.card ≤ r ∧ cost (E \ L) ≤ k

namespace Reduce
lemma of_card (h : E.card ≤ r) : Reduce E k r := ⟨E, Subset.rfl, h, by simp⟩
lemma of_cost (h : cost E ≤ k) : Reduce E k r := ⟨∅, empty_subset _, by simp, by simpa⟩
lemma weaken (h : Reduce E k r) (hk : k ≤ l) (hr : r ≤ s) : Reduce E l s := by
  obtain ⟨L,hl,hr',hk'⟩ := h
  exact ⟨_,hl,hr'.trans hr,hk'.trans hk⟩
lemma add (p : Reduce E k r) (q : Reduce F l s) (h : Disjoint E F) :
    Reduce (E ∪ F) (k + l) (r + s) := by
  obtain ⟨L,he,hr,hk⟩ := p
  obtain ⟨M,hf,hs,hl⟩ := q
  refine ⟨L ∪ M, union_subset_union he hf, (card_union_le ..).trans (Nat.add_le_add hr hs), ?_⟩
  have eq : (E ∪ F) \ (L ∪ M) = (E \ L) ∪ (F \ M) := by
    ext x
    have hd : x ∈ E → x ∉ F := fun e => disjoint_left.mp h e
    have h1 := @he x
    have h2 := @hf x
    simp only [mem_union, mem_sdiff]; tauto
  rw [eq]
  exact (cost_union (h.mono sdiff_subset sdiff_subset)).trans (Nat.add_le_add hk hl)
lemma split (h : F ⊆ E) (p : Reduce F k r) (q : Reduce (E \ F) l s) :
    Reduce E (k + l) (r + s) := by
  simpa only [union_sdiff_of_subset h] using p.add q disjoint_sdiff_self_right
lemma step (h : F ⊆ E) (hF : cost F ≤ k) (q : Reduce (E \ F) l r) :
    Reduce E (k + l) r := by
  simpa using split h (of_cost (r := 0) hF) q
lemma trans (h : L ⊆ E) (p : cost (E \ L) ≤ k) (q : Reduce L l r) :
    Reduce E (k + l) r := step sdiff_subset p (by rwa [Finset.sdiff_sdiff_eq_self h])
end Reduce

end EG
