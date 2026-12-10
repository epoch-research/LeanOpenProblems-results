import Submission.PathCapPort
import Submission.PathCapDegree

/-! # Finite form of the longer-path implication (§5)

`dense_heavy_cap` takes a dense endpoint-closed heavy population in one
orientation and explicit parity corrections. It does not require a separate
large-`d` assumption. `cap_of_marks` handles reversal for the chain API;
`unoriented_cap` also chooses a dense orientation, at cost two in density.
-/
namespace E571.PathCap
open Finset SimpleGraph
noncomputable section
variable {n j ℓ B A d K L M : ℕ} {H : Host n}

/-- The second term lets the caller omit a separate lower bound on `d`.
With such a bound already in hand, `cap_of_padding` needs only `tupleFloor`. -/
def threshold (K L j ℓ B A : ℕ) := max (tupleFloor j ℓ B A) (K * degreeFloor K L j ℓ B * A)

private lemma floors (hn : 0 < n) (hd : 0 < d) (reg : H.Regular d K) (hj : 2 ≤ j)
    {F : Finset (Path H j)} (dense : n*d^j ≤ L*#F) (pin : OnePin F A) (heavy : Heavy F M)
    (large : threshold K L j ℓ B A ≤ M) : tupleFloor j ℓ B A ≤ M ∧ degreeFloor K L j ℓ B ≤ d := by
  have floors := max_le_iff.mp large
  refine ⟨floors.1,?_⟩; by_contra! h
  obtain ⟨p,hp⟩ := nonempty_of_dense hn hd dense
  have lt := heavy_lt_degree_mul_pin (fun x => (reg x).2) hj pin heavy p hp
  exact lt.not_ge ((Nat.mul_le_mul_right A (Nat.mul_le_mul_left K h.le)).trans floors.2)

/-- Main fixed-orientation implication. Both density and exceptional-set size
are expressed by multiplication, with no vacuous rounded-down path counts. -/
theorem dense_heavy_cap (hn : 0 < n) (hd : 0 < d) (reg : H.Regular d K) (hj : 3 ≤ j) (hjℓ : j ≤ ℓ)
    (F : Finset (Path H j)) (s : Bool) (oriented : ∀ p ∈ F, H.side (p.pt 0) = s)
    (dense : n*d^j ≤ L*#F) (pin : OnePin F A) (heavy : Heavy F M) (large : threshold K L j ℓ B A ≤ M)
    {a b : ℕ} (ha : a ≤ 1) (hb : b ≤ 1) (sep : a+1 < j-b) (fit : a+b ≤ ℓ-j) (par : (a+b)%2 = (ℓ-j)%2)
    (E : Finset (Fin n)) (small : scale K L j * #E ≤ n) :
    Nonempty (Port H ℓ B d (scale K L j) (Chain.turn s a) E) := by
  obtain ⟨hM,hD⟩ := floors hn hd reg (by omega) dense pin heavy large
  exact cap_of_padding hn hd reg hj F s oriented dense pin heavy hD hM ha hb sep (t := (ℓ-j-a-b)/2) (by omega) E small

/-- Existential-constant interface on a supplied admissible population.
Counting *all* its members at the selected tuples gives the hypotheses on
the heavy part without any closure or abundance axiom. -/
theorem cap_constants (K L j ℓ B A : ℕ) (hj : 3 ≤ j) (hjℓ : j ≤ ℓ) :
    ∃ C M : ℕ, 0 < C ∧ ∀ {n d : ℕ} (H : Host n), 0 < n → 0 < d → H.Regular d K →
      ∀ (adm : Finset (Path H j)) (s : Bool), (∀ p ∈ heavyPart adm M, H.side (p.pt 0) = s) →
      n*d^j ≤ L*#(heavyPart adm M) → OnePin adm A →
      ∀ a b : ℕ, a ≤ 1 → b ≤ 1 → a+1 < j-b → a+b ≤ ℓ-j → (a+b)%2 = (ℓ-j)%2 →
      ∀ E : Finset (Fin n), C * #E ≤ n → Nonempty (Port H ℓ B d C (Chain.turn s a) E) := by
  classical
  refine ⟨scale K L j,threshold K L j ℓ B A,scale_pos ..,?_⟩
  intro n d H hn hd reg F s hs dense pin a b ha hb sep fit par E small
  exact dense_heavy_cap hn hd reg hj hjℓ _ s hs dense (pin.mono (filter_subset ..))
    (heavy_heavyPart F _) le_rfl ha hb sep fit par E small

/-- Use the already formalized parity choices for an ordinary or terminal
limb. If `marks.start` is the far-end side, reverse the *whole* family. -/
theorem cap_of_marks (hn : 0 < n) (hd : 0 < d) (reg : H.Regular d K) (hj : 3 ≤ j)
    (F : Finset (Path H j)) {obs core : Bool} (marks : Chain.Marks j ℓ obs core)
    (oriented : ∀ p ∈ F, H.side (p.pt 0) = obs) (dense : n*d^j ≤ L*#F) (pin : OnePin F A) (heavy : Heavy F M)
    (large : threshold K L j ℓ B A ≤ M) (E : Finset (Fin n)) (small : scale K L j * #E ≤ n) :
    Nonempty (Port H ℓ B d (scale K L j) core E) := by
  have useFamily (G : Finset (Path H j)) (hs : ∀ p ∈ G, H.side (p.pt 0) = marks.start)
      (mass : n*d^j ≤ L*#G) (pin' : OnePin G A) (heavy' : Heavy G M) :=
    let ⟨hM,hD⟩ := floors hn hd reg (by omega) mass pin' heavy' large
    cap_of_padding hn hd reg hj G marks.start hs mass pin' heavy' hD hM marks.a_le marks.b_le
      marks.distinct marks.length_eq E small
  rw [← marks.active_side]
  rcases marks.orient with e|e
  · exact useFamily F (fun p hp => (oriented p hp).trans e.symm) dense pin heavy
  · apply useFamily (reversed F) _ (by simpa only [card_reversed] using dense) pin.reversed heavy.reversed
    intro p hp; obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    rw [Path.reverse_pt _ (Nat.zero_le _),Nat.sub_zero,q.side_pt le_rfl,oriented q hq,e]

/-- Observe an unnamed side first; *then* select the candidate. The only
constraint on `core` is precisely the even/even one in `Chain.choose_marks`. -/
theorem unoriented_cap {k : ℕ} (hn : 0 < n) (hd : 0 < d) (reg : H.Regular d K) (hj : 3 ≤ j) (hjk : j ≤ k)
    (len : ℓ = k ∨ ℓ = k+1) (F : Finset (Path H j)) (dense : n*d^j ≤ L*#F) (pin : OnePin F A) (heavy : Heavy F M)
    (large : threshold K (2*L) j ℓ B A ≤ M) : ∃ obs : Bool, ∀ core : Bool, (k%2=0 → j%2=0 → core=obs) →
      ∀ E : Finset (Fin n), scale K (2*L) j * #E ≤ n → Nonempty (Port H ℓ B d (scale K (2*L) j) core E) := by
  classical
  obtain ⟨obs,many⟩ := orient_half F
  refine ⟨obs,fun core align E small => ?_⟩
  obtain ⟨marks⟩ := Chain.choose_marks hj hjk len obs core align
  apply cap_of_marks hn hd reg hj (onSide F obs) marks (fun _ hp => (mem_filter.mp hp).2) _
    (pin.mono (filter_subset ..)) (heavy.onSide obs) large E small
  exact dense.trans (by simpa only [Nat.mul_left_comm,Nat.mul_assoc] using Nat.mul_le_mul_left L many)

end
end E571.PathCap
