import Submission.BlockCut
import Submission.BlockSample

/-! Assemble the labeled disjoint blocks using the maximum cut and the two-sample bound. -/
namespace EG184
open Finset

/-- Use labels `0, …, L-1`. After `i` labels, either half the pool has been
covered, or the total size so far, times `L`, is at least `i*u`. -/
private lemma pack_blocks {R : Finset ℕ} {u L : ℕ} {rel : ℕ → ℕ → Prop}
    (hL : 0 < L) (hRu : R.card ≤ u) (hR : u ≤ 12 * R.card)
    (step : ∀ W ⊆ R, u ≤ 24 * W.card → ∃ B ⊆ W, u ≤ L * B.card ∧
      ∀ x ∈ B, ∀ y ∈ B, x ≠ y → rel x y) :
    ∃ S ⊆ R, ∃ f : ℕ → ℕ, R.card ≤ 2 * S.card ∧ (∀ v ∈ S, f v < L) ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → f x = f y → rel x y := by
  classical
  have aux (i : ℕ) : ∃ S ⊆ R, ∃ f : ℕ → ℕ, (∀ v ∈ S, f v < i) ∧
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → f x = f y → rel x y) ∧
      (R.card ≤ 2 * S.card ∨ i*u ≤ L*S.card) := by
    induction i with
    | zero => exact ⟨∅, empty_subset _, fun _ => 0, by simp, by simp, Or.inr (by simp)⟩
    | succ i ih =>
      obtain ⟨S,hS,f,hf,hc,hprogress⟩ := ih
      by_cases hdone : R.card ≤ 2 * S.card
      · exact ⟨S,hS,f,fun v hv => Nat.lt_succ_of_lt (hf v hv),hc,Or.inl hdone⟩
      have hrest := card_sdiff_add_card_eq_card hS
      obtain ⟨B,hB,hsize,hgood⟩ := step (R \ S) sdiff_subset (by omega)
      have hdis : Disjoint S B := disjoint_of_subset_right hB disjoint_sdiff
      let g (v : ℕ) := if v ∈ S then f v else i
      have gold {v} (hv : v ∈ S) : g v = f v := if_pos hv
      have gnew {v} (hv : v ∈ B) : g v = i := if_neg (mem_sdiff.mp (hB hv)).2
      refine ⟨S ∪ B, union_subset hS (hB.trans sdiff_subset), g, ?_, ?_, Or.inr ?_⟩
      · intro v hv
        rcases mem_union.mp hv with h|h
        · rw [gold h]; exact Nat.lt_succ_of_lt (hf v h)
        · rw [gnew h]; exact Nat.lt_succ_self i
      · intro x hx y hy hne heq
        rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
        · rw [gold hx, gold hy] at heq
          exact hc x hx y hy hne heq
        · rw [gold hx, gnew hy] at heq
          exact ((hf x hx).ne heq).elim
        · rw [gnew hx, gold hy] at heq
          exact ((hf y hy).ne heq.symm).elim
        · exact hgood x hx y hy hne
      · rw [Nat.succ_mul, card_union_of_disjoint hdis, Nat.mul_add]
        exact Nat.add_le_add (hprogress.resolve_left hdone) hsize
  obtain ⟨S,hS,f,hf,hc,hprogress⟩ := aux L
  refine ⟨S,hS,f,?_,hf,hc⟩
  rcases hprogress with h|h
  · exact h
  · have hfull := Nat.le_of_mul_le_mul_left h hL
    omega

/-- In a dense loopless graph, a positive fraction of the designated vertices
can be partitioned into few blocks with large pairwise codegrees in a separate reservoir. -/
theorem get_blocks : ∃ K : ℕ, ∀ (E : Edges) (U T : Finset ℕ) (k : ℕ),
    K ≤ k → k^40 ≤ U.card → T ⊆ U → U.card ≤ 6*T.card →
    (∀ t ∈ T, nb E t ⊆ U) → (∀ t ∈ T, U.card ≤ k*deg E t) →
    (∀ v : ℕ, s(v,v) ∉ E) → Nonempty (Blocks E U T k) := by
  refine ⟨192, ?_⟩
  intro E U T k hk hu hTU huT hn hd hl
  obtain ⟨R,A,hRT,hAU,hsep,hR,hdeg⟩ := BlockProof.cut_reservoir hTU huT hn hd hl
  have hRU := hRT.trans hTU
  let rel (x y : ℕ) := k^10 ≤ ((A ∩ nb E x) ∩ nb E y).card
  have step (W : Finset ℕ) (hw : W ⊆ R) (hsize : U.card ≤ 24*W.card) :
      ∃ B ⊆ W, U.card ≤ k^3 * B.card ∧ ∀ x ∈ B, ∀ y ∈ B, x ≠ y → rel x y :=
    BlockProof.one_block hk hu (card_le_card hAU) (card_le_card (hw.trans hRU)) hsize
      (fun x hx => hdeg x (hw hx))
  have hL : 0 < k^3 := pow_pos (by omega) _
  obtain ⟨S,hSR,f,hcov,hf,hcomm⟩ := pack_blocks hL (card_le_card hRU) hR step
  exact ⟨{
    S := S, A := A, f := f
    subT := hSR.trans hRT
    subU := hAU
    sep := disjoint_of_subset_left hSR hsep
    large := by omega
    range := hf
    common := hcomm }⟩

end EG184
