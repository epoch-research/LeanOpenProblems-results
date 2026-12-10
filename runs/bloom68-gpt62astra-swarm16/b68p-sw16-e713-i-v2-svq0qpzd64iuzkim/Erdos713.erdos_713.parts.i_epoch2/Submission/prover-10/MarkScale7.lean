import Submission.MarkBounded

/-! Convert bounded high-density hosts to any specified rounded-order property after an
additive deletion of `O(n √n)` edges. -/
open Filter SimpleGraph
namespace Erdos713.Mark

open scoped Classical in
/-- Supplies the class after deletion from a bounded-degree marked-graph-free host. -/
abbrev PruneAt (P : (n : ℕ) → SimpleGraph (Fin n) → Prop) (d : ℕ) (B : ℝ) : Prop :=
  ∀ A : ℝ, 0 < A → ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n), (MarkNF d).Free G →
    (G.maxDegree:ℝ) ≤ A*Real.sqrt n → ∃ R ≤ G, P n R ∧
      (G.edgeFinset.card : ℝ) ≤ R.edgeFinset.card + B * n * Real.sqrt n

open scoped Classical in
lemma dense_squares {P : (n : ℕ) → SimpleGraph (Fin n) → Prop} {B : ℝ} {d : ℕ}
    (h : Conjecture) (pr : PruneAt P d B) (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1)
    (hloss : 4*B ≤ ε*Real.sqrt d) : ∀ᶠ m : ℕ in atTop,
      ∃ R : SimpleGraph (Fin (d*m^2)), (MarkNF d).Free R ∧ P (d*m^2) R ∧
        (1-ε) * (d:ℝ)^2 * (m:ℝ)^3 ≤ 2*R.edgeFinset.card := by
  classical
  obtain ⟨A,hA,hG⟩ := bounded_hosts_of_conjecture h d hd (ε:=ε/2) (by positivity) (by linarith)
  have hp := pr A hA
  have hsq : Tendsto (fun m : ℕ ↦ d*m^2) atTop atTop :=
    Filter.tendsto_atTop_mono (fun m ↦ (Nat.le_self_pow (by decide : 2 ≠ 0) m).trans
      (Nat.le_mul_of_pos_left _ hd)) tendsto_id
  filter_upwards [hsq.eventually hG,hsq.eventually hp] with m hGm hpm
  obtain ⟨G,hfree,hdeg,hden⟩ := hGm
  obtain ⟨R,hRG,hPR,hdel⟩ := hpm G hfree hdeg
  refine ⟨R,(fun e ↦ hfree (e.trans (.of_le hRG))),hPR, ?_⟩
  have hs : Real.sqrt (d*m^2 : ℕ) = Real.sqrt (d:ℝ)*m := by
    push_cast; rw [Real.sqrt_mul (by positivity),Real.sqrt_sq (by positivity)]
  change (1-ε/2) * (Real.sqrt d/2) * (d*m^2:ℕ) * Real.sqrt (d*m^2:ℕ) ≤ G.edgeFinset.card at hden
  rw [hs] at hden hdel
  push_cast at hden hdel
  have hl := mul_le_mul_of_nonneg_right hloss (by positivity : 0 ≤ (d:ℝ) * (m:ℝ)^3 * Real.sqrt d)
  have hc := Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) d)
  nlinarith only [hden,hdel,hl,congrArg (·*((d:ℝ)*(m:ℝ)^3)) hc,
    congrArg (·*(ε*(d:ℝ)*(m:ℝ)^3)) hc]

open scoped Classical in
/-- Combine a uniform pruning lemma and a gap at an unbounded family of square-root orders. -/
lemma notConjecture_of_subseq {P : (n : ℕ) → SimpleGraph (Fin n) → Prop} {B : ℝ} {d : ℕ}
    (pr : PruneAt P d B) (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1)
    (hloss : 4*B ≤ ε*Real.sqrt d) (gap : ∃ᶠ m : ℕ in atTop,
      ∀ R : SimpleGraph (Fin (d*m^2)), (MarkNF d).Free R → P (d*m^2) R →
        2*(R.edgeFinset.card:ℝ) < (1-ε) * (d:ℝ)^2 * (m:ℝ)^3) : ¬Conjecture := by
  intro h
  obtain ⟨m,hm,⟨R,hR,hP,he⟩⟩ := (gap.and_eventually (dense_squares h pr hd hε hε' hloss)).exists
  exact (hm R hR hP).not_ge he

end Erdos713.Mark

#print axioms Erdos713.Mark.notConjecture_of_subseq
