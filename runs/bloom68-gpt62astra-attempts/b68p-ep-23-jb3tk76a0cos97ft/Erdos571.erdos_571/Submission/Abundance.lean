import Submission.AbundanceDeletion
import Submission.AbundanceFrame
import Submission.AbundanceLower
import Submission.AbundancePin

/-! # Finite abundance of an oriented connected test

`counting_inequality` compares the greedy supply of full tree rows with the
pin budget and the extension cost of the observed ample tests. Under explicit
slack, `exists_dense_ampleViews` gives a **single position** with a positive
fraction of the `n * d^f` scale. The count is of distinct restrictions, not
of full rows and not of root tuples. The alternatives certifying amplitude
are oriented test copies; they need not extend the observed full row.

Use `Position.whole` to include the full template. Supply `Obstructs` for
all nonempty subsets of the original free roles. No closure or admissibility
condition on copies of smaller tests is required.
-/
namespace E571.Abundance
open Finset SimpleGraph
noncomputable section

variable {A : Type*} {T : SimpleGraph A} {n d K M : ℕ} {H : Host n} {c : A → Bool}

open scoped Classical in
/-- Only the ample restrictions actually witnessed in `F`. Repeated extensions
of the same restriction are counted once. -/
def Position.ampleViews (p : Position T) (H : Host n) (c : A → Bool) (M : ℕ) (F : Finset (A → Fin n)) :=
  (F.image p.view) ∩ p.observations H c M

lemma Position.ampleViews_subset (p : Position T) (F : Finset (A → Fin n)) :
    p.ampleViews H c M F ⊆ p.observations H c M := inter_subset_right

open scoped Classical in
/-- The combinatorial inequality for **any** population of oriented full rows.
The degree bound is an upper bound only; the pin term needs no degree bound. -/
theorem card_le_pins_add_views [Fintype A] {D : ℕ} (hT : T.IsTree) (deg : ∀ v, H.G.degree v ≤ D)
    {R : Finset A} {tests : Finset (Position T)} (ob : Obstructs R tests) (hM : 0 < M)
    (F : Finset (A → Fin n)) (rows : ∀ f ∈ F, IsCopy T H c f) :
    #F ≤ pinBudget R M * n^R.card + ∑ p ∈ tests, #(p.ampleViews H c M F) * D^(T.edgeFinset.card - p.edges) := by
  classical
  let bad (p : Position T) := p.ampleViews H c M F
  have loss := deletion_bound hT deg F (fun f hf _ _ ha => (rows f hf).adj ha) tests bad
  have cap := card_safe ob hM (avoiding F tests bad) (fun f hf => rows f (mem_avoiding.mp hf).1) (by
    intro f hf p hp amp
    obtain ⟨hF,hs⟩ := mem_avoiding.mp hf
    exact hs p hp (mem_inter.mpr ⟨mem_image_of_mem p.view hF,amp⟩))
  exact loss.trans (Nat.add_le_add_right cap _)

open scoped Classical in
/-- The finite inequality before making any large-degree or slack estimates. -/
theorem counting_inequality [Fintype A] (hT : T.IsTree) (col : Proper T c) (reg : H.Regular d K) (hd : 0 < d)
    {R : Finset A} {tests : Finset (Position T)} (ob : Obstructs R tests) (hM : 0 < M) :
    n*(d-T.edgeFinset.card)^T.edgeFinset.card ≤ (K+1) * (pinBudget R M * n^R.card +
      ∑ p ∈ tests, #(p.ampleViews H c M (copies T H c)) * (K*d)^(T.edgeFinset.card-p.edges)) :=
  (card_oriented_tree hT col reg hd).trans (Nat.mul_le_mul_left _
    (card_le_pins_add_views hT (fun v => (reg v).2) ob hM _ (fun _ => mem_copies.mp)))

/-- For `d ≥ 2e`, `n*d^e` is at most this factor times the greedy supply. -/
def greedyCost (K e : ℕ) := (K+1) * 2^e

/-- A uniform reciprocal fraction independent of `M`, `n`, `d` and the chosen
position. The `+1`s keep it positive even for an empty list or `K=0`. -/
def densityScale (K e positions : ℕ) := 2 * greedyCost K e * (positions+1) * (K+1)^e

lemma densityScale_pos (K e positions : ℕ) : 0 < densityScale K e positions := by
  unfold densityScale greedyCost; positivity

/-- Pure numerical extraction, also usable with different counts and caps.
All quantities are naturals; there is no loss from rounding at the threshold. -/
theorem exists_dense_term {ι : Type*} (tests : Finset ι) (edges num : ι → ℕ) {e cap : ℕ}
    (sub : ∀ p ∈ tests, edges p ≤ e) (large : 2*e ≤ d)
    (bound : n*(d-e)^e ≤ (K+1) * (cap + ∑ p ∈ tests, num p * (K*d)^(e-edges p)))
    (slack : 2 * greedyCost K e * cap < n*d^e) :
    ∃ p ∈ tests, n*d^(edges p) < densityScale K e tests.card * num p := by
  classical
  let price (p : ι) := num p * (K*d)^(e-edges p)
  have step := Nat.pow_le_pow_left (show d ≤ 2*(d-e) by omega) e
  rw [mul_pow] at step
  have upper : n*d^e ≤ greedyCost K e * (cap + ∑ p ∈ tests, price p) := calc
    _ ≤ n*(2^e*(d-e)^e) := Nat.mul_le_mul_left _ step
    _ = 2^e*(n*(d-e)^e) := by ring
    _ ≤ 2^e*((K+1)*(cap + ∑ p ∈ tests, price p)) := Nat.mul_le_mul_left _ bound
    _ = _ := by unfold greedyCost; ring
  have mass : n*d^e < 2 * greedyCost K e * ∑ p ∈ tests, price p := by
    rw [Nat.mul_add] at upper
    rw [Nat.mul_assoc] at slack ⊢
    omega
  obtain empty | hpos := tests.eq_empty_or_nonempty
  · simp [empty] at mass
  obtain ⟨p,hp,hm⟩ := tests.exists_max_image price hpos
  have hs : (∑ q ∈ tests, price q) ≤ tests.card * price p := by
    simpa [nsmul_eq_mul] using tests.sum_le_card_nsmul price _ hm
  have best := mass.trans_le (Nat.mul_le_mul_left _ hs)
  let f := edges p
  have add : f + (e-f) = e := Nat.add_sub_of_le (sub p hp)
  have split : (n*d^f)*d^(e-f) < ((2*greedyCost K e*tests.card*K^(e-f))*num p)*d^(e-f) := calc
    _ = n*d^e := by rw [Nat.mul_assoc,← pow_add,add]
    _ < _ := best
    _ = _ := by simp only [price, f, mul_pow]; ring
  have kpow : K^(e-f) ≤ (K+1)^e :=
    (Nat.pow_le_pow_left (Nat.le_succ K) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.sub_le ..))
  exact ⟨p,hp,(Nat.lt_of_mul_lt_mul_right split).trans_le (Nat.mul_le_mul_right _
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.le_succ _)) kpow))⟩

open scoped Classical in
/-- At one position, more than `n*d^f / densityScale` different ample test
copies occur as restrictions of full oriented copies. -/
theorem exists_dense_ampleViews [Fintype A] (hT : T.IsTree) (col : Proper T c) (reg : H.Regular d K) (hd : 0 < d)
    {R : Finset A} {tests : Finset (Position T)} (ob : Obstructs R tests) (hM : 0 < M)
    (large : 2*T.edgeFinset.card ≤ d)
    (slack : 2 * greedyCost K T.edgeFinset.card * (pinBudget R M * n^R.card) < n*d^T.edgeFinset.card) :
    ∃ p ∈ tests, n*d^p.edges < densityScale K T.edgeFinset.card tests.card * #(p.ampleViews H c M (copies T H c)) :=
  exists_dense_term tests Position.edges _ (fun p _ => p.edges_le hT) large
    (counting_inequality hT col reg hd ob hM) slack

open scoped Classical in
/-- Same conclusion for all oriented test copies at ample root tuples. -/
theorem exists_dense_ample [Fintype A] (hT : T.IsTree) (col : Proper T c) (reg : H.Regular d K) (hd : 0 < d)
    {R : Finset A} {tests : Finset (Position T)} (ob : Obstructs R tests) (hM : 0 < M)
    (large : 2*T.edgeFinset.card ≤ d)
    (slack : 2 * greedyCost K T.edgeFinset.card * (pinBudget R M * n^R.card) < n*d^T.edgeFinset.card) :
    ∃ p ∈ tests, n*d^p.edges < densityScale K T.edgeFinset.card tests.card * #(p.observations H c M) := by
  obtain ⟨p,hp,hh⟩ := exists_dense_ampleViews hT col reg hd ob hM large slack
  exact ⟨p,hp,hh.trans_le (Nat.mul_le_mul_left _ (card_le_card (p.ampleViews_subset _)))⟩

end
end E571.Abundance
