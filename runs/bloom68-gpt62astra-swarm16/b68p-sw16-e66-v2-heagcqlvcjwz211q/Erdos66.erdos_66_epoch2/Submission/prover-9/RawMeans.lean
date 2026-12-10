import FormalConjecturesUtil

/-! # Marginals of a raw-context thinning

Expression of expected pair counts as deterministic marginal products, when the
raw endpoints are different. This works on arbitrary measure spaces and in
particular on the full infinite product of raw choices.
-/

open MeasureTheory ProbabilityTheory Finset Function

namespace Erdos66.RawMeans

variable {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {B : I → Type*}

/-- The active bucket is `some color` and the background (unthinned) condition holds. -/
def painted (get : (i : I) → Ω → Option (B i)) (ctx : ℕ → I) (ok : Set ℕ)
    (color : ∀ x, B (ctx x)) (ω : Ω) : Set ℕ :=
  {x | x ∈ ok ∧ get (ctx x) ω = some (color x)}

/-- Probability of obtaining two specified active buckets in two different contexts. -/
lemma pair_atom_of_indep (get : (i : I) → Ω → Option (B i))
    [∀ i, MeasurableSpace (Option (B i))] [∀ i, MeasurableSingletonClass (Option (B i))]
    (ind : iIndepFun get μ) {i j : I} (hij : i ≠ j) (b : B i) (c : B j) :
    μ.real {ω | get i ω = some b ∧ get j ω = some c} =
      μ.real {ω | get i ω = some b} * μ.real {ω | get j ω = some c} := by
  have h := (ind.indepFun hij).measure_inter_preimage_eq_mul {some b} {some c}
    (measurableSet_singleton _) (measurableSet_singleton _)
  rw [measureReal_def, measureReal_def, measureReal_def, ← ENNReal.toReal_mul]
  exact congrArg ENNReal.toReal h

/-- Count just the pairs in the supplied finite family. -/
noncomputable def count (T : Finset (ℕ × ℕ)) (A : Set ℕ) : ℕ := by
  classical exact (T.filter fun z => z.1 ∈ A ∧ z.2 ∈ A).card

open AdditiveCombinatorics in
lemma sumRep_eq_count (n : ℕ) (A : Set ℕ) : sumRep A n = count (antidiagonal n) A := by
  classical exact sumRep_def A n

lemma integral_count [IsFiniteMeasure μ] (T : Finset (ℕ × ℕ)) (A : Ω → Set ℕ)
    (hm : ∀ z ∈ T, MeasurableSet {ω | z.1 ∈ A ω ∧ z.2 ∈ A ω}) :
    (∫ ω, (count T (A ω) : ℝ) ∂μ) = ∑ z ∈ T, μ.real {ω | z.1 ∈ A ω ∧ z.2 ∈ A ω} := by
  classical
  let f (z : ℕ × ℕ) := ({ω | z.1 ∈ A ω ∧ z.2 ∈ A ω} : Set Ω).indicator (1 : Ω → ℝ)
  have hc (ω : Ω) : (count T (A ω) : ℝ) = ∑ z ∈ T, f z ω := by
    simp only [count, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
      f, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
  simp_rw [hc]
  rw [integral_finsetSum (f:=f) (μ:=μ) T (fun z hz => (integrable_const (1:ℝ)).indicator (hm z hz))]
  exact sum_congr rfl (fun z hz => integral_indicator_one (hm z hz))

lemma painted_pair_measurable (get : (i : I) → Ω → Option (B i)) (ctx : ℕ → I)
    (ok : Set ℕ) (color : ∀ x, B (ctx x)) (hm : ∀ i u, MeasurableSet {ω | get i ω = some u})
    (a b : ℕ) : MeasurableSet {ω | a ∈ painted get ctx ok color ω ∧ b ∈ painted get ctx ok color ω} := by
  by_cases ha : a ∈ ok <;> by_cases hb : b ∈ ok <;>
    simp only [painted, Set.mem_ofPred_eq, ha, hb, and_false, false_and, true_and,
      Set.ofPred_false, MeasurableSet.empty]
  exact (hm _ _).inter (hm _ _)

/-- Evaluate the expected count for candidates with distinct raw endpoints.
`q i` is the probability of a *specified* active bucket (activation
probability divided by the number of buckets). Infinite or finite ambient
index sets are supported equally. -/
lemma integral_offdiag [IsFiniteMeasure μ] (get : (i : I) → Ω → Option (B i))
    (ctx : ℕ → I) (ok : Set ℕ) (color : ∀ x, B (ctx x)) (q : I → ℝ)
    (hm : ∀ i u, MeasurableSet {ω | get i ω = some u})
    (hpair : ∀ i j, i ≠ j → ∀ u v, μ.real {ω | get i ω = some u ∧ get j ω = some v} = q i * q j)
    (T : Finset (ℕ × ℕ)) (hT : ∀ z ∈ T, ctx z.1 ≠ ctx z.2) :
    (∫ ω, (count T (painted get ctx ok color ω) : ℝ) ∂μ) =
      ∑ z ∈ T, ok.indicator (q ∘ ctx) z.1 * ok.indicator (q ∘ ctx) z.2 := by
  classical
  rw [integral_count _ _ (fun z _ => painted_pair_measurable get ctx ok color hm _ _)]
  apply sum_congr rfl
  intro z hz
  by_cases ha : z.1 ∈ ok <;> by_cases hb : z.2 ∈ ok <;>
    simp [painted, ha, hb, Function.comp_apply]
  exact hpair _ _ (hT z hz) _ _

/-- Evaluate an arbitrary function of a pair of active bucket labels. Useful
for clipping or marking exceptional counts: a disabled raw context makes the
contribution zero, otherwise apply `H` to the two bucket values. -/
noncomputable def activePair {U V : Type*} (H : U → V → ℝ) : Option U → Option V → ℝ
  | some a, some b => H a b
  | _, _ => 0

lemma integral_activePair [IsFiniteMeasure μ] {U V : Type*} [Fintype U] [Fintype V]
    (u : Ω → Option U) (v : Ω → Option V) (H : U → V → ℝ)
    (hm : ∀ i j, MeasurableSet {ω | u ω = some i ∧ v ω = some j}) :
    (∫ ω, activePair H (u ω) (v ω) ∂μ) =
      ∑ i, ∑ j, μ.real {ω | u ω = some i ∧ v ω = some j} * H i j := by
  classical
  let f (i : U) (j : V) := ({ω | u ω = some i ∧ v ω = some j} : Set Ω).indicator (fun _ => H i j)
  have h (ω : Ω) : activePair H (u ω) (v ω) = ∑ i, ∑ j, f i j ω := by
    cases hu : u ω <;> cases hv : v ω <;>
      simp [f,activePair,hu,hv,Set.indicator_apply,ite_and]
  have hint (i : U) (j : V) : Integrable (f i j) μ := (integrable_const _).indicator (hm i j)
  simp_rw [h]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hint i j))]
  apply sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => hint i j)]
  apply sum_congr rfl
  intro j _
  exact integral_indicator_const _ (hm i j)

/-- Candidate pairs are partitioned by raw endpoint labels. Fake means use
independent active buckets even if the endpoints lie in the same raw context.
On an individual diagonal class, a bound on every bucket-pair fiber implies
the same bound on its fake mean. -/
lemma fake_le_of_fiber_card {U V α : Type*} [Fintype U] [Fintype V] [DecidableEq (U × V)]
    [Nonempty U] [Nonempty V] (T : Finset α) (g : α → U × V) (W : ℝ)
    (hW : ∀ u v, ((T.filter fun z => g z = (u,v)).card : ℝ) ≤ W) :
    (T.card : ℝ) / ((Fintype.card U : ℝ) * Fintype.card V) ≤ W := by
  have h := card_eq_sum_card_fiberwise (s:=T) (t:=(univ:Finset (U × V))) (f:=g)
    (fun _ _ => mem_univ _)
  have hc : (T.card : ℝ) = ∑ k : U × V, ((T.filter fun z => g z = k).card : ℝ) := by
    exact_mod_cast h
  rw [hc,div_le_iff₀ (by positivity)]
  calc
    _ ≤ ∑ _ : U × V, W := sum_le_sum (fun k _ => hW k.1 k.2)
    _ = _ := by simp [Fintype.card_prod]; ring

/-- Fake off-diagonal weights can be extended to all candidates at the cost
of the maximal total weight on the discarded pairs. Both true and fake
errors are positive and one needs the maximum rather than their sum. -/
lemma abs_gap_of_offdiag {L L' R R' W : ℝ} (hl : L' ≤ L) (hr : R' ≤ R)
    (he : L' = R') (hlt : L ≤ L' + W) (hrt : R ≤ R' + W) : |L-R| ≤ W := by
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end Erdos66.RawMeans
