import Submission.FarStar
import Submission.FarKeyGraph
import Submission.FarThreshold

/-! # Rare far-endpoint contributions from stars and matchings

The marginal mean of the whole supported bipartite graph is exponentially small,
but a bound on each opposing-star expectation is also essential: it permits
using an exponentially sharp independent-neighbor tail at every fixed center.
The final result is stated directly on supported natural summands, counting
ordered pairs with the small summand first (no factor two).
-/

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace Erdos66.FarTail

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem real_graph_union_bound {U V : Type*} [DecidableEq U] [DecidableEq V]
    {A : U ⊕ V → Set Ω} (hind : iIndepSet A μ) (E : Finset (U × V)) (w : U × V → ℕ) (D r : ℕ) :
    μ.real {ω | 2*D*r < ∑ e ∈ Tail.activeEdges A E ω, w e} ≤
    (∑ u ∈ E.image Prod.fst, μ.real {ω | D < ∑ e ∈ Tail.activeEdges A E ω with e.1 = u, w e}) +
    (∑ v ∈ E.image Prod.snd, μ.real {ω | D < ∑ e ∈ Tail.activeEdges A E ω with e.2 = v, w e}) +
    (∑ e ∈ E, μ.real (A (.inl e.1)) * μ.real (A (.inr e.2)))^r := by
  have h := Tail.measure_weighted_graph_le hind E w D r
  let a (u : U) := μ {ω | D < ∑ e ∈ Tail.activeEdges A E ω with e.1 = u, w e}
  let b (v : V) := μ {ω | D < ∑ e ∈ Tail.activeEdges A E ω with e.2 = v, w e}
  let d (e : U × V) := μ (A (.inl e.1)) * μ (A (.inr e.2))
  have hfa : ∀ u ∈ E.image Prod.fst, a u ≠ ⊤ := fun _ _ => measure_ne_top _ _
  have hfb : ∀ v ∈ E.image Prod.snd, b v ≠ ⊤ := fun _ _ => measure_ne_top _ _
  have hfd : ∀ e ∈ E, d e ≠ ⊤ := fun _ _ => ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)
  have ha := ENNReal.sum_ne_top.mpr hfa
  have hb := ENNReal.sum_ne_top.mpr hfb
  have hd := ENNReal.pow_ne_top (n := r) (ENNReal.sum_ne_top.mpr hfd)
  have hab := ENNReal.add_ne_top.mpr ⟨ha,hb⟩
  have h' := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hab,hd⟩) h
  rw [ENNReal.toReal_add hab hd, ENNReal.toReal_add ha hb, ENNReal.toReal_pow,
    ENNReal.toReal_sum hfa, ENNReal.toReal_sum hfb, ENNReal.toReal_sum hfd] at h'
  simpa only [a,b,d, measureReal_def, ENNReal.toReal_mul] using h' 

/-- Quantitative far-tail lemma for an arbitrary finite support graph (no finiteness of the
vertex types needed). The matching mean is unweighted because the graph is already supported. -/
theorem graph_le {U V : Type*} [DecidableEq U] [DecidableEq V] {A : U ⊕ V → Set Ω}
    (hind : iIndepSet A μ) (hA : ∀ i, MeasurableSet (A i)) (E : Finset (U × V))
    (w : U × V → ℕ) {ε c L g W t : ℝ} {D r : ℕ} (B : FarThreshold.Bounds ε c L g W D r t)
    (hL : 1 ≤ L) (hW : 0 < W)
    (hN : Real.log ((E.image Prod.fst).card + (E.image Prod.snd).card : ℕ) ≤ 2 * L)
    (hw : ∀ e ∈ E, (w e : ℝ) ≤ W)
    (hrow : ∀ u, (∑ e ∈ E with e.1 = u, (w e : ℝ) * μ.real (A (.inr e.2))) ≤ L ^ (3/5 : ℝ))
    (hcol : ∀ v, (∑ e ∈ E with e.2 = v, (w e : ℝ) * μ.real (A (.inl e.1))) ≤ L ^ (3/5 : ℝ))
    (htotal : (∑ e ∈ E, μ.real (A (.inl e.1)) * μ.real (A (.inr e.2))) ≤ Real.exp (-c * L / g)) :
    μ.real {ω | ε * L < ((∑ e ∈ Tail.activeEdges A E ω, w e : ℕ) : ℝ)} ≤ Real.exp (-7 * L) := by
  classical
  have h0 := real_graph_union_bound hind E w D r
  refine (measureReal_mono (μ := μ) (s₂ := {ω | 2*D*r < ∑ e ∈ Tail.activeEdges A E ω, w e}) ?_).trans (h0.trans ?_)
  · intro ω hω
    exact_mod_cast B.budget.trans_lt hω
  let x := -t * D + (Real.exp (t * W) - 1) / W * L^(3/5:ℝ)
  have hr (u : U) : μ.real {ω | D < ∑ e ∈ Tail.activeEdges A E ω with e.1 = u, w e} ≤ Real.exp x :=
    FarStar.active_row_tail_le_of_fiber hind hA E w u D hW B.tilt_nonneg hw (hrow u)
  have hc (v : V) : μ.real {ω | D < ∑ e ∈ Tail.activeEdges A E ω with e.2 = v, w e} ≤ Real.exp x :=
    FarStar.active_col_tail_le_of_fiber hind hA E w v D hW B.tilt_nonneg hw (hcol v)
  let s := ∑ e ∈ E, μ.real (A (.inl e.1)) * μ.real (A (.inr e.2))
  have hsn : 0 ≤ s := sum_nonneg fun e _ => mul_nonneg measureReal_nonneg measureReal_nonneg
  calc
    _ ≤ (∑ u ∈ E.image Prod.fst, Real.exp x) + (∑ v ∈ E.image Prod.snd, Real.exp x) + s^r :=
      add_le_add (add_le_add (sum_le_sum fun u _ => hr u) (sum_le_sum fun v _ => hc v)) le_rfl
    _ = (((E.image Prod.fst).card + (E.image Prod.snd).card : ℕ) : ℝ) * Real.exp x + s^r := by
      simp [Nat.cast_add, add_mul, nsmul_eq_mul]
    _ ≤ _ := B.graph_rhs_le hL hW.le hN hsn htotal le_rfl

open scoped Classical in
/-- Given the key-fiber weights and the small-first marginal/star sums in natural coordinates,
all graph bounds are instantiated on the actual, potentially infinite, key-mask probability law. -/
theorem supported_le {K : Type*} [DecidableEq K] {key : ℕ → Option K} {n : ℕ} {S : Finset ℕ}
    (h : FarKeyGraph.Supported key n S) {A : K → Set Ω} (hind : iIndepSet A μ)
    (hA : ∀ u, MeasurableSet (A u)) {q : K → ℝ} (hq : ∀ u, μ.real (A u) = q u)
    (hd : Disjoint h.assignment.L h.assignment.R)
    {ε c L g W t : ℝ} {D r : ℕ} (B : FarThreshold.Bounds ε c L g W D r t)
    (hL : 1 ≤ L) (hW : 0 < W) (hN : Real.log (2 * S.card : ℕ) ≤ 2 * L)
    (hw : ∀ e ∈ h.graph.E, (h.graph.w e : ℝ) ≤ W)
    (hrow : ∀ u : h.Left, (∑ a ∈ S with key a = some u.val,
      FarKeyGraph.marginal key q (n-a)) ≤ L ^ (3/5 : ℝ))
    (hcol : ∀ v : h.Right, (∑ a ∈ S with key (n-a) = some v.val,
      FarKeyGraph.marginal key q a) ≤ L ^ (3/5 : ℝ))
    (htotal : (∑ a ∈ S, FarKeyGraph.marginal key q a * FarKeyGraph.marginal key q (n-a)) ≤
      Real.exp (-c * L / g)) :
    μ.real {ω | ε * L < (((S.filter fun a => a ∈ FarKeyGraph.picked key A ω ∧
      n-a ∈ FarKeyGraph.picked key A ω).card : ℕ) : ℝ)} ≤ Real.exp (-7 * L) := by
  classical
  let F := A ∘ h.assignment.sideKey
  have hN' : Real.log ((h.graph.E.image Prod.fst).card + (h.graph.E.image Prod.snd).card : ℕ) ≤ 2*L := by
    simp only [FarKeyGraph.Assignment.image_fst_E, FarKeyGraph.Assignment.image_snd_E,
      FarKeyGraph.Assignment.onSides_L, FarKeyGraph.Assignment.onSides_R, card_univ]
    by_cases hz : Fintype.card h.Left + Fintype.card h.Right = 0
    · rw [hz]; simp; linarith
    · exact (Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hz) (by exact_mod_cast h.card_vertices_le)).trans hN
  have hh := graph_le (A := F) (h.assignment.indep_onSides hind hd) (fun i => hA _) h.graph.E
    h.graph.w B hL hW hN' hw (fun u => ?_) (fun v => ?_) ?_
  · convert hh using 1
    congr 1
    ext ω; simp only [Set.mem_ofPred_eq, h.activated_count A ω]; rfl
  · change (∑ e ∈ h.graph.E with e.1 = u, (h.graph.w e : ℝ) * μ.real (A e.2.val)) ≤ _
    simp only [hq, h.left_star]; exact hrow u
  · change (∑ e ∈ h.graph.E with e.2 = v, (h.graph.w e : ℝ) * μ.real (A e.1.val)) ≤ _
    simp only [hq, h.right_star]; exact hcol v
  · change (∑ e ∈ h.graph.E, μ.real (A e.1.val) * μ.real (A e.2.val)) ≤ _
    simp only [hq]
    exact (h.support_mean_le q (fun u => hq u ▸ measureReal_nonneg)).trans htotal

end Erdos66.FarTail
