import Submission.ClusterDefs

/-!
# Uniform finite edge labels

The average on the finite function space factors on products. A single
exponential-moment bound works with both positive and negative tilts; no
measurability assumptions on the vertex or edge type are needed.
-/

namespace EG184.Routing.PoolSampling

open scoped BigOperators

noncomputable section

variable {Ω α β : Type*}

/-- Expectation with respect to normalized counting measure. -/
def avg [Fintype Ω] (f : Ω → ℝ) : ℝ := (∑ w, f w) / Fintype.card Ω

private theorem avg_mono [Fintype Ω] {f g : Ω → ℝ} (h : ∀ w, f w ≤ g w) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ h i) (Nat.cast_nonneg _)

private theorem avg_const [Fintype Ω] [Nonempty Ω] (a : ℝ) : avg (fun _ : Ω ↦ a) = a := by
  have hp : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [avg, nsmul_eq_mul, hp, mul_div_cancel_left₀]

private theorem avg_sum [Fintype Ω] (T : Finset α) (g : α → Ω → ℝ) :
    avg (fun w ↦ ∑ i ∈ T, g i w) = ∑ i ∈ T, avg (g i) := by
  unfold avg
  rw [Finset.sum_comm, Finset.sum_div]

private theorem avg_mul [Fintype Ω] (a : ℝ) (f : Ω → ℝ) :
    avg (fun w ↦ a * f w) = a * avg f := by
  simp [avg, ← Finset.mul_sum, mul_div_assoc]

private theorem avg_prod [DecidableEq α] [Fintype α] [Fintype β] (g : α → β → ℝ) :
    avg (fun w : α → β ↦ ∏ i, g i (w i)) = ∏ i, avg (g i) := by
  classical
  simp only [avg, ← Fintype.prod_sum, Fintype.card_fun, Nat.cast_pow,
    Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ]

open scoped Classical in
/-- The indicator and probability of a condition on the labeling. -/
def indic (P : Ω → Prop) (w : Ω) : ℝ := if P w then 1 else 0

def prob [Fintype Ω] (P : Ω → Prop) := avg (indic P)

open scoped Classical in
/-- Number of coordinates of `B` whose label is one of `L`. -/
def hits (B : Finset α) (L : Finset β) (w : α → β) : ℕ :=
  (B.filter (fun i ↦ w i ∈ L)).card

theorem hits_le_card (B : Finset α) (L : Finset β) (w : α → β) : hits B L w ≤ B.card := by
  classical
  exact Finset.card_filter_le _ _

open scoped Classical in
private theorem avg_hit_factor [Fintype β] [Nonempty β] (L : Finset β) (a : ℝ) :
    avg (fun j ↦ if j ∈ L then a else 1) = 1 + (L.card : ℝ) / Fintype.card β * (a - 1) := by
  classical
  have h (j : β) : (if j ∈ L then a else 1) = (if j ∈ L then a - 1 else 0) + 1 := by
    split <;> simp
  have hp : (Fintype.card β : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [avg, h, Finset.sum_add_distrib, Finset.sum_ite_mem_eq, Finset.sum_const,
    nsmul_eq_mul, Finset.card_univ, mul_one]
  field_simp; ring

private theorem avg_moment_le [DecidableEq α] [Fintype α] [Fintype β] [Nonempty β]
    (B : Finset α) (L : Finset β) (u : ℝ) :
    avg (fun w ↦ Real.exp (u * hits B L w)) ≤
      Real.exp ((B.card : ℝ) * ((L.card : ℝ) / Fintype.card β * (Real.exp u - 1))) := by
  classical
  let f (j : β) := if j ∈ L then Real.exp u else 1
  have he (w : α → β) : Real.exp (u * hits B L w) =
      ∏ i, (if i ∈ B then f (w i) else 1) := by
    rw [Finset.prod_ite_mem_eq, mul_comm, Real.exp_nat_mul]
    simp only [f, hits, ← Finset.prod_filter, Finset.prod_const]
  have he' : avg (fun w ↦ Real.exp (u * hits B L w)) = avg f ^ B.card := by
    simp_rw [he]
    rw [avg_prod (fun i j ↦ if i ∈ B then f j else 1)]
    have h (i : α) : avg (fun j : β ↦ if i ∈ B then f j else 1) =
        if i ∈ B then avg f else 1 := by split_ifs <;> simp_all [avg_const]
    simp only [h, Finset.prod_ite_mem_eq, Finset.prod_const]
  have hf : 0 ≤ avg f := by
    unfold avg; apply div_nonneg _ (Nat.cast_nonneg _)
    exact Finset.sum_nonneg fun j _ ↦ by dsimp [f]; split <;> positivity
  rw [he', Real.exp_nat_mul]
  apply pow_le_pow_left₀ hf _
  rw [show avg f = _ from avg_hit_factor L (Real.exp u), add_comm]
  exact Real.add_one_le_exp _

/-- Exponential Markov bound on any event for which the tilted score is nonnegative. -/
theorem prob_le_moment [DecidableEq α] [Fintype α] [Fintype β] [Nonempty β]
    (B : Finset α) (L : Finset β) (r u : ℝ) (P : (α → β) → Prop)
    (h : ∀ w, P w → 0 ≤ r + u * hits B L w) :
    prob P ≤ Real.exp (r + (B.card : ℝ) * ((L.card : ℝ) / Fintype.card β * (Real.exp u - 1))) := by
  calc
    prob P ≤ avg (fun w ↦ Real.exp r * Real.exp (u * hits B L w)) := by
      apply avg_mono
      intro w
      rw [← Real.exp_add]
      unfold indic
      split_ifs with hp
      · exact Real.one_le_exp_iff.mpr (h w hp)
      · exact Real.exp_nonneg _
    _ = Real.exp r * _ := avg_mul _ _
    _ ≤ _ := by rw [Real.exp_add]; exact mul_le_mul_of_nonneg_left (avg_moment_le B L u) (Real.exp_nonneg _)

private theorem indic_nonneg (P : Ω → Prop) (w : Ω) : 0 ≤ indic P w := by
  unfold indic; split <;> norm_num

/-- Union bound, grouping nonempty vertex subsets by their cardinality. -/
theorem exists_avoid [Fintype Ω] [Nonempty Ω] {Z V : Type*} [Fintype Z]
    (U : Finset V) (P : Z → Finset V → Ω → Prop) (b : ℕ → ℝ)
    (hb : ∀ z W, W ⊆ U → 0 < W.card → prob (P z W) ≤ b W.card)
    (hbudget : (Fintype.card Z : ℝ) *
      (∑ k ∈ Finset.range U.card, (U.card.choose (k+1) : ℝ) * b (k+1)) < 1) :
    ∃ w, ∀ z W, W ⊆ U → 0 < W.card → ¬ P z W w := by
  classical
  let count (w : Ω) := ∑ z, ∑ k ∈ Finset.range U.card,
    ∑ W ∈ U.powersetCard (k+1), indic (P z W) w
  have hmean : avg count < 1 := by
    simp only [count, avg_sum]
    apply lt_of_le_of_lt _ hbudget
    calc
      _ ≤ ∑ _z : Z, ∑ k ∈ Finset.range U.card, ∑ _W ∈ U.powersetCard (k+1), b (k+1) := by
        refine Finset.sum_le_sum fun z _ ↦ Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun W hW ↦ ?_
        obtain ⟨hsub, heq⟩ := Finset.mem_powersetCard.mp hW
        simpa only [prob, heq] using hb z W hsub (by omega)
      _ = _ := by simp only [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, Finset.card_univ]
  obtain ⟨w, hw⟩ : ∃ w, count w < 1 := by
    by_contra! hall
    exact hmean.not_ge ((avg_const (Ω := Ω) 1).symm.le.trans (avg_mono hall))
  refine ⟨w, fun z W hWU hpos hP ↦ hw.not_ge ?_⟩
  let k := W.card - 1
  have heq : W.card = k+1 := by dsimp [k]; omega
  have hk : k ∈ Finset.range U.card := Finset.mem_range.mpr (by have := Finset.card_le_card hWU; omega)
  have hW : W ∈ U.powersetCard (k+1) := Finset.mem_powersetCard.mpr ⟨hWU, heq⟩
  calc
    1 = indic (P z W) w := by simp [indic, hP]
    _ ≤ ∑ W' ∈ U.powersetCard (k+1), indic (P z W') w :=
      Finset.single_le_sum (f := fun W' ↦ indic (P z W') w) (fun _ _ ↦ indic_nonneg _ _) hW
    _ ≤ ∑ j ∈ Finset.range U.card, ∑ W' ∈ U.powersetCard (j+1), indic (P z W') w :=
      Finset.single_le_sum (f := fun j ↦ ∑ W' ∈ U.powersetCard (j+1), indic (P z W') w)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ indic_nonneg _ _) hk
    _ ≤ count w :=
      Finset.single_le_sum (f := fun z' ↦ ∑ j ∈ Finset.range U.card,
        ∑ W' ∈ U.powersetCard (j+1), indic (P z' W') w)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ indic_nonneg _ _)
        (Finset.mem_univ z)

end
end EG184.Routing.PoolSampling
