import Submission.E713.PortTolerance

/-! # From arbitrary fixed tolerances to a simultaneous reduction

All the finite truncation and panel parameters may depend on the tolerance.
At each order choose a candidate minimizing the sum of the four normalized
nonnegative errors. This avoids any rate requirement or compatibility across
orders or tolerances.
-/

namespace E713.Port
open SimpleGraph Finset Filter
open scoped Topology
noncomputable section

private structure Choice {n : ℕ} (G : SimpleGraph (Fin n)) where
  graph : SimpleGraph (Fin n)
  sub : graph ≤ G
  data : Panels graph

private instance {n : ℕ} (G : SimpleGraph (Fin n)) : Finite (Choice G) := by
  apply Finite.of_injective (fun S : Choice G => (S.graph,S.data.A,S.data.good))
  rintro ⟨H,h,⟨A,B,a,b,c⟩⟩ ⟨H',h',⟨A',B',a',b',c'⟩⟩ eq
  simp only [Prod.mk.injEq] at eq
  obtain ⟨rfl,rfl,rfl⟩ := eq
  rfl

private instance {n : ℕ} (G : SimpleGraph (Fin n)) : Nonempty (Choice G) := by
  refine ⟨⟨G,le_rfl,∅,∅,?_,?_,?_⟩⟩ <;> simp

private def Choice.loss {n : ℕ} {G : SimpleGraph (Fin n)} (S : Choice G) : ℝ :=
  ((Darts G : ℝ) - Darts S.graph) / (n * Real.sqrt n)
private def Choice.bad {n : ℕ} {G : SimpleGraph (Fin n)} (S : Choice G) : ℝ :=
  (S.data.badW : ℝ) / (n : ℝ)^2
private def Choice.budget {n : ℕ} {G : SimpleGraph (Fin n)} (S : Choice G) : ℝ :=
  max ((S.data.mass : ℝ) - 3*(PoorDarts S.graph : ℝ)) 0 / (n * Real.sqrt n)
private def Choice.omit {n : ℕ} {G : SimpleGraph (Fin n)} (S : Choice G) : ℝ :=
  (S.data.missing : ℝ) / n

private def Choice.cost {n : ℕ} {G : SimpleGraph (Fin n)} (S : Choice G) :=
  S.loss + S.bad + S.budget + S.omit

private theorem Choice.nonneg {n : ℕ} {G : SimpleGraph (Fin n)} (S : Choice G) :
    0 ≤ S.loss ∧ 0 ≤ S.bad ∧ 0 ≤ S.budget ∧ 0 ≤ S.omit := by
  classical
  have mono : Darts S.graph ≤ Darts G := sum_le_sum fun _ _ => degree_le_of_le S.sub
  exact ⟨div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr mono)) (by positivity),
    div_nonneg (by positivity) (by positivity),div_nonneg (le_max_right _ _) (by positivity),
    div_nonneg (by positivity) (by positivity)⟩

private def chooseMin {n : ℕ} (G : SimpleGraph (Fin n)) : Choice G := by
  classical
  let : Fintype (Choice G) := Fintype.ofFinite _
  exact (univ.exists_min_image Choice.cost univ_nonempty).choose

private theorem chooseMin_le {n : ℕ} (G : SimpleGraph (Fin n)) (s : Choice G) :
    (chooseMin G).cost ≤ s.cost := by
  classical
  let : Fintype (Choice G) := Fintype.ofFinite _
  exact (univ.exists_min_image Choice.cost univ_nonempty).choose_spec.2 s (mem_univ s)

private theorem chooseMin_le_of_approx {n : ℕ} (G : SimpleGraph (Fin n)) {ε : ℝ}
    (he : 0 < ε) (hw : HasApprox G ε) : (chooseMin G).cost ≤ 4*ε := by
  obtain ⟨H, hHG, r, hl, hb, hp, hm⟩ := hw
  let S : Choice G := ⟨H, hHG, r⟩
  apply (chooseMin_le G S).trans
  by_cases hz : n = 0
  · simp only [Choice.cost, Choice.loss, Choice.bad, Choice.budget, Choice.omit, hz,
      Nat.cast_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero,
      add_zero]
    positivity
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz)
  have hd := mul_pos hn (Real.sqrt_pos.mpr hn)
  have ql : S.loss ≤ ε := (div_le_iff₀ hd).mpr hl
  have qb : S.bad ≤ ε := (div_le_iff₀ (sq_pos_of_pos hn)).mpr hb
  have qp : S.budget ≤ ε := (div_le_iff₀ hd).mpr <|
    max_le (sub_le_iff_le_add'.mpr hp) (mul_nonneg he.le hd.le)
  have qm : S.omit ≤ ε := (div_le_iff₀ hn).mpr hm
  unfold Choice.cost
  linarith

/-- No compatibility of the approximate graph and panels across choices of
`ε` is needed. `G` need not have a prescribed density or increase in order. -/
theorem reduction_of_approximate {n : ℕ → ℕ} (G : ∀ i, SimpleGraph (Fin (n i)))
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, HasApprox (G i) ε) : Nonempty (Reduction G) := by
  let S i := chooseMin (G i)
  have h0 (i) := (S i).nonneg
  have hcost (i) : 0 ≤ (S i).cost := by unfold Choice.cost; rcases h0 i with ⟨_,_,_,_⟩; linarith
  have lim : Tendsto (fun i => (S i).cost) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [h (ε/8) (by positivity)] with i hi
    rw [Real.dist_0_eq_abs, abs_of_nonneg (hcost i)]
    exact (chooseMin_le_of_approx _ (by positivity) hi).trans_lt (by linarith)
  refine ⟨⟨fun i => (S i).graph, fun i => (S i).sub, fun i => (S i).data, ?_, ?_, ?_, ?_⟩⟩
  · change Tendsto (fun i => (S i).loss) atTop (𝓝 0)
    apply squeeze_zero' (.of_forall fun i => (h0 i).1) _ lim
    exact .of_forall fun i => by unfold Choice.cost; rcases h0 i with ⟨_,_,_,_⟩; linarith
  · change Tendsto (fun i => (S i).bad) atTop (𝓝 0)
    apply squeeze_zero' (.of_forall fun i => (h0 i).2.1) _ lim
    exact .of_forall fun i => by unfold Choice.cost; rcases h0 i with ⟨_,_,_,_⟩; linarith
  · change Tendsto (fun i => (S i).budget) atTop (𝓝 0)
    apply squeeze_zero' (.of_forall fun i => (h0 i).2.2.1) _ lim
    exact .of_forall fun i => by unfold Choice.cost; rcases h0 i with ⟨_,_,_,_⟩; linarith
  · change Tendsto (fun i => (S i).omit) atTop (𝓝 0)
    apply squeeze_zero' (.of_forall fun i => (h0 i).2.2.2) _ lim
    exact .of_forall fun i => by unfold Choice.cost; rcases h0 i with ⟨_,_,_,_⟩; linarith

end
end E713.Port
