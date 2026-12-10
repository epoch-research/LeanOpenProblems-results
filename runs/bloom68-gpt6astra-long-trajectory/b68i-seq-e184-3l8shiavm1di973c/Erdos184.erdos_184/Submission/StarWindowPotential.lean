import Submission.StarWindowCompletion
import Submission.ProtectedRotationSubpower

/-!
# The original-label component potential

`PhiLambda Λ G = rank G - mu G / (2*Λ) + J G`. Here `rank` is
`|V| - number of actual connected components`, including isolates; `mu` sums
the actual component minima (isolated components contribute zero). No selected
scale or planning minimum occurs in this definition.
-/

set_option autoImplicit false
set_option linter.style.openClassical false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open SimpleGraph PhysicalGraph
open scoped Classical

namespace StarWindowPotential

/-- The bounded increasing degree term, with the exact logarithm from extraction. -/
noncomputable def j (d : ℕ) : ℝ := 1 - 1 / Real.log (Real.exp 1 + d)

@[simp] lemma j_zero : j 0 = 0 := by simp [j]

lemma one_le_log (d : ℕ) : 1 ≤ Real.log (Real.exp 1 + d) := by
  calc
    1 = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ _ := Real.log_le_log (Real.exp_pos 1) (le_add_of_nonneg_right (Nat.cast_nonneg d))

lemma j_nonneg (d : ℕ) : 0 ≤ j d := by
  have hl := one_le_log d
  unfold j
  have := (div_le_one (by linarith : 0 < Real.log (Real.exp 1 + d))).mpr hl
  linarith

lemma j_le_one (d : ℕ) : j d ≤ 1 := by
  have hl := one_le_log d
  unfold j
  have : 0 ≤ 1 / Real.log (Real.exp 1 + d) := by positivity
  linarith

lemma j_mono : Monotone j := by
  intro a b hab
  have ha := one_le_log a
  have hb := one_le_log b
  have hl : Real.log (Real.exp 1 + a) ≤ Real.log (Real.exp 1 + b) :=
    Real.log_le_log (by positivity) (by gcongr)
  have hi := one_div_le_one_div_of_le (by linarith : 0 < Real.log (Real.exp 1 + a)) hl
  unfold j
  linarith

/-- Exact identification with the protected-rotation original-degree weight. -/
lemma j_sub_two {d : ℕ} (hd : 2 ≤ d) :
    j d - j (d - 2) = ProtectedRotation.degreeWeight d := by
  unfold j ProtectedRotation.degreeWeight ProtectedRotation.degreePrice
  rw [Nat.cast_sub hd]
  norm_num only [Nat.cast_ofNat]
  rw [show Real.exp 1 + ((d : ℝ) - 2) = Real.exp 1 + d - 2 by ring]
  ring

variable {V : Type*} [Fintype V]

noncomputable def components (G : SimpleGraph V) : ℕ := Fintype.card G.ConnectedComponent

/-- All component minima are summed; zero minima of isolates contribute zero. -/
noncomputable def mu (G : SimpleGraph V) : ℝ :=
  ∑ c : G.ConnectedComponent, (c.toSimpleGraph.minDegree : ℝ)

noncomputable def rank (G : SimpleGraph V) : ℝ := (Fintype.card V : ℝ) - components G

noncomputable def W (Λ : ℝ) (G : SimpleGraph V) : ℝ := rank G - mu G / (2 * Λ)

noncomputable def J (G : SimpleGraph V) : ℝ := ∑ v : V, j (G.degree v)

noncomputable def PhiLambda (Λ : ℝ) (G : SimpleGraph V) : ℝ := W Λ G + J G

lemma component_degree (G : SimpleGraph V) (c : G.ConnectedComponent) (v : c) :
    c.toSimpleGraph.degree v = G.degree v := by
  have h : G.neighborSet (v : V) ⊆ c.supp :=
    fun _ hw => c.mem_supp_of_adj_mem_supp v.property hw
  convert G.degree_induce_of_neighborSet_subset h using 1; congr!

lemma component_even {G : SimpleGraph V} (he : EvenGraph G) (c : G.ConnectedComponent) :
    EvenGraph c.toSimpleGraph := by
  intro v
  rw [component_degree]
  exact he v

/-- Every original label belongs to exactly one actual component. -/
noncomputable def componentSigmaEquiv (G : SimpleGraph V) :
    (Σ c : G.ConnectedComponent, c) ≃ V :=
  Equiv.sigmaFiberEquiv G.connectedComponentMk

lemma sum_components (G : SimpleGraph V) (f : V → ℝ) :
    (∑ c : G.ConnectedComponent, ∑ v : c, f v) = ∑ v : V, f v := by
  calc
    _ = ∑ x : (Σ c : G.ConnectedComponent, c), f x.2 :=
      (Fintype.sum_sigma (fun x : (Σ c : G.ConnectedComponent, c) => f x.2)).symm
    _ = _ := Fintype.sum_equiv (componentSigmaEquiv G) _ _ (fun _ => rfl)

lemma card_sum_components (G : SimpleGraph V) :
    (∑ c : G.ConnectedComponent, (Fintype.card c : ℝ)) = (Fintype.card V : ℝ) := by
  simpa using sum_components G (fun _ => 1)

lemma components_connected {G : SimpleGraph V} (hg : G.Connected) : components G = 1 := by
  letI : Nonempty V := hg.nonempty
  letI : Subsingleton G.ConnectedComponent := hg.preconnected.subsingleton_connectedComponent
  unfold components
  exact Fintype.card_eq_one_iff.mpr ⟨G.connectedComponentMk (Classical.arbitrary V),
    fun _ => Subsingleton.elim _ _⟩

lemma component_minDegree_connected {G : SimpleGraph V} (hg : G.Connected)
    (c : G.ConnectedComponent) : c.toSimpleGraph.minDegree = G.minDegree := by
  letI : Nonempty V := hg.nonempty
  letI : Nonempty c := c.nonempty_supp.to_subtype
  apply Nat.le_antisymm
  · obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
    obtain ⟨w, hw⟩ := c.nonempty_supp
    have hvc : v ∈ c := by
      change G.connectedComponentMk v = c
      exact (ConnectedComponent.sound (hg v w)).trans hw
    have h := c.toSimpleGraph.minDegree_le_degree ⟨v, hvc⟩
    rw [component_degree] at h
    exact h.trans_eq hv.symm
  · apply c.toSimpleGraph.le_minDegree_of_forall_le_degree
    intro v
    rw [component_degree]
    exact G.minDegree_le_degree v

lemma mu_connected {G : SimpleGraph V} (hg : G.Connected) : mu G = G.minDegree := by
  unfold mu
  simp_rw [component_minDegree_connected hg]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  change (components G : ℝ) * G.minDegree = _
  rw [components_connected hg]
  simp

lemma W_connected (Λ : ℝ) {G : SimpleGraph V} (hg : G.Connected) :
    W Λ G = (Fintype.card V : ℝ) - 1 - (G.minDegree : ℝ) / (2 * Λ) := by
  rw [W, rank, components_connected hg, mu_connected hg]
  norm_num

/-- Additivity on the ACTUAL components, including every isolated label. -/
lemma PhiLambda_components (Λ : ℝ) (G : SimpleGraph V) :
    PhiLambda Λ G = ∑ c : G.ConnectedComponent, PhiLambda Λ c.toSimpleGraph := by
  have hj : (∑ c : G.ConnectedComponent, J c.toSimpleGraph) = J G := by
    unfold J
    simp_rw [component_degree]
    convert sum_components G (fun v => j (G.degree v)) using 1
  simp_rw [PhiLambda, W_connected Λ (ConnectedComponent.connected_toSimpleGraph _)]
  rw [Finset.sum_add_distrib, ← hj]
  congr 1
  simp only [W, rank, mu, Finset.sum_sub_distrib, Finset.sum_div,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [card_sum_components]
  rfl

lemma mu_nonneg (G : SimpleGraph V) : 0 ≤ mu G :=
  Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _

lemma mu_le_rank (G : SimpleGraph V) : mu G ≤ rank G := by
  have hb : ∀ c : G.ConnectedComponent,
      (c.toSimpleGraph.minDegree : ℝ) ≤ (Fintype.card c : ℝ) - 1 := by
    intro c
    letI : Nonempty c := c.nonempty_supp.to_subtype
    have h := c.toSimpleGraph.minDegree_lt_card
    have : c.toSimpleGraph.minDegree + 1 ≤ Fintype.card c := h
    have hr : (c.toSimpleGraph.minDegree : ℝ) + 1 ≤ (Fintype.card c : ℝ) := by exact_mod_cast this
    linarith
  calc
    mu G ≤ ∑ c : G.ConnectedComponent, ((Fintype.card c : ℝ) - 1) :=
      Finset.sum_le_sum fun c _ => hb c
    _ = rank G := by
      rw [Finset.sum_sub_distrib, card_sum_components]
      simp [rank, components]

lemma rank_nonneg (G : SimpleGraph V) : 0 ≤ rank G :=
  (mu_nonneg G).trans (mu_le_rank G)

lemma rank_le_card (G : SimpleGraph V) : rank G ≤ Fintype.card V := by
  exact sub_le_self _ (Nat.cast_nonneg _)

lemma J_nonneg (G : SimpleGraph V) : 0 ≤ J G := Finset.sum_nonneg fun v _ => j_nonneg _

lemma J_le_card (G : SimpleGraph V) : J G ≤ Fintype.card V := by
  calc
    J G ≤ ∑ _v : V, (1 : ℝ) := Finset.sum_le_sum fun v _ => j_le_one _
    _ = _ := by simp

lemma J_mono {G H : SimpleGraph V} (h : H ≤ G) : J H ≤ J G := by
  apply Finset.sum_le_sum
  intro v _
  exact j_mono (degree_le_of_le h)

lemma W_nonneg {Λ : ℝ} (hΛ : 1 ≤ Λ) (G : SimpleGraph V) : 0 ≤ W Λ G := by
  have hden : 1 ≤ 2 * Λ := by linarith
  have hdiv : mu G / (2 * Λ) ≤ mu G :=
    div_le_self (mu_nonneg G) hden
  unfold W
  linarith [mu_le_rank G]

lemma W_le_card {Λ : ℝ} (hΛ : 0 ≤ Λ) (G : SimpleGraph V) : W Λ G ≤ Fintype.card V := by
  unfold W
  have hdiv : 0 ≤ mu G / (2 * Λ) := div_nonneg (mu_nonneg G) (by positivity)
  linarith [rank_le_card G]

lemma PhiLambda_nonneg {Λ : ℝ} (hΛ : 1 ≤ Λ) (G : SimpleGraph V) : 0 ≤ PhiLambda Λ G :=
  add_nonneg (W_nonneg hΛ G) (J_nonneg G)

lemma PhiLambda_le_twice_card {Λ : ℝ} (hΛ : 0 ≤ Λ) (G : SimpleGraph V) :
    PhiLambda Λ G ≤ 2 * (Fintype.card V : ℝ) := by
  unfold PhiLambda
  linarith [W_le_card hΛ G, J_le_card G]

@[simp] lemma components_bot : components (⊥ : SimpleGraph V) = Fintype.card V := by
  let e : V ≃ (⊥ : SimpleGraph V).ConnectedComponent :=
    Equiv.ofBijective (⊥ : SimpleGraph V).connectedComponentMk ⟨by
      intro v w h
      exact reachable_bot.mp (ConnectedComponent.exact h), by
      intro c
      exact c.exists_rep⟩
  unfold components
  convert (Fintype.card_congr e).symm using 1; congr!

@[simp] lemma mu_bot : mu (⊥ : SimpleGraph V) = 0 := by
  apply Finset.sum_eq_zero
  intro c _
  have hc : c.toSimpleGraph = ⊥ := by ext v w; rfl
  have hm : c.toSimpleGraph.minDegree = 0 := by
    have h : (⊥ : SimpleGraph c).minDegree = 0 := minDegree_bot_eq_zero
    convert h using 1; congr!
  simp only [hm, Nat.cast_zero]

@[simp] lemma J_bot : J (⊥ : SimpleGraph V) = 0 := by simp [J]

@[simp] lemma PhiLambda_bot (Λ : ℝ) : PhiLambda Λ (⊥ : SimpleGraph V) = 0 := by
  simp [PhiLambda, W, rank]

lemma component_minDegree_pos {G : SimpleGraph V} (c : G.ConnectedComponent)
    (hc : c.toSimpleGraph ≠ ⊥) : 0 < c.toSimpleGraph.minDegree := by
  obtain ⟨v, w, hvw⟩ := ne_bot_iff_exists_adj.mp hc
  letI : Nontrivial c := hvw.nontrivial
  exact c.connected_toSimpleGraph.preconnected.minDegree_pos_of_nontrivial

/-- This is literally the sum over positive components: isolates add zero. -/
lemma mu_eq_sum_positive (G : SimpleGraph V) :
    mu G = ∑ c : G.ConnectedComponent with c.toSimpleGraph ≠ ⊥,
      (c.toSimpleGraph.minDegree : ℝ) := by
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro c _ hc
  have hb : c.toSimpleGraph = ⊥ := by simpa only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] using hc
  have hm : c.toSimpleGraph.minDegree = 0 := by
    have h : (⊥ : SimpleGraph c).minDegree = 0 := minDegree_bot_eq_zero
    convert h using 1; congr!
  simp [hm]

lemma J_drop_nonneg {G R : SimpleGraph V} (hle : R ≤ G) : 0 ≤ J G - J R :=
  sub_nonneg.mpr (J_mono hle)

/-- One parent minimum, exactly once. This holds for any actual remainder on
old labels, including total erasure, with no child connectedness assumption. -/
lemma W_drop_connected (Λ : ℝ) {G : SimpleGraph V} (hg : G.Connected) (R : SimpleGraph V) :
    W Λ G - W Λ R = (components R : ℝ) - 1 + (mu R - G.minDegree) / (2 * Λ) := by
  rw [W_connected Λ hg, W, rank]
  ring

lemma components_pos (G : SimpleGraph V) [Nonempty V] : 0 < components G := by
  unfold components
  exact Fintype.card_pos

lemma componentMk_inj_of_degree_zero {G : SimpleGraph V} {v w : V} (hv : G.degree v = 0)
    (he : G.connectedComponentMk v = G.connectedComponentMk w) : v = w := by
  by_contra hne
  exact not_reachable_of_left_degree_zero hne hv (ConnectedComponent.exact he)

/-- A PROPER retired set earns at least its cardinality in component-rank
refund, including the case in which every original edge is consumed. -/
lemma components_ge_retired_add_one {R : SimpleGraph V} (S : Finset V)
    (hs : S ≠ Finset.univ) (hz : ∀ v ∈ S, R.degree v = 0) :
    S.card + 1 ≤ components R := by
  obtain ⟨w, hw⟩ : ∃ w : V, w ∉ S := by
    by_contra h
    apply hs
    apply Finset.eq_univ_iff_forall.mpr
    simpa only [not_exists, not_not] using h
  let f : S ⊕ Unit → R.ConnectedComponent := fun x => match x with
    | Sum.inl v => R.connectedComponentMk v
    | Sum.inr _ => R.connectedComponentMk w
  have hi : Function.Injective f := by
    intro a b hab
    cases a with
    | inl a =>
      cases b with
      | inl b =>
        have he : (a : V) = b := componentMk_inj_of_degree_zero (hz a a.property) hab
        exact congrArg Sum.inl (Subtype.ext he)
      | inr b =>
        have he : (a : V) = w := componentMk_inj_of_degree_zero (hz a a.property) hab
        exact (hw (he ▸ a.property)).elim
    | inr a =>
      cases b with
      | inl b =>
        have he : (b : V) = w := componentMk_inj_of_degree_zero (hz b b.property) hab.symm
        exact (hw (he ▸ b.property)).elim
      | inr b => congr
  have hcard := Fintype.card_le_of_injective f hi
  simpa only [components, Fintype.card_sum, Fintype.card_coe, Fintype.card_unit] using hcard

lemma W_drop_retired {Λ : ℝ} (hΛ : 0 < Λ) {G R : SimpleGraph V}
    (hg : G.Connected) (S : Finset V) (hs : S ≠ Finset.univ)
    (hz : ∀ v ∈ S, R.degree v = 0) :
    (S.card : ℝ) - (G.minDegree : ℝ) / (2 * Λ) ≤ W Λ G - W Λ R := by
  rw [W_drop_connected Λ hg]
  have hr : (S.card : ℝ) + 1 ≤ (components R : ℝ) := by
    exact_mod_cast components_ge_retired_add_one S hs hz
  have hm : 0 ≤ mu R / (2 * Λ) := div_nonneg (mu_nonneg R) (by positivity)
  rw [sub_div]
  linarith

/-- A degree lower bound controls the sum of actual component minima even
when the graph has isolated vertices or no edges. -/
lemma le_mu_of_degree_lower (G : SimpleGraph V) [Nonempty V] {a : ℝ}
    (h : ∀ v, a ≤ (G.degree v : ℝ)) : a ≤ mu G := by
  let c := G.connectedComponentMk (Classical.arbitrary V)
  letI : Nonempty c := c.nonempty_supp.to_subtype
  obtain ⟨v, hv⟩ := c.toSimpleGraph.exists_minimal_degree_vertex
  have hmin : a ≤ (c.toSimpleGraph.minDegree : ℝ) := by
    rw [hv, component_degree]
    exact h v
  apply hmin.trans
  unfold mu
  convert Finset.single_le_sum (f := fun c : G.ConnectedComponent => (c.toSimpleGraph.minDegree : ℝ))
    (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ c) using 1

lemma component_bot_of_isolated {G : SimpleGraph V} {v : V} (hv : G.degree v = 0) :
    (G.connectedComponentMk v).toSimpleGraph = ⊥ := by
  apply eq_bot_iff_forall_not_adj.mpr
  intro a b hab
  have ha : v = (a : V) := componentMk_inj_of_degree_zero hv a.property.symm
  have hb : v = (b : V) := componentMk_inj_of_degree_zero hv b.property.symm
  have habG : G.Adj (a : V) (b : V) := hab
  have hbad : G.Adj v v := by simpa only [← ha, ← hb] using habG
  exact hbad.ne rfl

noncomputable def isolatedVertices (G : SimpleGraph V) : Finset V :=
  Finset.univ.filter fun v => G.degree v = 0

noncomputable def positiveComponents (G : SimpleGraph V) : Finset G.ConnectedComponent :=
  Finset.univ.filter fun c => c.toSimpleGraph ≠ ⊥

/-- Isolated original labels correspond one-to-one to edgeless actual
components; no isolate disappears from the accounting. -/
noncomputable def isolateComponentEquiv (G : SimpleGraph V) :
    {v : V // G.degree v = 0} ≃ {c : G.ConnectedComponent // c.toSimpleGraph = ⊥} :=
  Equiv.ofBijective (fun v => ⟨G.connectedComponentMk v, component_bot_of_isolated v.property⟩) ⟨by
    intro v w he
    exact Subtype.ext (componentMk_inj_of_degree_zero v.property (congrArg Subtype.val he)), by
    intro c
    obtain ⟨v, hv⟩ := c.1.nonempty_supp
    have hd : G.degree v = 0 := by
      have h := component_degree G c.1 ⟨v, hv⟩
      have hz : c.1.toSimpleGraph.degree ⟨v, hv⟩ = 0 := by
        have hbot : (⊥ : SimpleGraph c.1).degree ⟨v, hv⟩ = 0 := by simp
        convert hbot using 1
        congr! 1
        exact c.property
      exact h.symm.trans hz
    exact ⟨⟨v, hd⟩, Subtype.ext hv⟩⟩

lemma components_eq_isolates_add_positive (G : SimpleGraph V) :
    components G = (isolatedVertices G).card + (positiveComponents G).card := by
  have he := Fintype.card_congr (isolateComponentEquiv G)
  have hsplit := Fintype.card_subtype_compl (fun c : G.ConnectedComponent => c.toSimpleGraph = ⊥)
  have hle := Fintype.card_subtype_le (fun c : G.ConnectedComponent => c.toSimpleGraph = ⊥)
  have hsplit' : Fintype.card {c : G.ConnectedComponent // c.toSimpleGraph ≠ ⊥} =
      Fintype.card G.ConnectedComponent - Fintype.card {c : G.ConnectedComponent // c.toSimpleGraph = ⊥} := by
    convert hsplit using 1
  have h : Fintype.card G.ConnectedComponent = Fintype.card {v : V // G.degree v = 0} +
      Fintype.card {c : G.ConnectedComponent // c.toSimpleGraph ≠ ⊥} := by omega
  simpa only [components, isolatedVertices, positiveComponents, Fintype.card_subtype] using h

/-- The `z + k - 1` form of the exact deletion identity. -/
lemma W_drop_connected_isolates (Λ : ℝ) {G : SimpleGraph V} (hg : G.Connected)
    (R : SimpleGraph V) :
    W Λ G - W Λ R = (isolatedVertices R).card + (positiveComponents R).card - 1 +
      (mu R - G.minDegree) / (2 * Λ) := by
  rw [W_drop_connected Λ hg, components_eq_isolates_add_positive, Nat.cast_add]

end StarWindowPotential
