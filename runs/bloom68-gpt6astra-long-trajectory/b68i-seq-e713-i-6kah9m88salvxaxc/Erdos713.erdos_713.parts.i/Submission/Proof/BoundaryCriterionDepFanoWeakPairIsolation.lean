import Submission.Proof.BoundaryCriterionDepFanoWeakPairTail

/-! Spanning high-degree isolation. Every original vertex is retained, including
isolated placeholders. The uncovered-pair estimate explicitly charges lost
common-neighbor witnesses, including originally multiple witnesses. -/
noncomputable section
namespace BoundaryCriterionDepFanoWeakPair
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Remove exactly the edges with at least one endpoint in X. -/
def isolate (X : Finset V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ x ∉ X ∧ y ∉ X
  symm.symm _ _ h := ⟨h.1.symm,h.2.2,h.2.1⟩
  loopless.irrefl _ h := G.loopless.irrefl _ h.1

lemma isolate_le (X : Finset V) : isolate G X ≤ G := fun _ _ h => h.1

lemma isolate_free {W : Type*} (H : SimpleGraph W) (X : Finset V) (hf : H.Free G) :
    H.Free (isolate G X) := fun h => hf (h.trans_le (isolate_le G X))

lemma isolate_degree_zero {X : Finset V} {v : V} (hv : v ∈ X) :
    (isolate G X).degree v = 0 := by
  apply (SimpleGraph.degree_eq_zero _ _).mpr
  intro w h
  exact h.2.1 hv

lemma degree_eq_sum (v : V) : G.degree v = ∑ w : V, if G.Adj v w then 1 else 0 := by
  simp only [SimpleGraph.degree,SimpleGraph.neighborFinset_eq_filter,Finset.sum_boole,Nat.cast_id]

/-- The degree sum loses at most twice the original degree mass on X. -/
theorem isolate_degree_sum (X : Finset V) :
    (∑ v : V, G.degree v) ≤ (∑ v : V, (isolate G X).degree v) + 2*∑ v ∈ X, G.degree v := by
  have h (v w : V) : (if G.Adj v w then 1 else 0 : ℕ) ≤
      (if (isolate G X).Adj v w then 1 else 0) +
      (if v ∈ X then (if G.Adj v w then 1 else 0) else 0) +
      (if w ∈ X then (if G.Adj w v then 1 else 0) else 0) := by
    by_cases ha : G.Adj v w
    · have har := ha.symm
      by_cases hv : v ∈ X <;> by_cases hw : w ∈ X <;> simp [isolate,ha,har,hv,hw]
    · simp only [ha,if_false]
      omega
  have hs := Finset.sum_le_sum (fun v (_ : v ∈ (Finset.univ : Finset V)) =>
    Finset.sum_le_sum (fun w (_ : w ∈ (Finset.univ : Finset V)) => h v w))
  have hfirst : (∑ v : V, ∑ w : V, if v ∈ X then (if G.Adj v w then 1 else 0 : ℕ) else 0) =
      ∑ v ∈ X, G.degree v := by
    simp_rw [Finset.sum_ite_irrel,Finset.sum_const_zero,← degree_eq_sum]
    rw [← Finset.sum_filter]
    simp
  have hsecond : (∑ v : V, ∑ w : V, if w ∈ X then (if G.Adj w v then 1 else 0 : ℕ) else 0) =
      ∑ v ∈ X, G.degree v := by
    rw [Finset.sum_comm]
    exact hfirst
  simp only [Finset.sum_add_distrib,← degree_eq_sum,hfirst,hsecond] at hs
  omega

lemma uncovered_isolate_covered (X : Finset V) (p : Pair V)
    (hp : codegree (isolate G X) p.val.1 p.val.2 = 0) :
    codegree G p.val.1 p.val.2 = 0 ∨ p.val.1 ∈ X ∨ p.val.2 ∈ X ∨
      ∃ z, z ∈ X ∧ G.Adj z p.val.1 ∧ G.Adj z p.val.2 := by
  by_cases h0 : codegree G p.val.1 p.val.2 = 0
  · exact Or.inl h0
  by_cases hx : p.val.1 ∈ X
  · exact Or.inr (Or.inl hx)
  by_cases hy : p.val.2 ∈ X
  · exact Or.inr (Or.inr (Or.inl hy))
  obtain ⟨z,hz,hz'⟩ := (codegree_pos_iff G _ _).mp (Nat.pos_of_ne_zero h0)
  have hzx : z ∈ X := by
    by_contra hn
    exact (codegree_zero_iff (isolate G X) _ _).mp hp
      ⟨z,⟨hz,hx,hn⟩,⟨hz',hy,hn⟩⟩
  exact Or.inr (Or.inr (Or.inr ⟨z,hzx,hz.symm,hz'.symm⟩))

lemma pair_endpoint_left_le (X : Finset V) :
    Fintype.card {p : Pair V // p.val.1 ∈ X} ≤ X.card * Fintype.card V := by
  let f : {p : Pair V // p.val.1 ∈ X} → X × V := fun p => (⟨p.val.val.1,p.property⟩,p.val.val.2)
  have hi : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext (congrArg (fun z : X × V => z.1.val) h) (congrArg (fun z : X × V => z.2) h)
  simpa only [Fintype.card_prod,Fintype.card_coe] using Fintype.card_le_of_injective f hi

lemma pair_endpoint_right_le (X : Finset V) :
    Fintype.card {p : Pair V // p.val.2 ∈ X} ≤ X.card * Fintype.card V := by
  let f : {p : Pair V // p.val.2 ∈ X} → X × V := fun p => (⟨p.val.val.2,p.property⟩,p.val.val.1)
  have hi : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext (congrArg (fun z : X × V => z.2) h) (congrArg (fun z : X × V => z.1.val) h)
  simpa only [Fintype.card_prod,Fintype.card_coe] using Fintype.card_le_of_injective f hi

lemma lost_witness_le (X : Finset V) :
    Fintype.card {p : Pair V // ∃ z, z ∈ X ∧ G.Adj z p.val.1 ∧ G.Adj z p.val.2} ≤
      ∑ z ∈ X, G.degree z ^ 2 := by
  let A := {p : Pair V // ∃ z, z ∈ X ∧ G.Adj z p.val.1 ∧ G.Adj z p.val.2}
  let B := Σ z : X, G.neighborSet z.val × G.neighborSet z.val
  let f : A → B := fun p =>
    ⟨⟨Classical.choose p.property,(Classical.choose_spec p.property).1⟩,
      ⟨p.val.val.1,(Classical.choose_spec p.property).2.1⟩,
      ⟨p.val.val.2,(Classical.choose_spec p.property).2.2⟩⟩
  have hi : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : B => (z.2.1.val,z.2.2.val)) h
  have hc : Fintype.card B = ∑ z ∈ X, G.degree z ^ 2 := by
    simp only [B,Fintype.card_sigma,Fintype.card_prod,SimpleGraph.card_neighborSet_eq_degree,
      ← pow_two]
    exact (Finset.sum_subtype X (fun _ => Iff.rfl) (fun z => G.degree z ^ 2)).symm
  exact (Fintype.card_le_of_injective f hi).trans_eq hc

/-- Newly uncovered pairs are charged to an endpoint in X or an original common
neighbor in X. This is valid without any codegree-one hypothesis. -/
theorem isolate_uncovered (X : Finset V) :
    U (isolate G X) ≤ U G + 2*X.card*Fintype.card V + ∑ z ∈ X, G.degree z ^ 2 := by
  rw [U_eq_card]
  have hcov := Fintype.card_subtype_mono _ _ (uncovered_isolate_covered G X)
  have h₀ := Fintype.card_subtype_or (fun p : Pair V => codegree G p.val.1 p.val.2 = 0)
    (fun p : Pair V => p.val.1 ∈ X ∨ p.val.2 ∈ X ∨
      ∃ z, z ∈ X ∧ G.Adj z p.val.1 ∧ G.Adj z p.val.2)
  have h₁ := Fintype.card_subtype_or (fun p : Pair V => p.val.1 ∈ X)
    (fun p : Pair V => p.val.2 ∈ X ∨ ∃ z, z ∈ X ∧ G.Adj z p.val.1 ∧ G.Adj z p.val.2)
  have h₂ := Fintype.card_subtype_or (fun p : Pair V => p.val.2 ∈ X)
    (fun p : Pair V => ∃ z, z ∈ X ∧ G.Adj z p.val.1 ∧ G.Adj z p.val.2)
  have hl := pair_endpoint_left_le (V := V) X
  have hr := pair_endpoint_right_le (V := V) X
  have hw := lost_witness_le G X
  rw [← U_eq_card G] at h₀
  nlinarith

/-- The specific spanning graph used for W. -/
def trimmed (p : Parameters (Fintype.card V)) : SimpleGraph V := isolate G (high G p.q p.τ)

lemma trimmed_le (p : Parameters (Fintype.card V)) : trimmed G p ≤ G := isolate_le G _

lemma trimmed_degree (p : Parameters (Fintype.card V)) (v : V) :
    ((trimmed G p).degree v : ℝ) ≤ (1+p.τ)*p.q := by
  by_cases hv : v ∈ high G p.q p.τ
  · rw [trimmed,isolate_degree_zero G hv,Nat.cast_zero]
    exact mul_nonneg (by linarith [p.tau_nonneg]) p.q_pos.le
  · have h := not_lt.mp ((mem_high G p.q p.τ v).not.mp hv)
    exact le_trans (by exact_mod_cast SimpleGraph.degree_le_of_le (trimmed_le G p)) h

lemma trimmed_degree_order (p : Parameters (Fintype.card V)) (v : V) :
    (trimmed G p).degree v ≤ p.order := by
  exact_mod_cast (trimmed_degree G p v).trans p.order_lower

/-- Complete isolation conclusion from the actual edge-density and raw-Xi
hypotheses. No coverage, moment, or cleaned-chart bounds are assumed. -/
theorem trimmed_bounds (p : Parameters (Fintype.card V))
    (he : (1/2-p.δ)*p.q^3 ≤ (G.edgeFinset.card : ℝ))
    (hXi : (Xi G : ℝ) ≤ p.ρ*p.q^4) :
    ((1-3*p.τ)*p.q^3 ≤ ∑ v : V, ((trimmed G p).degree v : ℝ)) ∧
    ((U (trimmed G p) : ℝ) ≤ 4*p.τ*p.q^4) ∧
    ((Xi (trimmed G p) : ℝ) ≤ p.ρ*p.q^4) ∧
    ((M (trimmed G p) : ℝ) ≤ p.τ^3*p.q^4) ∧
    ((Z (trimmed G p) : ℝ) ≤ 2*p.τ^3*p.q^4) := by
  obtain ⟨hc,hd,hs⟩ := high_tail_bounds G p (variance_le G p he hXi)
  have he' : (∑ v : V, (G.degree v : ℝ)) ≤
      (∑ v : V, ((trimmed G p).degree v : ℝ)) + 2*∑ v ∈ high G p.q p.τ, (G.degree v : ℝ) := by
    exact_mod_cast isolate_degree_sum G (high G p.q p.τ)
  rw [sum_degrees_real] at he'
  have hu : (U (trimmed G p) : ℝ) ≤ (U G : ℝ) +
      2*((high G p.q p.τ).card : ℝ)*(Fintype.card V : ℝ) +
        ∑ z ∈ high G p.q p.τ, (G.degree z : ℝ)^2 := by
    exact_mod_cast isolate_uncovered G (high G p.q p.τ)
  have hXi' : (Xi (trimmed G p) : ℝ) ≤ p.ρ*p.q^4 :=
    (by exact_mod_cast Xi_mono G (trimmed_le G p) : (Xi (trimmed G p) : ℝ) ≤ Xi G).trans hXi
  have hXi'' : (Xi (trimmed G p) : ℝ) ≤ p.τ^3*p.q^4 :=
    hXi'.trans (mul_le_mul_of_nonneg_right p.rho_le (pow_nonneg p.q_pos.le 4))
  refine ⟨?_,?_,hXi',?_,?_⟩
  · have hfactor := mul_le_mul_of_nonneg_right p.cleanup_density_factor (pow_nonneg p.q_pos.le 3)
    nlinarith
  · rw [← p.q_sq] at hu
    have hcard := mul_le_mul_of_nonneg_right hc (show 0 ≤ 2*p.q^2 by positivity)
    have hu₀ := uncovered_le G p he hXi
    have hfactor := mul_le_mul_of_nonneg_right p.cleanup_uncovered_factor (pow_nonneg p.q_pos.le 4)
    nlinarith
  · exact (by exact_mod_cast M_le_Xi (trimmed G p) : (M (trimmed G p) : ℝ) ≤ Xi (trimmed G p)).trans hXi''
  · have hz : (Z (trimmed G p) : ℝ) ≤ 2*(Xi (trimmed G p) : ℝ) := by
      exact_mod_cast Z_le_two_Xi (trimmed G p)
    linarith

end BoundaryCriterionDepFanoWeakPair
