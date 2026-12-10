import Submission.MatchingBound
import Submission.KeyLowerPB
import Submission.NetTransfer

/-! # From compressed key-graph profiles to a uniform probability estimate

The same profile witnesses failure for every target producing those edges
and weights. Thus the term needing a near-critical Chernoff estimate costs
only the number of profiles. Effects with genuinely small probabilities
(e.g. far pairs and overlap-trimming errors) can be charged individually
to the residual event.
-/

namespace Erdos66.StageRisk
open Finset Real ProductBernoulli
variable {V ι : Type*} [DecidableEq V]
noncomputable section

def mass (E : Finset (Finset V)) (p : V → ℝ) := ∑ e ∈ E, coeff p e

def lowEvent (E : Finset (Finset V)) (p : V → ℝ) (η : ℝ) : Set (Finset V) :=
  {x | ∑ e ∈ E, hit e x ≤ (1-η)*mass E p}

/-- The two high-side events below involve only matchings, so shared endpoints
do not worsen their estimates. A separate trim estimate handles nonmatchings. -/
def profileEvent (E : Finset (Finset V)) (p : V → ℝ) (extra : Finset V → ℝ) (η : ℝ) :
    Set (Finset V) := lowEvent E p η ∪
    matchingEvent E id (fun _ => 1) ((1+η)*mass E p) ∪
    matchingEvent E id extra (η*mass E p)

/-- Per-profile deterministic assumptions. Here `extra` is the excess weight
above one of an unordered pair of keys. -/
structure ProfileBound (U : Finset V) (E : Finset (Finset V)) (p : V → ℝ)
    (extra : Finset V → ℝ) (η : ℝ) : Prop where
  supports : ∀ e ∈ E, e ⊆ U
  pairs : ∀ e ∈ E, e.card=2
  neigh : ∀ v ∈ U, neighborMass E p v ≤ 1/2
  rar : ∃ W : ℝ, (∀ e ∈ E, 0 ≤ extra e ∧ extra e ≤ W) ∧
    exp W * (∑ e ∈ E, extra e * coeff p e) ≤ η*mass E p/2

private theorem prob_union_le_add {U : Finset V} {p : V → ℝ} (hp : Legal p)
    (F G : Set (Finset V)) : prob U p (F ∪ G) ≤ prob U p F + prob U p G := by
  let B : Bool → Set (Finset V) := fun i => if i then F else G
  have h := prob_le_net_sum U p hp (F ∪ G) Finset.univ B (by
    rintro x _ (hx|hx)
    · exact ⟨true, mem_univ _, hx⟩
    · exact ⟨false, mem_univ _, hx⟩)
  simpa [B,Fintype.sum_bool] using h

theorem prob_profile_le {U : Finset V} {E : Finset (Finset V)} {p : V → ℝ} {extra : Finset V → ℝ} {η : ℝ} (hη : η ∈ Set.Icc 0 1) (hp : Legal p)
    (h : ProfileBound U E p extra η) (hμ : 0 < mass E p) :
    prob U p (profileEvent E p extra η) ≤ 3 * exp (-(η^2 * mass E p)/8) := by
  have lo := prob_low_simple_graph _ _ hp E h.supports h.pairs h.neigh hη
  change prob U p (lowEvent E p η) ≤ _ at lo
  let μ := mass E p
  have hhi := matching_units_upper (E:=E) hp id h.supports (M:=μ) (s:=η*μ) hμ
    (le_refl _) (mul_nonneg hη.1 hμ.le) (by nlinarith [mul_le_mul_of_nonneg_right hη.2 hμ.le])
  rw [show μ+η*μ=(1+η)*μ by ring] at hhi
  have h1 : -(η*μ)^2/(4*μ) ≤ -(η^2*μ)/8 := by
    apply (div_le_iff₀ (by dsimp [μ]; positivity : (0:ℝ)<4*μ)).2
    nlinarith [sq_nonneg (η*μ)]
  have hi := hhi.trans (exp_le_exp.mpr h1)
  obtain ⟨W,hw,hr⟩ := h.rar
  have hla := matching_rare_upper (E:=E) hp id h.supports extra hw (a:=1) (t:=η*μ)
    zero_le_one (by simpa [μ] using hr)
  have h2 : -(1*(η*μ))/2 ≤ -(η^2*μ)/8 := by
    have : η^2 ≤ η := by nlinarith [mul_nonneg hη.1 (sub_nonneg.mpr hη.2)]
    nlinarith [mul_le_mul_of_nonneg_right this hμ.le, mul_nonneg hη.1 hμ.le]
  have la := hla.trans (exp_le_exp.mpr h2)
  have hu := prob_union_le_add (U:=U) hp (lowEvent E p η ∪ matchingEvent E id (fun _ => 1) ((1+η)*μ))
      (matchingEvent E id extra (η*μ))
  have hv := prob_union_le_add (U:=U) hp (lowEvent E p η) (matchingEvent E id (fun _ => 1) ((1+η)*μ))
  change _ ≤ 3 * exp (-(η^2 * μ)/8)
  change prob U p (lowEvent E p η) ≤ exp (-(η^2*μ)/8) at lo
  exact hu.trans <| by linarith [hv,lo,hi,la]

theorem pass_profile {E : Finset (Finset V)} {p : V → ℝ} {extra : Finset V → ℝ} {η : ℝ}
    {x : Finset V} (hx : x ∉ profileEvent E p extra η) :
    (1-η)*mass E p ≤ ∑ e ∈ E, hit e x ∧
    ∀ F ⊆ E, (∀ e ∈ F, e ⊆ x) → (F : Set (Finset V)).PairwiseDisjoint id →
        ∑ e ∈ F, (1+extra e) ≤ (1+2*η)*mass E p := by
  have hlo : x ∉ lowEvent E p η := fun h => hx (Or.inl (Or.inl h))
  refine ⟨le_of_lt (lt_of_not_ge hlo), ?_⟩
  intro F hF ha hd
  have h1 : ¬ (1+η)*mass E p ≤ ∑ _e ∈ F, (1:ℝ) := fun h =>
    hx (Or.inl (Or.inr ⟨F,hF,ha,hd,h⟩))
  have h2 : ¬ η*mass E p ≤ ∑ e ∈ F, extra e := fun h => hx (Or.inr ⟨F,hF,ha,hd,h⟩)
  rw [Finset.sum_add_distrib]
  linarith [lt_of_not_ge h1, lt_of_not_ge h2]

/-- Both the index of a target's profile and the realization of its count can
be functions of the chosen finite prefix (outer `N`); this theorem concerns
just one finite stage. The matching witness for the upper bracket need not be
measurably chosen. -/
theorem stage_risk {U : Finset V} {p : V → ℝ} (hp : Legal p)
    (N : Finset ℕ) (T : Finset ι) (code : ℕ → ι) (memT : ∀ n ∈ N, code n ∈ T)
    (E : ι → Finset (Finset V)) (extra : ι → Finset V → ℝ)
    (R : ℕ → Finset V → ℝ) (L : ℕ → ℝ) {η L₀ : ℝ} (hη : η ∈ Set.Icc 0 1) (hL₀ : 0<L₀)
    (bound : ∀ i ∈ T, ProfileBound U (E i) p (extra i) η)
    (minMean : ∀ i ∈ T, L₀ ≤ mass (E i) p)
    (lp : ∀ n ∈ N, 0 < L n)
    (cal : ∀ n ∈ N, (1-η)*L n ≤ 2*mass (E (code n)) p ∧ 2*mass (E (code n)) p ≤ (1+η)*L n)
    (resid : Set (Finset V))
    (lo : ∀ x ⊆ U, x ∉ resid → ∀ n ∈ N, 2*(∑ e ∈ E (code n), hit e x) ≤ R n x)
    (hi : ∀ x ⊆ U, x ∉ resid → ∀ n ∈ N, ∃ F ⊆ E (code n), (∀ e ∈ F, e ⊆ x) ∧
          (F : Set (Finset V)).PairwiseDisjoint id ∧ R n x ≤ 2*(∑ e ∈ F, (1+extra (code n) e)) + η * L n) :
    prob U p {x | ∃ n ∈ N, 6*η < |R n x / L n - 1|} ≤
       prob U p resid + T.card * (3 * exp (-(η^2*L₀)/8)) := by
  classical
  let B := fun i => profileEvent (E i) p (extra i) η
  have hbad : ∀ x ⊆ U, (∃ n ∈ N, 6*η < |R n x / L n - 1|) → x ∈ resid ∪ {s | ∃ i ∈ T, s ∈ B i} := by
    intro x hx hex
    by_contra hn
    have hres : x ∉ resid := fun h => hn (Or.inl h)
    obtain ⟨n,hnN,hh⟩ := hex
    have hnot : x ∉ B (code n) := fun h => hn (Or.inr ⟨code n,memT n hnN,h⟩)
    obtain ⟨hlo,hhi⟩ := pass_profile hnot
    obtain ⟨F,hF,ha,hd,hR⟩ := hi x hx hres n hnN
    have hr := lo x hx hres n hnN
    have hL := lp n hnN
    obtain ⟨hcL,hcU⟩ := cal n hnN
    have errL : (1-6*η)*L n ≤ R n x := by
      have he : (1-6*η) ≤ (1-η)*(1-η) := by nlinarith [hη.1,sq_nonneg η]
      nlinarith [mul_le_mul_of_nonneg_right he hL.le,
        mul_le_mul_of_nonneg_left hcL (sub_nonneg.mpr hη.2),hlo]
    have errU : R n x ≤ (1+6*η)*L n := by
      have hb := hhi _ hF ha hd
      have he : (1+2*η)*(1+η) + η ≤ 1+6*η := by
        nlinarith [mul_nonneg hη.1 (sub_nonneg.mpr hη.2)]
      nlinarith [mul_le_mul_of_nonneg_right he hL.le,
         mul_le_mul_of_nonneg_left hcU (by linarith [hη.1] : 0 ≤ 1+2*η)]
    have h1 := (le_div_iff₀ hL).2 errL
    have h2 := (div_le_iff₀ hL).2 errU
    exact not_lt_of_ge (abs_le.mpr ⟨by linarith,by linarith⟩) hh
  have hnet : prob U p {s | ∃ i ∈ T, s ∈ B i} ≤ T.card*(3*exp (-(η^2*L₀)/8)) := by
    calc
      _ ≤ ∑ i ∈ T, prob U p (B i) := prob_finUnion_le _ hp ..
      _ ≤ ∑ _i ∈ T, (3*exp (-(η^2*L₀)/8)) := by
        apply Finset.sum_le_sum
        intro i hi'
        refine (prob_profile_le hη hp (bound i hi') (lt_of_lt_of_le hL₀ (minMean i hi'))).trans ?_
        gcongr <;> exact minMean i hi'
      _ = _ := by simp
  exact (prob_mono hp hbad).trans ((prob_union_le_add hp ..).trans (add_le_add (le_refl _) hnet))

end
end Erdos66.StageRisk
