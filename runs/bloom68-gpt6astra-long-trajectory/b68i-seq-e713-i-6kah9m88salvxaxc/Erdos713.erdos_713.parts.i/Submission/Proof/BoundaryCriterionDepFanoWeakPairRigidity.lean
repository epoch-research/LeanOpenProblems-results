import Submission.Proof.BoundaryCriterionDepFanoWeakPairTheoremW
import Submission.Proof.BoundaryCriterionDepFanoWeakPairDepExtractionComposition

/-! Binary-order rigidity from full W and the checked Latin-repair theorem.
The off-grid conclusion for arbitrary H2-free graphs is an excess alternative,
not an edge upper bound and not ME. -/
noncomputable section
namespace BoundaryCriterionDepFanoWeakPair
open FanoExtraction BinaryPolarity LatinRepair
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

lemma repair_scale_bound {τ : ℝ} (ht : 0 ≤ τ) (hs : 200*τ ≤ 1/490000) :
    0 ≤ 7*Real.sqrt (200*τ) ∧ 7*Real.sqrt (200*τ) ≤ 1/100 ∧
      0 < 1-10*(7*Real.sqrt (200*τ)) := by
  have hr := Real.sqrt_nonneg (200*τ)
  have he := Real.sq_sqrt (show 0 ≤ 200*τ by positivity)
  have hb : Real.sqrt (200*τ) ≤ 1/700 := by nlinarith
  constructor
  · positivity
  constructor <;> nlinarith

/-- Exact binary interval at the constructed integer order m. -/
theorem weak_pair_binary_interval (p : Parameters (Fintype.card V)) (hfree : H2.Free G)
    (he : (1/2-p.δ)*p.q^3 ≤ (G.edgeFinset.card : ℝ))
    (hXi : (Xi G : ℝ) ≤ p.ρ*p.q^4) (hs : 200*p.τ ≤ 1/490000) :
    ∃ k : ℕ, (1-7*Real.sqrt (200*p.τ))*(p.order : ℝ) ≤ ((2^k : ℕ) : ℝ) ∧
      ((2^k : ℕ) : ℝ) ≤ (p.order : ℝ)/(1-10*(7*Real.sqrt (200*p.τ))) := by
  obtain ⟨_,L,_,_,hL⟩ := weak_pair_chart G p hfree he hXi
  exact Optional.exists_power_two_from_combined L p.order_pos hL hs

/-- Theorem W2 with its explicit relative error at sqrt(n), not at a falsely
integral square root. -/
theorem weak_pair_binary_rigidity (p : Parameters (Fintype.card V)) (hfree : H2.Free G)
    (he : (1/2-p.δ)*p.q^3 ≤ (G.edgeFinset.card : ℝ))
    (hXi : (Xi G : ℝ) ≤ p.ρ*p.q^4) (hs : 200*p.τ ≤ 1/490000) :
    ∃ k : ℕ, |p.q-((2^k : ℕ) : ℝ)|/p.q ≤
      (10*(7*Real.sqrt (200*p.τ))+2*p.τ)/(1-10*(7*Real.sqrt (200*p.τ))) := by
  obtain ⟨k,hl,hu⟩ := weak_pair_binary_interval G p hfree he hXi hs
  let a := 7*Real.sqrt (200*p.τ)
  let B := (10*a+2*p.τ)/(1-10*a)
  obtain ⟨ha0,ha,hden⟩ := repair_scale_bound p.tau_nonneg hs
  change 0 ≤ a at ha0
  change a ≤ 1/100 at ha
  change 0 < 1-10*a at hden
  have hlow : (1-a)*p.q ≤ ((2^k : ℕ) : ℝ) :=
    (mul_le_mul_of_nonneg_left p.q_le_order (by linarith)).trans hl
  have hab : a ≤ B := by
    apply (le_div_iff₀ hden).mpr
    nlinarith [p.tau_nonneg,sq_nonneg a]
  have habq := mul_le_mul_of_nonneg_right hab p.q_pos.le
  have hu' : ((2^k : ℕ) : ℝ) ≤ ((1+2*p.τ)*p.q)/(1-10*a) :=
    hu.trans (div_le_div_of_nonneg_right p.order_upper hden.le)
  have hr : ((1+2*p.τ)*p.q)/(1-10*a) = p.q+B*p.q := by
    dsimp only [B]
    field_simp [ne_of_gt hden]
    ring
  rw [hr] at hu'
  refine ⟨k,(div_le_iff₀ p.q_pos).mpr (abs_le.mpr ⟨?_,?_⟩)⟩
  · change -(B*p.q) ≤ p.q-((2^k : ℕ) : ℝ)
    linarith
  · change p.q-((2^k : ℕ) : ℝ) ≤ B*p.q
    nlinarith

/-- Literal-root W2 directly on the original graph. -/
theorem theorem_W2 (hn : 0 < Fintype.card V) {δ ρ : ℝ} (hd : 0 ≤ δ) (hr : 0 ≤ ρ)
    (hfree : H2.Free G)
    (he : (1/2-δ)*(Fintype.card V : ℝ)^(3/2 : ℝ) ≤ (G.edgeFinset.card : ℝ))
    (hXi : (Xi G : ℝ) ≤ ρ*(Fintype.card V : ℝ)^2)
    (hs : 200*errorTau (Fintype.card V) δ ρ ≤ 1/490000) :
    ∃ k : ℕ, |Real.sqrt (Fintype.card V : ℝ)-((2^k : ℕ) : ℝ)|/Real.sqrt (Fintype.card V : ℝ) ≤
      (10*(7*Real.sqrt (200*errorTau (Fintype.card V) δ ρ))+2*errorTau (Fintype.card V) δ ρ)/
        (1-10*(7*Real.sqrt (200*errorTau (Fintype.card V) δ ρ))) := by
  have hs' : errorTau (Fintype.card V) δ ρ ≤ 1/20 := by linarith
  let p := Parameters.ofErrors hn hd hr hs'
  apply weak_pair_binary_rigidity G p hfree ?_ ?_ hs
  · change (1/2-δ)*(Real.sqrt (Fintype.card V : ℝ))^3 ≤ _
    rwa [sqrt_cube_eq_rpow]
  · change (Xi G : ℝ) ≤ ρ*(Real.sqrt (Fintype.card V : ℝ))^4
    rw [show (4 : ℕ) = 2*2 by decide,pow_mul,Real.sq_sqrt (Nat.cast_nonneg _)]
    exact hXi

/-- There is no small-error W competitor when sqrt(n)=3*2^j. -/
theorem off_grid_parameter_obstruction (p : Parameters (Fintype.card V)) (hfree : H2.Free G)
    (he : (1/2-p.δ)*p.q^3 ≤ (G.edgeFinset.card : ℝ))
    (hXi : (Xi G : ℝ) ≤ p.ρ*p.q^4) (j : ℕ) (hq : p.q = ((3*2^j : ℕ) : ℝ)) :
    1/490000 < 200*p.τ := by
  by_contra! hs
  obtain ⟨k,hl,hu⟩ := weak_pair_binary_interval G p hfree he hXi hs
  let a := 7*Real.sqrt (200*p.τ)
  obtain ⟨ha0,ha,hden⟩ := repair_scale_bound p.tau_nonneg hs
  have hm0 : (0 : ℝ) ≤ p.order := Nat.cast_nonneg _
  have hQ0 : (0 : ℝ) ≤ ((2^k : ℕ) : ℝ) := Nat.cast_nonneg _
  have ham := mul_le_mul_of_nonneg_right ha hm0
  have haQ := mul_le_mul_of_nonneg_right ha hQ0
  have ht : p.τ ≤ 1/98000000 := by linarith
  have htq := mul_le_mul_of_nonneg_right ht p.q_pos.le
  have hu' := (le_div_iff₀ hden).mp hu
  have hmlo := p.q_le_order
  have hmhi := p.order_upper
  have hlo : (9/10)*p.q ≤ ((2^k : ℕ) : ℝ) := by nlinarith
  have hhi : ((2^k : ℕ) : ℝ) ≤ (6/5)*p.q := by nlinarith
  rw [hq] at hlo hhi
  exact no_power_two_in_middle j k ⟨hlo,hhi⟩

/-- The explicit positive off-grid constant M_*^(-3), M_*=98,000,000. -/
def offGridConstant : ℝ := (1/98000000)^3
lemma offGridConstant_pos : 0 < offGridConstant := by norm_num [offGridConstant]

lemma off_grid_square (j : ℕ) : (3*2^j : ℕ)^2 = 9*4^j := by
  rw [mul_pow,← pow_mul,Nat.mul_comm j 2,pow_mul]
  norm_num

lemma sqrt_off_grid (j : ℕ) : Real.sqrt ((9*4^j : ℕ) : ℝ) = ((3*2^j : ℕ) : ℝ) := by
  have h : (((3*2^j : ℕ) : ℝ))^2 = ((9*4^j : ℕ) : ℝ) := by exact_mod_cast off_grid_square j
  rw [← h,Real.sqrt_sq (Nat.cast_nonneg _)]

/-- Unrestricted all-host excess alternative: near-boundary H2-free graphs at
off-grid orders must have macroscopic ordered codegree excess. This is NOT an
edge upper bound for arbitrary H2-free graphs. -/
theorem off_grid_excess (j : ℕ) (hn : Fintype.card V = 9*4^j) {δ : ℝ} (hd : 0 ≤ δ)
    (hfree : H2.Free G)
    (he : (1/2-δ)*(Fintype.card V : ℝ)^(3/2 : ℝ) ≤ (G.edgeFinset.card : ℝ)) :
    offGridConstant-4*δ-1/Real.sqrt (Fintype.card V : ℝ) <
      (Xi G : ℝ)/(Fintype.card V : ℝ)^2 := by
  by_contra! hbad
  have hn0 : 0 < Fintype.card V := by rw [hn]; positivity
  have hnR : (0 : ℝ) < Fintype.card V := by exact_mod_cast hn0
  let ρ : ℝ := (Xi G : ℝ)/(Fintype.card V : ℝ)^2
  have hr : 0 ≤ ρ := by dsimp only [ρ]; positivity
  have ht0 := errorTau_nonneg (Fintype.card V) hd hr
  have hcube := errorTau_cube (Fintype.card V) hd hr
  have hcube' : (errorTau (Fintype.card V) δ ρ)^3 ≤ (1/98000000 : ℝ)^3 := by
    dsimp only [offGridConstant] at hbad
    change _ = 4*δ+ρ+1/Real.sqrt (Fintype.card V : ℝ) at hcube
    dsimp only [ρ] at hcube
    linarith
  have ht : errorTau (Fintype.card V) δ ρ ≤ 1/98000000 :=
    (pow_le_pow_iff_left₀ ht0 (by norm_num) (by decide : (3 : ℕ) ≠ 0)).mp hcube'
  have hsmall : errorTau (Fintype.card V) δ ρ ≤ 1/20 := by linarith
  let p := Parameters.ofErrors hn0 hd hr hsmall
  have hX : (Xi G : ℝ) ≤ p.ρ*p.q^4 := by
    change (Xi G : ℝ) ≤ ρ*(Real.sqrt (Fintype.card V : ℝ))^4
    rw [show (4 : ℕ) = 2*2 by decide,pow_mul,Real.sq_sqrt hnR.le]
    dsimp only [ρ]
    rw [div_mul_cancel₀ _ (ne_of_gt (pow_pos hnR 2))]
  have hE : (1/2-p.δ)*p.q^3 ≤ (G.edgeFinset.card : ℝ) := by
    change (1/2-δ)*(Real.sqrt (Fintype.card V : ℝ))^3 ≤ _
    rwa [sqrt_cube_eq_rpow]
  have hq : p.q = ((3*2^j : ℕ) : ℝ) := by
    change Real.sqrt (Fintype.card V : ℝ) = _
    rw [hn,sqrt_off_grid]
  have ho := off_grid_parameter_obstruction G p hfree hE hX j hq
  change 1/490000 < 200*errorTau (Fintype.card V) δ ρ at ho
  linarith

/-- Spanning edit-versus-excess alternative, with no degree or codegree cap.
The cleaned graph J is arbitrary; no existence assertion for a good cleanup is
made. -/
theorem off_grid_edit_excess (j : ℕ) (hn : Fintype.card V = 9*4^j) {δ : ℝ} (hd : 0 ≤ δ)
    (hfree : H2.Free G)
    (he : (1/2-δ)*(Fintype.card V : ℝ)^(3/2 : ℝ) ≤ (G.edgeFinset.card : ℝ))
    (J : SimpleGraph V) (hJG : J ≤ G) :
    offGridConstant-4*δ-1/Real.sqrt (Fintype.card V : ℝ) <
      4*((G.edgeFinset.card-J.edgeFinset.card : ℕ) : ℝ)/(Fintype.card V : ℝ)^(3/2 : ℝ) +
        (Xi J : ℝ)/(Fintype.card V : ℝ)^2 := by
  have hnR : (0 : ℝ) < Fintype.card V := by rw [hn]; positivity
  have hN : 0 < (Fintype.card V : ℝ)^(3/2 : ℝ) := Real.rpow_pos_of_pos hnR _
  let r : ℝ := ((G.edgeFinset.card-J.edgeFinset.card : ℕ) : ℝ)
  let δ' := δ+r/(Fintype.card V : ℝ)^(3/2 : ℝ)
  have hmono : J.edgeFinset.card ≤ G.edgeFinset.card :=
    Finset.card_le_card (SimpleGraph.edgeFinset_mono hJG)
  have hedges : (J.edgeFinset.card : ℝ)+r = (G.edgeFinset.card : ℝ) := by
    dsimp only [r]
    exact_mod_cast Nat.add_sub_of_le hmono
  have hd' : 0 ≤ δ' := by dsimp only [δ',r]; positivity
  have hJfree : H2.Free J := fun h => hfree (h.trans_le hJG)
  have hJedge : (1/2-δ')*(Fintype.card V : ℝ)^(3/2 : ℝ) ≤ (J.edgeFinset.card : ℝ) := by
    dsimp only [δ']
    rw [sub_mul,add_mul,div_mul_cancel₀ _ (ne_of_gt hN)]
    linarith
  have h := off_grid_excess J j hn hd' hJfree hJedge
  dsimp only [δ'] at h
  change _ < 4*r/(Fintype.card V : ℝ)^(3/2 : ℝ)+(Xi J : ℝ)/(Fintype.card V : ℝ)^2
  rw [mul_div_assoc]
  linarith

end BoundaryCriterionDepFanoWeakPair
