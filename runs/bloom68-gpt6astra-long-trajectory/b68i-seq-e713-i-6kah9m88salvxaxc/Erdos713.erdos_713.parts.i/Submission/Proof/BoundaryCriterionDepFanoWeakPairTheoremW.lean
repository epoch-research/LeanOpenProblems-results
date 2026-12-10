import Submission.Proof.BoundaryCriterionDepFanoWeakPairHoleDeficit

/-!
# Full finite Theorem W

This is an ordinary-graph theorem from edge density and raw ordered Xi. The
actual isolated graph, good frame, filtered cells, padding, hole charges and
all 34 ordinary collision bounds are proved upstream. No cleanup assertion ME
is used or concluded, and this is not the original singleton conjecture.
-/
noncomputable section
namespace BoundaryCriterionDepFanoWeakPair
open FanoExtraction BinaryPolarity LatinRepair
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

lemma collisionBudget_at_order (p : Parameters (Fintype.card V)) (J : SimpleGraph V) :
    (collisionBudget J p.order : ℝ) ≤ 3*p.q^7 := by
  have hm := p.order_le_eleven_tenths
  have hq := p.q_pos.le
  have hb : 0 ≤ (4/5)*p.q-32 := by linarith [p.q_large]
  have h₁ := mul_nonneg hb (pow_nonneg hq 6)
  have h₂ := mul_le_mul_of_nonneg_left hm (show 0 ≤ 2*p.q^6 by positivity)
  unfold collisionBudget
  push_cast
  rw [← p.q_sq]
  nlinarith

/-- Substitution of the proved counts into the existing finite extraction error.
This bound is independent of H2-freeness; H2 enters only in the collision-to-Latin
interface, where ordinary projection collisions have already been counted. -/
theorem trimmed_frameError (p : Parameters (Fintype.card V))
    (he : (1/2-p.δ)*p.q^3 ≤ (G.edgeFinset.card : ℝ))
    (hXi : (Xi G : ℝ) ≤ p.ρ*p.q^4) :
    frameError (trimmed G p) p.order p.order ≤ 200*p.τ := by
  let J := trimmed G p
  have hH := trimmed_holeDeficit G p he hXi
  have hT := trimmed_frame_lower G p he hXi
  have hC := collisionBudget_at_order p J
  have hm := p.order_le_eleven_tenths
  have hm' := p.q_le_order
  have hq := p.q_pos.le
  have ht := p.tau_nonneg
  have hH0 : (0 : ℝ) ≤ holeDeficit J p.order := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ p.order := Nat.cast_nonneg _
  have hmul := mul_le_mul hm hH hH0 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 11/10) hq)
  have hnum₀ : ((3*p.order*holeDeficit J p.order+collisionBudget J p.order : ℕ) : ℝ) ≤
      (429/5)*p.τ*p.q^8+3*p.q^7 := by
    push_cast
    nlinarith
  have hqinv : 1 ≤ p.τ^3*p.q := (div_le_iff₀ p.q_pos).mp p.inv_q_le
  have hq7 : p.q^7 ≤ p.τ^3*p.q^8 := by
    have h := mul_le_mul_of_nonneg_right hqinv (pow_nonneg hq 7)
    nlinarith
  have hfactor : (429/5)*p.τ+3*p.τ^3 ≤ 100*p.τ := by
    nlinarith [p.two_cube_le_tau]
  have hf := mul_le_mul_of_nonneg_right hfactor (pow_nonneg hq 8)
  have hnum : ((3*p.order*holeDeficit J p.order+collisionBudget J p.order : ℕ) : ℝ) ≤
      100*p.τ*p.q^8 := by nlinarith
  have hmpow := pow_le_pow_left₀ hq hm' 3
  have hdenprod := mul_le_mul hT hmpow (pow_nonneg hq 3)
    (show (0 : ℝ) ≤ frameCount J from Nat.cast_nonneg _)
  have hden : p.q^8/2 ≤ (frameCount J : ℝ)*(p.order : ℝ)^3 := by nlinarith
  have hden' := mul_le_mul_of_nonneg_left hden (show 0 ≤ 200*p.τ by positivity)
  have hpT : (0 : ℝ) < frameCount J := by exact_mod_cast trimmed_frame_pos G p he hXi
  have hpm : (0 : ℝ) < p.order := by exact_mod_cast p.order_pos
  unfold frameError
  apply (div_le_iff₀ (mul_pos hpT (pow_pos hpm 3))).mpr
  change ((3*p.order*holeDeficit J p.order+collisionBudget J p.order : ℕ) : ℝ) ≤ _
  nlinarith

/-- Strong fixed-order W: the witness is exactly a labelled actual graph frame,
not an assumed chart or an abstract approximately Latin object. -/
theorem weak_pair_chart (p : Parameters (Fintype.card V)) (hfree : H2.Free G)
    (he : (1/2-p.δ)*p.q^3 ≤ (G.edgeFinset.card : ℝ))
    (hXi : (Xi G : ℝ) ≤ p.ρ*p.q^4) :
    ∃ F : Frame (trimmed G p), ∃ L : OptionPartialLatin (Fin p.order) (Fin p.order) (Fin p.order),
      L = (F.labelsOfDegree (trimmed_degree_order G p)).table ∧
      L.H = p.order^2-F.definedCells ∧
      (L.H : ℝ)/(p.order : ℝ)^2 + (Optional.allBadCount L : ℝ)/(p.order : ℝ)^3 ≤ 200*p.τ := by
  have hJ : H2.Free (trimmed G p) := isolate_free G H2 _ hfree
  have hT := trimmed_frame_pos G p he hXi
  obtain ⟨F,L,hL,hH,hw⟩ := finite_extraction (trimmed G p) (trimmed_degree_order G p) le_rfl hJ hT
  refine ⟨F,L,hL,hH,?_⟩
  exact (normalized_weight (trimmed G p) p.order_pos hT hw).trans (trimmed_frameError G p he hXi)

/-- Full W with numerical data specified by the exact square/cube equations. -/
theorem weak_pair_latin (p : Parameters (Fintype.card V)) (hfree : H2.Free G)
    (he : (1/2-p.δ)*p.q^3 ≤ (G.edgeFinset.card : ℝ))
    (hXi : (Xi G : ℝ) ≤ p.ρ*p.q^4) :
    ∃ m : ℕ, 0 < m ∧ p.q ≤ (m : ℝ) ∧ (m : ℝ) ≤ (1+2*p.τ)*p.q ∧
      ∃ L : OptionPartialLatin (Fin m) (Fin m) (Fin m),
        (L.H : ℝ)/(m : ℝ)^2 + (Optional.allBadCount L : ℝ)/(m : ℝ)^3 ≤ 200*p.τ := by
  obtain ⟨_,L,_,_,hL⟩ := weak_pair_chart G p hfree he hXi
  exact ⟨p.order,p.order_pos,p.q_le_order,p.order_upper,L,hL⟩

/-- The literal nonnegative real cube root appearing in the handwritten W. -/
def errorTau (n : ℕ) (δ ρ : ℝ) : ℝ :=
  (4*δ+ρ+1/Real.sqrt (n : ℝ)) ^ (1/3 : ℝ)

lemma errorTau_nonneg (n : ℕ) {δ ρ : ℝ} (hd : 0 ≤ δ) (hr : 0 ≤ ρ) :
    0 ≤ errorTau n δ ρ := by
  unfold errorTau
  exact Real.rpow_nonneg (by positivity) _

lemma errorTau_cube (n : ℕ) {δ ρ : ℝ} (hd : 0 ≤ δ) (hr : 0 ≤ ρ) :
    (errorTau n δ ρ)^3 = 4*δ+ρ+1/Real.sqrt (n : ℝ) := by
  unfold errorTau
  have hbase : 0 ≤ 4*δ+ρ+1/Real.sqrt (n : ℝ) := by positivity
  simpa only [Nat.cast_ofNat,one_div] using
    (Real.rpow_inv_natCast_pow hbase (by decide : (3 : ℕ) ≠ 0))

def Parameters.ofErrors {n : ℕ} (hn : 0 < n) {δ ρ : ℝ} (hd : 0 ≤ δ) (hr : 0 ≤ ρ)
    (hs : errorTau n δ ρ ≤ 1/20) : Parameters n where
  q := Real.sqrt (n : ℝ)
  τ := errorTau n δ ρ
  δ := δ
  ρ := ρ
  q_pos := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  q_sq := Real.sq_sqrt (Nat.cast_nonneg _)
  tau_nonneg := errorTau_nonneg n hd hr
  delta_nonneg := hd
  rho_nonneg := hr
  cube := errorTau_cube n hd hr
  small := hs

lemma sqrt_cube_eq_rpow (n : ℕ) : (Real.sqrt (n : ℝ))^3 = (n : ℝ)^(3/2 : ℝ) := by
  rw [Real.sqrt_eq_rpow,← Real.rpow_mul_natCast (Nat.cast_nonneg n)]
  norm_num

/-- Theorem W, with the literal square root, cube root and n^(3/2) edge
normalization. All hypotheses concern the original ordinary graph. -/
theorem theorem_W (hn : 0 < Fintype.card V) {δ ρ : ℝ} (hd : 0 ≤ δ) (hr : 0 ≤ ρ)
    (hfree : H2.Free G)
    (he : (1/2-δ)*(Fintype.card V : ℝ)^(3/2 : ℝ) ≤ (G.edgeFinset.card : ℝ))
    (hXi : (Xi G : ℝ) ≤ ρ*(Fintype.card V : ℝ)^2)
    (hs : errorTau (Fintype.card V) δ ρ ≤ 1/20) :
    ∃ m : ℕ, 0 < m ∧ Real.sqrt (Fintype.card V : ℝ) ≤ (m : ℝ) ∧
      (m : ℝ) ≤ (1+2*errorTau (Fintype.card V) δ ρ)*Real.sqrt (Fintype.card V : ℝ) ∧
      ∃ L : OptionPartialLatin (Fin m) (Fin m) (Fin m),
        (L.H : ℝ)/(m : ℝ)^2 + (Optional.allBadCount L : ℝ)/(m : ℝ)^3 ≤
          200*errorTau (Fintype.card V) δ ρ := by
  let p := Parameters.ofErrors hn hd hr hs
  apply weak_pair_latin G p hfree
  · change (1/2-δ)*(Real.sqrt (Fintype.card V : ℝ))^3 ≤ _
    rwa [sqrt_cube_eq_rpow]
  · change (Xi G : ℝ) ≤ ρ*(Real.sqrt (Fintype.card V : ℝ))^4
    have hq := Real.sq_sqrt (Nat.cast_nonneg (Fintype.card V) : (0 : ℝ) ≤ Fintype.card V)
    rw [show (4 : ℕ) = 2*2 by decide,pow_mul,hq]
    exact hXi

/-- The same W statement also covers the empty host (with the empty Latin
square of order zero). The positive-host theorem additionally gives m>0. -/
theorem theorem_W_all_orders {δ ρ : ℝ} (hd : 0 ≤ δ) (hr : 0 ≤ ρ)
    (hfree : H2.Free G)
    (he : (1/2-δ)*(Fintype.card V : ℝ)^(3/2 : ℝ) ≤ (G.edgeFinset.card : ℝ))
    (hXi : (Xi G : ℝ) ≤ ρ*(Fintype.card V : ℝ)^2)
    (hs : errorTau (Fintype.card V) δ ρ ≤ 1/20) :
    ∃ m : ℕ, Real.sqrt (Fintype.card V : ℝ) ≤ (m : ℝ) ∧
      (m : ℝ) ≤ (1+2*errorTau (Fintype.card V) δ ρ)*Real.sqrt (Fintype.card V : ℝ) ∧
      ∃ L : OptionPartialLatin (Fin m) (Fin m) (Fin m),
        (L.H : ℝ)/(m : ℝ)^2 + (Optional.allBadCount L : ℝ)/(m : ℝ)^3 ≤
          200*errorTau (Fintype.card V) δ ρ := by
  by_cases hn : 0 < Fintype.card V
  · obtain ⟨m,_,hlo,hhi,L,hL⟩ := theorem_W G hn hd hr hfree he hXi hs
    exact ⟨m,hlo,hhi,L,hL⟩
  · have hn0 : Fintype.card V = 0 := by omega
    let L : OptionPartialLatin (Fin 0) (Fin 0) (Fin 0) :=
      ⟨fun _ _ => none,fun r => Fin.elim0 r,fun r => Fin.elim0 r⟩
    refine ⟨0,?_,?_,L,?_⟩
    · simp [hn0]
    · simp [hn0]
    · simp only [Nat.cast_zero,zero_pow (by decide : (2 : ℕ) ≠ 0),
        zero_pow (by decide : (3 : ℕ) ≠ 0),div_zero,zero_add]
      exact mul_nonneg (by norm_num) (errorTau_nonneg _ hd hr)

end BoundaryCriterionDepFanoWeakPair
