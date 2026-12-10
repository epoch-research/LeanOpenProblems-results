import Submission.Proof.F160BridgeInterfaces
import Submission.Proof.OffgridFinite
import Submission.Proof.BoundaryCriterionAnalytic

/-! Conditional F160 off-order gap from the explicit shared NearCriticalModels
hypothesis. The finite obstruction is F160's own Q80/H2+65-forest theorem,
with correction 321. No old-source pruning or freeness is used. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option Elab.async false
noncomputable section
namespace F160.Tail
open Finite713 SimpleGraph Filter BoundaryCriterionDepFanoWeakPair
open scoped Classical Topology

/-- Original physical host order, including all isolates. -/
def offOrder (j : ℕ) : ℕ := 27 * 4^j
/-- Original full-three base order, including all padded isolates. -/
def offBaseOrder (j : ℕ) : ℕ := 9 * 4^j

lemma offOrder_eq (j : ℕ) : offOrder j = 3 * offBaseOrder j := by
  unfold offOrder offBaseOrder
  ring

lemma offOrder_div_three (j : ℕ) : offOrder j / 3 = offBaseOrder j := by
  rw [offOrder_eq]
  omega

lemma offOrder_dvd (j : ℕ) : 3 ∣ offOrder j := ⟨offBaseOrder j, offOrder_eq j⟩

lemma offBaseOrder_pos (j : ℕ) : 0 < offBaseOrder j := by
  unfold offBaseOrder
  positivity

lemma offOrder_pos (j : ℕ) : 0 < offOrder j := by
  unfold offOrder
  positivity

lemma offBaseOrder_tendsto : Tendsto offBaseOrder atTop atTop := by
  apply tendsto_atTop_mono (f := fun j : ℕ => j) _ tendsto_id
  intro j
  have h1 := (Nat.lt_two_pow_self (n := j)).le
  have h2 := Nat.pow_le_pow_left (by decide : 2 ≤ 4) j
  unfold offBaseOrder
  omega

lemma offOrder_tendsto : Tendsto offOrder atTop atTop := by
  apply tendsto_atTop_mono (f := offBaseOrder) _ offBaseOrder_tendsto
  intro j
  rw [offOrder_eq]
  omega

lemma sqrt_offBaseOrder_tendsto :
    Tendsto (fun j => Real.sqrt (offBaseOrder j : ℝ)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp offBaseOrder_tendsto)

/-- The complete F160-specific pruning correction tends to zero. -/
lemma pruning_error_tendsto :
    Tendsto (fun j => 321 / Real.sqrt (offBaseOrder j : ℝ)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop sqrt_offBaseOrder_tendsto

lemma three_halves_triple (m : ℕ) :
    ((3*m : ℕ) : ℝ)^(3/2 : ℝ) = 3 * Real.sqrt 3 * (m : ℝ)^(3/2 : ℝ) := by
  have hn (n : ℕ) : (n : ℝ)^(3/2 : ℝ) = (n : ℝ) * Real.sqrt (n : ℝ) := by
    rw [show (3/2 : ℝ) = 1 + (1/2 : ℝ) by norm_num,
      Real.rpow_add_of_nonneg (Nat.cast_nonneg n) (by norm_num) (by norm_num),
      Real.rpow_one, ← Real.sqrt_eq_rpow]
  rw [hn, hn, Nat.cast_mul, Nat.cast_ofNat,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
  ring

/-- Exact density conversion using BOTH the vertex factor three and edge
factor nine. This identity has no positive-order assumption. -/
lemma density_rescale_identity (m : ℕ) (δ η : ℝ) :
    9 * ((1/2 - (δ+η)/Real.sqrt 3) * (m : ℝ)^(3/2 : ℝ)) +
        η * ((3*m : ℕ) : ℝ)^(3/2 : ℝ) =
      (Real.sqrt 3 / 2 - δ) * ((3*m : ℕ) : ℝ)^(3/2 : ℝ) := by
  have hs : 0 < Real.sqrt (3 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hsq : (Real.sqrt (3 : ℝ))^2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3 : (Real.sqrt (3 : ℝ))^3 = 3 * Real.sqrt 3 := by
    calc
      _ = (Real.sqrt (3 : ℝ))^2 * Real.sqrt 3 := by ring
      _ = _ := by rw [hsq]
  rw [three_halves_triple]
  field_simp
  ring_nf
  simp only [hsq, hs3]
  ring

variable {V W : Type*} [Fintype V] [Fintype W]

/-- Graph-level normalized loss transport for an actual spanning full model. -/
theorem model_base_density {G : SimpleGraph W} {Z : SimpleGraph V}
    (M : SpanningThreeModel G Z) {δ η : ℝ}
    (hdense : (Real.sqrt 3 / 2 - δ) * (Fintype.card W : ℝ)^(3/2 : ℝ) ≤
      (G.edgeFinset.card : ℝ))
    (hloss : (G.edgeFinset.card : ℝ) ≤ (M.graph.edgeFinset.card : ℝ) +
      η * (Fintype.card W : ℝ)^(3/2 : ℝ)) :
    (1/2 - (δ+η)/Real.sqrt 3) * (Fintype.card V : ℝ)^(3/2 : ℝ) ≤
      (Z.edgeFinset.card : ℝ) := by
  have hpay : (G.edgeFinset.card : ℝ) ≤ 9 * (Z.edgeFinset.card : ℝ) +
      η * (Fintype.card W : ℝ)^(3/2 : ℝ) := by
    simpa only [M.edgecard, Nat.cast_mul, Nat.cast_ofNat] using hloss
  have hid := density_rescale_identity (Fintype.card V) δ η
  rw [← M.host_card] at hid
  linarith

/-- Finite F160 graph-level obstruction, with all freeness transported through
M.iso and M.le_host. No C4-free premise occurs. -/
theorem model_obstruction {G : SimpleGraph W} {Z : SimpleGraph V}
    (M : SpanningThreeModel G Z) (j : ℕ) (hm : Fintype.card V = 9*4^j)
    (hfree : F160.graph.Free G) {δ η ρ : ℝ} (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    (hdense : (Real.sqrt 3 / 2 - δ) * (Fintype.card W : ℝ)^(3/2 : ℝ) ≤
      (G.edgeFinset.card : ℝ))
    (hloss : (G.edgeFinset.card : ℝ) ≤ (M.graph.edgeFinset.card : ℝ) +
      η * (Fintype.card W : ℝ)^(3/2 : ℝ))
    (hXi : (Xi Z : ℝ) ≤ ρ * (Fintype.card V : ℝ)^2) :
    offGridConstant < (4 / Real.sqrt 3) * (δ+η) + ρ +
      321 / Real.sqrt (Fintype.card V : ℝ) := by
  have hb := model_base_density M hdense hloss
  have hd : 0 ≤ (δ+η)/Real.sqrt 3 := by positivity
  have ho := ModelAudit.offgrid_full_model_obstruction Z j hm hd
    (M.free_blowup F160.graph hfree) hb hXi
  convert ho using 1; ring

/-- The literal source is nonempty; edge-finset instance choices are immaterial. -/
lemma source_ne_bot : F160.graph ≠ ⊥ := by
  have hc : 0 < Nat.card F160.graph.edgeSet := by
    simpa only [edgeFinset_card, ← Nat.card_eq_fintype_card] using
      (show 0 < F160.graph.edgeFinset.card by rw [F160.source_edgecard]; decide)
  have hc' : 0 < F160.graph.edgeFinset.card := by
    simpa only [edgeFinset_card, ← Nat.card_eq_fintype_card] using hc
  exact SimpleGraph.edgeFinset_nonempty.mp (Finset.card_pos.mp hc')

/-- Actual attainment of Mathlib's extremalNumber on Fin n, not a surrogate. -/
theorem extremal_attained (n : ℕ) :
    ∃ G : SimpleGraph (Fin n), F160.graph.Free G ∧
      G.edgeFinset.card = extremalNumber n F160.graph := by
  obtain ⟨G, _, hG⟩ := exists_isExtremal_free (V := Fin n) source_ne_bot
  obtain ⟨hf, he⟩ := isExtremal_free_iff.mp hG
  refine ⟨G, hf, ?_⟩
  rw [Fintype.card_fin] at he
  convert! he using 1
  congr!

/-- Honest conditional graph-level gap. First choose η=c*/64, obtain δ₀,N
from the shared hypothesis, then shrink δ=min δ₀ η; no δ(η) budget is assumed. -/
theorem graph_off_order_gap (hmodels : F160Bridge.NearCriticalModels) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j : ℕ in atTop,
      ∀ G : SimpleGraph (Fin (offOrder j)), F160.graph.Free G →
        (G.edgeFinset.card : ℝ) <
          (Real.sqrt 3 / 2 - δ) * (offOrder j : ℝ)^(3/2 : ℝ) := by
  let η : ℝ := offGridConstant / 64
  have hη : 0 < η := div_pos offGridConstant_pos (by norm_num)
  obtain ⟨δ₀, hδ₀, N, _, hm⟩ := hmodels η hη
  let δ : ℝ := min δ₀ η
  have hδ : 0 < δ := lt_min hδ₀ hη
  have hδold : δ ≤ δ₀ := min_le_left _ _
  have hδsmall : δ ≤ offGridConstant/64 := min_le_right _ _
  refine ⟨δ, hδ, ?_⟩
  have hN := offOrder_tendsto.eventually (eventually_ge_atTop N)
  have hS := sqrt_offBaseOrder_tendsto.eventually
    (eventually_ge_atTop (642/offGridConstant))
  filter_upwards [hN, hS] with j hj hs
  intro G hfree
  by_contra! hdense
  have hdense₀ : (Real.sqrt 3 / 2 - δ₀) * (offOrder j : ℝ)^(3/2 : ℝ) ≤
      (G.edgeFinset.card : ℝ) :=
    (mul_le_mul_of_nonneg_right (sub_le_sub_left hδold _)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans hdense
  obtain ⟨Z, M, hloss, hXi⟩ := hm (offOrder j) hj (offOrder_dvd j) G hfree hdense₀
  have hb : Fintype.card (Fin (offOrder j / 3)) = 9*4^j := by
    rw [Fintype.card_fin, offOrder_div_three]
    rfl
  have ho := model_obstruction M j hb hfree hδ.le hη.le
    (by simpa only [Fintype.card_fin] using hdense)
    (by simpa only [Fintype.card_fin] using hloss)
    (by simpa only [Fintype.card_fin] using hXi)
  have hsqrt : (1:ℝ) ≤ Real.sqrt 3 := by
    exact (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hbudget := ModelAudit.final_budget offGridConstant_pos hsqrt hδ.le hδsmall hs
  have hstrict := ModelAudit.final_budget_strict offGridConstant_pos
  rw [Fintype.card_fin, offOrder_div_three] at ho
  exact (not_lt_of_ge (hbudget.trans hstrict.le)) ho

/-- Conditional eventual STRICT off-order gap for the attained extremal number. -/
theorem off_order_strict_gap (hmodels : F160Bridge.NearCriticalModels) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j : ℕ in atTop,
      (extremalNumber (offOrder j) F160.graph : ℝ) <
        (Real.sqrt 3 / 2 - δ) * (offOrder j : ℝ)^(3/2 : ℝ) := by
  obtain ⟨δ, hδ, hg⟩ := graph_off_order_gap hmodels
  refine ⟨δ, hδ, hg.mono ?_⟩
  intro j hj
  obtain ⟨G, hfree, he⟩ := extremal_attained (offOrder j)
  simpa only [he] using hj G hfree

end F160.Tail
