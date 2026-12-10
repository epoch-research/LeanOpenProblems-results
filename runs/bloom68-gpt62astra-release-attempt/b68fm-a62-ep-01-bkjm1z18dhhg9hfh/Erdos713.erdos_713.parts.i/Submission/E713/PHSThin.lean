import Submission.E713.PHSBudget
import Submission.E713.PHSPower

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Eventual exact attainment of each strictly subpeak edge budget by a thin
prism-free graph, on the original vertex set at every sufficiently large order. -/

noncomputable section
open Finset SimpleGraph Filter Topology
open scoped Classical
namespace Erdos713Partial.Prism.PHS

abbrev peak : ℝ := Real.sqrt 3 / 2
lemma peak_pos : 0 < peak := by unfold peak; positivity

lemma prism_ne_bot : J ≠ ⊥ := ne_bot_iff_exists_adj.mpr
  ⟨.inl (p0 (false,0)), .inr ((false,0),false), Or.inl rfl⟩

private lemma extremizer (n : ℕ) : ∃ G : SimpleGraph (Fin n),
    J.Free G ∧ G.edgeFinset.card = E J n := by
  obtain ⟨G, _, hG⟩ := exists_isExtremal_free (V := Fin n) prism_ne_bot
  refine ⟨G, hG.prop, ?_⟩
  convert! (card_edgeFinset_of_isExtremal_free hG).trans
    (congrArg (E J) (Fintype.card_fin n))

/-- For fixed `L`, the finite degree budget is `O_L(sqrt n)`. -/
private lemma degree_budget (t : ℝ) (L : ℕ) : ∀ᶠ n : ℕ in atTop,
    ∀ {T D : ℕ}, (T:ℝ) ≤ t*(n:ℝ)^(3/2:ℝ) → n*D ≤ 2*T*L+n →
      (D:ℝ) ≤ (n:ℝ)^(1/2+1/100:ℝ) := by
  have grow : Tendsto (fun n : ℕ ↦ (n:ℝ)^(1/100:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/100)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (1:ℕ), grow.eventually (eventually_ge_atTop (2*t*L+1))]
    with n hn hg
  intro T D hT hD
  have one : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have pos : 0 < (n:ℝ) := by linarith
  have hn' : (n:ℝ) ≤ (n:ℝ)^(3/2:ℝ) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le one (by norm_num : (1:ℝ) ≤ 3/2)
  apply le_of_mul_le_mul_left (a := (n:ℝ)) _ pos
  calc
    (n:ℝ)*D ≤ 2*(T:ℝ)*L+n := by exact_mod_cast hD
    _ ≤ 2*(t*(n:ℝ)^(3/2:ℝ))*L + (n:ℝ)^(3/2:ℝ) := by gcongr
    _ = (2*t*L+1)*(n:ℝ)^(3/2:ℝ) := by ring
    _ ≤ (n:ℝ)^(1/100:ℝ)*(n:ℝ)^(3/2:ℝ) := mul_le_mul_of_nonneg_right hg (by positivity)
    _ = _ := by
      rw [← Real.rpow_add pos, show (1/100+3/2:ℝ) = 1+(1/2+1/100) by norm_num,
        Real.rpow_add pos, Real.rpow_one]

/-- The strict slack between `t` and the peak pays for all edges at saturated
vertices. Hence the maximal budgeted graph actually attains the integer target. -/
theorem exact_subpeak (hc : FullClaim) {t : ℝ} (ht : 0 < t) (htp : t < peak) :
    ∀ᶠ n : ℕ in atTop, ∃ H : SimpleGraph (Fin n), J.Free H ∧
      (Dmax H : ℝ) ≤ (n:ℝ)^(1/2+1/100:ℝ) ∧
      H.edgeFinset.card = ⌊t*(n:ℝ)^(3/2:ℝ)⌋₊ := by
  obtain ⟨u,htu,hup⟩ := exists_between htp
  have hu := ht.trans htu
  let η := 1-t/u
  have hη : 0 < η := sub_pos.mpr ((div_lt_one hu).mpr htu)
  have factor : 1-η = t/u := by dsimp only [η]; ring
  have hfac : 0 < 1-η := by rw [factor]; positivity
  obtain ⟨L,hL,hblocks⟩ := small_orders hc hη
  filter_upwards [hblocks, degree_budget t L, fullClaim_prism_eventual hc hup,
    eventually_gt_atTop (0:ℕ)] with n blocks deg lower hn
  obtain ⟨B,bound,cost⟩ := blocks
  obtain ⟨G,free,hedges⟩ := extremizer n
  let T := ⌊t*(n:ℝ)^(3/2:ℝ)⌋₊
  have hT : (T:ℝ) ≤ t*(n:ℝ)^(3/2:ℝ) := Nat.floor_le (by positivity)
  obtain ⟨H,hHG,hD,h,hHT⟩ := budget hn hL G free T bound
  refine ⟨H, fun h ↦ free (h.trans (IsContained.of_le hHG)), deg hT hD, ?_⟩
  rcases h with h | h
  · exact h
  · rw [hedges] at h
    have hlow := (lt_div_iff₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) (3/2:ℝ))).mp lower
    have room : t*(n:ℝ)^(3/2:ℝ) < (1-η)*(E J n : ℝ) := calc
      _ = (1-η)*(u*(n:ℝ)^(3/2:ℝ)) := by rw [factor]; field_simp
      _ < _ := mul_lt_mul_of_pos_left hlow hfac
    apply hHT.antisymm
    exact_mod_cast (show (T:ℝ) ≤ H.edgeFinset.card by linarith only [h, cost, room, hT])

end Erdos713Partial.Prism.PHS
