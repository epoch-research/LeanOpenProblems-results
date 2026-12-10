import Submission.Route713OS
import Submission.Route713.Rows
import Submission.Route713.SpineSupports
import Submission.Route713.Choose
import Submission.Route713.Scale

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! The uniform single-packing bound, using only the local sheets and their multiplicity. -/

open Finset SimpleGraph Filter
open Erdos713.OneSide
namespace Route713
set_option exponentiation.threshold 2048
set_option maxRecDepth 4096
universe u

/-- Options are indexed by their other spine endpoint. These five finite assertions about
an edge-disjoint packing suffice to bound every repeated physical wedge at its active centers. -/
theorem eventually_repeated_le_options {D C η ε : ℝ} (hD : 0 ≤ D) (hη : 0 < η) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {V : Type u} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj], Fintype.card V = n → F.Free G →
      Rect.RectBound G C → (∀ v, (G.degree v : ℝ) ≤ D * Real.sqrt n) →
      ∀ (U : Finset V) (O : V → Finset V) (B : V → V → Finset V),
        (∀ x ∈ U, η * Real.sqrt n ≤ ((O x).card : ℝ)) →
        (∀ x ∈ U, ∀ o ∈ O x, (B x o).card ≤ 20) →
        (∀ v, Assign.congestion U O B v ≤ 2 * G.degree v) →
        (∀ x ∈ U, ∀ o ∈ O x, ∃ p : Spine G x o 9, p.sheet ⊆ B x o) →
        (repeated G U : ℝ) ≤ ε * (n : ℝ)^2 := by
  have he : 0 < ε/2 := half_pos hε
  filter_upwards [eventually_gt_atTop (0 : ℕ), tendsto_scale_atTop.eventually_ge_atTop 110603,
    tendsto_scale_cast_atTop.eventually_ge_atTop C, eventually_scale_degree_bounds (D:=D) hη,
    tendsto_scale_error.eventually_le_const he,
    eventually_discard_error_le (K:=10) (D:=D) he]
    with n hn hl hc hsc hpow hdisc
  intro V _ _ G _ hV hf hC hd U O B hO hB hcong hsp
  let M := scale n
  have hnM : Fintype.card V ≤ M^1024 := hV.le.trans (card_lt_scale_pow n).le
  have hdM (v : V) : G.degree v ≤ M^513 := by
    exact_mod_cast (hd v).trans hsc.1.le
  have hOM (x) (hx : x ∈ U) : M^509 ≤ (O x).card := by
    exact_mod_cast (hsc.2.trans_le (hO x hx)).le
  have hKM : Rect.RectBound G (M : ℝ) := by
    intro X Y
    exact (hC X Y).trans <| mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc (sq_nonneg _)) (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  change 110603 ≤ M at hl
  obtain ⟨U',f,g,hsub,-,hsel,href,hload,hdel⟩ :=
    exists_clean_pair_selection U O B (M:=M) (by omega) (by omega : 2*20 ≤ M)
      hOM hB (fun v => (hcong v).trans (Nat.mul_le_mul_left 2 (hdM v)))
  have hsupp : Supports G U' (refLabels B f g) (ActualLens G) :=
    supports_actualLens_of_options G hsel fun x hx o ho => hsp x (hsub hx) o ho
  have hsmall : repeated G U' < M^2045 := by
    by_contra! hmass
    have hc0 : DRC.densityCoeff (Fintype.card P) (Fintype.card L) = 110603 := by decide
    obtain ⟨c, h⟩ := skeleton_of_repeated G (M:=M) (b:=3000) (by omega) (by omega) hnM hdM hKM
      href hload hsupp hmass inc (by decide) (by decide) (hc0.trans_le hl)
    exact hf (copy_of_arcs G c h)
  let Δ := ⌊D * Real.sqrt n⌋₊
  have hΔ (v : V) : G.degree v ≤ Δ := Nat.le_floor (hd v)
  have hδ : (Δ : ℝ) ≤ D * Real.sqrt n := Nat.floor_le (mul_nonneg hD (Real.sqrt_nonneg _))
  have hsum := repeated_le_repeated_add_card_mul_sq G hΔ U U'
  have hnat : repeated G U ≤ M ^ 2045 + (U \ U').card * Δ^2 :=
    hsum.trans (Nat.add_le_add_right hsmall.le _)
  have hdis := hdisc (U \ U').card Δ (by exact_mod_cast hdel.trans_eq (by rw [hV])) hδ
  have hn' : 0 < (n : ℝ)^2 := pow_pos (Nat.cast_pos.mpr hn) _
  have p1 := (div_le_iff₀ hn').mp hpow
  have p2 := (div_le_iff₀ hn').mp hdis
  have hreal : (repeated G U : ℝ) ≤ (M : ℝ)^2045 + ((U \ U').card : ℝ) * (Δ : ℝ)^2 := by
    exact_mod_cast hnat
  change (M : ℝ)^2045 ≤ _ at p1
  linarith

end Route713
