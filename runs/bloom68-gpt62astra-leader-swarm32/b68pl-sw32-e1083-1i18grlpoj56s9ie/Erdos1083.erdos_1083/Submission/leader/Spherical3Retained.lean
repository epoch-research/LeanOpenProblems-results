import Submission.Spherical3LineEventual
import Submission.GnomonicSelection

/-! # A single retained cloud for the spherical three-dimensional incidence and motion bounds -/

namespace Erdos1083.Spherical3Retained

open Filter SphericalCoordinates
attribute [local instance low] Classical.propDecidable

/-- A single subset and frame used for the physical points, projected sites and compact-motion
labels. The line constraint counts original labels, not only chart values. -/
structure Prepared (P Q : Finset (E 4)) (R : Frame 3) : Prop where
  subset : Q ⊆ P
  size : P.card ≤ 4*Q.card
  unit : UnitCloud Q
  pos : ∀ q ∈ Q, 0 < R q 0
  plane_cap : ∀ U : Submodule ℝ (E 4), Module.finrank ℝ U ≤ 2 →
    (Q.filter (· ∈ U)).card ≤ P.card.sqrt

variable {P Q : Finset (E 4)} {R : Frame 3}

/-- The same chart is admissible for single sites and for all Witt pairs at once. -/
theorem Prepared.good (h : Prepared P Q R) : Good R Q := GnomonicInputs.good_of_pos h.pos

theorem Prepared.noAntipodes (h : Prepared P Q R) : NoAntipodes Q :=
  GnomonicInputs.noAntipodes_of_pos h.pos

theorem Prepared.injOn (h : Prepared P Q R) : Set.InjOn (site R) (Q : Set (E 4)) :=
  GnomonicInputs.site_injOn_of_pos h.unit h.pos

theorem Prepared.site_card (h : Prepared P Q R) : (Q.image (site R)).card = Q.card := by
  classical
  exact Finset.card_image_of_injOn h.injOn

theorem Prepared.line_cap (h : Prepared P Q R) (a b : V 3) :
    (Q.filter fun p ↦ ∃ t : ℝ, site R p = b + t • a).card ≤ P.card.sqrt :=
  GnomonicLineCap.incidence_le R Q h.good.site h.plane_cap a b

theorem Prepared.site_selectors (h : Prepared P Q R) : Selects (site R) Q (2*distinctDistances Q) :=
  selects_site_metric h.unit h.noAntipodes R h.good.site

/-- The global degree-`8s` selectors on every pair subcloud use the very same positive frame. -/
theorem Prepared.pair_selectors (h : Prepared P Q R) (Z : Finset (E 4 × E 4)) (hZ : Z ⊆ Q ×ˢ Q) :
    Selects (pairPoint R) Z (8*distinctDistances Q) := by
  have hs := h.site_selectors
  simpa only [show 2*(2*distinctDistances Q+2*distinctDistances Q)=8*distinctDistances Q by omega]
    using selects_pair h.unit (fun _ h ↦ h) (fun _ h ↦ h) h.good R R h.good.site h.good.site hs hs Z hZ

theorem Prepared.palette (h : Prepared P Q R) : distinctDistances Q ≤ distinctDistances P := by
  classical
  exact Finset.card_le_card (Finset.image_subset_image (Finset.offDiag_mono h.subset))

theorem select (P : Finset (E 4)) (hp : UnitCloud P)
    (hgap : Spherical3HeavyLines.cutoff * (distinctDistances P+2)^3 < P.card^2) :
    ∃ (Q : Finset (E 4)) (R : Frame 3), Prepared P Q R := by
  classical
  obtain ⟨A,hA,ha,_,hpc⟩ := Spherical3HeavyLines.prune P hp hgap
  obtain ⟨Q,hQ,R,hq,hpos⟩ := GnomonicSelection.exists_positive_half A fun p hp' hh ↦ by
    simpa [hh] using hp p (hA hp')
  refine ⟨Q,R,⟨hQ.trans hA,by omega,fun x hx ↦ hp x (hA (hQ hx)),hpos,fun U hU ↦ ?_⟩⟩
  exact (Finset.card_le_card (Finset.filter_subset_filter _ hQ)).trans (hpc U hU)

/-- A strict gap in a power of the original population transfers to a slightly smaller
strict gap in the population of any constant-factor retained subcloud. -/
theorem eventually_rescale {a b : ℝ} (hab : a < b) (hb : 0 ≤ b) {C : ℕ} (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop, ∀ q : ℕ, n ≤ C*q → (n:ℝ)^a ≤ (q:ℝ)^b := by
  have hh := ((tendsto_rpow_atTop (sub_pos.mpr hab)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop ((C:ℝ)^b)
  filter_upwards [hh,eventually_gt_atTop 0] with n hn hpos q hq
  change (C:ℝ)^b ≤ (n:ℝ)^(b-a) at hn
  have hR : 0 < (n:ℝ) := by exact_mod_cast hpos
  have hc : 0 < (C:ℝ) := by exact_mod_cast hC
  apply le_of_mul_le_mul_left (a := (C:ℝ)^b) _ (Real.rpow_pos_of_pos hc b)
  calc (C:ℝ)^b * (n:ℝ)^a ≤ (n:ℝ)^(b-a) * (n:ℝ)^a := by gcongr
       _ = (n:ℝ)^b := by rw [←Real.rpow_add hR, sub_add_cancel]
       _ ≤ ((C:ℝ)*(q:ℝ))^b := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hq) hb
       _ = (C:ℝ)^b*(q:ℝ)^b := Real.mul_rpow (by positivity) (by positivity)

/-- All elementary metric, chart, clipping, and population margins hold on one retained
subcloud, independently of later degree, curve, pin and rigid-motion choices. -/
theorem eventually_prepared {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ P : Finset (E 4), P.card = n → UnitCloud P →
      (distinctDistances P:ℝ) < (n:ℝ)^((2:ℝ)/3-δ) →
      ∃ (Q : Finset (E 4)) (R : Frame 3), Prepared P Q R ∧
        (distinctDistances Q:ℝ) < (Q.card:ℝ)^((2:ℝ)/3-min (δ/2) (1/3)) ∧
        (distinctDistances Q+1)^3 ≤ Q.card^2 ∧ 256*(distinctDistances Q+1) ≤ Q.card := by
  have he : (2:ℝ)/3-δ < 2/3-min (δ/2) (1/3) := by linarith [min_le_left (δ/2) ((1:ℝ)/3)]
  have hf : 0 ≤ (2:ℝ)/3-min (δ/2) (1/3) := by linarith [min_le_right (δ/2) ((1:ℝ)/3)]
  filter_upwards [Spherical3HeavyLines.eventual_gap Spherical3HeavyLines.cutoff hδ,
    Spherical3HeavyLines.eventual_gap (16*256^3) hδ, eventually_rescale he hf (C:=4) (by decide)]
    with n hn hn' hs P hcard hunit hgap
  subst n
  obtain ⟨Q,R,hQ⟩ := select P hunit (hn _ hgap)
  refine ⟨Q,R,hQ, lt_of_le_of_lt (by exact_mod_cast hQ.palette) (hgap.trans_le (hs _ hQ.size)), ?_⟩
  have hlarge := hn' _ hgap
  have he₁ := Nat.pow_le_pow_left hQ.size 2
  have hcount : (256*(distinctDistances Q+1))^3 ≤ Q.card^2 := by
    have hmul := calc (256*(distinctDistances Q+1))^3 *16 ≤ 16*256^3 * (distinctDistances P+2)^3 := by
                          rw [mul_pow]; have : distinctDistances Q + 1 ≤ distinctDistances P + 2 := by have := hQ.palette; omega
                          calc 256^3*(distinctDistances Q+1)^3*16 = 16*256^3*(distinctDistances Q+1)^3 := by ring
                               _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left this 3)
                      _ ≤ (4*Q.card)^2 := hlarge.le.trans he₁
    nlinarith
  have hq : (distinctDistances Q+1)^3 ≤ Q.card^2 :=
    (Nat.pow_le_pow_left (show distinctDistances Q+1 ≤ 256*(distinctDistances Q+1) by omega) 3).trans hcount
  have h3 : 256*(distinctDistances Q+1) ≤ Q.card := by
    by_contra! hc
    have hlt := Nat.pow_lt_pow_left hc (show 3 ≠ 0 by decide)
    have hpos : 0 < Q.card := by
      by_contra! hneg; rw [Nat.eq_zero_of_le_zero hneg] at hcount
      exact (not_le_of_gt (by positivity : 0 < (256*(distinctDistances Q+1))^3)) hcount
    exact (not_lt_of_ge (hcount.trans (Nat.pow_le_pow_right hpos (by decide : 2 ≤ 3)))) hlt
  exact ⟨hq,h3⟩

end Erdos1083.Spherical3Retained
