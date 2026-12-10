import Submission.E773.GramLift3
import Submission.E773.ModelPhase31
import Submission.E773.GridGate31
import Submission.E773.GramMinor
import Submission.E773.Ensemble

/-!
# Incoherent terms of the common-grid Gram model

The support of each summand includes both the atom-specific coprimality test and
its two rotated window tests. Restrict the sum to the joint support *before*
using horizontal periodicity: the rational phases are periodic, the windows
need not be. No row, rotation, major-arc, or interval-inverse law is an input to
the selected-model bounds at the end of this file.
-/

namespace E773.ModelMinor3
noncomputable section
open GramElim GramLift3 Grid1
open scoped BigOperators ComplexConjugate

/-- The entire `if` test in `Grid1.model`, at the atom's own conductor. -/
def live (N : ℕ) (u : Lift) (i z : Ang) : Prop :=
  IsCoprime (gNorm i) (u.den : ℤ) ∧ rotGate N i z

/-- The bounded single and pair carriers include the bad-index tests. -/
def singleCarrier (N : ℕ) (u : Lift) (i : Ang) : Finset Ang :=
  Model31Gate.boxed N (live N u i)

def pairCarrier (N : ℕ) (u v : Lift) (i j : Ang) : Finset Ang :=
  Model31Gate.boxed N (fun z => live N u i z ∧ live N v j z)

@[simp] theorem mem_singleCarrier {N : ℕ} {u : Lift} {i z : Ang} :
    z ∈ singleCarrier N u i ↔ z ∈ iSquare (2*N) ∧ live N u i z := Model31Gate.mem_boxed

@[simp] theorem mem_pairCarrier {N : ℕ} {u v : Lift} {i j z : Ang} :
    z ∈ pairCarrier N u v i j ↔ z ∈ iSquare (2*N) ∧ live N u i z ∧ live N v j z :=
  Model31Gate.mem_boxed

private theorem live_convex (N : ℕ) (u : Lift) (i : Ang) : Model31Gate.RowConvex (live N u i) :=
  (Model31Gate.rowConvex_const (IsCoprime (gNorm i) (u.den : ℤ))).and
    (GridGate31.grid_gate_convex N i)

/-- Exact geometry contract for f365, including empty windows and bad indices. -/
theorem single_geometry (N : ℕ) (u : Lift) (i : Ang) :
    GramMinor29.HorizontalConvex (singleCarrier N u i) ∧
      Model31Gate.BoxBound N (singleCarrier N u i) :=
  Model31Gate.boxed_geometry N (live_convex N u i)

theorem pair_geometry (N : ℕ) (u v : Lift) (i j : Ang) :
    GramMinor29.HorizontalConvex (pairCarrier N u v i j) ∧
      Model31Gate.BoxBound N (pairCarrier N u v i j) :=
  Model31Gate.boxed_geometry N ((live_convex N u i).and (live_convex N v j))

private theorem model_on {N : ℕ} {u : Lift} {i z : Ang} (h : live N u i z) :
    model N u i z = Grid1.char1 (modelPhase u i z) := if_pos h

private theorem model_off {N : ℕ} {u : Lift} {i z : Ang} (h : ¬ live N u i z) :
    model N u i z = 0 := if_neg h

/-- Cutting down the actual zero-extended sum costs nothing. -/
theorem sum_single_live (N : ℕ) (u : Lift) (i : Ang) :
    ∑ z ∈ iSquare (2*N), model N u i z = ∑ z ∈ singleCarrier N u i, model N u i z := by
  apply Eq.symm
  apply Finset.sum_subset (fun z hz => (mem_singleCarrier.mp hz).1)
  intro z hz hn
  exact model_off fun h => hn (mem_singleCarrier.mpr ⟨hz, h⟩)

theorem sum_pair_live (N : ℕ) (u v : Lift) (i j : Ang) :
    ∑ z ∈ iSquare (2*N), model N u i z * conj (model N v j z) =
      ∑ z ∈ pairCarrier N u v i j, model N u i z * conj (model N v j z) := by
  classical
  apply Eq.symm
  apply Finset.sum_subset (fun z hz => (mem_pairCarrier.mp hz).1)
  intro z hz hn
  by_cases hl : live N u i z
  · have hr : ¬live N v j z := fun h => hn (mem_pairCarrier.mpr ⟨hz, hl, h⟩)
    simp only [model_off hr, map_zero, mul_zero]
  · simp only [model_off hl, zero_mul]

/- ### Rational rows and the real quadratic perturbation -/

private def coeffs (u : Lift) (i : Ang) : Model31Phase.Atom :=
  ⟨0, u.sm.quad, rotCos i, -rotSin i, u.sm.linX, u.sm.linY⟩

private def residuePhase (u : Lift) (i z : Ang) : T :=
  rotRatPhase u.quad u.linX u.linY (rotResidue i u.den z)

private theorem periodic (u : Lift) (i : Ang) {q : ℕ} (hd : u.den ∣ q) (hu : rationalOk u) :
    Model31Phase.XPeriodic (q : ℤ) (residuePhase u i) :=
  fun y r n => rotRatPhase_shift i (r,y) (Nat.cast_dvd_cast hd) n hu.1 hu.2.1 hu.2.2

private theorem value_eq (u : Lift) (i z : Ang) :
    (coeffs u i).torusValue u.rad (residuePhase u i) z = Grid1.char1 (modelPhase u i z) := by
  simp only [Model31Phase.Atom.torusValue, Model31Phase.Atom.smooth, coeffs, residuePhase,
    modelPhase, gNorm, gToReal, evalSm, realRot, Grid1.char1, Model31Phase.char1,
    sub_eq_add_neg, neg_mul, neg_neg]

private theorem single_projected (u : Lift) (i : Ang) {q : ℕ} {H : ℝ}
    (hH : (H : T) = u.rad) (hd : u.den ∣ q) (hu : rationalOk u) :
    Model31Phase.Projected (q : ℤ) H |u.sm.quad| (fun z => Grid1.char1 (modelPhase u i z)) := by
  rw [show (fun z => Grid1.char1 (modelPhase u i z)) =
    (coeffs u i).torusValue u.rad (residuePhase u i) from funext fun z => (value_eq u i z).symm]
  exact Model31Phase.torus_single_projected (coeffs u i) hH (periodic u i hd hu)
    (abs_rotCos_le_one i) le_rfl

private theorem pair_projected (u v : Lift) (i j : Ang) {q : ℕ} {H : ℝ}
    (hH : (H : T) = u.rad-v.rad) (hd : u.den ∣ q) (hd' : v.den ∣ q)
    (hu : rationalOk u) (hv : rationalOk v) :
    Model31Phase.Projected (q : ℤ) H (|u.sm.quad| + |v.sm.quad|)
      (fun z => Grid1.char1 (modelPhase u i z) * conj (Grid1.char1 (modelPhase v j z))) := by
  simpa only [value_eq] using Model31Phase.torus_gram_projected (coeffs u i) (coeffs v j) hH
    (periodic u i hd hu) (periodic v j hd' hv) (abs_rotCos_le_one i) (abs_rotCos_le_one j)
    (show |(coeffs u i).g| + |(coeffs v j).g| ≤ |u.sm.quad| + |v.sm.quad| from le_rfl)

/-- The two Weyl modules use equal positive exponentials (not opposite signs).
The amplitude is fixed on the full residue class, not picked point by point. -/
private theorem rows_on {N q : ℕ} {S : Finset Ang} {H δ G : ℝ} {F V : Ang → ℂ}
    (hp : Model31Phase.Projected (q : ℤ) H δ V) (hg : δ * (N : ℝ)^2 ≤ G)
    (he : ∀ z ∈ S, F z = V z) : GramMinor29.Rows S q N H G F := by
  intro y _ r hr hq
  obtain ⟨a,b,c,w,ha,hw,hs⟩ := hp.on_residue_scaled (sq_nonneg (N:ℝ)) hg y r
  refine ⟨a,b,c,w,hw,ha,?_⟩
  intro x hx hm
  rw [he (x,y) hx, GramMinor29.E_eq_exp]
  exact hs x (hm.trans (Int.emod_eq_of_lt hr hq).symm)

private theorem smooth_quad {N : ℕ} {A : ℝ} {s : Smooth} (hN : 0 < N) (hs : smoothOk N A s) :
    |s.quad| * (N : ℝ)^2 ≤ A := (le_div_iff₀ (sq_pos_of_pos (Nat.cast_pos.mpr hN))).mp hs.1

/-- Direct f365 row law for the zero-extended model on its actual active set. -/
theorem single_rows {N q : ℕ} {H A : ℝ} {u : Lift} (i : Ang) (hN : 0 < N)
    (hH : (H : T) = u.rad) (hd : u.den ∣ q) (hu : rationalOk u) (hs : smoothOk N A u.sm) :
    GramMinor29.Rows (singleCarrier N u i) q N H A (model N u i) :=
  rows_on (single_projected u i hH hd hu) (smooth_quad hN hs)
    fun _ hz => model_on (mem_singleCarrier.mp hz).2

/-- Two atom-specific residue maps, four actual half-open windows, and a single
radial *difference*. Linear smooth coefficients are unrestricted by the row inverse. -/
theorem pair_rows {N q : ℕ} {H A B : ℝ} {u v : Lift} (i j : Ang) (hN : 0 < N)
    (hH : (H : T) = u.rad-v.rad) (hd : u.den ∣ q) (hd' : v.den ∣ q)
    (hu : rationalOk u) (hv : rationalOk v) (hs : smoothOk N A u.sm) (hs' : smoothOk N B v.sm) :
    GramMinor29.Rows (pairCarrier N u v i j) q N H (A+B)
      (fun z => model N u i z * conj (model N v j z)) := by
  apply rows_on (pair_projected u v i j hH hd hd' hu hv)
  · rw [add_mul]
    exact add_le_add (smooth_quad hN hs) (smooth_quad hN hs')
  · intro z hz
    obtain ⟨_, hl, hr⟩ := mem_pairCarrier.mp hz
    rw [model_on hl, model_on hr]

/- ### Invert large sums of the literal gated terms -/

private theorem pos_of_scales {M N : ℕ} (hM : 64 ≤ M) (hN : N = M^50000) : 0 < N :=
  hN ▸ pow_pos (by omega : 0 < M) _

/-- A large sum of the actual pair model forces radial coherence, even if the
caller makes no assumptions about the angular rows. -/
theorem pair_major_of_large {M N q : ℕ} {u v : Lift} (i j : Ang)
    (hM : 64 ≤ M) (hN : N = M^50000) (hq : 0 < q) (hB : q ≤ M^1320)
    (hd : u.den ∣ q) (hd' : v.den ∣ q) (hu : rationalOk u) (hv : rationalOk v)
    (hs : smoothOk N ((M:ℝ)^220) u.sm) (hs' : smoothOk N ((M:ℝ)^220) v.sm)
    (hlarge : (N:ℝ)^2 ≤ (M:ℝ) * ‖∑ z ∈ iSquare (2*N), model N u i z * conj (model N v j z)‖) :
    Maj (M^3000) ((M:ℝ)^3000 / (N:ℝ)^2) (u.rad-v.rad) := by
  obtain ⟨H,hH⟩ := QuotientAddGroup.mk_surjective (u.rad-v.rad)
  obtain ⟨hc,hbox⟩ := pair_geometry N u v i j
  have hr := pair_rows i j (pos_of_scales hM hN) hH hd hd' hu hv hs hs'
  rw [sum_pair_live] at hlarge
  have hm := GramMinor29.major3000_of_large_model hq hB hM hN hc hbox
    (show (M:ℝ)^220 + (M:ℝ)^220 ≤ 2*(M:ℝ)^220 by rw [two_mul]) hr hlarge
  rwa [← show (H : T) = u.rad-v.rad from hH]

theorem single_major_of_large {M N q : ℕ} {u : Lift} (i : Ang)
    (hM : 64 ≤ M) (hN : N = M^50000) (hq : 0 < q) (hB : q ≤ M^1320)
    (hd : u.den ∣ q) (hu : rationalOk u) (hs : smoothOk N ((M:ℝ)^220) u.sm)
    (hlarge : (N:ℝ)^2 ≤ (M:ℝ) * ‖∑ z ∈ iSquare (2*N), model N u i z‖) :
    Maj (M^3000) ((M:ℝ)^3000 / (N:ℝ)^2) u.rad := by
  obtain ⟨H,hH⟩ := QuotientAddGroup.mk_surjective u.rad
  obtain ⟨hc,hbox⟩ := single_geometry N u i
  have hr := single_rows i (pos_of_scales hM hN) hH hd hu hs
  rw [sum_single_live] at hlarge
  have hm := GramMinor29.major3000_of_large_model hq hB hM hN hc hbox
    (show (M:ℝ)^220 ≤ 2*(M:ℝ)^220 by rw [two_mul]; exact le_add_of_nonneg_right (by positivity))
    hr hlarge
  rwa [← show (H : T) = u.rad from hH]

/-- f486's normalization: divide the complex sum by `N²`, **not** by the
number of surviving lattice points. -/
abbrev sumN2 (N : ℕ) (F : Ang → ℂ) : ℂ := (∑ z ∈ iSquare (2*N), F z) / (N:ℂ)^2

private theorem small_of_not_large {M N : ℕ} {F : Ang → ℂ} (hM : 0 < M) (hN : 0 < N)
    (h : ¬ (N:ℝ)^2 ≤ (M:ℝ)*‖∑ z ∈ iSquare (2*N), F z‖) : ‖sumN2 N F‖ < 1/(M:ℝ) := by
  rw [sumN2, norm_div, norm_pow, Complex.norm_natCast,
    div_lt_div_iff₀ (sq_pos_of_pos (Nat.cast_pos.mpr hN)) (Nat.cast_pos.mpr hM)]
  simpa only [mul_comm _ (M:ℝ), one_mul] using lt_of_not_ge h

/-- Model-side incoherent minor estimate, with an arbitrary common period in
`(0,M^1320]`. No good-index assumptions, row laws, or inverse premises. -/
theorem pair_minor {M N q : ℕ} {u v : Lift} (i j : Ang)
    (hM : 64 ≤ M) (hN : N = M^50000) (hq : 0 < q) (hB : q ≤ M^1320)
    (hd : u.den ∣ q) (hd' : v.den ∣ q) (hu : rationalOk u) (hv : rationalOk v)
    (hs : smoothOk N ((M:ℝ)^220) u.sm) (hs' : smoothOk N ((M:ℝ)^220) v.sm)
    (hn : ¬Maj (M^3000) ((M:ℝ)^3000 / (N:ℝ)^2) (u.rad-v.rad)) :
    ‖sumN2 N (fun z => model N u i z * conj (model N v j z))‖ < 1/(M:ℝ) :=
  small_of_not_large (by omega) (pos_of_scales hM hN)
    (fun h => hn (pair_major_of_large i j hM hN hq hB hd hd' hu hv hs hs' h))

theorem single_minor {M N q : ℕ} {u : Lift} (i : Ang)
    (hM : 64 ≤ M) (hN : N = M^50000) (hq : 0 < q) (hB : q ≤ M^1320)
    (hd : u.den ∣ q) (hu : rationalOk u) (hs : smoothOk N ((M:ℝ)^220) u.sm)
    (hn : ¬Maj (M^3000) ((M:ℝ)^3000 / (N:ℝ)^2) u.rad) :
    ‖sumN2 N (model N u i)‖ < 1/(M:ℝ) :=
  small_of_not_large (by omega) (pos_of_scales hM hN)
    (fun h => hn (single_major_of_large i hM hN hq hB hd hu hs h))

/- ### Fixed selected model used in the Gram assembly -/

/-- The same atom-specific choice is used for all rows. Either missing atom
makes the entry zero; otherwise use exactly the lcm of the two chosen periods. -/
theorem selected_pair_minor {M N : ℕ} {p p' : PlanarAtom} (i j : Ang)
    (hM : 64 ≤ M) (hN : N = M^50000) (hn : ¬CoherentAt M N p p') :
    ‖sumN2 N (fun z => selectedModel M N p i z * conj (selectedModel M N p' j z))‖ < 1/(M:ℝ) := by
  classical
  have hMr : 0 < (M:ℝ) := Nat.cast_pos.mpr (by omega)
  by_cases h : EligibleAt M N p
  · by_cases h' : EligibleAt M N p'
    · let hu := chosen_spec h
      let hv := chosen_spec h'
      obtain ⟨hq,hB⟩ := pairPeriod_bounds hu hv
      rw [selectedModel_of_eligible h, selectedModel_of_eligible h']
      apply pair_minor i j hM hN hq hB (Nat.dvd_lcm_left ..) (Nat.dvd_lcm_right ..)
        hu.rational hv.rational hu.smooth hv.smooth
      simpa only [hu.rad, hv.rad] using hn
    · rw [selectedModel_of_ineligible h']
      simpa [sumN2] using (one_div_pos.mpr hMr)
  · rw [selectedModel_of_ineligible h]
    simpa [sumN2] using (one_div_pos.mpr hMr)

set_option exponentiation.threshold 1321 in
/-- Singleton selected-model test; even its period is supplied by selection. -/
theorem selected_single_minor {M N : ℕ} {p : PlanarAtom} (i : Ang)
    (hM : 64 ≤ M) (hN : N = M^50000) (hn : ¬Maj (M^3000) ((M:ℝ)^3000 / (N:ℝ)^2) p.c) :
    ‖sumN2 N (selectedModel M N p i)‖ < 1/(M:ℝ) := by
  classical
  by_cases h : EligibleAt M N p
  · let hu := chosen_spec h
    rw [selectedModel_of_eligible h]
    have hpow : M^660 ≤ M^1320 :=
      Nat.pow_le_pow_right (lt_of_lt_of_le (by decide : 0 < 64) hM) (by decide : 660 ≤ 1320)
    apply single_minor i hM hN hu.den_pos (hu.den_le.trans hpow) dvd_rfl hu.rational hu.smooth
    simpa only [hu.rad] using hn
  · rw [selectedModel_of_ineligible h]
    simpa [sumN2] using (one_div_pos.mpr (Nat.cast_pos.mpr (by omega : 0 < M)) : 0 < 1/(M:ℝ))

private theorem level_scales (l : ℕ) : bigN l = (short l)^50000 := by
  rw [short, bigN, ← pow_mul]

/-- Literal level-parameter pair interface. It also applies on the diagonal of
row indices; only the *frequency difference* is tested. -/
theorem selected_pair_minor_level {l : ℕ} {p p' : PlanarAtom} (i j : Ang)
    (hM : 64 ≤ short l) (hn : ¬CoherentAt (short l) (bigN l) p p') :
    ‖sumN2 (bigN l) (fun z => selectedModel (short l) (bigN l) p i z *
      conj (selectedModel (short l) (bigN l) p' j z))‖ < 1/(short l:ℝ) :=
  selected_pair_minor i j hM (level_scales l) hn

theorem selected_single_minor_level {l : ℕ} {p : PlanarAtom} (i : Ang)
    (hM : 64 ≤ short l) (hn : ¬Maj ((short l)^3000) ((short l:ℝ)^3000 / (bigN l:ℝ)^2) p.c) :
    ‖sumN2 (bigN l) (selectedModel (short l) (bigN l) p i)‖ < 1/(short l:ℝ) :=
  selected_single_minor i hM (level_scales l) hn

end
end E773.ModelMinor3
