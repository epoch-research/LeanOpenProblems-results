import Submission.E773.Ensemble
import Submission.E773.GramAngleSelect
import Submission.E773.GramExpansion8
import Submission.E773.GramMeanSelect22
import Submission.E773.GramPositive

/-! # Physical minor and omitted-pair bounds for the selected Gram law

This module directly supplies the physical `.raw_cap`, `.pair_omit`, and the physical
half of `.pair_minor` for `GramAssemConsumer31.LocalTests`. It uses the actual
Weyl theorem, not an inverse-law hypothesis. -/

/- Normalization at the physical four-gate Weyl scale: `X=8(N/M)`, `K=M²`.
No log or divisor budget is needed for these estimates. -/
namespace E773.Gram30

noncomputable section

/- The Weyl measurement tests `X² ≤ K ‖sum‖`, while the selection test
   is `1/M < D/N² * ‖sum‖`.  A bound on `D` in the other direction would
   not do this job.  We do not cancel `D`, so no nonzero-`D` side condition. -/
theorem size_at_weyl_scale {M R N : ℕ} {d : ℤ} {s : ℝ}
    (hM : 64 ≤ M) (hR : 0 < R) (hN : N = M*R) (hd : d ≤ (M:ℤ)^2) (hs : 0 ≤ s)
    (hb : 1/(M:ℝ) ≤ (d:ℝ)/(N:ℝ)^2*s) :
    ((8*R:ℕ):ℝ)^2 ≤ ((M^2:ℕ):ℝ) * s := by
  have hm : 0 < (M:ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hr : 0 < (R:ℝ) := by exact_mod_cast hR
  have hd' : (d:ℝ) ≤ (M:ℝ)^2 := by exact_mod_cast hd
  have h1 : 1/(M:ℝ) ≤ (M:ℝ)^2/(N:ℝ)^2*s :=
    hb.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hd' (sq_nonneg _)) hs)
  have h1' : (R:ℝ)^2 ≤ (M:ℝ)*s := by
    have he : (M:ℝ)^2/(N:ℝ)^2 = 1/(R:ℝ)^2 := by rw [hN]; push_cast; field_simp
    rw [he] at h1
    field_simp at h1
    linarith
  push_cast
  calc
    (8*(R:ℝ))^2 = 64 * (R:ℝ)^2 := by ring
    _ ≤ 64*((M:ℝ)*s) := by gcongr
    _ ≤ (M:ℝ)*((M:ℝ)*s) := mul_le_mul_of_nonneg_right (by exact_mod_cast hM) (by positivity)
    _ = _ := by ring

/-- The physical Weyl output, `Q=(M²)^36, ε_j=(M²)^100/X^j`, fits
both anisotropies and the two-orientation linear test at the chosen `M^220` cutoff. -/
theorem selection_budgets {M R N : ℕ} (hm : 64 ≤ M) (hR : 0 < R) (hN : N = M*R) :
    M^72*(2*M^2)^3 ≤ M^220 ∧ 4*(M^72)^2*M^2 ≤ M^220 ∧
    (((M^2:ℕ):ℝ)^100 / ((8*R:ℕ):ℝ)^2 ≤ (M:ℝ)^202/(N:ℝ)^2) ∧
    (((M^2:ℕ):ℝ)^100 / ((8*R:ℕ):ℝ) ≤ (M:ℝ)^201/N) ∧
    (M:ℝ)^202/(N:ℝ)^2 ≤ (M:ℝ)^220/(N:ℝ)^2 ∧
    2*(M:ℝ)*((M:ℝ)^201/N) ≤ (M:ℝ)^220/N := by
  have hM1 : 1 ≤ M := by omega
  have h8 : 8 ≤ M := by omega
  have h4 : 4 ≤ M := by omega
  have hmr : (1:ℝ) ≤ M := by exact_mod_cast hM1
  have hm0 : 0 < (M:ℝ) := lt_of_lt_of_le zero_lt_one hmr
  have hr : 0 < (R:ℝ) := by exact_mod_cast hR
  have h2 : (2:ℝ) ≤ M := by exact_mod_cast (show 2 ≤ M by omega)
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · calc
      _ = 8 * M^78 := by ring
      _ ≤ M * M^78 := Nat.mul_le_mul_right _ h8
      _ = M^79 := by ring
      _ ≤ _ := Nat.pow_le_pow_right hM1 (by decide)
  · calc
      _ = 4 * M^146 := by ring
      _ ≤ M * M^146 := Nat.mul_le_mul_right _ h4
      _ = M^147 := by ring
      _ ≤ _ := Nat.pow_le_pow_right hM1 (by decide)
  · rw [hN]; push_cast
    rw [show (M:ℝ)^202 = (M:ℝ)^2*(M:ℝ)^200 by ring, mul_pow (M:ℝ), mul_div_mul_left _ _ (pow_ne_zero _ hm0.ne'), ← pow_mul]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    gcongr; linarith
  · rw [hN]; push_cast
    rw [show (M:ℝ)^201 = (M:ℝ)*(M:ℝ)^200 by ring, mul_div_mul_left _ _ hm0.ne', ← pow_mul]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    linarith
  · exact div_le_div_of_nonneg_right (pow_le_pow_right₀ hmr (by decide)) (sq_nonneg _)
  · rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    calc
      2*(M:ℝ)*(M:ℝ)^201 ≤ (M:ℝ)*(M:ℝ)*(M:ℝ)^201 := by gcongr
      _ = (M:ℝ)^203 := by ring
      _ ≤ _ := pow_le_pow_right₀ hmr (by decide)

/-- The probability normalization of the Weyl gate is not the normalization
of the physical quartic. This is the constant cap on the latter. -/
theorem cap_at_weyl_scale {M R N : ℕ} {d : ℤ} {s : ℝ}
    (hM : 0 < M) (hR : 0 < R) (hN : N = M*R) (hd : d ≤ (M:ℤ)^2)
    (hs0 : 0 ≤ s) (hs : s ≤ ((2*(8*R)+1:ℕ):ℝ)^2) : (d:ℝ)/(N:ℝ)^2 * s ≤ 289 := by
  have hm0 : 0 < (M:ℝ) := by exact_mod_cast hM
  have hr1 : (1:ℝ) ≤ R := by exact_mod_cast hR
  have hr0 : 0 < (R:ℝ) := by linarith
  have hd' : (d:ℝ) ≤ (M:ℝ)^2 := by exact_mod_cast hd
  have hs' : s ≤ (17*(R:ℝ))^2 := by
    push_cast at hs
    exact hs.trans (pow_le_pow_left₀ (by positivity) (by linarith) _)
  calc
    _ ≤ (M:ℝ)^2/(N:ℝ)^2*(17*(R:ℝ))^2 :=
      mul_le_mul (div_le_div_of_nonneg_right hd' (sq_nonneg _)) hs' hs0 (by positivity)
    _ = 289 := by rw [hN]; push_cast; field_simp; ring

set_option exponentiation.threshold 100001 in
/-- No floor loss at the stock bigN: `R=bigN/short=M^49999`. -/
theorem scales_at_level {l : ℕ} (hM : 0 < short l) :
    let M := short l; let N := bigN l; let R := N/M
    0 < R ∧ N = M*R ∧ (M^2)^24 ≤ 8*R := by
  let M := short l
  have hN : bigN l = M^50000 := by simp only [bigN,M,short, ← pow_mul]
  have hn : bigN l = M * M^49999 := by rw [hN, show (50000:ℕ)=49999+1 by decide, pow_succ' M 49999]
  have hR : bigN l / M = M^49999 := by rw [hn, Nat.mul_div_cancel_left _ hM]
  change 0 < bigN l / M ∧ bigN l = M * (bigN l / M) ∧ (M^2)^24 ≤ 8 * (bigN l / M)
  rw [hR]
  have hm0 : 0 < M := hM
  refine And.intro (Nat.pow_pos (n:=49999) hm0) (And.intro hn ?_)
  rw [← pow_mul]
  exact (Nat.pow_le_pow_right hm0 (by decide : 2*24 ≤ 49999)).trans (Nat.le_mul_of_pos_left _ (by decide))

end
end E773.Gram30

/- Selection of the actual, signed physical Gram entries. `row` is reducibly the
stock `D/N²`-normalized raw pair, with distinct atom arguments. The binding measurement
and size estimates are discharged by `PhysicalPair30`. -/
namespace E773.Gram30
noncomputable section
set_option exponentiation.threshold 100001
open GramElim GramExpansion8
open scoped BigOperators

abbrev pairAtom (N : ℕ) (p : PlanarAtom) := atom N p.α p.c p.β p.γ
abbrev row (N : ℕ) (p p' : PlanarAtom) (i j : Ang) : ℂ :=
  raw N (signedSpin i j) (pairAtom N p) (pairAtom N p')
abbrev picked (M N : ℕ) := Eligible (M^220) (M^220) ((M:ℝ)^220/(N:ℝ)^2) ((M:ℝ)^220/N)
abbrev coherent (M N : ℕ) (p p' : PlanarAtom) := Maj (M^3000) ((M:ℝ)^3000/(N:ℝ)^2) (p.c-p'.c)
abbrev MeasureAt (M N : ℕ) := Measured (M^72) ((M:ℝ)^202/(N:ℝ)^2) ((M:ℝ)^201/N)

/-- One large *signed* entry forces the radial difference into the chosen major arcs. -/
theorem coherent_of_measured {l : ℕ} (B : PrimeBand l) (hM : 64 ≤ short l) {p p' : PlanarAtom}
    {i j : Ang} (hi : i ∈ B.reps) (hj : j ∈ B.reps) (hne : i≠j)
    (hh : MeasureAt (short l) (bigN l) p p' (signedSpin i j)) : coherent (short l) (bigN l) p p' := by
  let M := short l; let N := bigN l
  have hm : 0<M := by dsimp [M]; omega
  obtain ⟨hr,hn,-⟩ := scales_at_level hm
  obtain ⟨hq,-,-,-,he,-⟩ := selection_budgets hM hr hn
  obtain ⟨hepos, hsd, hd⟩ := signedSpin_box B hi hj hne
  have hh' := hh.quadratic_maj (M:=M) hepos hsd ((le_abs_self _).trans hd)
  have hqr := Nat.pow_le_pow_right hm (by decide : 220 ≤ 3000)
  have hrm : (1:ℝ) ≤ M := by exact_mod_cast hm
  exact hh'.2.2.mono (hq.trans hqr) (he.trans (div_le_div_of_nonneg_right
    (pow_le_pow_right₀ hrm (by decide : 220 ≤ 3000)) (sq_nonneg _)))

/-- Quantitative omitted-pair mass for literal raw rows, squared-rep normalization.
The two binding hypotheses refer to *actual* physical entries, not to model values. -/
theorem omitted_of_measurements {l : ℕ} (B : PrimeBand l) (hM : 64 ≤ short l) {p p' : PlanarAtom}
    (hcap : ∀ i ∈ B.reps, ∀ j ∈ B.reps, ‖row (bigN l) p p' i j‖ ≤ 289)
    (hh : ∀ i ∈ B.reps, ∀ j ∈ B.reps, 1/(short l:ℝ) < ‖row (bigN l) p p' i j‖ →
      MeasureAt (short l) (bigN l) p p' (signedSpin i j))
    (hno : ¬ (picked (short l) (bigN l) p ∧ picked (short l) (bigN l) p')) :
    (∑ ij ∈ B.reps.offDiag, ‖row (bigN l) p p' ij.1 ij.2‖) / (B.reps.card:ℝ)^2 ≤
      1/(short l:ℝ)+289/B.reps.card := by
  have hm : 0 < short l := by omega
  obtain ⟨hr,hn,-⟩ := scales_at_level hm
  obtain ⟨hq,hl,-,-,he,he'⟩ := selection_budgets hM hr hn
  refine ineligible_spin_offMean (Q:=(short l)^72)
    (ε₂:=(short l:ℝ)^202/(bigN l:ℝ)^2) (ε₁:=(short l:ℝ)^201/(bigN l:ℝ)) B p p' _
    (by norm_num) (by positivity) ?_ ?_ ?_
  · intro ij hij
    obtain ⟨hi,hj,-⟩ := Finset.mem_offDiag.mp hij
    exact hcap _ hi _ hj
  · intro ij hij hb
    obtain ⟨hi,hj,-⟩ := Finset.mem_offDiag.mp hij
    exact hh _ hi _ hj hb
  · rintro ⟨h1,h2⟩
    exact hno ⟨h1.mono hq hl he he',h2.mono hq hl he he'⟩

/-- Reindex the entire mixed complex paired norm (no pointwise evenness). -/
theorem sum_rows_swap (N : ℕ) (I : Finset Ang) (p p' : PlanarAtom) :
    (∑ ij ∈ I.offDiag, ‖row N p p' ij.2 ij.1‖) = ∑ ij ∈ I.offDiag, ‖row N p p' ij.1 ij.2‖ := by
  refine Finset.sum_bij' (fun ij _ => ij.swap) (fun ij _ => ij.swap) ?_ ?_ ?_ ?_ ?_
  · intro ij hij
    obtain ⟨hi,hj,hne⟩ := Finset.mem_offDiag.mp hij
    exact Finset.mem_offDiag.mpr ⟨hj,hi,hne.symm⟩
  · intro ij hij
    obtain ⟨hi,hj,hne⟩ := Finset.mem_offDiag.mp hij
    exact Finset.mem_offDiag.mpr ⟨hj,hi,hne.symm⟩
  · intros; rfl
  · intros; rfl
  · intros; rfl

end
end E773.Gram30

/- The physical side of the Gram comparison: one signed raw entry above `1/M` forces
radial coherence. If one of the literal atoms is unselected, the *square-normalized*
off-diagonal physical mass is at most `1/M+289/J`. Neither conclusion assumes an
inverse estimate, a large-frame selector, or a comparison with a model row. -/
namespace E773.Gram30
noncomputable section
open GramElim GramPhys22
open scoped BigOperators

private theorem norm_row_gate {N : ℕ} (p p' : PlanarAtom) (i j : Ang) :
    ‖row N p p' i j‖ = (D (signedSpin i j):ℝ)/(N:ℝ)^2 *
      ‖∑ w ∈ gate N (signedSpin i j), e (phase (signedSpin i j) w p p')‖ := by
  have hr : row N p p' i j = gateInteraction N (signedSpin i j) p p' :=
    boxPair_eq_gateInteraction N (signedSpin i j) p p'
  rw [hr, gateInteraction, norm_mul,norm_div,norm_pow]
  have hd : 0 ≤ D (signedSpin i j) := by unfold D; positivity
  have hdR : (0:ℝ) ≤ D (signedSpin i j) := by exact_mod_cast hd
  simp [Complex.norm_intCast, abs_of_nonneg hdR]

/-- This cap includes diagonal rows. The exceptional-angle estimate below does not. -/
theorem row_cap {l : ℕ} (B : PrimeBand l) {i j : Ang} (hi : i ∈ B.reps) (hj : j ∈ B.reps)
    (hm : 0 < short l) (p p' : PlanarAtom) : ‖row (bigN l) p p' i j‖ ≤ 289 := by
  let M := short l; let N := bigN l; let R := N / M; let a := signedSpin i j
  obtain ⟨hr,hn,-⟩ := scales_at_level hm
  rw [norm_row_gate]
  apply cap_at_weyl_scale hm hr hn (spinNormBand B hi hj).2 (norm_nonneg _) _
  calc
    _ ≤ ∑ _w ∈ gate N a, (1:ℝ) := (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ => by simp [e, Circle.norm_coe])
    _ = ((gate N a).card:ℝ) := by simp
    _ ≤ _ := by exact_mod_cast gateCard_bigN B hi hj hm

/-- A measurement on the actual four-positive-gate physical sum, with common-
scale estimates in terms of the original `bigN`, not of a guessed local radius. -/
theorem measured_of_row {l : ℕ} (B : PrimeBand l) {i j : Ang} (hi : i ∈ B.reps) (hj : j ∈ B.reps)
    (hM : 64 ≤ short l) {p p' : PlanarAtom}
    (hh : 1/(short l:ℝ) ≤ ‖row (bigN l) p p' i j‖) :
    MeasureAt (short l) (bigN l) p p' (signedSpin i j) := by
  let M := short l; let N := bigN l; let R := N/M
  have hm : 0 < M := by dsimp [M]; omega
  obtain ⟨hr,hn,hfit⟩ := scales_at_level hm
  rw [norm_row_gate] at hh
  have hsize := size_at_weyl_scale hM hr hn (spinNormBand B hi hj).2 (norm_nonneg _) hh
  have hm8 : 8 ≤ M^2 := (show 8 ≤ M by dsimp [M]; omega).trans (Nat.le_self_pow (by decide) M)
  have hh' := measured hm8 hfit (gateBound_bigN B hi hj hm) (gateSlices _ _) hsize
  obtain ⟨-,-,e₂,e₁,-,-⟩ := selection_budgets hM hr hn
  obtain ⟨⟨q,hq,hQ,hA,hB,hC⟩,⟨r,rpos,rQ,hL,hV⟩⟩ := hh'
  constructor
  · have hq' : q ≤ M^72 := by simpa only [← pow_mul] using hQ
    have he := mul_le_mul_of_nonneg_left e₂ (Nat.cast_nonneg q : (0:ℝ) ≤ q)
    exact ⟨q,hq,hq',hA.trans he,hB.trans he,hC.trans he⟩
  · have hr' : r ≤ M^72 := by simpa only [← pow_mul] using rQ
    have he := mul_le_mul_of_nonneg_left e₁ (Nat.cast_nonneg r : (0:ℝ) ≤ r)
    exact ⟨r,rpos,hr',hL.trans he,hV.trans he⟩

/-- Physical incoherence gives pointwise smallness, uniformly for every off-diagonal
prime pair, not just in average. -/
theorem row_minor {l : ℕ} (B : PrimeBand l) {i j : Ang} (hi : i ∈ B.reps) (hj : j ∈ B.reps)
    (hij : i≠j) (hM : 64 ≤ short l) {p p' : PlanarAtom}
    (hn : ¬coherent (short l) (bigN l) p p') : ‖row (bigN l) p p' i j‖ < 1/(short l:ℝ) := by
  by_contra! hb
  exact hn (coherent_of_measured B hM hi hj hij (measured_of_row B hi hj hM hb))

/-- Direct orientation used by the selected `LocalTests.pair_omit`. This controls the
mean of the physical norms, before any cancellation and with divisor `#reps²`. -/
theorem omitted_pair_direct {l : ℕ} (B : PrimeBand l) (hM : 64 ≤ short l) {p p' : PlanarAtom}
    (hn : ¬ (picked (short l) (bigN l) p ∧ picked (short l) (bigN l) p')) :
    (∑ ij ∈ B.reps.offDiag, ‖row (bigN l) p p' ij.1 ij.2‖) / (B.reps.card:ℝ)^2 ≤
      1/(short l:ℝ)+289/B.reps.card :=
  omitted_of_measurements B hM (fun _ hi _ hj => row_cap B hi hj (by omega) p p')
    (fun _ hi _ hj hh => measured_of_row B hi hj hM hh.le) hn

/-- If either atom was omitted, control the physical mass *before cancellation*.
This version is already in the reversed row convention `signedAngle ij.swap` of GramEnd4. -/
theorem omitted_pair {l : ℕ} (B : PrimeBand l) (hM : 64 ≤ short l) {p p' : PlanarAtom}
    (hn : ¬ (picked (short l) (bigN l) p ∧ picked (short l) (bigN l) p')) :
    (∑ ij ∈ B.reps.offDiag, ‖row (bigN l) p p' ij.2 ij.1‖) / (B.reps.card:ℝ)^2 ≤
      1/(short l:ℝ)+289/B.reps.card := by
  rw [sum_rows_swap]
  exact omitted_pair_direct B hM hn

end
end E773.Gram30

/- Physical pair fields for the selected Gram consumer. Only the definitions of
`offAvg` and `signedAngle` from the Gram assembly are needed here. `pairAtom`, `picked`
and `coherent` are abbreviations for exactly its gated atom, eligibility and coherence.
The exceptional mean uses `signedAngle r`; the two pointwise fields use `signedAngle r.swap`. -/
namespace E773.Gram30
noncomputable section
open GramElim GramExpansion8 GramPositive
variable {l : ℕ}
local notation "M" => short l
local notation "N" => bigN l

/-- The physical `LocalTests.raw_cap` field in the model row order. -/
theorem local_raw_cap (B : PrimeBand l) (hM : 0 < M) :
    ∀ p q : PlanarAtom, ∀ r ∈ B.reps.offDiag,
      ‖raw N (signedAngle r.swap) (pairAtom N p) (pairAtom N q)‖ ≤ 289 := by
  intro p q r hr
  obtain ⟨hi,hj,-⟩ := Finset.mem_offDiag.mp hr
  exact row_cap B hj hi hM p q

/-- The physical `LocalTests.pair_omit` field directly, before cancellation. -/
theorem local_pair_omit (B : PrimeBand l) (hM : 64 ≤ M) :
    ∀ p q : PlanarAtom, ¬ (picked M N p ∧ picked M N q) →
      offAvg B.reps (fun r => ‖raw N (signedAngle r) (pairAtom N p) (pairAtom N q)‖) ≤
        1/(M:ℝ) + 289/B.reps.card := fun _ _ hn => omitted_pair_direct B hM hn

/-- The physical half of `LocalTests.pair_minor`: only the order of the index
pair is reversed. The coefficients, including the radial difference, stay in order. -/
theorem local_pair_minor (B : PrimeBand l) (hM : 64 ≤ M) :
    ∀ p q : PlanarAtom, ¬ coherent M N p q → ∀ r ∈ B.reps.offDiag,
      ‖raw N (signedAngle r.swap) (pairAtom N p) (pairAtom N q)‖ ≤ 1/(M:ℝ) := by
  intro p q hn r hr
  obtain ⟨hi,hj,hij⟩ := Finset.mem_offDiag.mp hr
  exact (row_minor B hj hi hij.symm hM hn).le

end
end E773.Gram30
