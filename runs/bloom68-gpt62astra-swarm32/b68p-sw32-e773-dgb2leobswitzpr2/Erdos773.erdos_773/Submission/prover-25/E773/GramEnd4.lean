import Submission.E773.GramExpansion8
import Submission.E773.GramTransfer8
import Submission.E773.GramFinish

/-!
# From one common model of the four-coefficient planar atoms to the physical Gram law

`AtomComparison` compares singletons and **complex mixed pairs**, before choosing either
physical function or expanding it into chirps. Model rows are shared between both tests,
all pairs, and all expansions. `signedRaw` uses the orientation in which the first row
is the unconjugated atom. Only the *averaged* mixed raw entry is swap-invariant.

`gramLaw_of_atomLaw` is conditional: the model-vs-lattice estimates are not proved here.
-/

namespace E773.GramEnd4
noncomputable section
open GramExpansion8 GramPositive GramFinish
open scoped BigOperators ComplexConjugate

/-- In order: the two quadratics `α,c`, the two linears `β,γ`, the row and the lattice site. -/
abbrev ScalarModel := T → T → T → T → Ang → Ang → ℂ

/-- The first raw gate evaluates at `(L₁,L₄) = conj(a)*w`. For the left row `i`
this must be `i*conj(j)*w`, hence `a = signedAngle (j,i)`. No box mass in `raw`. -/
abbrev signedRaw (N : ℕ) (P Q : Ang → ℂ) (p : Ang × Ang) : ℂ :=
  raw N (signedAngle p.swap) P Q

/-- Mixed Gram entry on the *same* `iSquare (2*N)` for every atom and row. -/
abbrev modelEntry (N : ℕ) (P Q : Ang → Ang → ℂ) (p : Ang × Ang) : ℂ :=
  meanOn (modelBox N) (fun z => P p.1 z * conj (Q p.2 z))

/-- A fixed function on **all four coefficients**. The singleton compares a rectangular
mean to one physical `1/N²` mean. The pair compares `#I⁻²` off-diagonal sums, with
one external density factor on the physical `D(a)/N²` sum. There are no coefficient
weights, no input functions and no diagonal comparison in these hypotheses. -/
structure AtomComparison (N : ℕ) (I : Finset Ang) (M : ScalarModel) (err : ℝ) : Prop where
  bound : ∀ α c β γ i, i ∈ I → ∀ z ∈ modelBox N, ‖M α c β γ i z‖ ≤ 1
  singleton : ∀ α c β γ, ‖jointMean I (modelBox N) (M α c β γ) -
    (boxMass N : ℂ) * atomMean N (atom N α c β γ)‖ ≤ err
  pair : ∀ α c β γ α' c' β' γ',
    ‖(boxMass N : ℂ) * offAvg I (signedRaw N (atom N α c β γ) (atom N α' c' β' γ')) -
      offAvg I (modelEntry N (M α c β γ) (M α' c' β' γ'))‖ ≤ err

/-- Model sum at the *physical* normalization used by the Weyl and grid estimates. -/
abbrev modelSum (N : ℕ) (f : Ang → ℂ) : ℂ := (∑ z ∈ modelBox N, f z) / (N : ℂ)^2

theorem meanOn_eq_density_mul {N : ℕ} (hN : 1 ≤ N) (f : Ang → ℂ) :
    meanOn (modelBox N) f = (boxMass N : ℂ) * modelSum N f := by
  have hn : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hz : ((modelBox N).card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr
    (Finset.card_ne_zero.mpr (modelBox_nonempty N))
  simp only [meanOn, boxMass, modelSum, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_pow]
  field_simp

private theorem meanOn_const_mul {ι : Type*} (I : Finset ι) (d : ℂ) (f : ι → ℂ) :
    meanOn I (fun i => d * f i) = d * meanOn I f := by
  simp only [meanOn, ← Finset.mul_sum, mul_div_assoc]

private theorem meanOn_sub_const {ι : Type*} {I : Finset ι} (hI : I.Nonempty) (f : ι → ℂ) (m : ℂ) :
    meanOn I (fun i => f i - m) = meanOn I f - m := by
  simp only [meanOn, ← Finset.expect_eq_sum_div_card, Finset.expect_sub_distrib, Finset.expect_const hI]

/-- Direct producer interface for the selected atom model. Here **both sides of every
comparison** are in physical `1/N²` units. The row test is `ℓ¹` averaged with `1/#I`;
the pair test is `ℓ¹` averaged over ordered distinct rows with `1/#I²`. No further
geometric or analytic estimates are used to insert `boxMass`. -/
theorem AtomComparison.of_physicalL1 {N : ℕ} {I : Finset Ang} {M : ScalarModel} {err : ℝ}
    (hN : 1 ≤ N) (hI : I.Nonempty)
    (hB : ∀ α c β γ i, i ∈ I → ∀ z ∈ modelBox N, ‖M α c β γ i z‖ ≤ 1)
    (hm : ∀ α c β γ, meanOn I (fun i => ‖modelSum N (M α c β γ i) -
      atomMean N (atom N α c β γ)‖) ≤ err)
    (hp : ∀ α c β γ α' c' β' γ', offAvg I (fun p =>
      ‖signedRaw N (atom N α c β γ) (atom N α' c' β' γ') p -
        modelSum N (fun z => M α c β γ p.1 z * conj (M α' c' β' γ' p.2 z))‖) ≤ err) :
    AtomComparison N I M err := by
  have hc := boxMass_bounds hN
  have hd : ‖(boxMass N : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [hc.1])]
    exact hc.2
  refine ⟨hB, ?_, ?_⟩
  · intro α c β γ
    rw [jointMean_eq_rows]
    simp_rw [meanOn_eq_density_mul hN]
    rw [meanOn_const_mul, ← mul_sub, norm_mul, ← meanOn_sub_const hI]
    exact (mul_le_of_le_one_left (norm_nonneg _) hd).trans ((norm_meanOn_le _ _).trans (hm α c β γ))
  · intro α c β γ α' c' β' γ'
    unfold modelEntry
    simp_rw [meanOn_eq_density_mul hN]
    rw [GramTransfer8.offAvg_const_mul, ← mul_sub, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hd).trans
      ((norm_offAvg_sub_le _ _ _).trans (hp α c β γ α' c' β' γ'))

theorem AtomComparison.mono {N : ℕ} {I : Finset Ang} {M : ScalarModel} {err δ : ℝ}
    (cmp : AtomComparison N I M err) (h : err ≤ δ) : AtomComparison N I M δ :=
  ⟨cmp.bound, fun α c β γ => (cmp.singleton α c β γ).trans h,
    fun α c β γ α' c' β' γ' => (cmp.pair α c β γ α' c' β' γ').trans h⟩

/-- The analytic input. Fix the scalar model at each level *before* both functions and
all coefficients are quantified. `S` and `A` may be the same exponent. -/
def AtomLaw (M : ℕ → ScalarModel) : Prop := ∃ S A : ℕ, ∀ (l K : ℕ) (B : PrimeBand l),
  Budget l K → B.enough K → K^S ≤ l →
  AtomComparison (bigN l) B.reps (M l) ((K : ℝ)^A/l)

/-- Reindex entire ordered-pair sums, including mixed complex raw entries. -/
theorem offAvg_swap {ι k : Type*} [DivisionSemiring k] (I : Finset ι) (f : ι × ι → k) :
    offAvg I (fun p => f p.swap) = offAvg I f := by
  unfold offAvg
  congr 1
  apply Finset.sum_equiv (Equiv.prodComm ι ι) _ (fun _ _ => rfl)
  intro p
  change p ∈ I.offDiag ↔ p.swap ∈ I.offDiag
  simp only [Finset.mem_offDiag, Prod.fst_swap, Prod.snd_swap]
  exact ⟨fun h => ⟨h.2.1, h.1, h.2.2.symm⟩, fun h => ⟨h.2.1, h.1, h.2.2.symm⟩⟩

theorem offAvg_signedRaw (N : ℕ) (I : Finset Ang) (P Q : Ang → ℂ) :
    offAvg I (signedRaw N P Q) = offAvg I (fun p => raw N (signedAngle p) P Q) :=
  offAvg_swap I (fun p => raw N (signedAngle p) P Q)

/-- The signed **real physical form**, averaged over ordered pairs, equals the positive-angle
average times the exact off-diagonal mass. The angle values themselves need not be positive. -/
theorem offAvg_signed_form {l : ℕ} (B : PrimeBand l) (N : ℕ) (g h : RF) :
    offAvg B.reps (fun p => form N (signedAngle p) g g h h) =
      pairMass B.reps * avg B.angles (fun a => form N a g g h h) := by
  unfold PrimeBand.angles
  rw [← offDiag_eq_filter]
  exact offAvg_signed_eq_angle_mean B.reps B.prime B.norm_inj (fun a => form N a g g h h)
    (fun r s => form_neg_snd N r s g h)

theorem offAvg_physical_form {l : ℕ} (B : PrimeBand l) (N : ℕ) (g h : RF) :
    offAvg B.reps (fun p => form N (signedAngle p.swap) g g h h) =
      pairMass B.reps * avg B.angles (fun a => form N a g g h h) :=
  (offAvg_swap B.reps (fun p => form N (signedAngle p) g g h h)).trans (offAvg_signed_form B N g h)

/-- Exact common-model lower bound, including the unscaled physical normalization, the
coefficient mass `K²`, and the omitted diagonal. This is the f358/f396 join. -/
theorem AtomComparison.normalized_lower {N l K : ℕ} {B : PrimeBand l} {M : ScalarModel}
    {err : ℝ} {g h : RF} (cmp : AtomComparison N B.reps M err)
    (hI : 1 < B.reps.card) (hN : 1 ≤ N) (hK : 2 ≤ K) (herr : 0 ≤ err)
    (sg : supp (pos N) g) (sh : supp (pos N) h) (lg : l2sq N g ≤ 4) (lh : l2sq N h ≤ 4)
    (cg : Cheap N g K) (ch : Cheap N h K) :
    (boxMass N)^2 * (mean N g * mean N h)^2 - (K : ℝ)^4 * (4*err + err^2 + 1/B.reps.card) ≤
      boxMass N * pairMass B.reps * avg B.angles (fun a => form N a g g h h) := by
  obtain ⟨n, w, α, c, β, γ, hw, _, hpair, hmean⟩ := exists_expansion sg sh cg ch
  let P (j : Fin n) := atom N (α j) (c j) (β j) (γ j)
  let G (j : Fin n) := M (α j) (c j) (β j) (γ j)
  have hc := boxMass_bounds hN
  have hk : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hbound : |boxMass N * (mean N g * mean N h)| ≤ (K : ℝ)^2 := calc
    _ = boxMass N * (|mean N g| * |mean N h|) := by
      rw [abs_mul, abs_of_nonneg (by linarith [hc.1] : 0 ≤ boxMass N), abs_mul]
    _ ≤ 1*(2*2) := mul_le_mul hc.2
      (mul_le_mul (abs_mean_le_two sg lg) (abs_mean_le_two sh lh) (abs_nonneg _) (by norm_num))
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) zero_le_one
    _ ≤ _ := by simpa only [one_mul, sq] using mul_le_mul hk hk (by norm_num) (Nat.cast_nonneg K)
  have hw' : (∑ i, ‖w i‖) ≤ (K : ℝ)^2 := by simpa only [sq] using hw
  have hb := GramTransfer8.density_normalized_lower (M := G) (m := fun j => atomMean N (P j))
    (raw := fun j j' => signedRaw N (P j) (P j')) (d := boxMass N)
    hI (modelBox_nonempty N) herr hw'
    (fun j => cmp.bound (α j) (c j) (β j) (γ j))
    (fun j => cmp.singleton (α j) (c j) (β j) (γ j))
    (fun j j' => cmp.pair (α j) (c j) (β j) (γ j) (α j') (c j') (β j') (γ j'))
    (fun p _ => hpair (signedAngle p.swap)) hmean hbound (offAvg_physical_form B N g h)
  simpa only [← pow_mul, mul_div_assoc, pairMass] using hb

/-- Remove the common lattice density and pair mass from the *whole signed bound*.
In particular, this step does not replace `t*F` by `F` for a possibly negative `F`. -/
private theorem unscale {c t μ loss F : ℝ} (hc : 1/25 ≤ c) (ht : 1/2 ≤ t) (ht' : t ≤ 1)
    (hL : 0 ≤ loss) (bound : c^2 * μ^2 - loss ≤ c*t*F) : 1/25 * μ^2 - 50*loss ≤ F := by
  have hc₀ : 0 < c := lt_of_lt_of_le (by norm_num) hc
  have ht₀ : 0 < t := lt_of_lt_of_le (by norm_num) ht
  have hs : 1/25*(c*t) ≤ c^2 := calc
    _ ≤ 1/25*c := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hc₀.le ht') (by norm_num)
    _ ≤ c*c := mul_le_mul_of_nonneg_right hc hc₀.le
    _ = _ := (sq c).symm
  have h50 : 1 ≤ 50*(c*t) := by
    linarith only [mul_le_mul hc ht (by norm_num : (0:ℝ) ≤ 1/2) hc₀.le]
  apply (mul_le_mul_iff_right₀ (mul_pos hc₀ ht₀)).mp
  nlinarith only [bound, mul_le_mul_of_nonneg_right hs (sq_nonneg μ),
    mul_le_mul_of_nonneg_right h50 hL]

/-- A single level, with explicit polynomial budget. `model_budget` pays the diagonal from
`l² ≤ K*#I`; the `K⁴` is coefficient mass, not the number of atoms. -/
theorem gram_bound_of_atomComparison {l K A : ℕ} {B : PrimeBand l} {M : ScalarModel}
    {err : ℝ} {g h : RF} (cmp : AtomComparison (bigN l) B.reps M err)
    (hK : 2 ≤ K) (hen : B.enough K) (hroom : K^(A+14) ≤ l)
    (herr : 0 ≤ err) (hε : err ≤ (K : ℝ)^A/l)
    (sg : supp (pos (bigN l)) g) (sh : supp (pos (bigN l)) h)
    (lg : l2sq (bigN l) g ≤ 4) (lh : l2sq (bigN l) h ≤ 4)
    (cg : Cheap (bigN l) g K) (ch : Cheap (bigN l) h K) :
    1/25 * (mean (bigN l) g * mean (bigN l) h)^2 - (K : ℝ)⁻¹ ≤
      avg B.angles (fun a => form (bigN l) a g g h h) := by
  have hk : 0 < K := by omega
  have hKl : K ≤ l := by
    simpa only [pow_one] using (Nat.pow_le_pow_right hk (show 1 ≤ A+14 by omega)).trans hroom
  have hl := hk.trans_le hKl
  have hlr : 0 < (l : ℝ) := Nat.cast_pos.mpr hl
  have hN : 1 ≤ bigN l := pow_pos hl _
  have hI := enough_card hen hK hKl
  have ht := pairMass_bounds hI
  have hnorm := cmp.normalized_lower hI hN hK herr sg sh lg lh cg ch
  have hF := unscale (loss := (K:ℝ)^4*(4*err+err^2+1/B.reps.card))
    (boxMass_bounds hN).1 ht.1 ht.2 (by positivity) hnorm
  have hAl : (K : ℝ)^A ≤ l := by
    exact_mod_cast (Nat.pow_le_pow_right hk (show A ≤ A+14 by omega)).trans hroom
  have herr₁ := hε.trans ((div_le_one₀ hlr).mpr hAl)
  have hK₂ : (4 : ℝ) ≤ (K : ℝ)^2 := by
    exact_mod_cast ((show 4 = 2^2 by decide) ▸ Nat.pow_le_pow_left hK 2)
  have hsc : 4*(K : ℝ)^4*err ≤ (K : ℝ)^(A+6)/l := calc
    _ ≤ (K : ℝ)^2 * (K : ℝ)^4 * ((K : ℝ)^A/l) := by gcongr
    _ = _ := by rw [pow_add]; ring
  have hb := model_budget (A := A+6) hK (by simpa only [Nat.add_assoc] using hroom) hsc
    (enough_one_div_card hen hl)
  have hsq : err^2 ≤ err := by nlinarith only [mul_nonneg herr (sub_nonneg.mpr herr₁)]
  have hpay : 50*((K : ℝ)^4*(4*err+err^2+1/B.reps.card)) ≤
      66*(4*(K : ℝ)^4*err)+50*((K : ℝ)^4/B.reps.card) := by
    rw [div_eq_mul_inv ((K:ℝ)^4), one_div]
    linarith only [mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ (K:ℝ)^4),
      mul_nonneg (by positivity : 0 ≤ (K:ℝ)^4) herr]
  exact (sub_le_sub_left (hpay.trans hb) _).trans hF

/-- Conditional END interface. The witnesses are `max S (A+14)` and `1/25`.
No conditional theorem identifying models for already-weighted sums is required. -/
theorem gramLaw_of_atomLaw {M : ℕ → ScalarModel} (law : AtomLaw M) : GramLaw := by
  obtain ⟨S, A, hlaw⟩ := law
  refine ⟨max S (A+14), 1/25, by norm_num, ?_⟩
  intro l K B hb hen hl g h sg sh lg lh cg ch
  have hk : 0 < K := lt_of_lt_of_le (by decide : 0 < 2) hb.1
  have hS := (Nat.pow_le_pow_right hk (le_max_left S (A+14))).trans hl
  have hA := (Nat.pow_le_pow_right hk (le_max_right S (A+14))).trans hl
  exact gram_bound_of_atomComparison (hlaw l K B hb hen hS) hb.1 hen hA (by positivity) le_rfl
    sg sh lg lh cg ch

end
end E773.GramEnd4
