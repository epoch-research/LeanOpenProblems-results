import Mathlib

/-!
# Finite Gram positivity on a common model space

`I` is a finset of representatives; `Z` is a finset of points, for example a disk of
Gaussian integers. Every `G i` is evaluated on the *same* `z`. There is no group,
rank, or independence assumption. `offAvg` always has denominator `I.card ^ 2`,
not `I.offDiag.card`. All averages use ordinary sums divided by cardinalities.
-/

namespace E773.GramPositive

noncomputable section

open scoped BigOperators ComplexConjugate

variable {ι ζ α κ : Type*}

/-- Uniform finite average. On real functions this is definitionally sum/card. -/
def meanOn {K : Type*} [DivisionSemiring K] (S : Finset α) (f : α → K) : K :=
  (∑ x ∈ S, f x) / (S.card : K)

/-- The actual rectangular mean, not the mean of the absolute values. -/
def jointMean (I : Finset ι) (Z : Finset ζ) (G : ι → ζ → ℂ) : ℂ :=
  meanOn (I ×ˢ Z) (fun p => G p.1 p.2)

/-- A complex entry of the model Gram matrix. -/
def gramEntry (Z : Finset ζ) (G : ι → ζ → ℂ) (p : ι × ι) : ℂ :=
  meanOn Z (fun z => G p.1 z * conj (G p.2 z))

/-- Sum over **ordered distinct** pairs divided by the number of **all** ordered pairs. -/
def offAvg {K : Type*} [DivisionSemiring K] (I : Finset ι) (F : ι × ι → K) : K :=
  (∑ p ∈ I.offDiag, F p) / (I.card : K) ^ 2

/-- Real, square-normalized off-diagonal of the Gram matrix. -/
def offGram (I : Finset ι) (Z : Finset ζ) (G : ι → ζ → ℂ) : ℝ :=
  offAvg I (fun p => (gramEntry Z G p).re)

/-- The omitted diagonal, with the same square normalization. -/
def diagTerm (I : Finset ι) (Z : Finset ζ) (G : ι → ζ → ℂ) : ℝ :=
  (∑ i ∈ I, meanOn Z (fun z => ‖G i z‖ ^ 2)) / (I.card : ℝ) ^ 2

theorem jointMean_eq_rows (I : Finset ι) (Z : Finset ζ) (G : ι → ζ → ℂ) :
    jointMean I Z G = meanOn I (fun i => meanOn Z (G i)) := by
  simpa only [jointMean, meanOn, ← Finset.expect_eq_sum_div_card] using
    Finset.expect_product' I Z G

theorem jointMean_eq_cols (I : Finset ι) (Z : Finset ζ) (G : ι → ζ → ℂ) :
    jointMean I Z G = meanOn Z (fun z => meanOn I (fun i => G i z)) := by
  rw [jointMean_eq_rows]
  simpa only [meanOn, ← Finset.expect_eq_sum_div_card] using Finset.expect_comm I Z G

@[simp] theorem re_meanOn (S : Finset α) (f : α → ℂ) :
    (meanOn S f).re = meanOn S (fun x => (f x).re) := by simp [meanOn]

private theorem sum_meanOn (I : Finset ι) (Z : Finset ζ) (f : ι → ζ → ℝ) :
    (∑ i ∈ I, meanOn Z (f i)) = meanOn Z (fun z => ∑ i ∈ I, f i z) := by
  simp only [meanOn, ← Finset.sum_div, Finset.sum_comm (s := I) (t := Z)]

private theorem meanOn_add (S : Finset α) (f g : α → ℝ) :
    meanOn S (fun x => f x + g x) = meanOn S f + meanOn S g := by
  simp [meanOn, Finset.sum_add_distrib, add_div]

private theorem meanOn_div (S : Finset α) (f : α → ℝ) (d : ℝ) :
    meanOn S f / d = meanOn S (fun x => f x / d) := by
  simp only [meanOn, ← Finset.sum_div, div_right_comm (∑ x ∈ S, f x) (S.card : ℝ) d]

theorem norm_meanOn_le (S : Finset α) (f : α → ℂ) :
    ‖meanOn S f‖ ≤ meanOn S (fun x => ‖f x‖) := by
  simp only [meanOn, norm_div, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (norm_sum_le S f) (Nat.cast_nonneg _)

/-- Finite Jensen for the complex squared norm; valid even for an empty finset. -/
theorem jensen (S : Finset α) (f : α → ℂ) :
    ‖meanOn S f‖ ^ 2 ≤ meanOn S (fun x => ‖f x‖ ^ 2) :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_meanOn_le S f) 2).trans
    (sum_div_card_sq_le_sum_sq_div_card (s := S) (f := fun x => ‖f x‖))

/-- The full pair sum is a squared norm before averaging over points. -/
theorem sum_gram (I : Finset ι) (g : ι → ℂ) :
    (∑ p ∈ I ×ˢ I, (g p.1 * conj (g p.2)).re) = ‖∑ i ∈ I, g i‖ ^ 2 := by
  rw [← Complex.re_sum, Finset.sum_product, ← Finset.sum_mul_sum I I g (fun i => conj (g i)),
    ← map_sum,
    Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- The exact pointwise off-diagonal plus diagonal identity. -/
theorem sum_offDiag_add_diag (I : Finset ι) (g : ι → ℂ) :
    (∑ p ∈ I.offDiag, (g p.1 * conj (g p.2)).re) + (∑ i ∈ I, ‖g i‖ ^ 2) =
      ‖∑ i ∈ I, g i‖ ^ 2 := by
  classical
  have hd : (∑ p ∈ I.diag, (g p.1 * conj (g p.2)).re) = ∑ i ∈ I, ‖g i‖ ^ 2 := by
    rw [Finset.diag, Finset.sum_map]
    change (∑ i ∈ I, (g i * conj (g i)).re) = _
    simp only [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [← hd, add_comm, ← Finset.sum_union (Finset.disjoint_diag_offDiag I),
    Finset.diag_union_offDiag, sum_gram]

/-- The normalized Gram identity, including the **exact** discarded diagonal. -/
theorem offGram_add_diagTerm (I : Finset ι) (Z : Finset ζ) (G : ι → ζ → ℂ) :
    offGram I Z G + diagTerm I Z G = meanOn Z (fun z => ‖meanOn I (fun i => G i z)‖ ^ 2) := by
  unfold offGram offAvg diagTerm gramEntry
  simp_rw [re_meanOn]
  rw [← add_div, sum_meanOn, sum_meanOn, ← meanOn_add, meanOn_div]
  apply congrArg (meanOn Z)
  funext z
  rw [sum_offDiag_add_diag I (fun i => G i z)]
  simp only [meanOn, norm_div, Complex.norm_natCast, div_pow]

private theorem meanOn_le_const {S : Finset α} (hS : S.Nonempty) {f : α → ℝ} {c : ℝ}
    (h : ∀ x ∈ S, f x ≤ c) : meanOn S f ≤ c := by
  apply (div_le_iff₀ (Nat.cast_pos.mpr hS.card_pos)).mpr
  simpa [nsmul_eq_mul, mul_comm] using Finset.sum_le_sum h

/-- The diagonal costs at most `B² / |I|`, not `B²`. -/
theorem diagTerm_le {I : Finset ι} {Z : Finset ζ} {G : ι → ζ → ℂ} {B : ℝ}
    (hI : I.Nonempty) (hZ : Z.Nonempty) (hG : ∀ i ∈ I, ∀ z ∈ Z, ‖G i z‖ ≤ B) :
    diagTerm I Z G ≤ B ^ 2 / (I.card : ℝ) := by
  have h (i) (hi : i ∈ I) : meanOn Z (fun z => ‖G i z‖ ^ 2) ≤ B ^ 2 :=
    meanOn_le_const hZ fun z hz => pow_le_pow_left₀ (norm_nonneg _) (hG i hi z hz) 2
  calc
    diagTerm I Z G ≤ (∑ _i ∈ I, B ^ 2) / (I.card : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum h) (sq_nonneg _)
    _ = B ^ 2 / (I.card : ℝ) := by
      have hn : (I.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr hI.card_pos).ne'
      simp only [Finset.sum_const, nsmul_eq_mul]
      field_simp

/-- Gram positivity with the true rectangular mean. -/
theorem offGram_ge_jointMean {I : Finset ι} {Z : Finset ζ} {G : ι → ζ → ℂ} {B : ℝ}
    (hI : I.Nonempty) (hZ : Z.Nonempty) (hG : ∀ i ∈ I, ∀ z ∈ Z, ‖G i z‖ ≤ B) :
    ‖jointMean I Z G‖ ^ 2 - B ^ 2 / (I.card : ℝ) ≤ offGram I Z G := by
  have hj := jensen Z (fun z => meanOn I (fun i => G i z))
  rw [← jointMean_eq_cols, ← offGram_add_diagTerm] at hj
  linarith [diagTerm_le hI hZ hG]

/-- Sharper positive-part form of the estimate with an approximate complex mean. -/
theorem offGram_lower_posPart {I : Finset ι} {Z : Finset ζ} {G : ι → ζ → ℂ}
    {B ε : ℝ} {m : ℂ} (hI : I.Nonempty) (hZ : Z.Nonempty)
    (hG : ∀ i ∈ I, ∀ z ∈ Z, ‖G i z‖ ≤ B) (hm : ‖jointMean I Z G - m‖ ≤ ε) :
    (max 0 (‖m‖ - ε)) ^ 2 - B ^ 2 / (I.card : ℝ) ≤ offGram I Z G := by
  have h : max 0 (‖m‖ - ε) ≤ ‖jointMean I Z G‖ :=
    max_le (norm_nonneg _) (by linarith [norm_le_insert (jointMean I Z G) m])
  exact (sub_le_sub_right (pow_le_pow_left₀ (le_max_left _ _) h 2) _).trans
    (offGram_ge_jointMean hI hZ hG)

/-- Requested polynomial-error version, with no reality or sign assumption on `m`. -/
theorem offGram_lower {I : Finset ι} {Z : Finset ζ} {G : ι → ζ → ℂ} {B ε : ℝ} {m : ℂ}
    (hI : I.Nonempty) (hZ : Z.Nonempty) (hG : ∀ i ∈ I, ∀ z ∈ Z, ‖G i z‖ ≤ B)
    (hm : ‖jointMean I Z G - m‖ ≤ ε) :
    ‖m‖ ^ 2 - (2 * ‖m‖ + ε) * ε - B ^ 2 / (I.card : ℝ) ≤ offGram I Z G := by
  have hd : ‖m‖ - ‖jointMean I Z G‖ ≤ ε := by linarith [norm_le_insert (jointMean I Z G) m]
  have h : ‖m‖ ^ 2 - (2 * ‖m‖ + ε) * ε ≤ ‖jointMean I Z G‖ ^ 2 := by
    nlinarith [sq_nonneg (‖jointMean I Z G‖ - ‖m‖), sq_nonneg ε,
      mul_le_mul_of_nonneg_left hd (norm_nonneg m)]
  exact (sub_le_sub_right h _).trans (offGram_ge_jointMean hI hZ hG)

/-! ## Transfer from the model to actual quantities -/

/-- Uniform row-mean estimates imply the hypothesis on the rectangular mean. -/
theorem jointMean_close_of_rows {I : Finset ι} {Z : Finset ζ} {G : ι → ζ → ℂ}
    {m : ℂ} {ε : ℝ} (hI : I.Nonempty) (h : ∀ i ∈ I, ‖meanOn Z (G i) - m‖ ≤ ε) :
    ‖jointMean I Z G - m‖ ≤ ε := by
  have he : jointMean I Z G - m = meanOn I (fun i => meanOn Z (G i) - m) := by
    rw [jointMean_eq_rows]
    simp only [meanOn, ← Finset.expect_eq_sum_div_card, Finset.expect_sub_distrib,
      Finset.expect_const hI]
  rw [he]
  exact (norm_meanOn_le _ _).trans (meanOn_le_const hI h)

/-- Reversing an ordered pair conjugates its model correlation. -/
theorem gramEntry_swap (Z : Finset ζ) (G : ι → ζ → ℂ) (p : ι × ι) :
    gramEntry Z G p.swap = conj (gramEntry Z G p) := by
  simp [gramEntry, meanOn, map_sum, mul_comm]

@[simp] theorem re_offAvg (I : Finset ι) (F : ι × ι → ℂ) :
    (offAvg I F).re = offAvg I (fun p => (F p).re) := by
  simp only [offAvg, ← Nat.cast_pow, Complex.div_natCast_re, Complex.re_sum]

theorem offAvg_sub {K : Type*} [DivisionRing K] (I : Finset ι) (F H : ι × ι → K) :
    offAvg I (fun p => F p - H p) = offAvg I F - offAvg I H := by
  simp only [offAvg, Finset.sum_sub_distrib, sub_div]

/-- Black-box transfer: `actual` can itself already be an aggregate. -/
theorem actual_lower_of_close {I : Finset ι} {Z : Finset ζ} {G : ι → ζ → ℂ}
    {B ε δ actual : ℝ} {m : ℂ} (hI : I.Nonempty) (hZ : Z.Nonempty)
    (hG : ∀ i ∈ I, ∀ z ∈ Z, ‖G i z‖ ≤ B) (hm : ‖jointMean I Z G - m‖ ≤ ε)
    (hδ : |actual - offGram I Z G| ≤ δ) :
    ‖m‖ ^ 2 - (2 * ‖m‖ + ε) * ε - B ^ 2 / (I.card : ℝ) - δ ≤ actual := by
  linarith [(abs_le.mp hδ).1, offGram_lower hI hZ hG hm]

/-- For a complex comparison, only the *aggregate* error must be small; cancellation is allowed. -/
theorem actual_lower_of_complex_close {I : Finset ι} {Z : Finset ζ} {G : ι → ζ → ℂ}
    {A : ι × ι → ℂ} {B ε δ : ℝ} {m : ℂ} (hI : I.Nonempty) (hZ : Z.Nonempty)
    (hG : ∀ i ∈ I, ∀ z ∈ Z, ‖G i z‖ ≤ B) (hm : ‖jointMean I Z G - m‖ ≤ ε)
    (hδ : ‖offAvg I A - offAvg I (gramEntry Z G)‖ ≤ δ) :
    ‖m‖ ^ 2 - (2 * ‖m‖ + ε) * ε - B ^ 2 / (I.card : ℝ) - δ ≤ offAvg I (fun p => (A p).re) := by
  apply actual_lower_of_close hI hZ hG hm
  simpa only [Complex.sub_re, re_offAvg, offGram] using
    (Complex.abs_re_le_norm (offAvg I A - offAvg I (gramEntry Z G))).trans hδ

theorem offAvg_mono {I : Finset ι} {F H : ι × ι → ℝ} (h : ∀ p ∈ I.offDiag, F p ≤ H p) :
    offAvg I F ≤ offAvg I H := div_le_div_of_nonneg_right (Finset.sum_le_sum h) (sq_nonneg _)

/-- Nonuniform pair errors may instead be controlled in square-normalized `L¹`. -/
theorem norm_offAvg_sub_le (I : Finset ι) (F H : ι × ι → ℂ) :
    ‖offAvg I F - offAvg I H‖ ≤ offAvg I (fun p => ‖F p - H p‖) := by
  rw [← offAvg_sub]
  simp only [offAvg, norm_div, norm_pow, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (norm_sum_le _ _) (sq_nonneg _)

theorem actual_lower_of_L1 {I : Finset ι} {Z : Finset ζ} {G : ι → ζ → ℂ}
    {A : ι × ι → ℂ} {B ε δ : ℝ} {m : ℂ} (hI : I.Nonempty) (hZ : Z.Nonempty)
    (hG : ∀ i ∈ I, ∀ z ∈ Z, ‖G i z‖ ≤ B) (hm : ‖jointMean I Z G - m‖ ≤ ε)
    (hδ : offAvg I (fun p => ‖A p - gramEntry Z G p‖) ≤ δ) :
    ‖m‖ ^ 2 - (2 * ‖m‖ + ε) * ε - B ^ 2 / (I.card : ℝ) - δ ≤ offAvg I (fun p => (A p).re) :=
  actual_lower_of_complex_close hI hZ hG hm ((norm_offAvg_sub_le _ _ _).trans hδ)

/-- Pull a finite weighted atom expansion through the off-diagonal average. -/
theorem offAvg_weighted_sum (I : Finset ι) (T : Finset α) (c : α → ℂ) (F : α → ι × ι → ℂ) :
    offAvg I (fun p => ∑ t ∈ T, c t * F t p) = ∑ t ∈ T, c t * offAvg I (F t) := by
  unfold offAvg
  rw [Finset.sum_comm, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro t _
  rw [← Finset.mul_sum, mul_div_assoc]

/-- It suffices to compare atom terms *after* averaging ordered pairs and *before* weighting. -/
theorem norm_offAvg_weighted_sub_le (I : Finset ι) (T : Finset α) (c : α → ℂ)
    (F H : α → ι × ι → ℂ) (δ : α → ℝ) (h : ∀ t ∈ T, ‖offAvg I (F t) - offAvg I (H t)‖ ≤ δ t) :
    ‖offAvg I (fun p => ∑ t ∈ T, c t * F t p) - offAvg I (fun p => ∑ t ∈ T, c t * H t p)‖ ≤
      ∑ t ∈ T, ‖c t‖ * δ t := by
  rw [offAvg_weighted_sum, offAvg_weighted_sum, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t ht => ?_)
  rw [← mul_sub, norm_mul]
  exact mul_le_mul_of_nonneg_left (h t ht) (norm_nonneg _)

/-! ## Ordered pairs versus actual angle averages -/

/-- Match the alternative filtered-product spelling of ordered distinct pairs. -/
theorem offDiag_eq_filter [DecidableEq ι] (I : Finset ι) :
    I.offDiag = (I ×ˢ I).filter (fun p => p.1 ≠ p.2) := by
  ext p
  simp only [Finset.mem_offDiag, Finset.mem_filter, Finset.mem_product, and_assoc]

/-- Mass of the off-diagonal under the uniform distribution on **all** pairs. -/
theorem offDiag_mass (I : Finset ι) :
    (I.offDiag.card : ℝ) / (I.card : ℝ) ^ 2 = ((I.card : ℝ) - 1) / (I.card : ℝ) := by
  rw [Finset.offDiag_card, Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul]
  by_cases hn : (I.card : ℝ) = 0
  · simp [hn]
  · field_simp

theorem offAvg_const (I : Finset ι) (c : ℝ) :
    offAvg I (fun _ => c) = (((I.card : ℝ) - 1) / (I.card : ℝ)) * c := by
  rw [← offDiag_mass, div_mul_eq_mul_div]
  simp [offAvg]

/-- Distinguish an off-diagonal conditional expectation from its square-normalized sum. -/
theorem offAvg_eq_mass_mul_meanOn (I : Finset ι) (F : ι × ι → ℝ) :
    offAvg I F = (((I.card : ℝ) - 1) / (I.card : ℝ)) * meanOn I.offDiag F := by
  rw [← offDiag_mass, div_mul_eq_mul_div, meanOn, ← Finset.expect_eq_sum_div_card,
    Finset.card_mul_expect, offAvg]

theorem abs_offAvg_sub_le (I : Finset ι) (F H : ι × ι → ℝ) :
    |offAvg I F - offAvg I H| ≤ offAvg I (fun p => |F p - H p|) := by
  rw [← offAvg_sub]
  simp only [offAvg, abs_div, abs_of_nonneg (sq_nonneg (I.card : ℝ))]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (sq_nonneg _)

/-- Uniform *real-part* pair errors lose only their off-diagonal mass times `δ`. -/
theorem actual_lower_of_pairwise {I : Finset ι} {Z : Finset ζ} {G : ι → ζ → ℂ} {A : ι × ι → ℝ}
    {B ε δ : ℝ} {m : ℂ} (hI : I.Nonempty) (hZ : Z.Nonempty)
    (hG : ∀ i ∈ I, ∀ z ∈ Z, ‖G i z‖ ≤ B) (hm : ‖jointMean I Z G - m‖ ≤ ε)
    (hδ : ∀ p ∈ I.offDiag, |A p - (gramEntry Z G p).re| ≤ δ) :
    ‖m‖ ^ 2 - (2 * ‖m‖ + ε) * ε - B ^ 2 / (I.card : ℝ) -
      (((I.card : ℝ) - 1) / (I.card : ℝ)) * δ ≤ offAvg I A := by
  apply actual_lower_of_close hI hZ hG hm
  exact (abs_offAvg_sub_le I A (fun p => (gramEntry Z G p).re)).trans
    ((offAvg_mono hδ).trans_eq (offAvg_const I δ))

section Angles

variable [DecidableEq κ]

/-- If reversal preserves angle and angle determines its unordered pair, the fibers are
exactly two on the image. Symmetry by itself would not suffice. -/
theorem fiber_two_of_swap {I : Finset ι} {a : ι × ι → κ}
    (hswap : ∀ p ∈ I.offDiag, a p.swap = a p)
    (hsep : ∀ p ∈ I.offDiag, ∀ q ∈ I.offDiag, a q = a p → q = p ∨ q = p.swap)
    (θ : κ) (hθ : θ ∈ I.offDiag.image a) : (I.offDiag.filter (fun p => a p = θ)).card = 2 := by
  classical
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hθ
  obtain ⟨h₁, h₂, hne⟩ := Finset.mem_offDiag.mp hp
  have hsw : p.swap ∈ I.offDiag := Finset.mem_offDiag.mpr ⟨h₂, h₁, hne.symm⟩
  have hf : I.offDiag.filter (fun q => a q = a p) = {p, p.swap} := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hq, he⟩
      exact hsep p hp q hq he
    · rintro (rfl | rfl)
      · exact ⟨hp, rfl⟩
      · exact ⟨hsw, hswap p hp⟩
  rw [hf]
  exact Finset.card_pair fun he => hne (congrArg Prod.fst he)

/-- Exact counting identity on the represented angles (no claim about unrepresented angles). -/
theorem card_pairs_eq_twice_angles (I : Finset ι) (a : ι × ι → κ)
    (h₂ : ∀ θ ∈ I.offDiag.image a, (I.offDiag.filter (fun p => a p = θ)).card = 2) :
    I.offDiag.card = 2 * (I.offDiag.image a).card := by
  calc
    _ = _ := Finset.card_eq_sum_card_image a I.offDiag
    _ = ∑ _θ ∈ I.offDiag.image a, 2 := Finset.sum_congr rfl h₂
    _ = _ := by simp [Nat.mul_comm]

/-- The sum over actual angles counts each unoriented angle once rather than twice. -/
theorem sum_pairs_eq_twice_angles (I : Finset ι) (a : ι × ι → κ)
    (h₂ : ∀ θ ∈ I.offDiag.image a, (I.offDiag.filter (fun p => a p = θ)).card = 2) (F : κ → ℝ) :
    (∑ p ∈ I.offDiag, F (a p)) = 2 * ∑ θ ∈ I.offDiag.image a, F θ := by
  have hmap : ∀ p ∈ I.offDiag, a p ∈ I.offDiag.image a := fun p hp => Finset.mem_image_of_mem a hp
  rw [← Finset.sum_fiberwise_of_maps_to' hmap F, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro θ hθ
  rw [Finset.sum_const, h₂ θ hθ, nsmul_eq_mul, Nat.cast_ofNat]

/-- Normalizing by the actual numbers of distinct pairs and angles yields identical means. -/
theorem mean_pairs_eq_mean_angles (I : Finset ι) (a : ι × ι → κ)
    (h₂ : ∀ θ ∈ I.offDiag.image a, (I.offDiag.filter (fun p => a p = θ)).card = 2) (F : κ → ℝ) :
    meanOn I.offDiag (fun p => F (a p)) = meanOn (I.offDiag.image a) F := by
  unfold meanOn
  rw [sum_pairs_eq_twice_angles I a h₂ F, card_pairs_eq_twice_angles I a h₂,
    Nat.cast_mul, Nat.cast_ofNat, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]

/-- Exact comparison for square normalization: the multiplicity two cancels, leaving
`(n-1)/n`. This equality is signed and valid even for zero or one representative. -/
theorem offAvg_eq_angle_mean (I : Finset ι) (a : ι × ι → κ)
    (h₂ : ∀ θ ∈ I.offDiag.image a, (I.offDiag.filter (fun p => a p = θ)).card = 2) (F : κ → ℝ) :
    offAvg I (fun p => F (a p)) = (((I.card : ℝ) - 1) / (I.card : ℝ)) *
      meanOn (I.offDiag.image a) F := by
  rw [offAvg_eq_mass_mul_meanOn, mean_pairs_eq_mean_angles I a h₂ F]

/-- Transfer to the true signed angle average. Undoing square normalization requires
at least two representatives, and multiplies the *entire* lower bound by `n/(n-1)`. -/
theorem angle_lower_of_close {I : Finset ι} {Z : Finset ζ} {G : ι → ζ → ℂ} {B ε δ : ℝ} {m : ℂ}
    (a : ι × ι → κ) (F : κ → ℝ) (hI : 1 < I.card) (hZ : Z.Nonempty)
    (h₂ : ∀ θ ∈ I.offDiag.image a, (I.offDiag.filter (fun p => a p = θ)).card = 2)
    (hG : ∀ i ∈ I, ∀ z ∈ Z, ‖G i z‖ ≤ B) (hm : ‖jointMean I Z G - m‖ ≤ ε)
    (hδ : |offAvg I (fun p => F (a p)) - offGram I Z G| ≤ δ) :
    ((I.card : ℝ) / ((I.card : ℝ) - 1)) *
      (‖m‖ ^ 2 - (2 * ‖m‖ + ε) * ε - B ^ 2 / (I.card : ℝ) - δ) ≤ meanOn (I.offDiag.image a) F := by
  have hn : 1 < (I.card : ℝ) := by exact_mod_cast hI
  have hn₀ : (I.card : ℝ) ≠ 0 := (lt_trans zero_lt_one hn).ne'
  have hd : 0 < (I.card : ℝ) - 1 := sub_pos.mpr hn
  have h := actual_lower_of_close (Finset.card_pos.mp (by omega)) hZ hG hm hδ
  rw [offAvg_eq_angle_mean I a h₂ F] at h
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left h (show 0 ≤ (I.card : ℝ) / ((I.card : ℝ) - 1) by positivity)
    _ = _ := by field_simp

end Angles

/-! ### Concrete integer orientations

The unsigned map below is `(dot, |det|)`, the spin used for the actual angle set.
No primeness input is needed except to verify the exact fibers; that verification
uses just primality and injectivity of the representatives' squared lengths.
-/

/-- Integer coordinates of `b * conj(c)` at `p = (b,c)`. -/
def signedAngle (p : (ℤ × ℤ) × (ℤ × ℤ)) : ℤ × ℤ :=
  (p.1.1 * p.2.1 + p.1.2 * p.2.2, p.1.2 * p.2.1 - p.1.1 * p.2.2)

/-- Orientation after forgetting the sign of the second coordinate. -/
def absAngle (p : (ℤ × ℤ) × (ℤ × ℤ)) : ℤ × ℤ := ((signedAngle p).1, |(signedAngle p).2|)

theorem signedAngle_swap (p : (ℤ × ℤ) × (ℤ × ℤ)) :
    signedAngle p.swap = ((signedAngle p).1, -(signedAngle p).2) := by
  ext <;> dsimp [signedAngle] <;> ring

theorem absAngle_swap (p : (ℤ × ℤ) × (ℤ × ℤ)) : absAngle p.swap = absAngle p := by
  simp only [absAngle, signedAngle_swap, abs_neg]

/-- Squared Euclidean length in integer coordinates. -/
def normD (b : ℤ × ℤ) : ℤ := b.1 ^ 2 + b.2 ^ 2

private theorem normD_nonneg (b : ℤ × ℤ) : 0 ≤ normD b := add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem normD_absAngle (p : (ℤ × ℤ) × (ℤ × ℤ)) :
    normD (absAngle p) = normD p.1 * normD p.2 := by
  dsimp [normD, absAngle, signedAngle]
  rw [sq_abs]
  ring

private theorem prime_mul_rigid {a b c d : ℕ} (ha : a.Prime) (hc : c.Prime) (hd : d.Prime)
    (he : a * b = c * d) : (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have hdiv : a ∣ c * d := he ▸ dvd_mul_right a b
  rcases ha.dvd_mul.mp hdiv with h | h
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq ha hc).mp h
    exact Or.inl ⟨rfl, Nat.eq_of_mul_eq_mul_left ha.pos he⟩
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq ha hd).mp h
    rw [Nat.mul_comm c a] at he
    exact Or.inr ⟨rfl, Nat.eq_of_mul_eq_mul_left ha.pos he⟩

/-- **Not a fiber assumption**: prime, injectively labelled squared lengths imply the
actual unsigned integer angle has exactly two off-diagonal preimages. -/
theorem absAngle_fiber_two (I : Finset (ℤ × ℤ)) (hp : ∀ b ∈ I, (normD b).toNat.Prime)
    (hinj : ∀ b ∈ I, ∀ c ∈ I, normD b = normD c → b = c) (θ : ℤ × ℤ)
    (hθ : θ ∈ I.offDiag.image absAngle) : (I.offDiag.filter (fun p => absAngle p = θ)).card = 2 := by
  apply fiber_two_of_swap (fun p _ => absAngle_swap p) _ θ hθ
  intro p h₁ q h₂ he
  obtain ⟨hp₁, hp₂, _⟩ := Finset.mem_offDiag.mp h₁
  obtain ⟨hq₁, hq₂, _⟩ := Finset.mem_offDiag.mp h₂
  have he' : (normD q.1).toNat * (normD q.2).toNat = (normD p.1).toNat * (normD p.2).toNat := by
    simpa only [normD_absAngle, Int.toNat_mul (normD_nonneg _) (normD_nonneg _)] using
      congrArg (fun u => (normD u).toNat) he
  have hNat (b) (hb : b ∈ I) (c) (hc : c ∈ I) (h : (normD b).toNat = (normD c).toNat) : b = c := by
    apply hinj b hb c hc
    simpa only [Int.toNat_of_nonneg (normD_nonneg _)] using congrArg (fun n : ℕ => (n : ℤ)) h
  rcases prime_mul_rigid (hp _ hq₁) (hp _ hp₁) (hp _ hp₂) he' with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · exact Or.inl (Prod.ext (hNat _ hq₁ _ hp₁ hx) (hNat _ hq₂ _ hp₂ hy))
  · exact Or.inr (Prod.ext (hNat _ hq₁ _ hp₂ hx) (hNat _ hq₂ _ hp₁ hy))

/-- Pass from **signed** actual orientations to the uniform angle average, e.g. for
`F = Re ∘ T` when reversing the orientation conjugates `T`. -/
theorem offAvg_signed_eq_angle_mean (I : Finset (ℤ × ℤ)) (hp : ∀ b ∈ I, (normD b).toNat.Prime)
    (hinj : ∀ b ∈ I, ∀ c ∈ I, normD b = normD c → b = c)
    (F : ℤ × ℤ → ℝ) (hrev : ∀ d e : ℤ, F (d, -e) = F (d, e)) :
    offAvg I (fun p => F (signedAngle p)) = (((I.card : ℝ) - 1) / (I.card : ℝ)) *
      meanOn (I.offDiag.image absAngle) F := by
  have hF (v : ℤ × ℤ) : F v = F (v.1, |v.2|) := by
    obtain ⟨d, e⟩ := v
    change F (d, e) = F (d, |e|)
    rcases le_total 0 e with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, hrev]
  rw [show (fun p => F (signedAngle p)) = (fun p => F (absAngle p)) from funext fun p => hF _]
  exact offAvg_eq_angle_mean I absAngle (absAngle_fiber_two I hp hinj) F

end

end E773.GramPositive
