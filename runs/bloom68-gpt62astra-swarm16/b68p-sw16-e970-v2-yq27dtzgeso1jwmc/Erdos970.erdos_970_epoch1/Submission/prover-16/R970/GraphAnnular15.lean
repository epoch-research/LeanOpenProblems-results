import Submission.R970.GraphMarked15
import Submission.R970.GraphRare15

/-!
# Unweighted annular marked-prime mean on a large rational graph (f185 §§3–4)

`eventually_few_of_brackets` uses one signed raw test on the defective prime
subset. `eventually_marked_largeK` *constructs* its two brackets by the ordinary
f299 fundamental lemma. The only sieve-density input from the client is a
lower bound on `gap eps F E`, a difference of explicit Euler products.
-/
noncomputable section
namespace Erdos970.GraphAnnular
open Finset Filter GraphPoly GraphSlope
open scoped GraphSlope

/-- The row scale in terms of its actual integer length. -/
def rowScale (N : ℕ) : ℝ := (N : ℝ) / (1 + Real.log N)

theorem rowScale_pos {N : ℕ} (hN : 0 < N) : 0 < rowScale N := by
  unfold rowScale; positivity

/-- A natural number count, suitable for the all-`P` input on a fixed row. -/
abbrev markCount (N : ℕ) (F E : Finset ℕ) (a b : ℤ) (r : Labels) (P : ℕ) : ℕ :=
  (markedIndices N F E a b P r).card

/-- Can be the whole prime interval or any specified subset (e.g. an interior band). -/
def PrimeBand (R : ℝ) (T Ps : Finset ℕ) : Prop :=
  ∀ P ∈ Ps, P.Prime ∧ R < P ∧ (P : ℝ) ≤ 2*R ∧ ∀ p ∈ T, p < P

/-- The actual offending slopes in the given population. -/
def below {α : Type*} (Ps : Finset α) (n : α → ℕ) (v : ℝ) : Finset α :=
  Ps.filter (fun P => (n P : ℝ) < v)

/-- `P ∤ b` costs no deletion from a genuine prime interval in this range. -/
theorem denom_coprime {R : ℝ} {a b : ℤ} {P : ℕ} (hR : 0 < R) (hb : 0 < b)
    (hmax : (height R a b)^2 ≤ R) (hP : P.Prime) (hRP : R < P) : IsCoprime b (P : ℤ) := by
  have h1 : (1 : ℝ) ≤ b := by exact_mod_cast (show (1:ℤ) ≤ b by omega)
  have hbK : (b : ℝ) ≤ height R a b := le_add_of_nonneg_right (div_nonneg (abs_nonneg _) hR.le)
  have hk := h1.trans hbK
  have hKR : height R a b ≤ R := le_trans (by
    nlinarith only [hk, sq_nonneg (height R a b - 1)] : height R a b ≤ (height R a b)^2) hmax
  have hbp : b < (P : ℤ) := by exact_mod_cast hbK.trans_lt (hKR.trans_lt hRP)
  exact ((Nat.prime_iff_prime_int.mp hP).irreducible.coprime_iff_not_dvd.mpr
    (fun hd => hbp.not_ge (Int.le_of_dvd hb hd))).symm

/-- Uniformity is in `R` *before* choosing the two supports, `F`, `E`, `D`,
the row length, rational graph, labels and even the retained prime subset.
The hypothesis on `delta` is on the per-site main, not the physical count. -/
theorem eventually_few_of_brackets (J : ℕ) (κ η : ℝ) (hκ : 0 < κ) (hη : 0 < η) :
    ∀ᶠ R : ℝ in atTop, ∀ N D : ℕ, (Real.log R)^2 ≤ (N : ℝ) → D ≤ N^J →
    ∀ (F E : Finset ℕ) {eps : ℝ} (B : Fundamental.Bracket F D eps)
      (U : Fundamental.Bracket (F ∪ E) D eps), κ / (1 + Real.log N) ≤ delta B.lower U.upper →
    ∀ a b : ℤ, 0 < b → IsCoprime a b → (N : ℝ)^(2*J+2) ≤ height R a b → (height R a b)^2 ≤ R →
    ∀ (r : Labels) (Ps : Finset ℕ), PrimeBand R (F ∪ E) Ps →
      ((below Ps (markCount N F E a b r) ((κ/2) * rowScale N)).card : ℝ) ≤ η*R/Real.log R := by
  filter_upwards [eventually_few_largeK J 2 (κ/2) η (by norm_num) (by positivity) hη,
    eventually_gt_atTop (0:ℝ)] with R rare hR
  intro N D hN hD F E eps B U hδ a b hb hab hmin hmax r Ps band
  let A := B.lower ∪ U.upper
  let c := testCoeff B.lower U.upper
  let S := coords (F ∪ E)
  let bad := below Ps (markCount N F E a b r) ((κ/2) * rowScale N)
  have hsub : bad ⊆ Ps := filter_subset ..
  have hlevel : A ⊆ Icc 1 (N^J) := fun d hd =>
    (Icc_subset_Icc le_rfl hD) (test_support_level B U hd)
  have hdvd (d : ℕ) (hd : d ∈ A) : d ∣ period S :=
    dvd_period_of_support (test_support B U hd).1 (test_support B U hd).2.1
  have hmean : κ * rowScale N ≤ Radial.main N A c := calc
    _ = (N : ℝ) * (κ/(1+Real.log N)) := by unfold rowScale; ring
    _ ≤ (N : ℝ) * delta B.lower U.upper := mul_le_mul_of_nonneg_left hδ (Nat.cast_nonneg _)
    _ = _ := (test_main N B.lower U.upper).symm
  apply rare N hN 1 A c r hlevel hdvd (fun d _ => abs_testCoeff_le _ _ d) hb hab hmin hmax bad
  · intro P hp
    obtain ⟨hP,hlo,hhi,hs⟩ := band P (hsub hp)
    exact ⟨hP,hlo,hhi,denom_coprime hR hb hmax hP hlo,fun p h => hs p (mem_coords.mp h)⟩
  · intro P hp
    obtain ⟨hP,_,_,hs⟩ := band P (hsub hp)
    let score := trialScore N 1 A c (primeWord S a b P r)
    have hscore : score ≤ (markCount N F E a b r P : ℝ) := trialScore_le_markedIndices B U N a b P r hP hs
    have hlow : (markCount N F E a b r P : ℝ) < (κ/2) * rowScale N := (mem_filter.mp hp).2
    calc
      _ = (κ/2) * rowScale N := by unfold rowScale; ring
      _ ≤ -(score - Radial.main N A c) := by linarith only [hscore, hlow, hmean]
      _ ≤ _ := neg_le_abs _

/-- Finite last step: keep the good half, and charge the bad half nothing.
The RHS casts *one natural sum*, as in the finite f185 consumer. -/
theorem sum_of_few_below {α : Type*} (Ps : Finset α) (n : α → ℕ) {v : ℝ}
    (hv : 0 ≤ v) (hf : ((below Ps n v).card : ℝ) ≤ Ps.card/2) :
    v/2 * Ps.card ≤ ((∑ P ∈ Ps, n P : ℕ) : ℝ) := by
  classical
  let B := below Ps n v
  let G := Ps \ B
  have hsub : B ⊆ Ps := filter_subset ..
  have hc : (G.card : ℝ) + B.card = Ps.card := by exact_mod_cast card_sdiff_add_card_eq_card hsub
  have hg : (Ps.card : ℝ)/2 ≤ G.card := by change (B.card : ℝ) ≤ _ at hf; linarith only [hf,hc]
  calc
    _ = v * ((Ps.card : ℝ)/2) := by ring
    _ ≤ v * G.card := mul_le_mul_of_nonneg_left hg hv
    _ = ∑ _P ∈ G, v := by simp [mul_comm]
    _ ≤ ∑ P ∈ G, (n P : ℝ) := by
      apply sum_le_sum; intro P hp
      have h := mem_sdiff.mp hp
      exact le_of_not_gt fun hl => h.2 (mem_filter.mpr ⟨h.1, hl⟩)
    _ ≤ _ := by rw [Nat.cast_sum]; exact sum_le_sum_of_subset_of_nonneg sdiff_subset (by intros; positivity)

/-- If there are at least `c R / log R` primes, an exception estimate with
coefficient `c/2` pays for the good half. No prime-counting theorem is used. -/
theorem sum_of_dense_band {α : Type*} (Ps : Finset α) (n : α → ℕ) {R c v : ℝ}
    (hR : 1 < R) (hc : 0 < c) (hv : 0 < v)
    (hbad : ((below Ps n v).card : ℝ) ≤ (c/2)*R/Real.log R)
    (hdense : c*R/Real.log R ≤ (Ps.card : ℝ)) :
    v/2 * Ps.card ≤ ((∑ P ∈ Ps, n P : ℕ) : ℝ) ∧ 0 < ∑ P ∈ Ps, n P := by
  have half : ((below Ps n v).card : ℝ) ≤ Ps.card/2 := calc
    _ ≤ _ := hbad
    _ = (c*R/Real.log R)/2 := by ring
    _ ≤ _ := by gcongr
  have h := sum_of_few_below Ps n hv.le half
  have hrpos : 0 < R := zero_lt_one.trans hR
  have hl := Real.log_pos hR
  have hcard : 0 < (Ps.card : ℝ) := lt_of_lt_of_le (by positivity) hdense
  exact ⟨h,Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) h)⟩

/-- The single ordinary f299 support exponent, depending *only* on the sieve
tolerance. Clients may use `J = sieveExponent eps heps` and `w ≤ N`. -/
def sieveExponent (eps : ℝ) (heps : 0 < eps) : ℕ :=
  Classical.choose (Fundamental.fundamental eps heps)

theorem bracketAt (eps : ℝ) (heps : 0 < eps) (w : ℕ) (hw : 2 ≤ w) (T : Finset ℕ)
    (hT : ∀ p ∈ T, p.Prime ∧ p ≤ w) :
    Nonempty (Fundamental.Bracket T (w ^ sieveExponent eps heps) eps) :=
  Classical.choose_spec (Fundamental.fundamental eps heps) w hw T hT

/-- Main interface: no bracket, raw coefficient, variance, exceptional-set,
Siegel–Walfisz or AP-equidistribution hypothesis. `w^sieveExponent ≤ N^J`
is exactly the level check. `gap` is the explicit Euler-product input. -/
theorem eventually_marked_largeK (eps : ℝ) (heps : 0 < eps) (J : ℕ) (κ η c : ℝ)
    (hκ : 0 < κ) (hη : 0 < η) (hc : 0 < c) :
    ∀ᶠ R : ℝ in atTop, ∀ N w : ℕ, (Real.log R)^2 ≤ (N : ℝ) → 2 ≤ w →
    w ^ sieveExponent eps heps ≤ N^J → ∀ F E : Finset ℕ, (∀ p ∈ F ∪ E, p.Prime ∧ p ≤ w) →
    κ/(1 + Real.log N) ≤ gap eps F E →
    ∀ a b : ℤ, 0 < b → IsCoprime a b → (N : ℝ)^(2*J+2) ≤ height R a b → (height R a b)^2 ≤ R →
    ∀ (r : Labels) (Ps : Finset ℕ), PrimeBand R (F ∪ E) Ps →
    let n := markCount N F E a b r
    ((below Ps n ((κ/2) * rowScale N)).card : ℝ) ≤ η*R/Real.log R ∧
    (c*R/Real.log R ≤ (Ps.card : ℝ) →
      (κ/4) * rowScale N * Ps.card ≤ ((∑ P ∈ Ps, n P : ℕ) : ℝ) ∧ 0 < ∑ P ∈ Ps, n P) := by
  let e := min η (c/2)
  have he : 0 < e := lt_min hη (by positivity)
  filter_upwards [eventually_few_of_brackets J κ e hκ he, eventually_gt_atTop (1:ℝ)] with R rare hR
  intro N w hN hw hD F E hT hgap a b hb hab hmin hmax r Ps band
  obtain ⟨B⟩ := bracketAt eps heps w hw F (fun p hp => hT p (mem_union_left E hp))
  obtain ⟨U⟩ := bracketAt eps heps w hw (F ∪ E) hT
  have bound := rare N _ hN hD F E B U (hgap.trans (gap_le_delta B U)) a b hb hab hmin hmax r Ps band
  have hl := Real.log_pos hR
  have hr := zero_lt_one.trans hR
  have weaken (t : ℝ) (het : e ≤ t) : e*R/Real.log R ≤ t*R/Real.log R := by gcongr
  refine ⟨bound.trans (weaken _ (min_le_left ..)), ?_⟩
  intro hdense
  have hn : 0 < N := Nat.cast_pos.mp ((sq_pos_of_pos hl).trans_le hN)
  have hv := rowScale_pos hn
  obtain ⟨hsum,hpos⟩ := sum_of_dense_band Ps (markCount N F E a b r) hR hc
    (show 0 < (κ/2)*rowScale N by positivity) (bound.trans (weaken _ (min_le_right ..))) hdense
  exact ⟨by linarith only [hsum], hpos⟩

end Erdos970.GraphAnnular
