import Submission.Target
import Submission.Radicals

/-! # From matching offsets to matching roots

We take square roots of the signed shifts in one number field. Clearing a
common denominator gives integral offsets indexed by pairs. On each of the
two sign classes, their squared reductions are a fixed nonzero multiple of
the shift ratios, which are distinct on an exact antidiagonal.
-/

namespace Erdos66
open Filter Finset NumberField
open scoped NumberField

noncomputable section

namespace RootColor

variable {k p t s h : ℕ}

private lemma param_nat (i : Fin k) :
    param p t i = ((t + 8 * i.val : ℕ) : ZMod p) := by
  simp [param, shift]

variable [Fact p.Prime]

/-- At the prescribed primes the signed shifts are nonzero squares. -/
private lemma signed_square (hp4 : p % 4 = 3) {a ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (ha : legendreSym p a = ε) :
    ((ε * a : ℤ) : ZMod p) ≠ 0 ∧ IsSquare ((ε * a : ℤ) : ZMod p) := by
  have he : legendreSym p (ε * a) = 1 := by
    rw [legendreSym.mul, ha]
    rcases hε with rfl | rfl
    · rw [legendreSym.at_one, one_mul]
    · rw [legendreSym.at_neg_one (by omega), ZMod.χ₄_nat_three_mod_four hp4, neg_one_mul, neg_neg]
  have hn : ((ε * a : ℤ) : ZMod p) ≠ 0 := fun h =>
    one_ne_zero (he.symm.trans ((legendreSym.eq_zero_iff p _).mpr h))
  exact ⟨hn, (legendreSym.eq_one_iff p hn).mp he⟩

/-- For a fixed sum of the indices, the parameters have a common nonzero
sum, so their ratio determines the ordered pair. -/
private lemma ratio_inj (ht : 0 < t) (hp : 2 * (t + 8 * k) < p)
    (hu : ∀ i : Fin k, param p t i ≠ 0) {x y : Fin k × Fin k}
    (hx : x ∈ adPairs k s) (hy : y ∈ adPairs k s)
    (hxy : param p t x.2 / param p t x.1 = param p t y.2 / param p t y.1) : x = y := by
  have hsx := (mem_filter.mp hx).2
  have hsy := (mem_filter.mp hy).2
  have hsum : param p t x.1 + param p t x.2 = param p t y.1 + param p t y.2 := by
    simp only [param_nat, ← Nat.cast_add]
    congr 1
    omega
  have hn : param p t x.1 + param p t x.2 ≠ 0 := by
    rw [param_nat, param_nat, ← Nat.cast_add, ← ZMod.val_pos, ZMod.val_cast_of_lt (by omega)]
    omega
  have he : param p t x.1 = param p t y.1 := by
    rw [div_eq_div_iff (hu _) (hu _)] at hxy
    apply mul_left_cancel₀ hn
    conv_lhs => rw [hsum]
    rw [add_mul, add_mul, hxy, mul_comm (param p t y.1) (param p t x.1)]
  have hv := congrArg ZMod.val he
  rw [param_nat, param_nat, ZMod.val_cast_of_lt (by omega), ZMod.val_cast_of_lt (by omega)] at hv
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

variable {K : Type} [Field K]

/-- The formal ratio `rⱼ / rᵢ` with the product of all roots clearing denominators. -/
private def offset (r : Fin k → 𝓞 K) (ij : Fin k × Fin k) : 𝓞 K :=
  r ij.2 * ∏ l ∈ univ.erase ij.1, r l

private lemma offset_sq {σ : Fin k → ℤ} (hσ : ∀ i, σ i = 1 ∨ σ i = -1)
    {r : Fin k → 𝓞 K} (hr : ∀ i, r i ^ 2 = ((σ i * shift t i : ℤ) : 𝓞 K))
    (φ : 𝓞 K →+* ZMod p) (hu : ∀ i : Fin k, param p t i ≠ 0) (ij : Fin k × Fin k) :
    φ (offset r ij) ^ 2 = param p t ij.2 / param p t ij.1 *
      (((σ ij.1 * σ ij.2 : ℤ) : ZMod p) * ∏ i, ((σ i * shift t i : ℤ) : ZMod p)) := by
  have hφ (i : Fin k) : φ (r i) ^ 2 = ((σ i * shift t i : ℤ) : ZMod p) := by
    rw [← map_pow, hr, map_intCast]
  rw [offset, map_mul, mul_pow, map_prod, ← prod_pow]
  simp_rw [hφ]
  rw [← mul_prod_erase univ (fun i => ((σ i * shift t i : ℤ) : ZMod p)) (mem_univ ij.1),
    div_mul_eq_mul_div, eq_div_iff (hu ij.1)]
  rcases hσ ij.1 with he | he <;>
    simp only [he, Int.cast_mul, Int.cast_one, Int.cast_neg, param] <;> ring

open scoped Classical in
/-- Count a class whose offset squares are proportional to the ratios.
One witness supplies a nonzero direction `d`; every other witness agrees
with the corresponding offset times `d` up to sign. -/
private lemma class_bound (ht : 0 < t) (hp : 2 * (t + 8 * k) < p)
    (hu : ∀ i : Fin k, param p t i ≠ 0) {a b : ZMod p} (hb : b ≠ 0)
    {c : ZMod p → ℕ} {r : Fin k → 𝓞 K} {φ : 𝓞 K →+* ZMod p}
    (line : ∀ d : ZMod p, d ≠ 0 →
      #((univ.image (offset r)).filter fun z => φ z ≠ 0 ∧
        c (a + φ z * d) = c (a - φ z * d)) ≤ 4 * h)
    {B : Finset (Fin k × Fin k)} (hB : B ⊆ rootBad t c a b k s)
    {M : ZMod p} (hM : M ≠ 0)
    (hsq : ∀ ij ∈ B, φ (offset r ij) ^ 2 = param p t ij.2 / param p t ij.1 * M) :
    #B ≤ 4 * h := by
  rcases B.eq_empty_or_nonempty with hempty | ⟨x, hx⟩
  · simp [hempty]
  have hn (ij : Fin k × Fin k) : param p t ij.2 / param p t ij.1 ≠ 0 :=
    div_ne_zero (hu _) (hu _)
  obtain ⟨v, hv, _⟩ := (mem_filter.mp (hB hx)).2
  let d := v / φ (offset r x)
  have hd : d ^ 2 = b / M := by
    dsimp only [d]
    rw [div_pow, hv, hsq x hx, mul_div_mul_left _ _ (hn x)]
  have hd0 : d ≠ 0 := by
    rw [← pow_ne_zero_iff two_ne_zero, hd]
    exact div_ne_zero hb hM
  refine (card_le_card_of_injOn (offset r) ?_ ?_).trans (line d hd0)
  · intro y hy
    have hφ : φ (offset r y) ≠ 0 := by
      rw [← pow_ne_zero_iff two_ne_zero, hsq y hy]
      exact mul_ne_zero (hn y) hM
    refine mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ y), hφ, ?_⟩
    obtain ⟨u, hu', hc⟩ := (mem_filter.mp (hB hy)).2
    have he : u ^ 2 = (φ (offset r y) * d) ^ 2 := by
      rw [hu', mul_pow, hsq y hy, hd, mul_assoc, mul_div_cancel₀ _ hM]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with he | he
    · rwa [he] at hc
    · rw [he, sub_neg_eq_add, ← sub_eq_add_neg] at hc
      exact hc.symm
  · intro y hy z hz hyz
    apply ratio_inj ht hp hu (mem_filter.mp (hB hy)).1 (mem_filter.mp (hB hz)).1
    apply mul_right_cancel₀ hM
    rw [← hsq y hy, ← hsq z hz, hyz]

end RootColor

open RootColor in
/-- A line coloring for the cleared radical offsets controls the two roots
on every antidiagonal, with a factor of two for the two sign classes. -/
theorem root_supply (lines : LineSupply) : RootSupply := by
  classical
  intro k t h ht hh σ hσ
  let w (i : Fin k) := σ i * shift t i
  obtain ⟨K, hK, hN, r, hr, hred⟩ := radical_field w
  let R := univ.image (offset r)
  filter_upwards [hred, lines K h hh R, eventually_gt_atTop (2 * (t + 8 * k))] with p hφ hl hp
  intro _ hp4 hs
  have hw (i) : (w i : ZMod p) ≠ 0 ∧ IsSquare (w i : ZMod p) :=
    signed_square hp4 (hσ i) (hs i)
  obtain ⟨φ⟩ := hφ Fact.out (fun i => (hw i).2)
  obtain ⟨c, hc, hmatch⟩ := hl φ
  refine ⟨c, hc, ?_⟩
  have hu (i : Fin k) : param p t i ≠ 0 := by
    apply right_ne_zero_of_mul (a := (σ i : ZMod p))
    rw [param, ← Int.cast_mul]
    exact (hw i).1
  let W := ∏ i, (w i : ZMod p)
  have hW : W ≠ 0 := prod_ne_zero_iff.mpr fun i _ => (hw i).1
  intro a b hb s
  let B (ε : ℤ) := (rootBad t c a b k s).filter fun ij => σ ij.1 * σ ij.2 = ε
  have hB (ε : ℤ) (hε : (ε : ZMod p) ≠ 0) : #(B ε) ≤ 4 * h := by
    have hsub : B ε ⊆ rootBad t c a b k s := filter_subset _ _
    refine class_bound ht hp hu hb (hmatch a) hsub (mul_ne_zero hε hW) ?_
    intro ij hij
    rw [← (mem_filter.mp hij).2]
    exact offset_sq hσ hr φ hu ij
  have hcover : rootBad t c a b k s ⊆ B 1 ∪ B (-1) := by
    intro ij hij
    simp only [B, mem_union, mem_filter, hij, true_and]
    rcases hσ ij.1 with hi | hi <;> rcases hσ ij.2 with hj | hj <;> simp [hi, hj]
  refine (card_le_card hcover).trans ((card_union_le _ _).trans ?_)
  exact (Nat.add_le_add (hB 1 (by simp)) (hB (-1) (by simp))).trans (by omega)

end
end Erdos66
