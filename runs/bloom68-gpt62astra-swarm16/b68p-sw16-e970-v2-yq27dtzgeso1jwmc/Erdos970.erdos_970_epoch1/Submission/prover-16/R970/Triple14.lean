import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# A finite common-match and collinear-triple bound

`X` is a finite set of points, `R` a finite set of tests, and `E x ⊆ R` the
matches of `x`. Tests may have arbitrary nonnegative weights; points are
counted uniformly. The scalar field `K` can in particular be `ℝ` or `ℚ`.
`C` is any predicate on ordered triples; it need not classify repetitions.

With `n = |X|`, if every point matches a fraction `ρ` and every distinct
non-`C` triple matches at most a fraction `lam` in common, the number `T` of
ordered distinct `C` triples is at least `(ρ³-lam)n³ - (3n²-2n)`. If each
distinct pair has at most `M` possible third points, `card_le_of_thirds`
gives `n ≤ (M+3)/(ρ³-lam)` for `0 ≤ lam < ρ³` and nonempty `R`.
-/

namespace Erdos970.Triple14

open scoped BigOperators Classical
noncomputable section

variable {α β K : Type*}

/-- Ordered triples sampled with replacement. -/
def triples (X : Finset α) : Finset (α × α × α) := X ×ˢ (X ×ˢ X)

@[simp] theorem card_triples (X : Finset α) : (triples X).card = X.card ^ 3 := by
  simp [triples, Finset.card_product]; ring

/-- Pairwise distinctness, independent of the collinearity predicate. -/
def Distinct (x y z : α) : Prop := x ≠ y ∧ x ≠ z ∧ y ≠ z

/-- Only ordered, pairwise distinct triples satisfying `C`. -/
def collinearTriples (X : Finset α) (C : α → α → α → Prop) : Finset (α × α × α) :=
  (triples X).filter fun t => Distinct t.1 t.2.1 t.2.2 ∧ C t.1 t.2.1 t.2.2

/-- All triples with a repeated coordinate (irrespective of `C`). -/
def repeats (X : Finset α) : Finset (α × α × α) :=
  (triples X).filter fun t => ¬Distinct t.1 t.2.1 t.2.2

/-- Candidate third points other than the two endpoints. -/
def thirds (X : Finset α) (C : α → α → α → Prop) (x y : α) : Finset α :=
  X.filter fun z => x ≠ z ∧ y ≠ z ∧ C x y z

/-- Tests matched by all three points. -/
def common (E : α → Finset β) (x y z : α) : Finset β := E x ∩ E y ∩ E z

@[simp] theorem mem_common {E : α → Finset β} {x y z : α} {r : β} :
    r ∈ common E x y z ↔ r ∈ E x ∧ r ∈ E y ∧ r ∈ E z := by simp [common]

@[simp] theorem mem_thirds {X : Finset α} {C : α → α → α → Prop} {x y z : α} :
    z ∈ thirds X C x y ↔ z ∈ X ∧ x ≠ z ∧ y ≠ z ∧ C x y z := Finset.mem_filter

/-- Unnormalised test mass. -/
def mass [AddCommMonoid K] (w : β → K) (S : Finset β) : K := ∑ r ∈ S, w r

variable [Field K]

@[simp] theorem mass_one (S : Finset β) : mass (fun _ => (1 : K)) S = S.card := by
  simp [mass]

private theorem mass_over (w : β → K) {S R : Finset β} (h : S ⊆ R) :
    mass w S = ∑ r ∈ R, if r ∈ S then w r else 0 := by
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr h, mass]

private theorem common_subset (E : α → Finset β) (x y z : α) : common E x y z ⊆ E x :=
  Finset.Subset.trans Finset.inter_subset_left Finset.inter_subset_left

/-- Double-count ordered triples of matches, test by test. -/
theorem sum_common_eq (X : Finset α) (R : Finset β) (E : α → Finset β) (w : β → K)
    (hE : ∀ x ∈ X, E x ⊆ R) :
    ∑ t ∈ triples X, mass w (common E t.1 t.2.1 t.2.2) =
      ∑ r ∈ R, w r * ((X.filter fun x => r ∈ E x).card : K) ^ 3 := by
  calc
    _ = ∑ t ∈ triples X, ∑ r ∈ R, if r ∈ common E t.1 t.2.1 t.2.2 then w r else 0 := by
      refine Finset.sum_congr rfl fun t ht => mass_over w ?_
      exact (common_subset ..).trans (hE _ (Finset.mem_product.mp ht).1)
    _ = ∑ r ∈ R, ∑ t ∈ triples X, if r ∈ common E t.1 t.2.1 t.2.2 then w r else 0 :=
      Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun r _ => ?_
      have hf : (triples X).filter (fun t => r ∈ common E t.1 t.2.1 t.2.2) =
          triples (X.filter fun x => r ∈ E x) := by
        ext ⟨x, y, z⟩; simp [triples, common]; tauto
      rw [← Finset.sum_filter, hf]; simp [nsmul_eq_mul, mul_comm]

/-- Exact repeated-triple correction, also valid for zero or one point. -/
theorem card_repeats (X : Finset α) :
    ((repeats X).card : K) = 3 * (X.card : K) ^ 2 - 2 * X.card := by
  rw [repeats, Finset.natCast_card_filter]
  simp only [triples, Finset.sum_product]
  calc
    _ = ∑ x ∈ X, ∑ y ∈ X, ((if x = y then (X.card : K) - 2 else 0) + 2) := by
      refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
      by_cases h : x = y
      · simp [Distinct, h]
      · have hp : X.filter (fun z => ¬Distinct x y z) = {x, y} := by
          ext z; simp [Distinct, h]; grind
        rw [Finset.sum_boole, hp]; simp [h]
    _ = ∑ _x ∈ X, ((X.card : K) - 2 + X.card * 2) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      simp [Finset.sum_add_distrib, hx, nsmul_eq_mul]
    _ = _ := by simp [nsmul_eq_mul]; ring

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- The cubic tangent inequality, summed with arbitrary nonnegative weights.
No division or nonemptiness assumption is needed in this form. -/
private theorem cube_lower (R : Finset β) (w d : β → K) {a : K} (ha : 0 ≤ a)
    (hw : ∀ r ∈ R, 0 ≤ w r) (hd : ∀ r ∈ R, 0 ≤ d r)
    (hmean : a * mass w R ≤ ∑ r ∈ R, w r * d r) :
    a ^ 3 * mass w R ≤ ∑ r ∈ R, w r * d r ^ 3 := by
  have ht (r : β) (hr : r ∈ R) :
      a ^ 3 * w r + 3 * a ^ 2 * (w r * d r - a * w r) ≤ w r * d r ^ 3 := by
    have h := mul_nonneg (hw r hr)
      (mul_nonneg (sq_nonneg (d r - a)) (show 0 ≤ d r + 2 * a by linarith [hd r hr]))
    linarith only [h]
  have h := Finset.sum_le_sum ht
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib] at h
  exact le_trans (le_add_of_nonneg_right (mul_nonneg (by positivity) (sub_nonneg.mpr hmean))) h

/-- Cubic common-match bound. Dividing by `|X|³ * mass w R` when positive,
the mean common fraction for three independent draws is at least `ρ³`. -/
theorem sum_common_lower (X : Finset α) (R : Finset β) (E : α → Finset β) (w : β → K)
    {ρ : K} (hρ : 0 ≤ ρ) (hw : ∀ r ∈ R, 0 ≤ w r) (hE : ∀ x ∈ X, E x ⊆ R)
    (hdense : ∀ x ∈ X, ρ * mass w R ≤ mass w (E x)) :
    ρ ^ 3 * (X.card : K) ^ 3 * mass w R ≤ ∑ t ∈ triples X, mass w (common E t.1 t.2.1 t.2.2) := by
  let d (r : β) : K := (X.filter fun x => r ∈ E x).card
  have hmean : (ρ * X.card) * mass w R ≤ ∑ r ∈ R, w r * d r := calc
    _ = ∑ _x ∈ X, ρ * mass w R := by simp [nsmul_eq_mul]; ring
    _ ≤ ∑ x ∈ X, mass w (E x) := Finset.sum_le_sum hdense
    _ = ∑ x ∈ X, ∑ r ∈ R, if r ∈ E x then w r else 0 :=
      Finset.sum_congr rfl fun x hx => mass_over w (hE x hx)
    _ = ∑ r ∈ R, ∑ x ∈ X, if r ∈ E x then w r else 0 := Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Finset.sum_filter]; simp [d, nsmul_eq_mul, mul_comm]
  rw [sum_common_eq X R E w hE, ← mul_pow]
  exact cube_lower R w d (mul_nonneg hρ (Nat.cast_nonneg _)) hw
    (fun _ _ => Nat.cast_nonneg _) hmean

/-- Normalised common test mass for three uniform point draws with replacement. -/
theorem mean_common_lower (X : Finset α) (R : Finset β) (E : α → Finset β) (w : β → K)
    {ρ : K} (hρ : 0 ≤ ρ) (hX : X.Nonempty) (hw : ∀ r ∈ R, 0 ≤ w r) (hW : 0 < mass w R)
    (hE : ∀ x ∈ X, E x ⊆ R) (hdense : ∀ x ∈ X, ρ * mass w R ≤ mass w (E x)) :
    ρ ^ 3 ≤ (∑ t ∈ triples X, mass w (common E t.1 t.2.1 t.2.2)) /
      ((X.card : K) ^ 3 * mass w R) := by
  have hn : 0 < (X.card : K) := Nat.cast_pos.mpr (Finset.card_pos.mpr hX)
  exact (le_div_iff₀ (mul_pos (pow_pos hn _) hW)).mpr
    (by simpa only [mul_assoc] using sum_common_lower X R E w hρ hw hE hdense)

/-- Counting-measure version of the cubic common-match bound. -/
theorem sum_common_card_lower (X : Finset α) (R : Finset β) (E : α → Finset β)
    {ρ : K} (hρ : 0 ≤ ρ) (hE : ∀ x ∈ X, E x ⊆ R)
    (hdense : ∀ x ∈ X, ρ * R.card ≤ (E x).card) :
    ρ ^ 3 * (X.card : K) ^ 3 * R.card ≤
      ∑ t ∈ triples X, ((common E t.1 t.2.1 t.2.2).card : K) := by
  simpa only [mass_one] using sum_common_lower X R E (fun _ => (1 : K)) hρ
    (fun _ _ => zero_le_one) hE (by simpa only [mass_one] using hdense)

variable {X : Finset α} {R : Finset β} {E : α → Finset β} {C : α → α → α → Prop}
variable {w : β → K} {ρ lam M : K}

/-- For each distinct non-`C` triple use the sparse bound; for every other
triple use the full test mass. The two correction sets are disjoint. -/
private theorem sum_common_upper (hw : ∀ r ∈ R, 0 ≤ w r) (hE : ∀ x ∈ X, E x ⊆ R)
    (hsparse : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, Distinct x y z → ¬C x y z →
      mass w (common E x y z) ≤ lam * mass w R) :
    ∑ t ∈ triples X, mass w (common E t.1 t.2.1 t.2.2) ≤
      (lam * (X.card : K) ^ 3 + (1 - lam) * ((repeats X).card + (collinearTriples X C).card)) *
        mass w R := by
  let W := mass w R
  have hsplit : lam * W + (1 - lam) * W = W := by ring
  calc
    _ ≤ ∑ t ∈ triples X, (lam * W +
        (if ¬Distinct t.1 t.2.1 t.2.2 then (1 - lam) * W else 0) +
        (if Distinct t.1 t.2.1 t.2.2 ∧ C t.1 t.2.1 t.2.2 then (1 - lam) * W else 0)) := by
      refine Finset.sum_le_sum fun ⟨x, y, z⟩ ht => ?_
      obtain ⟨hx, hy, hz⟩ := (show x ∈ X ∧ y ∈ X ∧ z ∈ X by simpa [triples] using ht)
      have hfull : mass w (common E x y z) ≤ W :=
        Finset.sum_le_sum_of_subset_of_nonneg ((common_subset ..).trans (hE x hx))
          (fun r hr _ => hw r hr)
      by_cases hd : Distinct x y z
      · by_cases hc : C x y z
        · simpa [hd, hc, hsplit] using hfull
        · simpa [hd, hc, W] using hsparse x hx y hy z hz hd hc
      · simpa [hd, hsplit] using hfull
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
        card_triples, Nat.cast_pow, collinearTriples, repeats, W]
      ring

/-- Strong weighted triple-count inequality. Writing `n = |X|` and `T` for
the ordered distinct `C` count, `(ρ³-lam)n³ ≤ (1-lam)(T + 3n²-2n)`. This is
stated without dividing by `1-lam`, so it also holds at `lam = 1`. -/
theorem collinear_ineq_weighted (hρ : 0 ≤ ρ) (hw : ∀ r ∈ R, 0 ≤ w r)
    (hW : 0 < mass w R) (hE : ∀ x ∈ X, E x ⊆ R)
    (hdense : ∀ x ∈ X, ρ * mass w R ≤ mass w (E x))
    (hsparse : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, Distinct x y z → ¬C x y z →
      mass w (common E x y z) ≤ lam * mass w R) :
    (ρ ^ 3 - lam) * (X.card : K) ^ 3 ≤ (1 - lam) *
      ((collinearTriples X C).card + (3 * (X.card : K) ^ 2 - 2 * X.card)) := by
  have h := le_of_mul_le_mul_right ((sum_common_lower X R E w hρ hw hE hdense).trans
    (sum_common_upper hw hE hsparse)) hW
  rw [card_repeats] at h
  linarith only [h]

private theorem drop_factor (hlam : 0 ≤ lam) (h : (ρ ^ 3 - lam) * (X.card : K) ^ 3 ≤
    (1 - lam) * ((collinearTriples X C).card + (3 * (X.card : K) ^ 2 - 2 * X.card))) :
    (ρ ^ 3 - lam) * (X.card : K) ^ 3 - (3 * (X.card : K) ^ 2 - 2 * X.card) ≤
      (collinearTriples X C).card := by
  rw [← card_repeats] at h ⊢
  have h' := mul_le_mul_of_nonneg_right (show 1 - lam ≤ 1 by linarith)
    (show (0 : K) ≤ (collinearTriples X C).card + (repeats X).card by positivity)
  linarith only [h, h']

/-- Uniform tests. The lower bound on the number of **ordered distinct**
collinear triples loses exactly the number of possible repetitions, not a
fixed fraction of all draws. No hypothesis on `C x x z`, etc., is made. -/
theorem card_collinear_lower (hρ : 0 ≤ ρ) (hlam : 0 ≤ lam) (hR : R.Nonempty)
    (hE : ∀ x ∈ X, E x ⊆ R) (hdense : ∀ x ∈ X, ρ * R.card ≤ (E x).card)
    (hsparse : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, Distinct x y z → ¬C x y z →
      ((common E x y z).card : K) ≤ lam * R.card) :
    (ρ ^ 3 - lam) * (X.card : K) ^ 3 - (3 * (X.card : K) ^ 2 - 2 * X.card) ≤
      (collinearTriples X C).card := by
  apply drop_factor hlam
  apply collinear_ineq_weighted (w := fun _ => 1) hρ (fun _ _ => zero_le_one) _ hE
  · simpa only [mass_one] using hdense
  · simpa only [mass_one] using hsparse
  · simpa only [mass_one, Nat.cast_pos] using Finset.card_pos.mpr hR

/-- Fibering over the ordered *distinct* first two points gives exactly
`n(n-1)` opportunities, with at most `M` distinct third points apiece. -/
theorem card_collinear_le (hthird : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ((thirds X C x y).card : K) ≤ M) :
    ((collinearTriples X C).card : K) ≤ M * X.card * ((X.card : K) - 1) := by
  rw [collinearTriples, Finset.natCast_card_filter]
  simp only [triples, Finset.sum_product]
  calc
    _ ≤ ∑ x ∈ X, ∑ y ∈ X, (M - (if x = y then M else 0)) := by
      refine Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => ?_
      by_cases h : x = y
      · simp [Distinct, h]
      · simpa [thirds, Distinct, h, and_assoc] using hthird x hx y hy h
    _ = ∑ _x ∈ X, ((X.card : K) * M - M) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      simp [Finset.sum_sub_distrib, hx, nsmul_eq_mul]
    _ = _ := by simp [nsmul_eq_mul]; ring

/-- Positive total test mass and a gap `lam < ρ³` give a finite point cap.
`M` bounds the eligible *third points*, not the number of triples globally.
The proof divides by `|X|²` only in the nonempty case. -/
theorem card_le_of_thirds_weighted (hρ : 0 ≤ ρ) (hlam : 0 ≤ lam) (hgap : lam < ρ ^ 3)
    (hM : 0 ≤ M) (hw : ∀ r ∈ R, 0 ≤ w r) (hW : 0 < mass w R) (hE : ∀ x ∈ X, E x ⊆ R)
    (hdense : ∀ x ∈ X, ρ * mass w R ≤ mass w (E x))
    (hsparse : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, Distinct x y z → ¬C x y z →
      mass w (common E x y z) ≤ lam * mass w R)
    (hthird : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ((thirds X C x y).card : K) ≤ M) :
    (X.card : K) ≤ (M + 3) / (ρ ^ 3 - lam) := by
  rcases X.eq_empty_or_nonempty with he | hX
  · rw [he]; simp only [Finset.card_empty, Nat.cast_zero]
    exact div_nonneg (by linarith) (sub_nonneg.mpr hgap.le)
  have hn : 0 < (X.card : K) := Nat.cast_pos.mpr (Finset.card_pos.mpr hX)
  have hlow := drop_factor hlam (collinear_ineq_weighted hρ hw hW hE hdense hsparse)
  have hupp := card_collinear_le hthird
  apply (le_div_iff₀ (sub_pos.mpr hgap)).mpr
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hn)).mp
  linarith only [hlow, hupp, mul_nonneg hM hn.le, hn.le]

/-- Cardinality version for nonempty `R`. For a geometric application, take
`C x y z` to mean that `z` is on the line determined by `x,y`. -/
theorem card_le_of_thirds (hρ : 0 ≤ ρ) (hlam : 0 ≤ lam) (hgap : lam < ρ ^ 3)
    (hM : 0 ≤ M) (hR : R.Nonempty) (hE : ∀ x ∈ X, E x ⊆ R)
    (hdense : ∀ x ∈ X, ρ * R.card ≤ (E x).card)
    (hsparse : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, Distinct x y z → ¬C x y z →
      ((common E x y z).card : K) ≤ lam * R.card)
    (hthird : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ((thirds X C x y).card : K) ≤ M) :
    (X.card : K) ≤ (M + 3) / (ρ ^ 3 - lam) := by
  apply card_le_of_thirds_weighted hρ hlam hgap hM (w := fun _ => 1) (fun _ _ => zero_le_one)
    _ hE _ _ hthird
  · simpa only [mass_one, Nat.cast_pos] using Finset.card_pos.mpr hR
  · simpa only [mass_one] using hdense
  · simpa only [mass_one] using hsparse

/-- Small-error form: for `lam ≤ ρ³/2` the cap is at most `2(M+3)/ρ³`, in
particular at most `6(1+M)/ρ³` for `M ≥ 0`. -/
theorem card_le_of_small_error (hρ : 0 < ρ) (hlam : 0 ≤ lam) (hsmall : lam ≤ ρ ^ 3 / 2)
    (hM : 0 ≤ M) (hR : R.Nonempty) (hE : ∀ x ∈ X, E x ⊆ R)
    (hdense : ∀ x ∈ X, ρ * R.card ≤ (E x).card)
    (hsparse : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, Distinct x y z → ¬C x y z →
      ((common E x y z).card : K) ≤ lam * R.card)
    (hthird : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ((thirds X C x y).card : K) ≤ M) :
    (X.card : K) ≤ 2 * (M + 3) / ρ ^ 3 := by
  have hpow : 0 < ρ ^ 3 := pow_pos hρ _
  have hgap : lam < ρ ^ 3 := by linarith only [hpow, hsmall]
  have h := (le_div_iff₀ (sub_pos.mpr hgap)).mp
    (card_le_of_thirds hρ.le hlam hgap hM hR hE hdense hsparse hthird)
  apply (le_div_iff₀ hpow).mpr
  linarith only [h, mul_le_mul_of_nonneg_left hsmall (Nat.cast_nonneg X.card)]

/-- To discharge the third-point hypothesis one may instead exhibit, for
each pair, the finite set of possible third points on a covering line. No
line arithmetic, symmetry of `C`, or global choice of lines is required. -/
theorem thirds_le_of_line_cover
    (hline : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ∃ L : Finset α,
      (∀ z ∈ X, Distinct x y z → C x y z → z ∈ L) ∧ (L.card : K) ≤ M) :
    ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ((thirds X C x y).card : K) ≤ M := by
  intro x hx y hy hxy
  obtain ⟨L, hc, hL⟩ := hline x hx y hy hxy
  refine le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_)) hL
  intro z hz
  obtain ⟨hzX, hxz, hyz, hC⟩ := Finset.mem_filter.mp hz
  exact hc z hzX ⟨hxy, hxz, hyz⟩ hC

end
end Erdos970.Triple14
