import FormalConjecturesUtil
import Submission.Tripartite

/-!
# 2D Incidence Geometry, Polynomial Vanishing, and Monotone Block Pruning

This module provides:
1. Vandermonde / polynomial vanishing lemmas (`linear_eq_zero_of_two`, `quadratic_eq_zero_of_three`).
2. The 5-line monotone-walk injection proof of Solymosi's Claim 1 (`card_blockPairs_le_of_monotone`).
3. 2D collinearity determinant `det2`, rational projective coordinate transformation `projMap`,
   and line-uniqueness / `NonCollinearFor 5 S` lemmas.
-/

namespace Erdos101

open Finset Function EuclideanGeometry Affine AffineSubspace

/- ## Section 1: Vandermonde & Low-Degree Polynomial Vanishing -/

/-- If a linear polynomial `A * x + B` vanishes at two distinct points `x₁ ≠ x₂`,
then `A = 0` and `B = 0`. -/
lemma linear_eq_zero_of_two {A B x₁ x₂ : ℝ} (h12 : x₁ ≠ x₂)
    (h1 : A * x₁ + B = 0) (h2 : A * x₂ + B = 0) : A = 0 ∧ B = 0 := by
  have hA : A * (x₁ - x₂) = 0 := by linear_combination h1 - h2
  rcases mul_eq_zero.1 hA with rfl | h_eq
  · exact ⟨rfl, by linear_combination h1⟩
  · exact False.elim (h12 (sub_eq_zero.1 h_eq))

/-- If a quadratic polynomial `A * x^2 + B * x + C` vanishes at three pairwise distinct points
`x₁, x₂, x₃`, then `A = 0`, `B = 0`, and `C = 0`. -/
lemma quadratic_eq_zero_of_three {A B C x₁ x₂ x₃ : ℝ}
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃)
    (h1 : A * x₁ ^ 2 + B * x₁ + C = 0)
    (h2 : A * x₂ ^ 2 + B * x₂ + C = 0)
    (h3 : A * x₃ ^ 2 + B * x₃ + C = 0) : A = 0 ∧ B = 0 ∧ C = 0 := by
  have hA : A * ((x₁ - x₂) * (x₁ - x₃) * (x₂ - x₃)) = 0 := by
    linear_combination (x₂ - x₃) * h1 - (x₁ - x₃) * h2 + (x₁ - x₂) * h3
  have h_prod_ne : (x₁ - x₂) * (x₁ - x₃) * (x₂ - x₃) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (sub_ne_zero.2 h12) (sub_ne_zero.2 h13)) (sub_ne_zero.2 h23)
  rcases mul_eq_zero.1 hA with rfl | h_false
  · simp only [zero_mul, zero_add] at h1 h2
    obtain ⟨rfl, rfl⟩ := linear_eq_zero_of_two h12 h1 h2
    exact ⟨rfl, rfl, rfl⟩
  · exact False.elim (h_prod_ne h_false)

/- ## Section 2: Monotone-Walk Block Pruning (Solymosi's Claim 1) -/

/-- The block-index pair `(a / M, c / M)` of a pair `(a, c) ∈ ℕ × ℕ`. -/
def blockPair (M : ℕ) (p : ℕ × ℕ) : ℕ × ℕ := (p.1 / M, p.2 / M)

/-- **5-Line Monotone-Walk Injection Proof of Solymosi's Claim 1 (`2206.00889` `\label{calc}`)**:
For any strictly monotone relation `E ⊆ [0, M*N) × [0, M*N)` (`M > 0`), the map `(i, j) ↦ i + j`
is strictly increasing on distinct visited block pairs `(a / M, c / M)`, so `E` visits at most
`2 * N` distinct block pairs. -/
theorem card_blockPairs_le_of_monotone {M N : ℕ} (_hM : 0 < M) (E : Finset (ℕ × ℕ))
    (h_bound : ∀ p ∈ E, p.1 < M * N ∧ p.2 < M * N)
    (h_mono : ∀ p₁ ∈ E, ∀ p₂ ∈ E, p₁.1 ≤ p₂.1 → p₁.2 ≤ p₂.2) :
    #(E.image (blockPair M)) ≤ 2 * N := by
  let B := E.image (blockPair M)
  have h_sub : B.image (fun q : ℕ × ℕ ↦ q.1 + q.2) ⊆ range (2 * N) := by
    intro s hs
    rcases mem_image.1 hs with ⟨q, hq, rfl⟩
    rcases mem_image.1 hq with ⟨p, hp, rfl⟩
    obtain ⟨hp1, hp2⟩ := h_bound p hp
    rw [mem_range]
    have h1 : p.1 / M < N := Nat.div_lt_of_lt_mul hp1
    have h2 : p.2 / M < N := Nat.div_lt_of_lt_mul hp2
    dsimp [blockPair]
    omega
  have h_inj : Set.InjOn (fun q : ℕ × ℕ ↦ q.1 + q.2) B := by
    intro q₁ hq₁ q₂ hq₂ h_sum
    rcases mem_image.1 (mem_coe.1 hq₁) with ⟨p₁, hp₁, rfl⟩
    rcases mem_image.1 (mem_coe.1 hq₂) with ⟨p₂, hp₂, rfl⟩
    dsimp [blockPair] at h_sum ⊢
    rcases le_total p₁.1 p₂.1 with h12 | h21
    · have h_c : p₁.2 ≤ p₂.2 := h_mono p₁ hp₁ p₂ hp₂ h12
      have hd1 : p₁.1 / M ≤ p₂.1 / M := Nat.div_le_div_right h12
      have hd2 : p₁.2 / M ≤ p₂.2 / M := Nat.div_le_div_right h_c
      ext <;> omega
    · have h_c : p₂.2 ≤ p₁.2 := h_mono p₂ hp₂ p₁ hp₁ h21
      have hd1 : p₂.1 / M ≤ p₁.1 / M := Nat.div_le_div_right h21
      have hd2 : p₂.2 / M ≤ p₁.2 / M := Nat.div_le_div_right h_c
      ext <;> omega
  calc
    #B = #(B.image (fun q : ℕ × ℕ ↦ q.1 + q.2)) := (card_image_of_injOn h_inj).symm
    _ ≤ #(range (2 * N)) := card_le_card h_sub
    _ = 2 * N := card_range (2 * N)

/-- Pruning weak block pairs (those with `< k` edges of `E`) removes at most `2 * N * k` edges. -/
theorem card_weak_edges_le_of_monotone {M N k : ℕ} (hM : 0 < M) (E : Finset (ℕ × ℕ))
    (h_bound : ∀ p ∈ E, p.1 < M * N ∧ p.2 < M * N)
    (h_mono : ∀ p₁ ∈ E, ∀ p₂ ∈ E, p₁.1 ≤ p₂.1 → p₁.2 ≤ p₂.2) :
    #(E.filter fun p ↦ #(E.filter fun p' ↦ blockPair M p' = blockPair M p) < k) ≤ 2 * N * k := by
  let B := E.image (blockPair M)
  let W := E.filter fun p ↦ #(E.filter fun p' ↦ blockPair M p' = blockPair M p) < k
  have hW_map : ∀ p ∈ W, blockPair M p ∈ B := fun p hp ↦
    mem_image_of_mem _ (mem_of_mem_filter p hp)
  rw [card_eq_sum_card_fiberwise hW_map]
  calc
    ∑ q ∈ B, #(W.filter fun p ↦ blockPair M p = q)
      ≤ ∑ _q ∈ B, k := by
        refine sum_le_sum fun q _hq ↦ ?_
        by_cases h_emp : (W.filter fun p ↦ blockPair M p = q).Nonempty
        · obtain ⟨p₀, hp₀⟩ := h_emp
          rw [mem_filter] at hp₀
          have hp₀W := hp₀.1
          rw [mem_filter] at hp₀W
          have h_sub : W.filter (fun p ↦ blockPair M p = q) ⊆
              E.filter (fun p' ↦ blockPair M p' = blockPair M p₀) := by
            intro p hp
            rw [mem_filter] at hp ⊢
            exact ⟨mem_of_mem_filter p hp.1, hp.2.trans hp₀.2.symm⟩
          exact (card_le_card h_sub).trans (le_of_lt hp₀W.2)
        · rw [not_nonempty_iff_eq_empty.1 h_emp, card_empty]
          exact Nat.zero_le k
    _ = #B * k := by rw [sum_const, smul_eq_mul]
    _ ≤ (2 * N) * k := Nat.mul_le_mul_right k (card_blockPairs_le_of_monotone hM E h_bound h_mono)

/- ## Section 3: 2D Collinearity Determinant and Rational Projective Coordinates -/

/-- Twice the signed area of triangle `(a, b, c)` in `ℝ²`. -/
def det2 (a b c : ℝ²) : ℝ :=
  (a 0 - c 0) * (b 1 - c 1) - (b 0 - c 0) * (a 1 - c 1)

lemma det2_eq_zero_iff_triangle_area_eq_zero (a b c : ℝ²) :
    det2 a b c = 0 ↔ triangle_area a b c = 0 := by
  rw [triangle_area_eq_det]
  have h_det : Matrix.det !![a 0, b 0, c 0; a 1, b 1, c 1; 1, 1, 1] = det2 a b c := by
    simp [det2, Matrix.det_fin_three]
    ring
  rw [h_det, div_eq_zero_iff]
  norm_num

/-- Any point `x ∈ affineSpan ℝ {p, q}` is an affine combination `r • (p -ᵥ q) +ᵥ q`. -/
lemma exists_smul_vadd_of_mem_affineSpan_pair {p q x : ℝ²}
    (hx : x ∈ affineSpan ℝ ({p, q} : Set ℝ²)) :
    ∃ r : ℝ, x = r • (p -ᵥ q) +ᵥ q := by
  have hq : q ∈ affineSpan ℝ ({p, q} : Set ℝ²) := mem_affineSpan ℝ (by simp)
  have h_dir : x -ᵥ q ∈ (affineSpan ℝ ({p, q} : Set ℝ²)).direction := vsub_mem_direction hx hq
  rw [direction_affineSpan, Set.pair_comm, vectorSpan_pair, Submodule.mem_span_singleton] at h_dir
  rcases h_dir with ⟨r, hr⟩
  refine ⟨-r, ?_⟩
  rw [neg_smul, ← smul_neg, neg_vsub_eq_vsub_rev, hr, vsub_vadd]

/-- Conversely, `r • (p -ᵥ q) +ᵥ q` belongs to `affineSpan ℝ {p, q}`. -/
lemma smul_vsub_vadd_mem_affineSpan_pair (p q : ℝ²) (r : ℝ) :
    r • (p -ᵥ q) +ᵥ q ∈ affineSpan ℝ ({p, q} : Set ℝ²) := by
  have hp : p ∈ affineSpan ℝ ({p, q} : Set ℝ²) := mem_affineSpan ℝ (by simp)
  have hq : q ∈ affineSpan ℝ ({p, q} : Set ℝ²) := mem_affineSpan ℝ (by simp)
  exact vadd_mem_of_mem_direction (Submodule.smul_mem _ r (vsub_mem_direction hp hq)) hq

/-- If three points `a, b, c` lie on `affineSpan ℝ {p, q}`, then `det2 a b c = 0`. -/
lemma det2_eq_zero_of_mem_affineSpan_pair {p q a b c : ℝ²}
    (ha : a ∈ affineSpan ℝ ({p, q} : Set ℝ²))
    (hb : b ∈ affineSpan ℝ ({p, q} : Set ℝ²))
    (hc : c ∈ affineSpan ℝ ({p, q} : Set ℝ²)) :
    det2 a b c = 0 := by
  obtain ⟨ra, rfl⟩ := exists_smul_vadd_of_mem_affineSpan_pair ha
  obtain ⟨rb, rfl⟩ := exists_smul_vadd_of_mem_affineSpan_pair hb
  obtain ⟨rc, rfl⟩ := exists_smul_vadd_of_mem_affineSpan_pair hc
  simp only [det2, vadd_eq_add, vsub_eq_sub, PiLp.add_apply, PiLp.smul_apply,
    PiLp.sub_apply, smul_eq_mul]
  ring

/-- Conversely, if `p ≠ q` and `det2 p x q = 0`, then `x ∈ affineSpan ℝ {p, q}`. -/
lemma mem_affineSpan_pair_of_det2_eq_zero {p q x : ℝ²} (hpq : p ≠ q)
    (hdet : det2 p x q = 0) : x ∈ affineSpan ℝ ({p, q} : Set ℝ²) := by
  have h_coord : p 0 ≠ q 0 ∨ p 1 ≠ q 1 := by
    by_contra! h
    apply hpq
    ext i
    fin_cases i
    · exact h.1
    · exact h.2
  rw [det2] at hdet
  rcases h_coord with h0 | h1
  · have h_sub : p 0 - q 0 ≠ 0 := sub_ne_zero.2 h0
    let r : ℝ := (x 0 - q 0) / (p 0 - q 0)
    have hx : x = r • (p -ᵥ q) +ᵥ q := by
      ext i
      simp only [vadd_eq_add, vsub_eq_sub, PiLp.add_apply, PiLp.smul_apply,
        PiLp.sub_apply, smul_eq_mul, r]
      fin_cases i
      · change x 0 = (x 0 - q 0) / (p 0 - q 0) * (p 0 - q 0) + q 0
        field_simp
        ring
      · change x 1 = (x 0 - q 0) / (p 0 - q 0) * (p 1 - q 1) + q 1
        field_simp
        linear_combination hdet
    rw [hx]
    exact smul_vsub_vadd_mem_affineSpan_pair p q r
  · have h_sub : p 1 - q 1 ≠ 0 := sub_ne_zero.2 h1
    let r : ℝ := (x 1 - q 1) / (p 1 - q 1)
    have hx : x = r • (p -ᵥ q) +ᵥ q := by
      ext i
      simp only [vadd_eq_add, vsub_eq_sub, PiLp.add_apply, PiLp.smul_apply,
        PiLp.sub_apply, smul_eq_mul, r]
      fin_cases i
      · change x 0 = (x 1 - q 1) / (p 1 - q 1) * (p 0 - q 0) + q 0
        field_simp
        linear_combination -hdet
      · change x 1 = (x 1 - q 1) / (p 1 - q 1) * (p 1 - q 1) + q 1
        field_simp
        ring
    rw [hx]
    exact smul_vsub_vadd_mem_affineSpan_pair p q r

/-- The 3-direction rational coordinate transformation on `ℝ² \ {y = 0}` (`notes.txt` line 224). -/
noncomputable def projX (δ₀ : ℝ) (p : ℝ²) : ℝ := (1 - δ₀) * p 0 / p 1
noncomputable def projY (δ₀ : ℝ) (p : ℝ²) : ℝ := δ₀ * (p 0 - 1) / p 1

/-- Exact determinant preservation identity for `(projX δ₀, projY δ₀)` (`notes.txt` line 224). -/
lemma det2_proj_eq (δ₀ : ℝ) (a b c : ℝ²) (ha : a 1 ≠ 0) (hb : b 1 ≠ 0) (hc : c 1 ≠ 0) :
    (projX δ₀ a - projX δ₀ c) * (projY δ₀ b - projY δ₀ c) -
      (projX δ₀ b - projX δ₀ c) * (projY δ₀ a - projY δ₀ c) =
      δ₀ * (1 - δ₀) * det2 a b c / (a 1 * b 1 * c 1) := by
  simp only [projX, projY, det2]
  field_simp
  ring

/- ## Section 4: Line Uniqueness and `NonCollinearFor 5 S` Consequences -/

/-- Any two distinct points `p', q'` lying on the line `affineSpan ℝ {p, q}` (`p ≠ q`) span the
exact same line `affineSpan ℝ {p, q}`. -/
lemma affineSpan_pair_eq_of_mem {p q p' q' : ℝ²} (_hpq : p ≠ q) (hp'q' : p' ≠ q')
    (hp' : p' ∈ affineSpan ℝ ({p, q} : Set ℝ²))
    (hq' : q' ∈ affineSpan ℝ ({p, q} : Set ℝ²)) :
    affineSpan ℝ ({p', q'} : Set ℝ²) = affineSpan ℝ ({p, q} : Set ℝ²) := by
  have h_le : affineSpan ℝ ({p', q'} : Set ℝ²) ≤ affineSpan ℝ ({p, q} : Set ℝ²) :=
    affineSpan_le.2 (Set.insert_subset hp' (Set.singleton_subset_iff.2 hq'))
  have h_col : Collinear ℝ ({p, q} : Set ℝ²) := collinear_pair ℝ p q
  have h_dim_le : Module.finrank ℝ (vectorSpan ℝ ({p, q} : Set ℝ²)) ≤ 1 :=
    collinear_iff_finrank_le_one.1 h_col
  have h_indep : AffineIndependent ℝ ![p', q'] := affineIndependent_of_ne ℝ hp'q'
  have h_range : Set.range ![p', q'] = ({p', q'} : Set ℝ²) := by
    ext x; simp [Matrix.range_cons, Matrix.range_empty, or_comm]
  have h_dim_ge : 1 ≤ Module.finrank ℝ (vectorSpan ℝ ({p', q'} : Set ℝ²)) := by
    rw [← h_range, h_indep.finrank_vectorSpan (Fintype.card_fin 2)]
  have h_eq_dir : (affineSpan ℝ ({p', q'} : Set ℝ²)).direction =
      (affineSpan ℝ ({p, q} : Set ℝ²)).direction := by
    refine Submodule.eq_of_le_of_finrank_le (direction_le h_le) ?_
    rw [direction_affineSpan, direction_affineSpan]
    exact h_dim_le.trans h_dim_ge
  exact eq_of_direction_eq_of_nonempty_of_le h_eq_dir
    ⟨p', mem_affineSpan ℝ (Set.mem_insert p' {q'})⟩ h_le

/-- Under `NonCollinearFor 5 S`, any line `L` containing 4 distinct points `a, b, c, d ∈ S`
cannot contain a 5th distinct point `e ∈ S`. -/
lemma not_mem_line_of_four_mem {S : Set ℝ²} (hS5 : NonCollinearFor 5 S)
    {L : AffineSubspace ℝ ℝ²} (hL : Collinear ℝ (L : Set ℝ²))
    {a b c d e : ℝ²} (haS : a ∈ S) (hbS : b ∈ S) (hcS : c ∈ S) (hdS : d ∈ S) (heS : e ∈ S)
    (haL : a ∈ L) (hbL : b ∈ L) (hcL : c ∈ L) (hdL : d ∈ L) (heL : e ∈ L)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e) : False := by
  let A : Set ℝ² := {a, b, c, d, e}
  have hAS : A ⊆ S := by
    intro x hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
  have hAL : A ⊆ (L : Set ℝ²) := by
    intro x hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
  have hAfin : A.Finite := by simp [A]
  have hAcard : A.ncard = 5 := by
    rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem,
      Set.ncard_insert_of_notMem, Set.ncard_singleton]
    · simp [hde]
    · simp [hcd, hce]
    · simp [hbc, hbd, hbe]
    · simp [hab, hac, had, hae]
  exact hS5 A hAS hAfin hAcard (hL.subset hAL)

/-- Under `NonCollinearFor 5 S`, if `p, q ∈ S` (`p ≠ q`) and `a, b, c ∈ S` are three additional
points such that `{p, q, a, b, c}` are 5 pairwise distinct points with `det2 p a q = 0`,
`det2 p b q = 0`, and `det2 p c q = 0`, we get a contradiction (`False`). -/
lemma false_of_five_det2_eq_zero {S : Set ℝ²} (hS5 : NonCollinearFor 5 S)
    {p q a b c : ℝ²} (hpS : p ∈ S) (hqS : q ∈ S) (haS : a ∈ S) (hbS : b ∈ S) (hcS : c ∈ S)
    (hpq : p ≠ q) (hpa : p ≠ a) (hpb : p ≠ b) (hpc : p ≠ c)
    (hqa : q ≠ a) (hqb : q ≠ b) (hqc : q ≠ c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha_det : det2 p a q = 0) (hb_det : det2 p b q = 0) (hc_det : det2 p c q = 0) : False := by
  have hL_col : Collinear ℝ (affineSpan ℝ ({p, q} : Set ℝ²) : Set ℝ²) := by
    rw [collinear_iff_finrank_le_one, ← AffineSubspace.direction_eq_vectorSpan,
      direction_affineSpan, ← collinear_iff_finrank_le_one]
    exact collinear_pair ℝ p q
  exact not_mem_line_of_four_mem hS5 hL_col
    hpS hqS haS hbS hcS
    (mem_affineSpan ℝ (by simp))
    (mem_affineSpan ℝ (by simp))
    (mem_affineSpan_pair_of_det2_eq_zero hpq ha_det)
    (mem_affineSpan_pair_of_det2_eq_zero hpq hb_det)
    (mem_affineSpan_pair_of_det2_eq_zero hpq hc_det)
    hpq hpa hpb hpc hqa hqb hqc hab hac hbc

/- ## Section 5: Lexicographic Order on `ℝ²` and Canonical 4-Tuple Extraction -/

/-- Strict lexicographic order on `ℝ²`. -/
def lexLt (p q : ℝ²) : Prop :=
  p 0 < q 0 ∨ (p 0 = q 0 ∧ p 1 < q 1)

lemma lexLt_irrefl (p : ℝ²) : ¬ lexLt p p := by
  simp [lexLt]

lemma lexLt_trans {p q r : ℝ²} (hpq : lexLt p q) (hqr : lexLt q r) : lexLt p r := by
  rcases hpq with h1 | ⟨h1, h2⟩ <;> rcases hqr with h3 | ⟨h3, h4⟩
  · exact Or.inl (h1.trans h3)
  · exact Or.inl (h3 ▸ h1)
  · exact Or.inl (h1.symm ▸ h3)
  · exact Or.inr ⟨h1.trans h3, h2.trans h4⟩

lemma lexLt_trichotomous (p q : ℝ²) : lexLt p q ∨ p = q ∨ lexLt q p := by
  rcases lt_trichotomy (p 0) (q 0) with h0 | h0 | h0
  · exact Or.inl (Or.inl h0)
  · rcases lt_trichotomy (p 1) (q 1) with h1 | h1 | h1
    · exact Or.inl (Or.inr ⟨h0, h1⟩)
    · refine Or.inr (Or.inl ?_)
      ext i; fin_cases i
      · exact h0
      · exact h1
    · exact Or.inr (Or.inr (Or.inr ⟨h0.symm, h1⟩))
  · exact Or.inr (Or.inr (Or.inl h0))

lemma ne_of_lexLt {p q : ℝ²} (h : lexLt p q) : p ≠ q := by
  rintro rfl
  exact lexLt_irrefl p h

/-- If three collinear points `a, b, c ∈ ℝ²` satisfy `lexLt a b` and `lexLt b c`, then `b` is a
strict convex combination `(1 - t) • a + t • c` with `0 < t ∧ t < 1`. -/
lemma exists_convex_of_lexLt {a b c : ℝ²}
    (hb : b ∈ affineSpan ℝ ({a, c} : Set ℝ²))
    (hab : lexLt a b) (hbc : lexLt b c) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ b = (1 - t) • a + t • c := by
  rw [Set.pair_comm] at hb
  obtain ⟨t, ht_eq⟩ := exists_smul_vadd_of_mem_affineSpan_pair hb
  have hb_eq : b = (1 - t) • a + t • c := by
    ext i
    have hi := congr_arg (fun x : ℝ² ↦ x i) ht_eq
    simp only [vadd_eq_add, vsub_eq_sub, PiLp.add_apply, PiLp.smul_apply,
      PiLp.sub_apply, smul_eq_mul] at hi ⊢
    linarith
  refine ⟨t, ?_, ?_, hb_eq⟩
  · have h_ac : lexLt a c := lexLt_trans hab hbc
    have hb0 : b 0 = (1 - t) * a 0 + t * c 0 := by
      simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
        congr_arg (fun x : ℝ² ↦ x 0) hb_eq
    have hb1 : b 1 = (1 - t) * a 1 + t * c 1 := by
      simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
        congr_arg (fun x : ℝ² ↦ x 1) hb_eq
    rcases h_ac with h0 | ⟨h0, h1⟩
    · rcases hab with hab0 | ⟨hab0, hab1⟩
      · nlinarith
      · have : t * (c 0 - a 0) = 0 := by linarith
        rcases mul_eq_zero.1 this with rfl | h_contra
        · linarith
        · linarith
    · have hb0' : b 0 = a 0 := by rw [hb0, ← h0]; ring
      nlinarith [hab.resolve_left (by linarith)]
  · have h_ac : lexLt a c := lexLt_trans hab hbc
    have hb0 : b 0 = (1 - t) * a 0 + t * c 0 := by
      simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
        congr_arg (fun x : ℝ² ↦ x 0) hb_eq
    have hb1 : b 1 = (1 - t) * a 1 + t * c 1 := by
      simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
        congr_arg (fun x : ℝ² ↦ x 1) hb_eq
    rcases h_ac with h0 | ⟨h0, h1⟩
    · rcases hbc with hbc0 | ⟨hbc0, hbc1⟩
      · nlinarith
      · have : (1 - t) * (c 0 - a 0) = 0 := by linarith
        rcases mul_eq_zero.1 this with h_t1 | h_contra
        · have ht1 : t = 1 := by linarith
          subst ht1
          linarith
        · linarith
    · have hb0' : b 0 = c 0 := by rw [hb0, h0]; ring
      nlinarith [hbc.resolve_left (by linarith)]

/-- Injection of `ℝ²` into `ℝ ×ₗ ℝ` inducing the lexicographic linear order. -/
def toLex2 (p : ℝ²) : ℝ ×ₗ ℝ := toLex (p 0, p 1)

lemma toLex2_injective : Injective toLex2 := by
  intro p q h
  have h' : (p 0, p 1) = (q 0, q 1) := congr_arg ofLex h
  ext i; fin_cases i
  · exact congr_arg Prod.fst h'
  · exact congr_arg Prod.snd h'

lemma toLex2_lt_iff {p q : ℝ²} : toLex2 p < toLex2 q ↔ lexLt p q := by
  simp [toLex2, Prod.Lex.lt_iff, lexLt]

/-- Given a finite set `S : Set ℝ²` with `S.ncard = n`, there exists an injection `p_of : Fin n → ℝ²`
whose range is `S` and which is strictly monotone with respect to `lexLt`. -/
lemma exists_lex_order_iso {S : Set ℝ²} {n : ℕ} (hS_fin : S.Finite) (hS_card : S.ncard = n) :
    ∃ p_of : Fin n → ℝ², Injective p_of ∧ Set.range p_of = S ∧
      ∀ ⦃i j : Fin n⦄, i < j ↔ lexLt (p_of i) (p_of j) := by
  classical
  let s_fin : Finset ℝ² := hS_fin.toFinset
  let s_lex : Finset (ℝ ×ₗ ℝ) := s_fin.image toLex2
  have h_card : #s_lex = n := by
    rw [card_image_of_injective _ toLex2_injective]
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, hS_card]
  let iso : Fin n ≃o s_lex := s_lex.orderIsoOfFin h_card
  have h_mem : ∀ i : Fin n, ∃ p ∈ S, toLex2 p = (iso i).val := by
    intro i
    have hi : (iso i).val ∈ s_lex := (iso i).prop
    rcases mem_image.1 hi with ⟨p, hp, h_eq⟩
    rw [Set.Finite.mem_toFinset] at hp
    exact ⟨p, hp, h_eq⟩
  choose p_of hp_mem hp_lex using h_mem
  have hp_inj : Injective p_of := by
    intro i j h_eq
    have h_val : (iso i).val = (iso j).val := by rw [← hp_lex i, ← hp_lex j, h_eq]
    exact iso.injective (Subtype.ext h_val)
  refine ⟨p_of, hp_inj, ?_, ?_⟩
  · ext p
    simp only [Set.mem_range]
    refine ⟨?_, fun hpS ↦ ?_⟩
    · rintro ⟨i, rfl⟩
      exact hp_mem i
    · have hp_in : toLex2 p ∈ s_lex := by
        refine mem_image.2 ⟨p, ?_, rfl⟩
        rwa [Set.Finite.mem_toFinset]
      let j : Fin n := iso.symm ⟨toLex2 p, hp_in⟩
      refine ⟨j, toLex2_injective ?_⟩
      rw [hp_lex j]
      simp [j]
  · intro i j
    rw [← toLex2_lt_iff, hp_lex i, hp_lex j]
    exact iso.lt_iff_lt.symm

/-- Structure packaging the properties of a canonical 4-point line family on `Fin n`. -/
structure OrderedQuadrupleFamily (n : ℕ) (p_of : Fin n → ℝ²) where
  Q : Finset (Fin n × Fin n × Fin n × Fin n)
  lt₀₁ : ∀ q ∈ Q, q.1 < q.2.1
  lt₁₂ : ∀ q ∈ Q, q.2.1 < q.2.2.1
  lt₂₃ : ∀ q ∈ Q, q.2.2.1 < q.2.2.2
  mem_line : ∀ q ∈ Q, ∀ i : Fin n,
    p_of i ∈ affineSpan ℝ ({p_of q.1, p_of q.2.1} : Set ℝ²) ↔
      i = q.1 ∨ i = q.2.1 ∨ i = q.2.2.1 ∨ i = q.2.2.2
  eq_of_two_mem : ∀ q₁ ∈ Q, ∀ q₂ ∈ Q, ∀ i j : Fin n, i ≠ j →
    (i = q₁.1 ∨ i = q₁.2.1 ∨ i = q₁.2.2.1 ∨ i = q₁.2.2.2) →
    (j = q₁.1 ∨ j = q₁.2.1 ∨ j = q₁.2.2.1 ∨ j = q₁.2.2.2) →
    (i = q₂.1 ∨ i = q₂.2.1 ∨ i = q₂.2.2.1 ∨ i = q₂.2.2.2) →
    (j = q₂.1 ∨ j = q₂.2.1 ∨ j = q₂.2.2.1 ∨ j = q₂.2.2.2) →
    q₁ = q₂

/-- Any 4-element `Finset (Fin n)` is equal to `{i₀, i₁, i₂, i₃}` for a unique strictly
increasing quadruple `i₀ < i₁ < i₂ < i₃`. -/
lemma finset_card_four_eq {n : ℕ} (I : Finset (Fin n)) (hI : #I = 4) :
    let e := I.orderIsoOfFin hI
    (e 0).val < (e 1).val ∧ (e 1).val < (e 2).val ∧ (e 2).val < (e 3).val ∧
      ∀ i : Fin n, i ∈ I ↔ i = (e 0).val ∨ i = (e 1).val ∨ i = (e 2).val ∨ i = (e 3).val := by
  intro e
  refine ⟨e.lt_iff_lt.2 (by decide), e.lt_iff_lt.2 (by decide), e.lt_iff_lt.2 (by decide), ?_⟩
  intro i
  refine ⟨fun hi ↦ ?_, ?_⟩
  · obtain ⟨k, hk⟩ : ∃ k : Fin 4, (e k).val = i := ⟨e.symm ⟨i, hi⟩, by simp⟩
    fin_cases k
    · exact Or.inl hk.symm
    · exact Or.inr (Or.inl hk.symm)
    · exact Or.inr (Or.inr (Or.inl hk.symm))
    · exact Or.inr (Or.inr (Or.inr hk.symm))
  · rintro (rfl | rfl | rfl | rfl) <;> exact (e _).prop

/-- If two strictly increasing quadruples in `Fin n` have the same underlying 4-element set,
they are equal. -/
lemma eq_of_lt_of_iff {n : ℕ} {a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : Fin n}
    (ha₀₁ : a₀ < a₁) (ha₁₂ : a₁ < a₂) (ha₂₃ : a₂ < a₃)
    (hb₀₁ : b₀ < b₁) (hb₁₂ : b₁ < b₂) (hb₂₃ : b₂ < b₃)
    (h_iff : ∀ i : Fin n,
      (i = a₀ ∨ i = a₁ ∨ i = a₂ ∨ i = a₃) ↔ (i = b₀ ∨ i = b₁ ∨ i = b₂ ∨ i = b₃)) :
    (a₀, a₁, a₂, a₃) = (b₀, b₁, b₂, b₃) := by
  have ha₀ : a₀ = b₀ ∨ a₀ = b₁ ∨ a₀ = b₂ ∨ a₀ = b₃ := (h_iff a₀).1 (Or.inl rfl)
  have ha₁ : a₁ = b₀ ∨ a₁ = b₁ ∨ a₁ = b₂ ∨ a₁ = b₃ := (h_iff a₁).1 (Or.inr (Or.inl rfl))
  have ha₂ : a₂ = b₀ ∨ a₂ = b₁ ∨ a₂ = b₂ ∨ a₂ = b₃ := (h_iff a₂).1 (Or.inr (Or.inr (Or.inl rfl)))
  have ha₃ : a₃ = b₀ ∨ a₃ = b₁ ∨ a₃ = b₂ ∨ a₃ = b₃ := (h_iff a₃).1 (Or.inr (Or.inr (Or.inr rfl)))
  have hb₀ : b₀ = a₀ ∨ b₀ = a₁ ∨ b₀ = a₂ ∨ b₀ = a₃ := (h_iff b₀).2 (Or.inl rfl)
  have hb₁ : b₁ = a₀ ∨ b₁ = a₁ ∨ b₁ = a₂ ∨ b₁ = a₃ := (h_iff b₁).2 (Or.inr (Or.inl rfl))
  have hb₂ : b₂ = a₀ ∨ b₂ = a₁ ∨ b₂ = a₂ ∨ b₂ = a₃ := (h_iff b₂).2 (Or.inr (Or.inr (Or.inl rfl)))
  have hb₃ : b₃ = a₀ ∨ b₃ = a₁ ∨ b₃ = a₂ ∨ b₃ = a₃ := (h_iff b₃).2 (Or.inr (Or.inr (Or.inr rfl)))
  simp only [Prod.mk.injEq, Fin.ext_iff, Fin.lt_def] at *
  omega

/-- Extraction of `OrderedQuadrupleFamily` from any set `LSet` of 4-point lines of `S`. -/
lemma exists_ordered_quadruple_family {S : Set ℝ²} {n : ℕ}
    (p_of : Fin n → ℝ²) (hp_inj : Injective p_of) (hp_range : Set.range p_of = S)
    (LSet : Set (AffineSubspace ℝ ℝ²))
    (hLSet : ∀ L ∈ LSet, (∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ affineSpan ℝ ({p, q} : Set ℝ²) = L) ∧
      (↑L ∩ S).ncard = 4) :
    ∃ F : OrderedQuadrupleFamily n p_of, #F.Q = LSet.ncard := by
  classical
  have hI_card : ∀ L ∈ LSet, #(univ.filter fun i : Fin n ↦ p_of i ∈ L) = 4 := by
    intro L hL
    have h4 := (hLSet L hL).2
    rw [← h4, ← Set.ncard_coe_finset]
    have h_bij : Set.BijOn p_of ↑(univ.filter fun i : Fin n ↦ p_of i ∈ L) (↑L ∩ S) := by
      refine ⟨fun i hi ↦ ?_, hp_inj.injOn, fun x hx ↦ ?_⟩
      · simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hi
        exact ⟨hi, hp_range ▸ Set.mem_range_self i⟩
      · obtain ⟨i, rfl⟩ : x ∈ Set.range p_of := hp_range.symm ▸ hx.2
        exact ⟨i, by simpa using hx.1, rfl⟩
    exact h_bij.ncard_eq
  let quadOf (L : AffineSubspace ℝ ℝ²) (hL : L ∈ LSet) : Fin n × Fin n × Fin n × Fin n :=
    let e := (univ.filter fun i : Fin n ↦ p_of i ∈ L).orderIsoOfFin (hI_card L hL)
    ((e 0).val, (e 1).val, (e 2).val, (e 3).val)
  let Q : Finset (Fin n × Fin n × Fin n × Fin n) :=
    univ.filter fun q ↦ ∃ L : AffineSubspace ℝ ℝ², ∃ hL : L ∈ LSet, quadOf L hL = q
  have h_mem_Q : ∀ q ∈ Q,
      q.1 < q.2.1 ∧ q.2.1 < q.2.2.1 ∧ q.2.2.1 < q.2.2.2 ∧
      ∀ i : Fin n, p_of i ∈ affineSpan ℝ ({p_of q.1, p_of q.2.1} : Set ℝ²) ↔
        i = q.1 ∨ i = q.2.1 ∨ i = q.2.2.1 ∨ i = q.2.2.2 := by
    intro q hq
    simp only [Q, mem_filter, mem_univ, true_and] at hq
    rcases hq with ⟨L, hL, rfl⟩
    have h_four := finset_card_four_eq (univ.filter fun i : Fin n ↦ p_of i ∈ L) (hI_card L hL)
    simp only [mem_filter, mem_univ, true_and] at h_four
    obtain ⟨h01, h12, h23, h_iff⟩ := h_four
    refine ⟨h01, h12, h23, ?_⟩
    rcases (hLSet L hL).1 with ⟨p, hpS, p', hp'S, hpp', rfl⟩
    have h0_mem : p_of (quadOf (affineSpan ℝ {p, p'}) hL).1 ∈ affineSpan ℝ ({p, p'} : Set ℝ²) :=
      (h_iff _).2 (Or.inl rfl)
    have h1_mem : p_of (quadOf (affineSpan ℝ {p, p'}) hL).2.1 ∈ affineSpan ℝ ({p, p'} : Set ℝ²) :=
      (h_iff _).2 (Or.inr (Or.inl rfl))
    have h01_ne : p_of (quadOf (affineSpan ℝ {p, p'}) hL).1 ≠
        p_of (quadOf (affineSpan ℝ {p, p'}) hL).2.1 :=
      hp_inj.ne h01.ne
    have h_span := affineSpan_pair_eq_of_mem hpp' h01_ne h0_mem h1_mem
    intro i
    rw [h_span]
    exact h_iff i
  have h_eq_two : ∀ q₁ ∈ Q, ∀ q₂ ∈ Q, ∀ i j : Fin n, i ≠ j →
      (i = q₁.1 ∨ i = q₁.2.1 ∨ i = q₁.2.2.1 ∨ i = q₁.2.2.2) →
      (j = q₁.1 ∨ j = q₁.2.1 ∨ j = q₁.2.2.1 ∨ j = q₁.2.2.2) →
      (i = q₂.1 ∨ i = q₂.2.1 ∨ i = q₂.2.2.1 ∨ i = q₂.2.2.2) →
      (j = q₂.1 ∨ j = q₂.2.1 ∨ j = q₂.2.2.1 ∨ j = q₂.2.2.2) →
      q₁ = q₂ := by
    intro q₁ hq₁ q₂ hq₂ i j hij hi₁ hj₁ hi₂ hj₂
    obtain ⟨h1_01, h1_12, h1_23, h1_iff⟩ := h_mem_Q q₁ hq₁
    obtain ⟨h2_01, h2_12, h2_23, h2_iff⟩ := h_mem_Q q₂ hq₂
    have hp_ij : p_of i ≠ p_of j := hp_inj.ne hij
    have h_span₁ := affineSpan_pair_eq_of_mem (hp_inj.ne h1_01.ne) hp_ij
      ((h1_iff i).2 hi₁) ((h1_iff j).2 hj₁)
    have h_span₂ := affineSpan_pair_eq_of_mem (hp_inj.ne h2_01.ne) hp_ij
      ((h2_iff i).2 hi₂) ((h2_iff j).2 hj₂)
    have h_span_eq : affineSpan ℝ ({p_of q₁.1, p_of q₁.2.1} : Set ℝ²) =
        affineSpan ℝ ({p_of q₂.1, p_of q₂.2.1} : Set ℝ²) := h_span₁.symm.trans h_span₂
    exact eq_of_lt_of_iff h1_01 h1_12 h1_23 h2_01 h2_12 h2_23 fun k ↦ by
      rw [← h1_iff k, ← h2_iff k, h_span_eq]
  refine ⟨⟨Q, fun q hq ↦ (h_mem_Q q hq).1, fun q hq ↦ (h_mem_Q q hq).2.1,
    fun q hq ↦ (h_mem_Q q hq).2.2.1, fun q hq ↦ (h_mem_Q q hq).2.2.2, h_eq_two⟩, ?_⟩
  rw [← Set.ncard_coe_finset]
  let f : Q → ℝ² × ℝ² := fun q ↦ (p_of q.val.1, p_of q.val.2.1)
  have h_bij : Set.BijOn (fun q : Fin n × Fin n × Fin n × Fin n ↦
      affineSpan ℝ ({p_of q.1, p_of q.2.1} : Set ℝ²)) (Q : Set _) LSet := by
    refine ⟨fun q hq ↦ ?_, fun q₁ hq₁ q₂ hq₂ h_span ↦ ?_, fun L hL ↦ ?_⟩
    · simp only [Q, Finset.mem_coe, mem_filter, mem_univ, true_and] at hq
      rcases hq with ⟨L, hL, rfl⟩
      have h_four := finset_card_four_eq (univ.filter fun i : Fin n ↦ p_of i ∈ L) (hI_card L hL)
      simp only [mem_filter, mem_univ, true_and] at h_four
      obtain ⟨h01, _, _, h_iff⟩ := h_four
      rcases (hLSet L hL).1 with ⟨p, _, p', _, hpp', rfl⟩
      have h_span := affineSpan_pair_eq_of_mem hpp' (hp_inj.ne h01.ne)
        ((h_iff _).2 (Or.inl rfl)) ((h_iff _).2 (Or.inr (Or.inl rfl)))
      dsimp only
      rwa [h_span]
    · obtain ⟨h1_01, h1_12, h1_23, h1_iff⟩ := h_mem_Q q₁ hq₁
      obtain ⟨h2_01, h2_12, h2_23, h2_iff⟩ := h_mem_Q q₂ hq₂
      dsimp only at h_span
      exact eq_of_lt_of_iff h1_01 h1_12 h1_23 h2_01 h2_12 h2_23 fun k ↦ by
        rw [← h1_iff k, ← h2_iff k, h_span]
    · refine ⟨quadOf L hL, ?_, ?_⟩
      · simp only [Q, Finset.mem_coe, mem_filter, mem_univ, true_and]
        exact ⟨L, hL, rfl⟩
      · have h_four := finset_card_four_eq (univ.filter fun i : Fin n ↦ p_of i ∈ L) (hI_card L hL)
        simp only [mem_filter, mem_univ, true_and] at h_four
        obtain ⟨h01, _, _, h_iff⟩ := h_four
        rcases (hLSet L hL).1 with ⟨p, _, p', _, hpp', rfl⟩
        exact affineSpan_pair_eq_of_mem hpp' (hp_inj.ne h01.ne)
          ((h_iff _).2 (Or.inl rfl)) ((h_iff _).2 (Or.inr (Or.inl rfl)))
  exact h_bij.ncard_eq

namespace OrderedQuadrupleFamily

variable {n : ℕ} {p_of : Fin n → ℝ²} (F : OrderedQuadrupleFamily n p_of)

lemma lt₀₂ {q : Fin n × Fin n × Fin n × Fin n} (hq : q ∈ F.Q) : q.1 < q.2.2.1 :=
  (F.lt₀₁ q hq).trans (F.lt₁₂ q hq)

lemma lt₀₃ {q : Fin n × Fin n × Fin n × Fin n} (hq : q ∈ F.Q) : q.1 < q.2.2.2 :=
  (F.lt₀₂ hq).trans (F.lt₂₃ q hq)

lemma lt₁₃ {q : Fin n × Fin n × Fin n × Fin n} (hq : q ∈ F.Q) : q.2.1 < q.2.2.2 :=
  (F.lt₁₂ q hq).trans (F.lt₂₃ q hq)

/-- The map `q ↦ (q.1, q.2.1)` is injective on `F.Q`. -/
lemma injOn_fst_snd : Set.InjOn (fun q : Fin n × Fin n × Fin n × Fin n ↦ (q.1, q.2.1)) F.Q := by
  intro q₁ hq₁ q₂ hq₂ h
  simp only [Prod.mk.injEq] at h
  exact F.eq_of_two_mem q₁ hq₁ q₂ hq₂ q₁.1 q₁.2.1 (F.lt₀₁ q₁ hq₁).ne
    (Or.inl rfl) (Or.inr (Or.inl rfl))
    (Or.inl h.1) (Or.inr (Or.inl h.2))

/-- The number of quadruples in `F.Q` is at most `n ^ 2`. -/
lemma card_le_sq : #F.Q ≤ n ^ 2 := by
  calc
    #F.Q = #(F.Q.image fun q ↦ (q.1, q.2.1)) := (card_image_of_injOn F.injOn_fst_snd).symm
    _ ≤ #(univ : Finset (Fin n × Fin n)) := card_le_univ _
    _ = n ^ 2 := by rw [card_univ, Fintype.card_prod, Fintype.card_fin, sq]

/-- Tripartite projection `t₀₁₂` of `F.Q` onto the first three coordinates `(q.1, q.2.1, q.2.2.1)`. -/
def t₀₁₂ : Finset (Fin n × Fin n × Fin n) :=
  F.Q.image fun q ↦ (q.1, q.2.1, q.2.2.1)

lemma card_t₀₁₂ : #F.t₀₁₂ = #F.Q := by
  refine card_image_of_injOn fun q₁ hq₁ q₂ hq₂ h ↦ ?_
  simp only [Prod.mk.injEq] at h
  exact F.injOn_fst_snd hq₁ hq₂ (Prod.ext h.1 h.2.1)

instance explicitDisjoint_t₀₁₂ : SimpleGraph.TripartiteFromTriangles.ExplicitDisjoint F.t₀₁₂ where
  inj₀ := by
    intro a b c a' h₁ h₂
    simp only [t₀₁₂, mem_image] at h₁ h₂
    rcases h₁ with ⟨q₁, hq₁, hq₁_eq⟩
    rcases h₂ with ⟨q₂, hq₂, hq₂_eq⟩
    simp only [Prod.mk.injEq] at hq₁_eq hq₂_eq
    have hq := F.eq_of_two_mem q₁ hq₁ q₂ hq₂ b c
      (by rw [← hq₁_eq.2.1, ← hq₁_eq.2.2]; exact (F.lt₁₂ q₁ hq₁).ne)
      (Or.inr (Or.inl hq₁_eq.2.1.symm)) (Or.inr (Or.inr (Or.inl hq₁_eq.2.2.symm)))
      (Or.inr (Or.inl hq₂_eq.2.1.symm)) (Or.inr (Or.inr (Or.inl hq₂_eq.2.2.symm)))
    subst hq
    exact hq₁_eq.1.symm.trans hq₂_eq.1
  inj₁ := by
    intro a b c b' h₁ h₂
    simp only [t₀₁₂, mem_image] at h₁ h₂
    rcases h₁ with ⟨q₁, hq₁, hq₁_eq⟩
    rcases h₂ with ⟨q₂, hq₂, hq₂_eq⟩
    simp only [Prod.mk.injEq] at hq₁_eq hq₂_eq
    have hq := F.eq_of_two_mem q₁ hq₁ q₂ hq₂ a c
      (by rw [← hq₁_eq.1, ← hq₁_eq.2.2]; exact (F.lt₀₂ hq₁).ne)
      (Or.inl hq₁_eq.1.symm) (Or.inr (Or.inr (Or.inl hq₁_eq.2.2.symm)))
      (Or.inl hq₂_eq.1.symm) (Or.inr (Or.inr (Or.inl hq₂_eq.2.2.symm)))
    subst hq
    exact hq₁_eq.2.1.symm.trans hq₂_eq.2.1
  inj₂ := by
    intro a b c c' h₁ h₂
    simp only [t₀₁₂, mem_image] at h₁ h₂
    rcases h₁ with ⟨q₁, hq₁, hq₁_eq⟩
    rcases h₂ with ⟨q₂, hq₂, hq₂_eq⟩
    simp only [Prod.mk.injEq] at hq₁_eq hq₂_eq
    have hq := F.eq_of_two_mem q₁ hq₁ q₂ hq₂ a b
      (by rw [← hq₁_eq.1, ← hq₁_eq.2.1]; exact (F.lt₀₁ q₁ hq₁).ne)
      (Or.inl hq₁_eq.1.symm) (Or.inr (Or.inl hq₁_eq.2.1.symm))
      (Or.inl hq₂_eq.1.symm) (Or.inr (Or.inl hq₂_eq.2.1.symm))
    subst hq
    exact hq₁_eq.2.2.symm.trans hq₂_eq.2.2

/-- General `ExplicitDisjoint` for any 3-coordinate projection of `F.Q`. -/
lemma explicitDisjoint_image (f₁ f₂ f₃ : (Fin n × Fin n × Fin n × Fin n) → Fin n)
    (hm₁ : ∀ q ∈ F.Q, f₁ q = q.1 ∨ f₁ q = q.2.1 ∨ f₁ q = q.2.2.1 ∨ f₁ q = q.2.2.2)
    (hm₂ : ∀ q ∈ F.Q, f₂ q = q.1 ∨ f₂ q = q.2.1 ∨ f₂ q = q.2.2.1 ∨ f₂ q = q.2.2.2)
    (hm₃ : ∀ q ∈ F.Q, f₃ q = q.1 ∨ f₃ q = q.2.1 ∨ f₃ q = q.2.2.1 ∨ f₃ q = q.2.2.2)
    (hne₁₂ : ∀ q ∈ F.Q, f₁ q ≠ f₂ q)
    (hne₁₃ : ∀ q ∈ F.Q, f₁ q ≠ f₃ q)
    (hne₂₃ : ∀ q ∈ F.Q, f₂ q ≠ f₃ q) :
    SimpleGraph.TripartiteFromTriangles.ExplicitDisjoint
      (F.Q.image fun q ↦ (f₁ q, f₂ q, f₃ q)) where
  inj₀ := by
    intro a b c a' h₁ h₂
    simp only [mem_image] at h₁ h₂
    rcases h₁ with ⟨q₁, hq₁, hq₁_eq⟩
    rcases h₂ with ⟨q₂, hq₂, hq₂_eq⟩
    simp only [Prod.mk.injEq] at hq₁_eq hq₂_eq
    have hq := F.eq_of_two_mem q₁ hq₁ q₂ hq₂ b c
      (by rw [← hq₁_eq.2.1, ← hq₁_eq.2.2]; exact hne₂₃ q₁ hq₁)
      (hq₁_eq.2.1 ▸ hm₂ q₁ hq₁) (hq₁_eq.2.2 ▸ hm₃ q₁ hq₁)
      (hq₂_eq.2.1 ▸ hm₂ q₂ hq₂) (hq₂_eq.2.2 ▸ hm₃ q₂ hq₂)
    subst hq
    exact hq₁_eq.1.symm.trans hq₂_eq.1
  inj₁ := by
    intro a b c b' h₁ h₂
    simp only [mem_image] at h₁ h₂
    rcases h₁ with ⟨q₁, hq₁, hq₁_eq⟩
    rcases h₂ with ⟨q₂, hq₂, hq₂_eq⟩
    simp only [Prod.mk.injEq] at hq₁_eq hq₂_eq
    have hq := F.eq_of_two_mem q₁ hq₁ q₂ hq₂ a c
      (by rw [← hq₁_eq.1, ← hq₁_eq.2.2]; exact hne₁₃ q₁ hq₁)
      (hq₁_eq.1 ▸ hm₁ q₁ hq₁) (hq₁_eq.2.2 ▸ hm₃ q₁ hq₁)
      (hq₂_eq.1 ▸ hm₁ q₂ hq₂) (hq₂_eq.2.2 ▸ hm₃ q₂ hq₂)
    subst hq
    exact hq₁_eq.2.1.symm.trans hq₂_eq.2.1
  inj₂ := by
    intro a b c c' h₁ h₂
    simp only [mem_image] at h₁ h₂
    rcases h₁ with ⟨q₁, hq₁, hq₁_eq⟩
    rcases h₂ with ⟨q₂, hq₂, hq₂_eq⟩
    simp only [Prod.mk.injEq] at hq₁_eq hq₂_eq
    have hq := F.eq_of_two_mem q₁ hq₁ q₂ hq₂ a b
      (by rw [← hq₁_eq.1, ← hq₁_eq.2.1]; exact hne₁₂ q₁ hq₁)
      (hq₁_eq.1 ▸ hm₁ q₁ hq₁) (hq₁_eq.2.1 ▸ hm₂ q₁ hq₁)
      (hq₂_eq.1 ▸ hm₁ q₂ hq₂) (hq₂_eq.2.1 ▸ hm₂ q₂ hq₂)
    subst hq
    exact hq₁_eq.2.2.symm.trans hq₂_eq.2.2

lemma card_image_three (f₁ f₂ f₃ : (Fin n × Fin n × Fin n × Fin n) → Fin n)
    (hm₁ : ∀ q ∈ F.Q, f₁ q = q.1 ∨ f₁ q = q.2.1 ∨ f₁ q = q.2.2.1 ∨ f₁ q = q.2.2.2)
    (hm₂ : ∀ q ∈ F.Q, f₂ q = q.1 ∨ f₂ q = q.2.1 ∨ f₂ q = q.2.2.1 ∨ f₂ q = q.2.2.2)
    (hne₁₂ : ∀ q ∈ F.Q, f₁ q ≠ f₂ q) :
    #(F.Q.image fun q ↦ (f₁ q, f₂ q, f₃ q)) = #F.Q := by
  refine card_image_of_injOn fun q₁ hq₁ q₂ hq₂ h ↦ ?_
  simp only [Prod.mk.injEq] at h
  exact F.eq_of_two_mem q₁ hq₁ q₂ hq₂ (f₁ q₁) (f₂ q₁) (hne₁₂ q₁ hq₁)
    (hm₁ q₁ hq₁) (hm₂ q₁ hq₁) (h.1 ▸ hm₁ q₂ hq₂) (h.2.1 ▸ hm₂ q₂ hq₂)

/-- Restricting `F` to any subset `Q' ⊆ F.Q` produces an `OrderedQuadrupleFamily`. -/
def restrict (Q' : Finset (Fin n × Fin n × Fin n × Fin n)) (hQ' : Q' ⊆ F.Q) :
    OrderedQuadrupleFamily n p_of where
  Q := Q'
  lt₀₁ q hq := F.lt₀₁ q (hQ' hq)
  lt₁₂ q hq := F.lt₁₂ q (hQ' hq)
  lt₂₃ q hq := F.lt₂₃ q (hQ' hq)
  mem_line q hq := F.mem_line q (hQ' hq)
  eq_of_two_mem q₁ hq₁ q₂ hq₂ := F.eq_of_two_mem q₁ (hQ' hq₁) q₂ (hQ' hq₂)

/-- For any `q ∈ F.Q` and any two distinct vertices `i ≠ j` of `q`, a point `p_of k` is collinear
with `p_of i` and `p_of j` (`det2 (p_of i) (p_of k) (p_of j) = 0`) if and only if `k` is one of
the four vertices of `q`. -/
lemma det2_eq_zero_iff_of_mem (hp_inj : Injective p_of)
    {q : Fin n × Fin n × Fin n × Fin n} (hq : q ∈ F.Q)
    {i j : Fin n} (hij : i ≠ j)
    (hi : i = q.1 ∨ i = q.2.1 ∨ i = q.2.2.1 ∨ i = q.2.2.2)
    (hj : j = q.1 ∨ j = q.2.1 ∨ j = q.2.2.1 ∨ j = q.2.2.2)
    (k : Fin n) :
    det2 (p_of i) (p_of k) (p_of j) = 0 ↔
      k = q.1 ∨ k = q.2.1 ∨ k = q.2.2.1 ∨ k = q.2.2.2 := by
  have h01 : p_of q.1 ≠ p_of q.2.1 := hp_inj.ne (F.lt₀₁ q hq).ne
  have hpij : p_of i ≠ p_of j := hp_inj.ne hij
  have h_span : affineSpan ℝ ({p_of i, p_of j} : Set ℝ²) =
      affineSpan ℝ ({p_of q.1, p_of q.2.1} : Set ℝ²) :=
    affineSpan_pair_eq_of_mem h01 hpij ((F.mem_line q hq i).2 hi) ((F.mem_line q hq j).2 hj)
  rw [← F.mem_line q hq k, ← h_span]
  exact ⟨mem_affineSpan_pair_of_det2_eq_zero hpij, fun hk ↦
    det2_eq_zero_of_mem_affineSpan_pair
      (left_mem_affineSpan_pair ℝ (p_of i) (p_of j)) hk
      (right_mem_affineSpan_pair ℝ (p_of i) (p_of j))⟩

/-- Any three points on a quadruple `q ∈ F.Q` have `det2 = 0`. -/
lemma det2_eq_zero_of_mem (hp_inj : Injective p_of)
    {q : Fin n × Fin n × Fin n × Fin n} (hq : q ∈ F.Q)
    (i j k : Fin n)
    (hi : i = q.1 ∨ i = q.2.1 ∨ i = q.2.2.1 ∨ i = q.2.2.2)
    (hj : j = q.1 ∨ j = q.2.1 ∨ j = q.2.2.1 ∨ j = q.2.2.2)
    (hk : k = q.1 ∨ k = q.2.1 ∨ k = q.2.2.1 ∨ k = q.2.2.2) :
    det2 (p_of i) (p_of j) (p_of k) = 0 := by
  by_cases hik : i = k
  · subst hik; simp [det2]
  · exact (F.det2_eq_zero_iff_of_mem hp_inj hq hik hi hk j).2 hj

/-- **Uniform Pencil-Restriction Lemma**: For any 3-coordinate projection `(f₁, f₂, f₃)` of `F.Q`,
applying `exists_anchor_two_line_fin` yields an anchor `zstar : Fin n` and a subset `Q' ⊆ F.Q`
of size `≥ (27 / 2) * triangleRemovalBound (ε / 9) * n^2` such that every `q ∈ Q'` has
`f₃ q ≠ zstar` and its `f₁` and `f₂` vertices lie on lines of `F.Q` through `zstar`. -/
theorem exists_pencil_restriction [NeZero n]
    (f₁ f₂ f₃ : (Fin n × Fin n × Fin n × Fin n) → Fin n)
    (hm₁ : ∀ q ∈ F.Q, f₁ q = q.1 ∨ f₁ q = q.2.1 ∨ f₁ q = q.2.2.1 ∨ f₁ q = q.2.2.2)
    (hm₂ : ∀ q ∈ F.Q, f₂ q = q.1 ∨ f₂ q = q.2.1 ∨ f₂ q = q.2.2.1 ∨ f₂ q = q.2.2.2)
    (hm₃ : ∀ q ∈ F.Q, f₃ q = q.1 ∨ f₃ q = q.2.1 ∨ f₃ q = q.2.2.1 ∨ f₃ q = q.2.2.2)
    (hne₁₂ : ∀ q ∈ F.Q, f₁ q ≠ f₂ q)
    (hne₁₃ : ∀ q ∈ F.Q, f₁ q ≠ f₃ q)
    (hne₂₃ : ∀ q ∈ F.Q, f₂ q ≠ f₃ q)
    {ε : ℝ} (hε : 0 < ε) (hQ : ε * (n : ℝ) ^ 2 ≤ #F.Q)
    (hn : 2 / (27 * SimpleGraph.triangleRemovalBound (ε / 9)) ≤ (n : ℝ)) :
    ∃ zstar : Fin n, ∃ Q' ⊆ F.Q,
      (27 / 2) * SimpleGraph.triangleRemovalBound (ε / 9) * (n : ℝ) ^ 2 ≤ #Q' ∧
      ∀ q ∈ Q', f₃ q ≠ zstar ∧
        (∃ q₁ ∈ F.Q, f₁ q₁ = f₁ q ∧ f₃ q₁ = zstar) ∧
        (∃ q₂ ∈ F.Q, f₂ q₂ = f₂ q ∧ f₃ q₂ = zstar) := by
  let t := F.Q.image fun q ↦ (f₁ q, f₂ q, f₃ q)
  have : SimpleGraph.TripartiteFromTriangles.ExplicitDisjoint t :=
    F.explicitDisjoint_image f₁ f₂ f₃ hm₁ hm₂ hm₃ hne₁₂ hne₁₃ hne₂₃
  have ht_card : #t = #F.Q := F.card_image_three f₁ f₂ f₃ hm₁ hm₂ hne₁₂
  have ht_ge : ε * (n : ℝ) ^ 2 ≤ #t := by rw [ht_card]; exact hQ
  have ht_le : (#t : ℝ) ≤ (n : ℝ) ^ 2 := by
    rw [ht_card]; exact_mod_cast F.card_le_sq
  obtain ⟨zstar, hE_card, hE_mem⟩ := exists_anchor_two_line_fin t hε ht_ge ht_le hn
  let E := ((genuineTriangles t).filter fun x ↦ x.2.2 = zstar).image fun x ↦ (x.1, x.2.1)
  let Q' := F.Q.filter fun q ↦ (f₁ q, f₂ q) ∈ E
  refine ⟨zstar, Q', filter_subset _ _, ?_, ?_⟩
  · have hE_sub : E ⊆ Q'.image (fun q ↦ (f₁ q, f₂ q)) := by
      intro p hp
      have hg := hE_mem p hp
      rw [mem_genuineTriangles_iff] at hg
      rcases hg.2.1 with ⟨c', hc'⟩
      rcases mem_image.1 hc' with ⟨q, hq, hq_eq⟩
      simp only [Prod.mk.injEq] at hq_eq
      refine mem_image.2 ⟨q, mem_filter.2 ⟨hq, ?_⟩, Prod.ext hq_eq.1 hq_eq.2.1⟩
      rwa [hq_eq.1, hq_eq.2.1]
    have h_le : (#E : ℝ) ≤ #Q' := by
      exact_mod_cast (card_le_card hE_sub).trans (card_image_le)
    exact hE_card.trans h_le
  · intro q hq
    rw [mem_filter] at hq
    have hg := hE_mem (f₁ q, f₂ q) hq.2
    rw [mem_genuineTriangles_iff] at hg
    refine ⟨?_, ?_, ?_⟩
    · rintro rfl
      exact hg.1 (mem_image.2 ⟨q, hq.1, rfl⟩)
    · rcases hg.2.2.1 with ⟨b', hb'⟩
      rcases mem_image.1 hb' with ⟨q₁, hq₁, hq₁_eq⟩
      simp only [Prod.mk.injEq] at hq₁_eq
      exact ⟨q₁, hq₁, hq₁_eq.1, hq₁_eq.2.2⟩
    · rcases hg.2.2.2 with ⟨a', ha'⟩
      rcases mem_image.1 ha' with ⟨q₂, hq₂, hq₂_eq⟩
      simp only [Prod.mk.injEq] at hq₂_eq
      exact ⟨q₂, hq₂, hq₂_eq.2.1, hq₂_eq.2.2⟩

end OrderedQuadrupleFamily

/-- Division-free strict ray order around an anchor `d` on `{x : ℝ² | lexLt x d}`. -/
def rayLt (d x y : ℝ²) : Prop :=
  0 < det2 d x y

/-- Transitivity of `rayLt d` on `{x : ℝ² | lexLt x d}` via a 1-line polynomial identity. -/
lemma rayLt_trans {d x y z : ℝ²} (hx : lexLt x d) (hy : lexLt y d) (hz : lexLt z d)
    (hxy : rayLt d x y) (hyz : rayLt d y z) : rayLt d x z := by
  rw [rayLt, det2] at hxy hyz ⊢
  have hu0 : 0 ≤ d 0 - x 0 := by rcases hx with h | ⟨h, _⟩ <;> linarith
  have hw0 : 0 ≤ d 0 - z 0 := by rcases hz with h | ⟨h, _⟩ <;> linarith
  have hv0 : 0 < d 0 - y 0 := by
    rcases hy with h | ⟨h, h1⟩
    · linarith
    · exfalso
      have : (d 0 - z 0) * (y 1 - z 1) - (y 0 - z 0) * (d 1 - z 1) =
          -(d 0 - z 0) * (d 1 - y 1) := by rw [h]; ring
      nlinarith
  have hu0_pos : 0 < d 0 - x 0 := by
    rcases hx with h | ⟨h, h1⟩
    · linarith
    · exfalso
      have : (d 0 - y 0) * (x 1 - y 1) - (x 0 - y 0) * (d 1 - y 1) =
          (d 0 - y 0) * (x 1 - d 1) := by rw [h]; ring
      nlinarith
  have h_id : (d 0 - y 0) * ((d 0 - z 0) * (x 1 - z 1) - (x 0 - z 0) * (d 1 - z 1)) =
      (d 0 - z 0) * ((d 0 - y 0) * (x 1 - y 1) - (x 0 - y 0) * (d 1 - y 1)) +
      (d 0 - x 0) * ((d 0 - z 0) * (y 1 - z 1) - (y 0 - z 0) * (d 1 - z 1)) := by ring
  nlinarith

/-- Strict ray betweenness: if `b = (1 - t) • a + t • c` with `0 < t < 1` and `rayLt d a c`,
then `rayLt d a b` and `rayLt d b c`. -/
lemma rayLt_between {d a b c : ℝ²} {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hb : b = (1 - t) • a + t • c) (hac : rayLt d a c) :
    rayLt d a b ∧ rayLt d b c := by
  have hb0 : b 0 = (1 - t) * a 0 + t * c 0 := by
    simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using congr_arg (fun x : ℝ² ↦ x 0) hb
  have hb1 : b 1 = (1 - t) * a 1 + t * c 1 := by
    simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using congr_arg (fun x : ℝ² ↦ x 1) hb
  rw [rayLt, det2] at hac ⊢
  rw [rayLt, det2, hb0, hb1]
  have h1 : (d 0 - ((1 - t) * a 0 + t * c 0)) * (a 1 - ((1 - t) * a 1 + t * c 1)) -
      (a 0 - ((1 - t) * a 0 + t * c 0)) * (d 1 - ((1 - t) * a 1 + t * c 1)) =
      t * ((d 0 - c 0) * (a 1 - c 1) - (a 0 - c 0) * (d 1 - c 1)) := by ring
  have h2 : (d 0 - c 0) * (((1 - t) * a 1 + t * c 1) - c 1) -
      (((1 - t) * a 0 + t * c 0) - c 0) * (d 1 - c 1) =
      (1 - t) * ((d 0 - c 0) * (a 1 - c 1) - (a 0 - c 0) * (d 1 - c 1)) := by ring
  exact ⟨by nlinarith, by nlinarith⟩

/-- Points `b` and `w` on the same open ray from `d` (`b = (1 - s) • d + s • w` with `0 < s`)
have identical `rayLt d` comparisons with every point `x : ℝ²`. -/
lemma rayLt_iff_of_ray_eq {d b w x : ℝ²} {s : ℝ} (hs : 0 < s)
    (hb : b = (1 - s) • d + s • w) :
    (rayLt d x b ↔ rayLt d x w) ∧ (rayLt d b x ↔ rayLt d w x) := by
  have hb0 : b 0 = (1 - s) * d 0 + s * w 0 := by
    simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using congr_arg (fun p : ℝ² ↦ p 0) hb
  have hb1 : b 1 = (1 - s) * d 1 + s * w 1 := by
    simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using congr_arg (fun p : ℝ² ↦ p 1) hb
  have h1 : det2 d x b = s * det2 d x w := by
    simp only [det2, hb0, hb1]; ring
  have h2 : det2 d b x = s * det2 d w x := by
    simp only [det2, hb0, hb1]; ring
  simp [rayLt, h1, h2, mul_pos_iff_of_pos_left hs]

/-- **Identity B Linear Elimination Lemma**: If two branches `(D₁, z₁)` and `(D₂, z₂)` satisfy
`D_s * (z_s - y_r) = Δ_r` at two distinct horizontal levels `y₁ ≠ y₂` with `Δ₁ ≠ 0`, then
`D₁ = D₂` and `z₁ = z₂`. -/
lemma identity_b_linear_elimination {D₁ D₂ z₁ z₂ y₁ y₂ Δ₁ Δ₂ : ℝ}
    (hy : y₁ ≠ y₂) (hΔ₁ : Δ₁ ≠ 0)
    (h11 : D₁ * (z₁ - y₁) = Δ₁) (h21 : D₂ * (z₂ - y₁) = Δ₁)
    (h12 : D₁ * (z₁ - y₂) = Δ₂) (h22 : D₂ * (z₂ - y₂) = Δ₂) :
    D₁ = D₂ ∧ z₁ = z₂ := by
  have h_lin1 : (D₂ - D₁) * y₁ + (D₁ * z₁ - D₂ * z₂) = 0 := by linear_combination h11 - h21
  have h_lin2 : (D₂ - D₁) * y₂ + (D₁ * z₁ - D₂ * z₂) = 0 := by linear_combination h12 - h22
  obtain ⟨hD, hDz⟩ := linear_eq_zero_of_two hy h_lin1 h_lin2
  have hD_eq : D₁ = D₂ := by linarith
  have hD₁_ne : D₁ ≠ 0 := by
    rintro rfl
    simp only [zero_mul] at h11
    exact hΔ₁ h11.symm
  refine ⟨hD_eq, ?_⟩
  apply mul_left_cancel₀ hD₁_ne
  linear_combination hDz + z₂ * hD

/-- **Identity B from Collinearity Determinants**: If `a = (u_r, y_r)` and `b = (v_r, y_r)` share
the horizontal coordinate `y_r`, `det2 a b₂ c = 0` on `L₂`, and `det2 a₁ b c = 0` on `L₁`
(with `b₂ 1 ≠ y_r` and `a₁ 1 ≠ y_r`), then the cotangent difference `D` satisfies
`D * (c 1 - y_r) = b 0 - a 0`, eliminating `c 0` identically. -/
lemma identity_b_from_det2 {a b c b₂ a₁ : ℝ²}
    (hab : a 1 = b 1)
    (hL₂ : det2 a b₂ c = 0) (hL₁ : det2 a₁ b c = 0)
    (hb₂ : b₂ 1 - a 1 ≠ 0) (ha₁ : a₁ 1 - b 1 ≠ 0) :
    ((b₂ 0 - a 0) / (b₂ 1 - a 1) - (a₁ 0 - b 0) / (a₁ 1 - b 1)) * (c 1 - a 1) = b 0 - a 0 := by
  rw [det2] at hL₂ hL₁
  rw [hab] at hL₂ hb₂ ⊢
  field_simp
  linear_combination (a₁ 1 - b 1) * hL₂ + (b₂ 1 - b 1) * hL₁

lemma nat_sSup_le {A : Set ℕ} {b : ℕ} (h : ∀ m ∈ A, m ≤ b) : sSup A ≤ b := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simp
  · exact csSup_le hne h

/-- Reduction of the asymptotic `=o[atTop]` bound on 4-point lines to `OrderedQuadrupleFamily`. -/
lemma isLittleO_of_orderedQuadrupleFamily_bound
    (f : ℕ → ℕ)
    (hf : ∀ n : ℕ, ∀ b : ℕ,
      (∀ (S : Set ℝ²), S.ncard = n → S.Finite → NonCollinearFor 5 S →
        ∀ (p_of : Fin n → ℝ²), (∀ i j : Fin n, i < j ↔ lexLt (p_of i) (p_of j)) →
        Set.range p_of = S → ∀ F : OrderedQuadrupleFamily n p_of, #F.Q ≤ b) →
      f n ≤ b)
    (h_main : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ (p_of : Fin n → ℝ²),
      (∀ i j : Fin n, i < j ↔ lexLt (p_of i) (p_of j)) →
      NonCollinearFor 5 (Set.range p_of) →
      ∀ F : OrderedQuadrupleFamily n p_of, (#F.Q : ℝ) ≤ ε * (n : ℝ) ^ 2) :
    (fun n ↦ (f n : ℝ)) =o[Filter.atTop] (fun n ↦ (n : ℝ) ^ 2) := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := h_main ε hε
  rw [Filter.eventually_atTop]
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
  let b : ℕ := ⌊ε * (n : ℝ) ^ 2⌋₊
  have hfn : f n ≤ b := by
    refine hf n b fun S hS_card hS_fin hS5 p_of hp_mono hp_range F ↦ ?_
    have h_le : (#F.Q : ℝ) ≤ ε * (n : ℝ) ^ 2 := by
      rw [← hp_range] at hS5
      exact hN n hn p_of hp_mono hS5 F
    exact Nat.le_floor h_le
  calc
    (f n : ℝ) ≤ (b : ℝ) := Nat.cast_le.2 hfn
    _ ≤ ε * (n : ℝ) ^ 2 := Nat.floor_le (by positivity)

/-- Main bound on `#F.Q` for any `OrderedQuadrupleFamily` under `NonCollinearFor 5`. -/
theorem orderedQuadrupleFamily_card_bound :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ (p_of : Fin n → ℝ²),
      (∀ i j : Fin n, i < j ↔ lexLt (p_of i) (p_of j)) →
      NonCollinearFor 5 (Set.range p_of) →
      ∀ F : OrderedQuadrupleFamily n p_of, (#F.Q : ℝ) ≤ ε * (n : ℝ) ^ 2 := by
  sorry

end Erdos101
