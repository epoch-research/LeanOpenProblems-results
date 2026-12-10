import Submission.Proof.Grid15Dyadic
import Submission.Proof.Grid15Shift

/-! # Full-prime-box interface to the true shifted-row score

The successful tag and sign may depend on `x`. The family of weights `weight T
coef`, including its support test, does not take `x` as an argument. `row_box_center`
transfers the uncentered bias to the AP-centered bias at cost `1/2^g.last`.
-/

namespace Grid15.Box
open Finset

/-- A real CRT remainder on an actual ordered tuple with fixed cofactor. -/
noncomputable def rowError (M : ℕ) (x : ℤ) (z : Tuple × ℕ) : ℝ :=
  (row (z.1.last * shiftStep z.2 z.1.axis) x M : ℝ) -
    (M : ℝ) / ((z.1.last : ℝ) * (shiftStep z.2 z.1.axis : ℝ))

/-- The f139 §4/f260 interface, in cross-multiplied form. Ordering/endpoints
may impose arbitrary *additional* cuts on `T`. Axes/final dyads are never
truncated at them. The selected pointwise mask is explicitly a function of the
primary key, cofactor and **one** sign bit in a fixed numeric family. -/
theorem select_row_box (T : Finset (Tuple × ℕ)) (coef : Tuple × ℕ → ℝ)
    (M R k : ℕ) (L : ℝ) (x : ℤ) {Q : ℝ} (hM : 0 < M) (hL : 0 < L) (hQ : 0 < Q)
    (hfit : ∀ z ∈ T, z.1.Fits M R)
    (hval : ∀ z ∈ T, z.1.last.Prime ∧ ValidTuple z.2 z.1.axis ∧ z.1.last.Coprime (shiftStep z.2 z.1.axis))
    (hj : ∀ z ∈ T, 0 < z.2 ∧ (z.2 : ℝ) * z.1.product ≤ (M : ℝ) * L^k)
    (hw : ∀ z ∈ T, |coef z| ≤ 1) (ha : Q ≤ |∑ z ∈ T, coef z * rowError M x z|) :
    ∃ g ∈ T.image (fun z => z.1.signature), ∃ j : ℕ, 0 < j ∧ (j : ℝ) * g.scale ≤ (M : ℝ)*L^k ∧
      ∃ b : Bool, 0 < g.volume ∧ (∀ s t, |weight T coef g j b s t| ≤ 1) ∧
        (∀ s t, weight T coef g j b s t ≠ 0 →
          s.Prime ∧ ValidTuple j t ∧ s.Coprime (shiftStep j t)) ∧
        Q / ((M : ℝ) * L^k * (2 * (1 + Real.log M))^R) * g.target.card * (∏ i, ((g.axes i).card : ℝ)) ≤
          ∑ s ∈ g.target, ∑ t ∈ Fintype.piFinset g.axes, weight T coef g j b s t *
            ((row (s * shiftStep j t) x M : ℝ) - (M : ℝ) / ((s : ℝ) * shiftStep j t)) := by
  obtain ⟨g,hg,j,hj',b,hv,hw',h⟩ := select_cofactor_box T coef (rowError M x) (by positivity) hQ
    (fun z hz => ⟨hfit z hz, ⟨(hval z hz).1,(hval z hz).2.1.2.1⟩,hj z hz⟩) hw ha
  obtain ⟨hjp,hjU⟩ := (mem_cofactors (Nat.cast_pos.mpr g.scale_pos)).mp hj'
  refine ⟨g,hg,j,hjp,hjU,b,hv,hw',fun s t hn => hval _ (mem_of_sign_mask_ne_zero hn),?_⟩
  have h' := (le_div_iff₀ (Nat.cast_pos.mpr hv)).mp h
  simpa only [rowError, Tuple.volume, Nat.cast_mul, Nat.cast_prod, mul_assoc] using h'

/-- Retain the full box when changing from the interval-length main term to
`row (shiftStep j t) x M / s`. Signed/fractional `V` is allowed and no lower
bound for `b` is required for the transfer. -/
theorem row_box_center (M : ℕ) (x : ℤ) (g : Tuple) {j : ℕ} (hj : 0 < j)
    (V : ℕ → (Fin g.n → ℕ) → ℝ) (hw : ∀ s ∈ g.target, ∀ t ∈ Fintype.piFinset g.axes, |V s t| ≤ 1)
    {b : ℝ} (hb : b * g.volume ≤ ∑ s ∈ g.target, ∑ t ∈ Fintype.piFinset g.axes, V s t *
      ((row (s * shiftStep j t) x M : ℝ) - (M : ℝ) / ((s : ℝ) * shiftStep j t))) :
    (b - 1 / (2 : ℝ)^g.last) * g.volume ≤
      ∑ s ∈ g.target, ∑ t ∈ Fintype.piFinset g.axes, V s t *
        ((row (s * shiftStep j t) x M : ℝ) - (row (shiftStep j t) x M : ℝ)/s) := by
  let F s (t : Fin g.n → ℕ) := V s t * ((row (s * shiftStep j t) x M : ℝ) - (row (shiftStep j t) x M : ℝ)/s)
  have h : b * g.volume ≤ ∑ s ∈ g.target, ∑ t ∈ Fintype.piFinset g.axes, (F s t + 1/(2 : ℝ)^g.last) := by
    apply hb.trans; apply sum_le_sum; intro s hs; apply sum_le_sum; intro t ht
    have hm : 0 < shiftStep j t := Nat.mul_pos hj (prod_pos fun i _ =>
      (mem_primeDyad.mp (Fintype.mem_piFinset.mp ht i)).1.pos)
    have hP : (2 : ℝ)^g.last ≤ s := by exact_mod_cast (mem_Ico.mp (mem_filter.mp hs).1).1
    have hc := row_center_abs_sub_le x M (s := s) hm
    have hdiff : V s t * ((row (shiftStep j t) x M : ℝ)/s -
        (M : ℝ)/((s : ℝ) * shiftStep j t)) ≤ 1 / (s : ℝ) := (le_abs_self (V s t * ((row (shiftStep j t) x M : ℝ)/s -
      (M : ℝ)/((s : ℝ) * shiftStep j t)))).trans (by
        rw [abs_mul]; exact (mul_le_mul (hw s hs t ht) hc (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
    dsimp [F]
    linarith only [hdiff.trans (one_div_le_one_div_of_le (by positivity) hP)]
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, Fintype.card_piFinset, Nat.cast_prod] at h
  rw [sub_mul, Tuple.volume, Nat.cast_mul, Nat.cast_prod]
  change _ ≤ ∑ s ∈ g.target, ∑ t ∈ Fintype.piFinset g.axes, F s t
  rw [Tuple.volume, Nat.cast_mul, Nat.cast_prod] at h
  linarith only [h]

end Grid15.Box
