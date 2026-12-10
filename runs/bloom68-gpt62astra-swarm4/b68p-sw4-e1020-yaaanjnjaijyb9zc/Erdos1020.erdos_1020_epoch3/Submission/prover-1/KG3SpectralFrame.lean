import Submission.KG3SpectralForm
import Submission.KG3SpectralBounds

/-! # The exact degree-one frame on a uniform slice

The columns of the point-incidence matrix have two distinct Gram entries.
Their difference is `rho`, so on centered coefficients the Gram matrix
acts by `rho`. This identifies the normalized norm of the orthogonal
degree-one component with `levelSq`, for arbitrary real slice functions.
-/
namespace K3Flags.Johnson
open Finset
noncomputable section
variable {n r j : ℕ}

def oneVec (n r : ℕ) : E n r := gen r ∅
def vertex (r : ℕ) (i : Fin n) : E n r := gen r {i}

lemma form_oneVec (x : E n r) : form x (oneVec n r) = mean x.ofLp := by
  simp [form_dot, dot, oneVec, gen, mon]

lemma form_one_one (hn : r ≤ n) : form (oneVec n r) (oneVec n r) = 1 := by
  rw [form_oneVec]
  change mean (mon r (∅ : Finset (Fin n))) = 1
  rw [mean_mon _ (by simp), card_empty, ratio_zero hn]

lemma form_vertex (x : E n r) (i : Fin n) : form x (vertex r i) = dot x.ofLp (inc i) := by
  rw [form_dot]
  congr 1
  funext A
  simp [vertex, gen, mon, inc]

lemma form_vertex_one (hr : 1 ≤ r) (hn : r ≤ n) (i : Fin n) :
    form (vertex r i) (oneVec n r) = (r:ℝ)/n := by
  rw [form_oneVec]
  change mean (mon r {i}) = _
  rw [mean_mon _ (by simpa using hr), card_singleton, ratio_one hr hn]

lemma gram_vertex (hr : 2 ≤ r) (i j : Fin n) : form (vertex r i) (vertex r j) =
    if i = j then ratio n r 1 else ratio n r 2 := by
  have he : (fun A : Slice n r ↦ vertex r i A * vertex r j A) = mon r {i,j} := by
    funext A
    by_cases hi : i ∈ A.val <;> by_cases hj : j ∈ A.val <;> simp [vertex, gen, mon, insert_subset_iff, hi, hj]
  have hc : ({i,j} : Finset (Fin n)).card = if i = j then 1 else 2 := by
    by_cases h : i = j <;> simp [h]
  rw [form_dot, dot, he, mean_mon _ (by rw [hc]; split <;> omega), hc]
  split <;> rfl

lemma sum_vertex : ∑ i : Fin n, vertex r i = (r:ℝ) • oneVec n r := by
  apply PiLp.ext
  intro A
  simp [WithLp.ofLp_sum, Finset.sum_apply, vertex, oneVec, gen, mon]

lemma sum_coef_zero (hn : 0 < n) (f : Slice n r → ℝ) : ∑ i, coef f i = 0 := by
  let x : E n r := WithLp.toLp 2 f
  have H : ∑ i : Fin n, dot f (inc i) = (r:ℝ) * mean f := calc
    _ = ∑ i, form x (vertex r i) := by simp only [form_vertex, x]
    _ = form x (∑ i, vertex r i) := (form_sum_right ..).symm
    _ = _ := by rw [sum_vertex, form_smul_right, form_oneVec]
  simp only [coef, ← sum_div, sum_sub_distrib, H, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have he : (n:ℝ) * (r / (n:ℝ) * mean f) = r * mean f := by field_simp
  rw [he, sub_self, zero_div]

/-- The centered degree-one component, in the ambient Euclidean space. -/
def firstPart (f : Slice n r → ℝ) : E n r := ∑ i, coef f i • vertex r i

def constPart (f : Slice n r → ℝ) : E n r := mean f • oneVec n r

def tailPart (f : Slice n r → ℝ) : E n r := WithLp.toLp 2 f - (constPart f + firstPart f)

lemma decompose (f : Slice n r → ℝ) : WithLp.toLp 2 f = (constPart f + firstPart f) + tailPart f := by
  unfold tailPart
  abel

lemma constPart_mem (f : Slice n r → ℝ) : constPart f ∈ space n r 0 :=
  (space n r 0).smul_mem _ (gen_mem _ (by simp))

lemma firstPart_mem (f : Slice n r → ℝ) : firstPart f ∈ space n r 1 :=
  (space n r 1).sum_mem fun i _ ↦ (space n r 1).smul_mem _ (gen_mem _ (by simp))

lemma firstPart_one (hr : 1 ≤ r) (hn : r ≤ n) (f : Slice n r → ℝ) : form (firstPart f) (oneVec n r) = 0 := by
  simp only [firstPart, form_sum_left, form_smul_left, form_vertex_one hr hn, ← sum_mul,
    sum_coef_zero (by omega : 0 < n), zero_mul]

lemma firstPart_vertex (hr : 2 ≤ r) (hn : r ≤ n) (f : Slice n r → ℝ) (i : Fin n) :
    form (firstPart f) (vertex r i) = rho n r * coef f i := by
  simp only [firstPart, form_sum_left, form_smul_left, gram_vertex hr]
  calc
    _ = ∑ j : Fin n, ((if j = i then coef f i * (ratio n r 1 - ratio n r 2) else 0) +
                        coef f j * ratio n r 2) := by
      apply sum_congr rfl
      intro j _
      by_cases h : j = i <;> simp [h]
      ring
    _ = _ := by
      rw [sum_add_distrib, ← sum_mul, sum_coef_zero (by omega), ratio_diff hr hn]
      simp [mul_comm]

lemma firstPart_norm (hr : 2 ≤ r) (hn : r ≤ n) (f : Slice n r → ℝ) :
    form (firstPart f) (firstPart f) = levelSq f := by
  change form (firstPart f) (∑ i, coef f i • vertex r i) = _
  simp only [form_sum_right, form_smul_right, firstPart_vertex hr hn, levelSq, mul_sum]
  apply sum_congr rfl
  intro i _
  ring

/-- Test orthogonality to a whole filtration space on its spanning monomials. -/
lemma orthogonal_of_gen (hn : r ≤ n) {x : E n r}
    (h : ∀ s : Finset (Fin n), s.card ≤ j → form x (gen r s) = 0) : x ∈ (space n r j)ᗮ := by
  apply (Submodule.mem_orthogonal' _ _).2
  intro y hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨s,hs,rfl⟩ := hy
    have hpos : (n.choose r : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hn).ne'
    simpa [form, hpos] using h s hs
  | zero => simp
  | add u v _ _ hu hv => simp [inner_add_right, hu, hv]
  | smul c v _ hv => simp [inner_smul_right, hv]

lemma firstPart_orthogonal (hr : 1 ≤ r) (hn : r ≤ n) (f : Slice n r → ℝ) :
    firstPart f ∈ (space n r 0)ᗮ := by
  apply orthogonal_of_gen hn
  intro s hs
  obtain rfl := card_eq_zero.mp (show s.card = 0 by omega)
  exact firstPart_one hr hn f

lemma rho_pos (hr : 2 ≤ r) (hn : r < n) : 0 < rho n r := by
  have hr' : (2:ℝ) ≤ r := by exact_mod_cast hr
  have hn' : (r:ℝ) < n := by exact_mod_cast hn
  unfold rho
  exact div_pos (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) (by linarith))

lemma tailPart_orthogonal (hr : 2 ≤ r) (hn : r < n) (f : Slice n r → ℝ) :
    tailPart f ∈ (space n r 1)ᗮ := by
  apply orthogonal_of_gen hn.le
  intro s hs
  rcases Nat.eq_zero_or_pos s.card with h | h
  · obtain rfl := card_eq_zero.mp h
    change form (WithLp.toLp 2 f - (mean f • oneVec n r + firstPart f)) (oneVec n r) = 0
    rw [form_sub_left, form_add_left, form_smul_left, form_one_one hn.le,
      firstPart_one (by omega) hn.le, form_oneVec]
    simp
  · obtain ⟨i,rfl⟩ := card_eq_one.mp (show s.card = 1 by omega)
    change form (WithLp.toLp 2 f - (mean f • oneVec n r + firstPart f)) (vertex r i) = 0
    rw [form_sub_left, form_add_left, form_smul_left, form_comm (oneVec n r),
      form_vertex_one (by omega) hn.le, firstPart_vertex hr hn.le, form_vertex]
    simp only [coef]
    field_simp [(rho_pos hr hn).ne']
    ring

lemma op_oneVec (h : r ≤ n-r) : op n r (oneVec n r) = oneVec n r := by
  unfold oneVec
  rw [op_gen ∅ (by simp)]
  simp [ratio_zero h]

end
end K3Flags.Johnson
