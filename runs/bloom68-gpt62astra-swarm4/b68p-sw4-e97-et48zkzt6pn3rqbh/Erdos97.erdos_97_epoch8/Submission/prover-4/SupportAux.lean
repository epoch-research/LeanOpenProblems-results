import FormalConjecturesUtil

/-! Algebraic support lemmas for the three-layer construction. -/
open scoped BigOperators
noncomputable section
namespace E97.AnchorAux

/-- Binary place weights provide one unit of separation for every pair of distinct supports. -/
theorem separated_weights (ι : Type*) [Finite ι] : ∃ x : ι → ℝ,
    (∀ i, 0 < x i) ∧ Function.Injective x ∧ ∀ (A B : Finset ι), A ≠ B →
      (1 : ℝ) ≤ |∑ i ∈ A, x i - ∑ i ∈ B, x i| := by
  classical
  let := Fintype.ofFinite ι
  let e : ι ↪ ℕ := (Fintype.equivFin ι).toEmbedding.trans Fin.valEmbedding
  let n (i : ι) : ℕ := 2 ^ e i
  have hn : Function.Injective fun A : Finset ι ↦ ∑ i ∈ A, n i := by
    intro A B h
    apply (Finset.map_injective e)
    apply (Finset.geomSum_injective (show 2 ≤ (2 : ℕ) by decide))
    simpa [n, Finset.sum_map] using h
  refine ⟨(fun i ↦ (n i : ℝ)), (fun i ↦ by dsimp [n]; positivity), ?_, ?_⟩
  · intro i j hij
    change (n i : ℝ) = n j at hij
    have h' : ({i} : Finset ι) = {j} := hn (by simpa using (show n i = n j by exact_mod_cast hij))
    simpa using h'
  · intro A B hAB
    have hn' : (∑ i ∈ A, n i) ≠ ∑ i ∈ B, n i := fun h ↦ hAB (hn h)
    rcases lt_or_gt_of_ne hn' with h | h
    · have H : ∑ i ∈ A, n i + 1 ≤ ∑ i ∈ B, n i := by omega
      have H' : ∑ i ∈ A, (n i : ℝ) + 1 ≤ ∑ i ∈ B, (n i : ℝ) := by exact_mod_cast H
      rw [abs_of_nonpos] <;> linarith
    · have H : ∑ i ∈ B, n i + 1 ≤ ∑ i ∈ A, n i := by omega
      have H' : ∑ i ∈ B, (n i : ℝ) + 1 ≤ ∑ i ∈ A, (n i : ℝ) := by exact_mod_cast H
      rw [abs_of_nonneg] <;> linarith

/-- A uniform choice of abscissa bound, with slack and without computing giant sums. -/
theorem bounded {ι : Type*} [Finite ι] (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ i, x i < M := by
  classical
  let := Fintype.ofFinite ι
  refine ⟨1 + ∑ i, x i, ?_, ?_⟩
  · have := Finset.sum_nonneg (s := (Finset.univ : Finset ι)) (fun a _ ↦ hx a)
    linarith
  · intro i
    have h := Finset.single_le_sum (s := (Finset.univ : Finset ι)) (f := x)
        (fun i _ ↦ hx i) (Finset.mem_univ i)
    linarith

/-- The positive solution of the shared target-shell quadratic exists, without a radical formula. -/
theorem positive_root {m s x : ℝ} (_hm : 0 < m) (hs : 0 < s) (hx : 0 ≤ x)
    (h0 : 2 * x ^ 2 < (2*m - 1)*s^2) : ∃ z, 0 < z ∧ z < s ∧
       2*m*z^2 + 2*x*z + 2*x^2 = (2*m - 1)*s^2 := by
  let f : ℝ → ℝ := fun z ↦ 2*m*z^2 + 2*x*z + 2*x^2
  have hcont : Continuous f := by dsimp [f]; fun_prop
  have hf0 : f 0 < (2*m-1)*s^2 := by simpa [f] using h0
  have hfs : (2*m-1)*s^2 < f s := by dsimp [f]; nlinarith [mul_nonneg hx hs.le, sq_pos_of_pos hs, sq_nonneg x]
  obtain ⟨z, hz, he⟩ := intermediate_value_Icc (f := f) hs.le hcont.continuousOn ⟨hf0.le, hfs.le⟩
  refine ⟨z, lt_of_le_of_ne hz.1 ?_, lt_of_le_of_ne hz.2 ?_, he⟩
  · rintro rfl
    linarith
  · rintro rfl
    linarith

/-- The positive roots are strictly ordered (in reverse order to the abscissae). -/
theorem root_antitone {m x y a b t : ℝ} (hm : 0 < m) (hx : 0 ≤ x) (hxy : x < y)
    (ha : 0 < a) (_hb : 0 < b)
    (hxa : 2*m*a^2 + 2*x*a + 2*x^2 = t)
    (hyb : 2*m*b^2 + 2*y*b + 2*y^2 = t) : b < a := by
  by_contra! h
  have h1 : a^2 ≤ b^2 := by gcongr
  have h2 : x*a ≤ y*b := by gcongr; linarith
  have h3 : x^2 < y^2 := by exact sq_lt_sq' (by linarith) hxy
  nlinarith [mul_nonneg hm.le (sub_nonneg.mpr h1)]

def T {ι} (x z : ι → ℝ) (V F : Finset ι) : ℝ := ∑ i ∈ V, x i + ∑ i ∈ F, z i

def L {ι} (c kg kh : ℝ) (x z : ι → ℝ) (V F : Finset ι) : ℝ :=
  c/2 * (T x z V F)^2 + kg * (∑ i ∈ V, (x i)^2) + kh * (∑ i ∈ F, (z i)^2)

/-- Algebraic identity in the only same-support case (two distinct marked omissions). -/
theorem same_support_gap {ι : Type*} [DecidableEq ι] (c kg kh : ℝ) (x z : ι → ℝ)
    (V W : Finset ι) {a b : ι} (ha : a ∈ W) (hb : b ∈ W) :
    L c kg kh x z V (W.erase b) - L c kg kh x z V (W.erase a) -
      (c * T x z V (W.erase a) + 2*kh*z a) *
       (T x z V (W.erase b) - T x z V (W.erase a)) = (c/2-kh)*(z a-z b)^2 := by
  have HA := Finset.sum_erase_add W z ha
  have HB := Finset.sum_erase_add W z hb
  have H2A := Finset.sum_erase_add W (fun i ↦ (z i)^2) ha
  have H2B := Finset.sum_erase_add W (fun i ↦ (z i)^2) hb
  simp only [L,T]
  repeat rw [show ∑ i ∈ W.erase a, z i = (∑ i ∈ W, z i) - z a by linarith]
  repeat rw [show ∑ i ∈ W.erase b, z i = (∑ i ∈ W, z i) - z b by linarith]
  rw [show ∑ i ∈ W.erase a, z i ^ 2 = (∑ i ∈ W, z i ^ 2) - z a ^ 2 by linarith,
    show ∑ i ∈ W.erase b, z i ^ 2 = (∑ i ∈ W, z i ^ 2) - z b ^ 2 by linarith]
  ring

/-- Large-support gaps dominate all bounded residual terms. Numerical slack is deliberate. -/
theorem separated_slope {c t u C D l a b : ℝ} (hc : (1/2:ℝ) ≤ c)
    (h : (9/10:ℝ) ≤ |u-t|) (hl : |l| ≤ (1/50:ℝ))
    (hA : 0 ≤ a) (hB : 0 ≤ b) (hC : C ≤ 1/10) (hD : D ≤ 1/100) :
    0 < (c / 2 * u^2 + a + b) - (c / 2 * t^2 + C + D) - (c*t+l)*(u-t) := by
  let d := u-t
  have hd : (9/10:ℝ) ≤ |d| := h
  have h2 := le_abs_self (l*d)
  have h3 : l*d ≤ (1/50:ℝ) * |d| := by calc
    _ ≤ |l*d| := h2
    _ = |l| * |d| := abs_mul _ _
    _ ≤ _ := by gcongr
  have hd2 : (1/4:ℝ)*d^2 - (1/50) * |d| > 1/10 + 1/100 := by
    nlinarith [sq_abs d, mul_nonneg (sub_nonneg.mpr hd) (abs_nonneg d)]
  have h4 : (1/4:ℝ)*d^2 ≤ c/2 * d^2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  calc
    0 < c / 2 * d^2 - l*d + a + b - C - D := by linarith
    _ = _ := by dsimp [d]; ring

end E97.AnchorAux
