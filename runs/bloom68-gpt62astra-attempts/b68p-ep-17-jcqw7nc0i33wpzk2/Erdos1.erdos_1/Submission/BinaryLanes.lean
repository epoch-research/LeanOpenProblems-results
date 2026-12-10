import Mathlib

/-! Binary place labels for a row with no short integral relation. -/

namespace E1

open scoped BigOperators

namespace BinaryLanes

private def label {n q : ℕ} (b : Fin n → ℤ) (p : Fin n × Fin q) : ℕ :=
  2 ^ p.2.val * (b p.1).natAbs

private def lane {n q : ℕ} (S : Finset (Fin n × Fin q)) (i : Fin n) : Finset (Fin q) :=
  Finset.univ.filter fun j => (i, j) ∈ S

private def code {q : ℕ} (s : Finset (Fin q)) : ℕ :=
  ∑ j ∈ s.image Fin.val, 2 ^ j

private lemma code_lt {q : ℕ} (s : Finset (Fin q)) : code s < 2 ^ q := by
  apply Nat.geomSum_lt (by decide : 2 ≤ 2)
  intro j hj
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hj
  exact a.isLt

private lemma code_injective {q : ℕ} : Function.Injective (@code q) := by
  intro s t h
  apply Finset.image_injective Fin.val_injective
  exact Finset.geomSum_injective (n := 2) (by decide) h

/-- Regroup a sum on labelled positions by its row coordinate. -/
private lemma sum_label {n q : ℕ} (b : Fin n → ℤ) (S : Finset (Fin n × Fin q)) :
    S.sum (label b) = ∑ i, (b i).natAbs * code (lane S i) := by
  calc
    S.sum (label b) = ∑ p : Fin n × Fin q, if p ∈ S then label b p else 0 := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_comm (b i).natAbs, code, Finset.sum_image Fin.val_injective.injOn,
        Finset.sum_mul, lane, Finset.sum_filter]
      rfl

/-- Flipping coordinates of a relation absorbs the signs of the row without changing its size. -/
private lemma gap_abs {n : ℕ} (b : Fin n → ℤ) {M : ℤ}
    (hg : ∀ x : Fin n → ℤ, b ⬝ᵥ x = 0 → (∀ i, |x i| < M) → x = 0)
    (x : Fin n → ℤ) (hker : (fun i => |b i|) ⬝ᵥ x = 0) (hx : ∀ i, |x i| < M) : x = 0 := by
  let y (i : Fin n) := if 0 ≤ b i then x i else -x i
  have hdot : b ⬝ᵥ y = (fun i => |b i|) ⬝ᵥ x := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : 0 ≤ b i
    · simp [y, h, abs_of_nonneg h]
    · simp [y, h, abs_of_neg (lt_of_not_ge h)]
  have hy := hg y (hdot.trans hker) (by
    intro i
    by_cases h : 0 ≤ b i <;> simpa [y, h] using hx i)
  funext i
  have hi : y i = 0 := congrFun hy i
  by_cases h : 0 ≤ b i <;> simpa [y, h] using hi

/-- Injectivity holds on subsets of *positions*, before passing to the set of labels. -/
private lemma labelled_injective {n k : ℕ} (b : Fin n → ℤ)
    (hg : ∀ x : Fin n → ℤ, b ⬝ᵥ x = 0 → (∀ i, |x i| < 2 * (2 : ℤ) ^ k) → x = 0) :
    (fun S : Finset (Fin n × Fin (k+1)) => S.sum (label b)).Injective := by
  intro S T h
  change S.sum (label b) = T.sum (label b) at h
  simp only [sum_label] at h
  let c (U : Finset (Fin n × Fin (k+1))) (i : Fin n) := code (lane U i)
  have hZ : ∑ i, |b i| * (c S i : ℤ) = ∑ i, |b i| * (c T i : ℤ) := by
    simpa only [Nat.cast_sum, Nat.cast_mul, Int.natCast_natAbs] using
      congrArg (fun z : ℕ => (z : ℤ)) h
  let x (i : Fin n) := (c S i : ℤ) - c T i
  have hker : (fun i => |b i|) ⬝ᵥ x = 0 := by
    simpa only [dotProduct, x, mul_sub, Finset.sum_sub_distrib] using sub_eq_zero.mpr hZ
  have hc (U : Finset (Fin n × Fin (k+1))) (i : Fin n) : (c U i : ℤ) < 2 * (2 : ℤ) ^ k := by
    rw [mul_comm, ← pow_succ]
    exact_mod_cast code_lt (lane U i)
  have hx := gap_abs b hg x hker (by
    intro i
    rw [abs_lt]
    dsimp only [x]
    have := hc S i
    have := hc T i
    omega)
  apply Finset.ext
  rintro ⟨i, j⟩
  have hdiff : (c S i : ℤ) - c T i = 0 := congrFun hx i
  have heq : code (lane S i) = code (lane T i) := by exact_mod_cast sub_eq_zero.mp hdiff
  have hmem : j ∈ lane S i ↔ j ∈ lane T i := by rw [code_injective heq]
  simpa only [lane, Finset.mem_filter, Finset.mem_univ, true_and] using hmem

end BinaryLanes

open BinaryLanes in
/-- A row excluding short integral relations supplies `k+1` independent binary labels per entry. -/
theorem binary_lanes {m k : ℕ} (b : Fin (m+1) → ℤ)
    (hg : ∀ x : Fin (m+1) → ℤ, b ⬝ᵥ x = 0 → (∀ i, |x i| < 2 * (2 : ℤ)^k) → x = 0)
    (B : ℝ) (hB : ∀ i, |(b i : ℝ)| ≤ B) :
    ∃ (N : ℕ) (A : Finset ℕ), A ⊆ Finset.Icc 1 N ∧
      (fun (⟨S, _⟩ : A.powerset) => S.sum id).Injective ∧ N ≠ 0 ∧
      A.card = (m+1)*(k+1) ∧ (N : ℝ) ≤ (2 : ℝ)^k * B := by
  classical
  let w : Fin (m+1) × Fin (k+1) → ℕ := label b
  have hsum : (fun S : Finset (Fin (m+1) × Fin (k+1)) => S.sum w).Injective :=
    labelled_injective b hg
  have hinj : Function.Injective w := by
    intro p q h
    have hsing : ({p} : Finset _) = {q} := hsum (by simpa using h)
    simpa using hsing
  let A := Finset.univ.image w
  have hpos (a : ℕ) (ha : a ∈ A) : 0 < a := by
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp ha
    apply Nat.pos_of_ne_zero
    intro hz
    exact Finset.singleton_ne_empty p (hsum (by simpa using hz))
  have hne : A.Nonempty := Finset.univ_nonempty.image w
  let N := A.max' hne
  have hN : N ∈ A := A.max'_mem hne
  refine ⟨N, A, ?_, ?_, (hpos N hN).ne', ?_, ?_⟩
  · intro a ha
    exact Finset.mem_Icc.mpr ⟨hpos a ha, A.le_max' a ha⟩
  · rintro ⟨S, hS⟩ ⟨T, hT⟩ hst
    apply Subtype.ext
    change S = T
    change S.sum id = T.sum id at hst
    obtain ⟨U, rfl⟩ := Finset.subset_univ_image_iff.mp (Finset.mem_powerset.mp hS)
    obtain ⟨V, rfl⟩ := Finset.subset_univ_image_iff.mp (Finset.mem_powerset.mp hT)
    simp only [Finset.sum_image hinj.injOn, id_eq] at hst
    exact congrArg (Finset.image w) (hsum hst)
  · simp only [A, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin]
  · obtain ⟨p, _, hp⟩ := Finset.mem_image.mp hN
    rw [← hp]
    calc
      (w p : ℝ) = (2 : ℝ)^p.2.val * |(b p.1 : ℝ)| := by simp [w, label, Int.cast_abs]
      _ ≤ (2 : ℝ)^k * B := mul_le_mul
        (pow_le_pow_right₀ (by norm_num) (Nat.le_of_lt_succ p.2.isLt))
        (hB p.1) (abs_nonneg _) (by positivity)

end E1
