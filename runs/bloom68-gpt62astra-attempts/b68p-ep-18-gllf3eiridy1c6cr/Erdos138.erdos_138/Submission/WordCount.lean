import Submission.Interfaces
import Submission.WordCoordinate

/-! # Counting the quotient-key words of the progression chart -/

namespace VDW

open Finset Filter WordProof
open scoped Classical

/-- Each coordinate of the alphabet embeds in the corresponding code space. -/
private lemma alphabet_bound {n : ℕ} (hk : 0 < K n) :
    Fintype.card (ZTy n) ≤ (Fintype.card (CoordCode (K n) (Q n)))^(D n + 1) := by
  let emb (z : Fin (Q n)) : CoordCode (K n) (Q n) := (⟨0, hk⟩, z, z, 0)
  have inj : Function.Injective emb := fun _ _ e ↦ congrArg (fun c ↦ c.2.1) e
  have h := Fintype.card_le_of_injective emb inj
  simpa only [ZTy, Fintype.card_fun, Fintype.card_fin] using Nat.pow_le_pow_left h (D n + 1)

private lemma word_card_of_factors {k : ℕ} {V Z P : Type} [Fintype V] [Fintype P]
    [Nonempty Z] (w : V → Fin k → Z) (pack : V → P) (hf : w.FactorsThrough pack) :
    (wordSet w).card ≤ Fintype.card P := by
  obtain ⟨decode, hdecode⟩ := (Function.factorsThrough_iff w).mp hf
  rw [wordSet, hdecode]
  calc
    _ ≤ (univ.image decode).card := by
      apply card_le_card
      intro x hx
      obtain ⟨v, -, rfl⟩ := mem_image.mp hx
      exact mem_image_of_mem decode (mem_univ (pack v))
    _ ≤ Fintype.card P := card_image_le.trans_eq card_univ

/-- Pack the coordinate codes of a row into a single function. The entire
word factors through this function, so the number of words pays the
per-coordinate cardinal once for each coordinate, not once per position. -/
private lemma chart_word_bound {C n : ℕ} (hk : 0 < K n) (hb : 0 < Base C n) :
    (wordSet (fun v j ↦ key C n (point C n v j))).card ≤
      (Fintype.card (CoordCode (K n) (Q n)))^(D n + 1) := by
  have hq : 0 < Q n := Nat.succ_pos _
  let w (v : Row C n) (j : Fin (K n)) := key C n (point C n v j)
  let pack (v : Row C n) (i : Fin (D n + 1)) :=
    encode hk hq (pow_pos hb i.val) v.val.1.val v.val.2.val
  have hf : w.FactorsThrough pack := by
    intro v v' he
    funext j i
    apply Fin.ext
    exact encode_det hk hq (pow_pos hb i.val) (congrFun he i) j
  simpa only [Fintype.card_fun, Fintype.card_fin] using word_card_of_factors w pack hf

/-- With `k = n^60` the four code fields contribute degrees at most
`60`, `61`, `61` and `121`, respectively. -/
private lemma code_polynomial {n : ℕ} (hn : 3 ≤ n) :
    Fintype.card (CoordCode (K n) (Q n)) ≤ n^303 := by
  have hn' : 0 < n := by omega
  have hk : 1 ≤ K n := pow_pos hn' _
  have hq : Q n ≤ n^61 := calc
    2*K n + 1 ≤ 3*K n := by omega
    _ ≤ n*K n := Nat.mul_le_mul_right _ hn
    _ = n^61 := (pow_succ' n 60).symm
  have hr : K n*K n+1 ≤ n^121 := calc
    K n*K n+1 = n^120+1 := congrArg (· + 1) (pow_add n 60 60).symm
    _ ≤ 2*n^120 := by have := pow_pos hn' 120; omega
    _ ≤ n*n^120 := Nat.mul_le_mul_right _ (by omega)
    _ = n^121 := (pow_succ' n 120).symm
  simp only [CoordCode, Fintype.card_prod, Fintype.card_fin]
  calc
    _ ≤ K n * (n^61 * (n^61 * n^121)) := by gcongr
    _ = n^303 := by simp only [K, ← pow_add]

private lemma eventually_poly_le_two_pow (p : ℕ) : ∀ᶠ n : ℕ in atTop, n^p ≤ 2^n := by
  have h := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) p (r := 2) (by norm_num)).bound
    (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [h] with n hn
  have h' : (n : ℝ)^p ≤ (2 : ℝ)^n := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (Nat.cast_nonneg (α := ℝ) n) p),
      abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) n), one_mul] using hn
  exact_mod_cast h'

/-- Absorb the extra coordinate using `D+1 ≤ 2D`. The square of the
per-coordinate polynomial is eventually bounded by `2^n`. -/
private lemma code_budget {n : ℕ} (hn : 3 ≤ n) (hp : n^606 ≤ 2^n) :
    (Fintype.card (CoordCode (K n) (Q n)))^(D n + 1) ≤ Wd n := by
  have hn' : 0 < n := by omega
  have hD : 1 ≤ D n := pow_pos hn' _
  calc
    _ ≤ (n^303)^(D n + 1) := Nat.pow_le_pow_left (code_polynomial hn) _
    _ ≤ (n^303)^(2*D n) := Nat.pow_le_pow_right (pow_pos hn' _) (by omega)
    _ = (n^606)^(D n) := by rw [pow_mul (n^303) 2 (D n), ← pow_mul n 303 2]
    _ ≤ (2^n)^(D n) := Nat.pow_le_pow_left hp _
    _ = Wd n := by rw [← pow_mul, show n*D n = n^21 from (pow_succ' n 20).symm]

/-- Both the chart alphabet and the set of actual progression words fit in the
word budget, for all sufficiently large `n`. -/
theorem few_words : WordGoal := by
  intro C hC
  filter_upwards [eventually_ge_atTop (3 : ℕ), eventually_poly_le_two_pow 606] with n hn hp
  have hk : 0 < K n := pow_pos (by omega) _
  have hb : 0 < Base C n := pow_pos (by omega) _
  have hB := code_budget hn hp
  exact ⟨(alphabet_bound hk).trans hB, (chart_word_bound hk hb).trans hB⟩

end VDW
