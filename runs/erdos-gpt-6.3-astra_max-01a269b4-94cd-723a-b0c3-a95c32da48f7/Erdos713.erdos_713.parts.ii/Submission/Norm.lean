import Submission.Affine

/-! ## The norm graph lower bound for `K₃,₃` -/

open Finset Filter SimpleGraph Asymptotics

namespace Erdos713

abbrev cubeBiclique := completeBipartiteGraph (Fin 3) (Fin 3)

namespace NormGraph

variable {K : Type*} [Field K]

private def N (δ : K) (u : K × K) : K := u.1 ^ 2 - δ * u.2 ^ 2

private lemma norm_ne_zero {δ : K} (hδ : ¬ IsSquare δ) {u : K × K} (hu : u ≠ 0) :
    N δ u ≠ 0 := by
  intro h
  have he := sub_eq_zero.mp h
  by_cases hy : u.2 = 0
  · simp [hy] at he
    exact hu (Prod.ext he hy)
  · apply hδ
    refine (isSquare_iff_exists_sq _).mpr ⟨u.1 / u.2, ?_⟩
    rw [div_pow, he, mul_div_cancel_right₀ _ (pow_ne_zero _ hy)]

/-- Vertices with last coordinate zero are isolated. -/
private def graph (δ : K) : SimpleGraph ((K × K) × K) where
  Adj u v := u ≠ v ∧ u.2 ≠ 0 ∧ v.2 ≠ 0 ∧ N δ (u.1 + v.1) = u.2 * v.2
  symm := ⟨fun u v h => ⟨h.1.symm, h.2.2.1, h.2.1, by rw [add_comm, h.2.2.2, mul_comm]⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private lemma proj_injective {δ : K} {p : Fin 3 → (K × K) × K} {v : (K × K) × K}
    (hp : Function.Injective p) (h : ∀ i, (graph δ).Adj (p i) v) :
    Function.Injective (fun i => (p i).1) := by
  intro i j hij
  change (p i).1 = (p j).1 at hij
  apply hp
  refine Prod.ext hij (mul_right_cancel₀ (h i).2.2.1 ?_)
  rw [← (h i).2.2.2, ← (h j).2.2.2, hij]

/-- Matrix of the lifts, with the bilinear form absorbed into the right factor. -/
private def leftMat (δ : K) (p : Fin 3 → (K × K) × K) : Matrix (Fin 3) (Fin 5) K :=
  Matrix.of fun i => ![1, N δ (p i).1, (p i).1.1, (p i).1.2, (p i).2]

private def rightMat (δ : K) (p : Fin 3 → (K × K) × K) : Matrix (Fin 5) (Fin 3) K :=
  Matrix.of fun k j => ![N δ (p j).1, 1, 2 * (p j).1.1, -2 * δ * (p j).1.2, -(p j).2] k

private lemma pairing (δ : K) (p q : Fin 3 → (K × K) × K) (i j : Fin 3) :
    (leftMat δ p * rightMat δ q) i j = N δ ((p i).1 + (q j).1) - (p i).2 * (q j).2 := by
  simp [Matrix.mul_apply, leftMat, rightMat, Fin.sum_univ_succ, N]
  ring

/-- Testing the lifts on reflected points gives the matrix of pairwise norms of
 differences. Its determinant certifies independence of the three lifts. -/
private lemma rank_test {δ : K} (hδ : ¬ IsSquare δ) (h2 : (2 : K) ≠ 0)
    {u : Fin 3 → K × K} (hu : Function.Injective u) (M : Matrix (Fin 3) (Fin 3) K)
    (h : ∀ i j, M i j = N δ (u i - u j)) : M.rank = 3 := by
  have hd (i) : M i i = 0 := by simp [h, N]
  have hs (i j) : M i j = M j i := by
    simp [h, N]
    ring
  have hn (i j) (hne : i ≠ j) : M i j ≠ 0 := by
    rw [h]
    exact norm_ne_zero hδ (sub_ne_zero.mpr (hu.ne hne))
  have he : M.det = 2 * M 0 1 * M 1 2 * M 2 0 := by
    rw [Matrix.det_fin_three, hd 0, hd 1, hd 2, hs 1 0, hs 2 1, hs 0 2]
    ring
  have hdet : M.det ≠ 0 := by
    rw [he]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero h2 (hn 0 1 (by decide)))
      (hn 1 2 (by decide))) (hn 2 0 (by decide))
  rw [Matrix.rank_of_det_ne_zero hdet, Fintype.card_fin]

private def reflect (p : Fin 3 → (K × K) × K) (i : Fin 3) : (K × K) × K := (-(p i).1, 0)

private lemma free {δ : K} (hδ : ¬ IsSquare δ) (h2 : (2 : K) ≠ 0) :
    cubeBiclique.Free (graph δ) := by
  rintro ⟨f⟩
  let p (i : Fin 3) := f (.inl i)
  let q (j : Fin 3) := f (.inr j)
  have he (i j) : (graph δ).Adj (p i) (q j) :=
    f.toHom.map_adj (show cubeBiclique.Adj (.inl i) (.inr j) by simp [cubeBiclique])
  have hp : Function.Injective p := fun _ _ h => Sum.inl.inj (f.injective h)
  have hq : Function.Injective q := fun _ _ h => Sum.inr.inj (f.injective h)
  have hp' := proj_injective hp (fun i => he i 0)
  have hq' := proj_injective hq (fun j => (he 0 j).symm)
  have hl := Matrix.rank_mul_le_left (leftMat δ p) (rightMat δ (reflect p))
  have hr := Matrix.rank_mul_le_right (leftMat δ (reflect q)) (rightMat δ q)
  rw [rank_test hδ h2 hp' _ (by intros; simp [pairing, reflect, sub_eq_add_neg])] at hl
  rw [rank_test hδ h2 hq' _ (by
    intro i j
    simp [pairing, reflect, N]
    ring)] at hr
  have hz : leftMat δ p * rightMat δ q = 0 := by
    ext i j
    rw [pairing, (he i j).2.2.2, sub_self, Matrix.zero_apply]
  have h := Matrix.rank_add_rank_le_card_of_mul_eq_zero hz
  rw [Fintype.card_fin] at h
  omega

open scoped Classical in
/-- All planar coordinates except `-v.1` and `v.1` give nonzero, nonloop neighbors. -/
private lemma degree [Fintype K] {δ : K} (hδ : ¬ IsSquare δ) (v : (K × K) × K)
    (hv : v.2 ≠ 0) : Fintype.card K * (Fintype.card K - 1) ≤ (graph δ).degree v := by
  let S := (univ.erase (-v.1)).erase v.1
  let f (u : K × K) : (K × K) × K := (u, N δ (v.1 + u) / v.2)
  have hin : S.image f ⊆ (graph δ).neighborFinset v := by
    intro w hw
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hw
    obtain ⟨huv, hu'⟩ := mem_erase.mp hu
    have hne : v.1 + u ≠ 0 := fun h => (mem_erase.mp hu').1 (eq_neg_of_add_eq_zero_right h)
    refine ((graph δ).mem_neighborFinset _ _).mpr ⟨?_, hv, ?_, ?_⟩
    · exact fun he => huv (congrArg Prod.fst he.symm)
    · exact div_ne_zero (norm_ne_zero hδ hne) hv
    · exact (mul_div_cancel₀ _ hv).symm
  have hfi : Function.Injective f := fun _ _ h => congrArg Prod.fst h
  have hc := card_le_card hin
  rw [card_neighborFinset_eq_degree, card_image_of_injective _ hfi] at hc
  apply le_trans _ hc
  apply le_trans _ pred_card_le_card_erase
  rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_prod,
    Nat.mul_sub_left_distrib, Nat.mul_one]
  have := Fintype.one_lt_card (α := K)
  omega

private lemma field_bound [Fintype K] {δ : K} (hδ : ¬ IsSquare δ) (h2 : (2 : K) ≠ 0) :
    Fintype.card K ^ 2 * (Fintype.card K - 1) * (Fintype.card K * (Fintype.card K - 1)) ≤
      2 * extremalNumber (Fintype.card K ^ 3) cubeBiclique := by
  classical
  let S : Finset ((K × K) × K) := univ ×ˢ univ.erase 0
  have hv (v) (h : v ∈ S) : v.2 ≠ 0 := (mem_erase.mp (mem_product.mp h).2).1
  have hl := sum_le_sum (s := S) (fun v h => degree hδ v (hv v h))
  have hl' := hl.trans (sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _)
  rw [sum_const, smul_eq_mul, (graph δ).sum_degrees_eq_twice_card_edges] at hl'
  have hb := card_edgeFinset_le_extremalNumber (free hδ h2)
  have h := hl'.trans (Nat.mul_le_mul_left 2 hb)
  unfold S at h
  rwa [card_product, card_erase_of_mem (mem_univ _), card_univ, card_univ,
    Fintype.card_prod (K × K) K, Fintype.card_prod, ← sq, ← pow_succ] at h

private lemma prime_bound {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    p ^ 5 ≤ 8 * extremalNumber (p ^ 3) cubeBiclique := by
  let : Fact p.Prime := ⟨hp⟩
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  obtain ⟨δ, hδ⟩ := FiniteField.exists_nonsquare hchar
  have he := field_bound hδ (Ring.two_ne_zero hchar)
  rw [ZMod.card] at he
  have h1 : p ≤ 2 * (p - 1) := by omega
  calc
    p ^ 5 = p ^ 3 * p ^ 2 := by ring
    _ ≤ p ^ 3 * (2 * (p - 1)) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 _)
    _ = 4 * (p ^ 2 * (p - 1) * (p * (p - 1))) := by ring
    _ ≤ 8 * extremalNumber (p ^ 3) cubeBiclique := by linarith only [he]

end NormGraph

/-- The norm graph gives the required lower growth exponent along cubes of odd primes. -/
theorem lower_exponent_cube {q : ℕ} {H : SimpleGraph (Fin q)} {c α : ℝ}
    (h : cubeBiclique ⊑ H) (hc : 0 < c)
    (hf : (fun n : ℕ => (extremalNumber n H : ℝ)) ~[atTop] (fun n => c * (n : ℝ)^α)) :
    5 ≤ α * 3 := by
  suffices (5 : ℝ) ≤ α * ((3 : ℕ) : ℝ) by simpa
  apply lower_of_monomial hc hf (C := 1/512) (by norm_num)
  rw [frequently_atTop]
  intro N
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (max N 3)
  obtain ⟨hpN, hp3⟩ := max_le_iff.mp hp
  refine ⟨p ^ 3, hpN.trans (Nat.le_self_pow (by decide) _), ?_⟩
  have he := (NormGraph.prime_bound hprime hp3).trans
    (Nat.mul_le_mul_left 8 (h.extremalNumber_le (n := p ^ 3)))
  have he' : ((p : ℝ) ^ 5) ^ 3 ≤ (8 * (extremalNumber (p ^ 3) H : ℝ)) ^ 3 := by
    exact_mod_cast Nat.pow_le_pow_left he 3
  rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Nat.cast_pow]
  linarith only [he']

end Erdos713
