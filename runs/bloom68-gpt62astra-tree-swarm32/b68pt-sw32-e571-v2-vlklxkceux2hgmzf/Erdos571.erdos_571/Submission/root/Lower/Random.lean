import Mathlib

open Finset Function MvPolynomial
open scoped Classical

namespace Erdos571.Lower

/- The zero set of a polynomial over the ground field in a finite extension. -/
private theorem twice_goodCard
    {k K W : Type*} [Field k] [Field K] [Algebra k K] [Fintype W] [Fintype K]
    (B : MvPolynomial W k) (hB : B ≠ 0) (hK : 2 * B.totalDegree ≤ Fintype.card K) :
    Fintype.card (W → K) ≤ 2 * (univ.filter fun p : W → K => aeval p B ≠ 0).card := by
  classical
  let w := Fintype.equivFin W
  let P := MvPolynomial.map (algebraMap k K) B
  let Q := rename (R := K) w P
  have hP : P ≠ 0 := (MvPolynomial.map_injective _ (algebraMap k K).injective).ne (show B ≠ 0 from hB) |>.trans_eq (map_zero _)
  have hQ : Q ≠ 0 := by
    simpa only [Q, map_zero] using (rename_injective (R := K) w w.injective).ne hP
  have hPdeg : P.totalDegree ≤ B.totalDegree := sup_mono (MvPolynomial.support_map_subset _ B)
  have hQdeg : Q.totalDegree ≤ B.totalDegree := (totalDegree_rename_le _ _).trans hPdeg
  have hz := MvPolynomial.schwartz_zippel_totalDegree hQ (univ : Finset K)
  rw [Fintype.piFinset_univ, card_univ] at hz
  have hq : (0 : ℚ≥0) < Fintype.card K := by exact_mod_cast (Fintype.card_pos (α := K))
  have hz' := (div_le_div_iff₀ (pow_pos hq _) hq).mp hz
  have hz'' : (univ.filter fun f : Fin (Fintype.card W) → K => eval f Q = 0).card * Fintype.card K
        ≤ Q.totalDegree * (Fintype.card K)^(Fintype.card W) := by exact_mod_cast hz'
  have he : (univ.filter fun p : W → K => aeval p B = 0).card =
        (univ.filter fun f : Fin (Fintype.card W) → K => eval f Q = 0).card := by
    refine card_bij' (fun p _ => p ∘ w.symm) (fun f _ => f ∘ w) ?_ ?_ ?_ ?_
    · intro p hp; simp only [mem_filter, mem_univ, true_and] at hp ⊢
      simpa [Q, P, eval_rename, Function.comp_def, ← eval₂_eq_eval_map, ← aeval_def] using hp
    · intro f hf; simp only [mem_filter, mem_univ, true_and] at hf ⊢
      simpa [Q, P, eval_rename, ← eval₂_eq_eval_map, ← aeval_def] using hf
    · intro p _; funext i; simp
    · intro f _; funext i; simp
  rw [← he, ← Fintype.card_fun] at hz''
  have hbad : 2 * (univ.filter fun p : W → K => aeval p B = 0).card ≤ Fintype.card (W → K) := by
    apply Nat.le_of_mul_le_mul_right (c := Fintype.card K)
    · calc _ = 2 * ((univ.filter fun p : W → K => aeval p B = 0).card * Fintype.card K) := by ring
           _ ≤ 2 * (Q.totalDegree * Fintype.card (W → K)) := Nat.mul_le_mul_left _ hz''
           _ = (2 * Q.totalDegree) * Fintype.card (W → K) := by ring
           _ ≤ Fintype.card K * Fintype.card (W → K) := Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _ hQdeg).trans hK)
           _ = _ := mul_comm _ _
    · exact Fintype.card_pos
  have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset (W → K))) (fun p => aeval p B = 0)
  rw [card_univ] at h
  simp only [ne_eq]
  omega


private theorem fiber_card {K P V : Type*} [Field K] [AddCommGroup P] [Module K P]
    [AddCommGroup V] [Module K V] [Fintype P] [Fintype V]
    (f : P →ₗ[K] V) (hf : Surjective f) :
    (univ.filter fun p => f p = 0).card * Fintype.card V = Fintype.card P := by
  classical
  have h := Submodule.card_eq_card_quotient_mul_card f.ker
  rw [Nat.card_congr (f.quotKerEquivOfSurjective hf).toEquiv, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h
  simpa only [Fintype.card_subtype, LinearMap.mem_ker] using h.symm

/-- Each map has a zero with probability `1/card V`. Surjectivity for pairs makes the
second moment of the number of zeros small. Hence, even after excluding at most half
of the parameter tuples, some tuple has at least half the expected number of zeros. -/
theorem exists_many_of_pairSurjective {K P E V : Type*} [Field K] [AddCommGroup P] [Module K P]
    [AddCommGroup V] [Module K V] [Fintype P] [Fintype E] [Fintype V]
    (S : Finset P) (hS : Fintype.card P ≤ 2 * S.card) (L : E → P →ₗ[K] V)
    (hL : ∀ e, Surjective (L e)) (hLL : ∀ e f, e ≠ f → Surjective ((L e).prod (L f)))
    (hE : 8 * Fintype.card V < Fintype.card E) :
    ∃ p ∈ S, Fintype.card E ≤ 2 * Fintype.card V * (univ.filter fun e => L e p = 0).card := by
  classical
  let n : ℤ := Fintype.card E
  let c : ℤ := Fintype.card V
  let T : ℤ := Fintype.card P
  let I (e : E) (p : P) : ℤ := if L e p = 0 then 1 else 0
  let C (e : E) (p : P) : ℤ := c * I e p - 1
  have hOne (e : E) : c * (∑ p : P, I e p) = T := by
    simp only [I, sum_boole, c, T]
    exact_mod_cast (mul_comm _ _).trans (fiber_card _ (hL e))
  have hTwo (e f : E) (hef : e ≠ f) : c^2 * (∑ p : P, I e p * I f p) = T := by
    have hs (p : P) : I e p * I f p = if ((L e).prod (L f)) p = 0 then 1 else 0 := by
      simp only [I, LinearMap.prod_apply, Function.prod, Prod.mk_eq_zero]
      split_ifs <;> simp_all
    simp only [hs, sum_boole, c, T]
    have h := fiber_card _ (hLL e f hef)
    rw [Fintype.card_prod, ← sq] at h
    norm_cast
    convert! (mul_comm _ _).trans h using 1
    congr 2; ext; simp
  have hDiag (e : E) : ∑ p : P, I e p * I e p = ∑ p : P, I e p := by
    apply sum_congr rfl; intro p _; simp [I]
  have hProd (e f : E) : ∑ p : P, C e p * C f p = if e=f then T*(c-1) else 0 := by
    have hr : ∑ p : P, C e p * C f p = c^2 * (∑ p : P, I e p * I f p) -
                 c * (∑ p : P, I e p) - c * (∑ p : P, I f p) + T := by
      calc _ = ∑ p : P, (c^2 * (I e p * I f p) - c*I e p - c*I f p + 1) := by
                apply sum_congr rfl; intro p _; dsimp [C]; ring
           _ = _ := by simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, mul_one, T]
    rw [hr]
    by_cases hef : e=f
    · subst f; rw [if_pos rfl, hDiag]; linear_combination (c-2)*hOne e
    · rw [if_neg hef, hTwo e f hef, hOne e, hOne f]; ring
  let D (p : P) := ∑ e, C e p
  have hVar : ∑ p : P, (D p)^2 = n * (T*(c-1)) := by
    calc _ = ∑ p : P, ∑ e : E, ∑ f : E, C e p * C f p := by
                simp only [D, sq, mul_sum, sum_mul]; apply sum_congr rfl; intro p _; rw [sum_comm]
         _ = ∑ e : E, ∑ f : E, ∑ p : P, C e p * C f p := by
                rw [sum_comm]; apply sum_congr rfl; intro e _; rw [sum_comm]
         _ = _ := by simp [hProd, n]
  have hd (p : P) : D p = c * ((univ.filter fun e => L e p = 0).card : ℤ) - n := by
    simp only [D, C, I, n, sum_sub_distrib, ← mul_sum, sum_boole, sum_const,
      card_univ, nsmul_eq_mul, mul_one]
  by_contra! hn
  have hle (p : P) (hp : p ∈ S) : n^2 ≤ 4 * (D p)^2 := by
    have hx : 2 * c * ((univ.filter fun e => L e p = 0).card : ℤ) < n := by
      dsimp [c, n]; exact_mod_cast hn p hp
    have hc : 0 ≤ c := by dsimp [c]; positivity
    have hm : 0 ≤ ((univ.filter fun e => L e p = 0).card : ℤ) := by positivity
    rw [hd]; nlinarith [mul_nonneg hc hm,
      mul_nonneg (show 0 ≤ n - (2*c) * ((univ.filter fun e => L e p = 0).card : ℤ) by omega)
        (show 0 ≤ n by dsimp [n]; positivity)]
  have hsle : (S.card : ℤ) * n^2 ≤ 4 * (n * (T*(c-1))) := by
    calc _ = ∑ _ ∈ S, n^2 := by simp
         _ ≤ ∑ p ∈ S, 4 * (D p)^2 := sum_le_sum hle
         _ ≤ ∑ p : P, 4 * (D p)^2 := sum_le_sum_of_subset_of_nonneg S.subset_univ (by intros; positivity)
         _ = _ := by rw [← mul_sum, hVar]
  have ht : T ≤ 2 * (S.card : ℤ) := by dsimp [T]; exact_mod_cast hS
  have he : 8*c < n := by dsimp [c,n]; exact_mod_cast hE
  have hnp : 0 < n := lt_trans (by dsimp [c]; positivity : 0 < 8*c) he
  have htp : 0 < T := by dsimp [T]; positivity
  nlinarith [mul_le_mul_of_nonneg_right ht (sq_nonneg n), mul_pos (sub_pos.mpr he) (mul_pos hnp htp)]

/-- Polynomial avoidance together with the second moment estimate for an array of
pairwise independent linear evaluations. -/
theorem exists_good_many
    {k K W E V : Type*} [Field k] [Field K] [Algebra k K] [Fintype W] [Fintype E]
    [Fintype K] [AddCommGroup V] [Module K V] [Fintype V]
    (B : MvPolynomial W k) (hB : B ≠ 0) (hK : 2 * B.totalDegree ≤ Fintype.card K)
    (L : E → (W → K) →ₗ[K] V) (hL : ∀ e, Surjective (L e))
    (hLL : ∀ e f, e ≠ f → Surjective ((L e).prod (L f)))
    (hE : 8 * Fintype.card V < Fintype.card E) :
    ∃ p, aeval p B ≠ 0 ∧ Fintype.card E ≤ 2 * Fintype.card V * (univ.filter fun e => L e p = 0).card := by
  classical
  simpa only [mem_filter, mem_univ, true_and] using
    exists_many_of_pairSurjective _ (twice_goodCard B hB hK) L hL hLL hE

end Erdos571.Lower
