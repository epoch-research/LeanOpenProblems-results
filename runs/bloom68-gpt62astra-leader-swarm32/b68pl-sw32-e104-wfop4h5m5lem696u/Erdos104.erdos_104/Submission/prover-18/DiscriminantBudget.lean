import Submission.AdaptedBasis

/-! # A discriminant bound for a common pole divisor

The discriminant of a bounded-pole basis measures how many valuation layers
can disappear under trace. This gives a linear total ramification budget.
-/

open scoped WithZero BigOperators
open Module Finset

namespace Erdos104.PlaceBudget

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

private lemma ord_det_ge {n : Type*} [Fintype n] [DecidableEq n]
    (a : Valuation F ℤᵐ⁰) (M : Matrix n n F) (hm : M.det≠0) (r : n→ℤ)
    (h : ∀i j,M i j≠0 → r i≤ord a (M i j)) :
    ∑i,r i ≤ ord a M.det := by
  rw [Matrix.det_apply'] at hm ⊢
  apply ord_sum_ge a _ _ _ _ hm
  intro π _ hterm
  have hn : ∀i, M (π i) i≠0 := by simpa using Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hterm)
  have hprod : ∀s : Finset n, ord a (∏i∈s, M (π i) i) = ∑i∈s,ord a (M (π i) i) := by
    intro s; induction s using Finset.induction_on with
    | empty => simp [ord]
    | insert i s hi ih => rw [prod_insert hi, sum_insert hi, ord_mul _ (hn i)
        (Finset.prod_ne_zero_iff.mpr (fun j _ ↦ hn j)), ih]
  rw [ord_mul _ (left_ne_zero_of_mul hterm) (right_ne_zero_of_mul hterm), hprod]
  have hz : ord a ((π.sign:ℤ):F)=0 := by
    rcases Int.units_eq_one_or π.sign with hh|hh <;> simp [hh, ord, Valuation.map_neg]
  rw [hz, zero_add, ← Equiv.sum_comp π r]
  exact Finset.sum_le_sum (fun j _ ↦ h _ _ (hn j))

variable {W : Type*} [Fintype W] {e : W→ℕ}
variable {a : Valuation F ℤᵐ⁰} {v : W→Valuation K ℤᵐ⁰}

private def flag (i : Idx e) : ℤ := if (i.2:ℕ)=0 then 0 else 1

private lemma sum_flag (hp : ∀w, 0<e w) :
    ∑i : Idx e, flag i = ∑w, ((e w:ℤ)-1) := by
  rw [Fintype.sum_sigma]; apply Finset.sum_congr rfl
  intro w _
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (hp w).ne'
  change ∑i : Fin (e w), (if (i:ℕ)=0 then (0:ℤ) else 1) = (e w:ℤ)-1
  rw [hn, Fin.sum_univ_succ]; simp

/-- The local bound at a base place. The common pole allowances `E` may be
signed. No assumptions on tame ramification or on completions are used. -/
theorem Fiber.discriminant_bound [FiniteDimensional F K] [Algebra.IsSeparable F K]
    (P : Fiber a v e) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι F K) (E : W→ℤ) (hb : ∀w j, - E w ≤ ord (v w) (b j)) :
    ∑w, ((e w:ℤ)-1) ≤ ord a (Algebra.discr F b) + 2*∑w,E w := by
  classical
  let T := Unit ⊕ (Idx e × Idx e)
  let L : T→W→ℤ := Sum.elim (fun _ w ↦ - E w) (fun ik w ↦
    if ik.2.1 = w then (ik.2.2:ℕ)+flag ik.1 else 0)
  obtain ⟨h, hd, hoff, hcoords⟩ := P.exists_adapted L
  have hval (i : Idx e) w : flag i ≤ ord (v w) (h i) := by
    by_cases hi : i.1=w
    · rw [← hi, hd, flag]; split <;> omega
    · have := hoff i w hi; have := P.pos w
      dsimp [flag]; split <;> omega
  have hv0 (i : Idx e) w : 0 ≤ ord (v w) (h i) :=
    (show 0≤flag i by unfold flag; split <;> decide).trans (hval i w)
  have tr (i j : Idx e) : Algebra.trace F K (h i * h j)≠0 →
      flag i ≤ ord a (Algebra.trace F K (h i*h j)) := by
    rw [Algebra.trace_eq_matrix_trace h, Matrix.trace]
    simp only [Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul]
    intro hn
    apply ord_sum_ge _ _ _ _ _ hn
    intro k _ hne
    let ik : T := Sum.inr (i,k)
    have hy : ∀w, L ik w ≤ ord (v w) ((h i*h j)*h k) := by
      intro w
      rw [ord_mul _ (mul_ne_zero (h.ne_zero _) (h.ne_zero _)) (h.ne_zero _),
        ord_mul _ (h.ne_zero _) (h.ne_zero _)]
      change (if k.1=w then (k.2:ℕ)+flag i else 0) ≤ _
      split_ifs with he
      · rw [← he, hd]; linarith [hval i k.1, hv0 j k.1]
      · linarith [hv0 i w,hv0 j w,hv0 k w]
    have hc := hcoords ik _ hy k hne
    change -(((k.2:ℕ)-(if k.1=k.1 then (k.2:ℕ)+flag i else 0):ℤ)/(e k.1:ℤ)) ≤ _ at hc
    simp only [if_true, sub_add_cancel_left] at hc
    have hp : 0 < (e k.1:ℤ) := by exact_mod_cast P.pos k.1
    rcases eq_or_ne (i.2:ℕ) 0 with h0|h0
    · simpa [flag,h0] using hc
    · have hr := Int.ediv_neg_of_neg_of_pos (show (-1:ℤ)<0 by decide) hp
      simp [flag,h0] at hc ⊢; omega
  have hdet := ord_det_ge a (Algebra.traceMatrix F h) (Algebra.discr_not_zero_of_basis F h)
    flag (fun i j ↦ by simpa [Algebra.traceMatrix_apply,Algebra.traceForm_apply] using tr i j)
  rw [sum_flag P.pos] at hdet
  change _ ≤ ord a (Algebra.discr F h) at hdet
  let f : ι ≃ Idx e := Fintype.equivOfCardEq (by
    rw [← Module.finrank_eq_card_basis b, Module.finrank_eq_card_basis h])
  let g := b.reindex f
  have hg : Algebra.discr F g=Algebra.discr F b := by
    rw [show (⇑g) = b ∘ f.symm from funext (Basis.reindex_apply b f), Algebra.discr_reindex]
  let M := h.toMatrix g
  have htr : Algebra.discr F g = M.det^2 * Algebra.discr F h := by
    simpa only [M,Basis.toMatrix_map_vecMul] using Algebra.discr_of_matrix_vecMul h M
  have hM : M.det≠0 := fun hz ↦ Algebra.discr_not_zero_of_basis F g (by simp [htr,hz])
  have hMd := ord_det_ge a M hM (digitShift e (-E)) (fun i j hij ↦ by
    exact hcoords (Sum.inl ()) (g j) (fun w ↦ by simpa [L,g] using hb w (f.symm j)) i hij)
  rw [sum_digitShift P.pos] at hMd
  change ∑w, -E w ≤ _ at hMd
  rw [Finset.sum_neg_distrib] at hMd
  rw [← hg,htr, ord_mul _ (pow_ne_zero _ hM) (Algebra.discr_not_zero_of_basis F h),
    pow_two, ord_mul _ hM hM]
  linarith

end Erdos104.PlaceBudget
