import Submission.PolySpec

/-! # A finite second-moment estimate for pairwise independent tests

We count with natural numbers throughout. `v` is the reciprocal of the success
probability. The scaled number of successes `N` has mean `n`, the number of tests,
and second moment at most `n² + n*v`. If `v ≤ n`, at least one eighth of all
samples have `2*N ≥ n`.
-/

namespace E571.Poly.DenseProof

open Fintype Finset
open scoped Sym2

open scoped Classical in
/-- Each related pair gives exactly one undirected edge, across the two summands. -/
theorem card_edgeFinset_ofRel {U W : Type} [Fintype U] [Fintype W] (D : U → W → Prop) :
    (ofRel D).edgeFinset.card = #{p : U × W | D p.1 p.2} := by
  symm
  apply Finset.card_bij (fun p _ => s(Sum.inl p.1, Sum.inr p.2))
  · intro p hp
    exact SimpleGraph.mem_edgeFinset.mpr (mem_filter.mp hp).2
  · rintro ⟨u, w⟩ _ ⟨u', w'⟩ _ h
    simpa [Sym2.eq_iff] using h
  · rintro ⟨x, y⟩ h
    have hxy := SimpleGraph.mem_edgeFinset.mp h
    cases x with
    | inl u =>
      cases y with
      | inl _ => exact False.elim hxy
      | inr w => exact ⟨(u, w), mem_filter.mpr ⟨mem_univ _, hxy⟩, rfl⟩
    | inr w =>
      cases y with
      | inl u => exact ⟨(u, w), mem_filter.mpr ⟨mem_univ _, hxy⟩, Sym2.eq_swap⟩
      | inr _ => exact False.elim hxy

private theorem sum_weight {C : Type} [Fintype C] (r : C → Prop) [DecidablePred r] (v : ℕ) :
    (∑ c, if r c then v else 0) = #{c : C | r c} * v := by
  simp [Finset.sum_ite]

/-- A finite Paley–Zygmund bound, in terms of the one- and two-test fiber counts. -/
theorem dense_fraction {C I : Type} [Fintype C] [Nonempty C] [Fintype I]
    (R : C → I → Prop) [DecidableRel R] (v : ℕ) (hv : 0 < v) (hvn : v ≤ card I)
    (h₁ : ∀ i, #{c : C | R c i} * v = card C)
    (h₂ : ∀ i j, i ≠ j → #{c : C | R c i ∧ R c j} * (v * v) = card C) :
    card C ≤ 8 * #{c : C | card I ≤ 2 * #{i : I | R c i} * v} := by
  classical
  let n := card I
  let t := card C
  let H (c : C) (i : I) := if R c i then v else 0
  let N (c : C) := ∑ i, H c i
  have hfirst (i : I) : ∑ c, H c i = t := (sum_weight _ _).trans (h₁ i)
  have hmean : ∑ c, N c = t * n := calc
    _ = ∑ i, ∑ c, H c i := Finset.sum_comm
    _ = _ := by simp [hfirst, n, mul_comm]
  have hpair (i j : I) : (∑ c, H c i * H c j) ≤ t + (if j = i then t * v else 0) := by
    by_cases h : j = i
    · subst j
      have hsq (c : C) : H c i * H c i = H c i * v := by by_cases R c i <;> simp [H, *]
      simp [hsq, ← Finset.sum_mul, hfirst]
    · have hij (c : C) : H c i * H c j = if R c i ∧ R c j then v * v else 0 := by
        by_cases R c i <;> by_cases R c j <;> simp [H, *]
      rw [if_neg h, add_zero]
      simp only [hij]
      rw [sum_weight (fun c => R c i ∧ R c j), h₂ i j (Ne.symm h)]
  have hsquare : (∑ c, N c ^ 2) ≤ 2 * t * n ^ 2 := calc
    _ = ∑ i, ∑ j, ∑ c, H c i * H c j := by
      simp only [N, sq, Finset.sum_mul]
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ ≤ ∑ i : I, ∑ j : I, (t + (if j = i then t * v else 0)) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpair i j
    _ = n * (n * t + t * v) := by simp [sum_add_distrib, n]
    _ ≤ n * (n * t + t * n) := by gcongr
    _ = _ := by ring
  let S := univ.filter fun c => n ≤ 2 * N c
  -- The tables in S carry at least half of the total first moment.
  have htrunc : t * n ≤ 2 * ∑ c ∈ S, N c := by
    have h (c : C) : 2 * N c ≤ n + (if c ∈ S then 2 * N c else 0) := by
      by_cases hc : c ∈ S
      · simp [hc]
      · have hn : ¬ n ≤ 2 * N c := by simpa [S] using hc
        simp [hc]; omega
    have hh := Finset.sum_le_sum (s := univ) fun c _ => h c
    simp only [← Finset.mul_sum, hmean, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
      Finset.sum_ite_mem, univ_inter] at hh
    change 2 * (t * n) ≤ t * n + 2 * ∑ c ∈ S, N c at hh
    omega
  -- Cauchy–Schwarz turns this into a lower bound on the size of S.
  have hCS : (∑ c ∈ S, N c) ^ 2 ≤ S.card * ∑ c ∈ S, N c ^ 2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℕ)) N
  have hcancel : t * (t * n ^ 2) ≤ (8 * S.card) * (t * n ^ 2) := calc
    _ = (t * n) ^ 2 := by ring
    _ ≤ (2 * ∑ c ∈ S, N c) ^ 2 := by gcongr
    _ = 4 * (∑ c ∈ S, N c) ^ 2 := by ring
    _ ≤ 4 * (S.card * ∑ c ∈ S, N c ^ 2) := by gcongr
    _ ≤ 4 * (S.card * ∑ c, N c ^ 2) := by gcongr; exact subset_univ _
    _ ≤ 4 * (S.card * (2 * t * n ^ 2)) := by gcongr
    _ = _ := by ring
  have ht : 0 < t := Fintype.card_pos
  have hn : 0 < n := hv.trans_le hvn
  have hcard := Nat.le_of_mul_le_mul_right hcancel (by positivity)
  simpa only [S, N, H, sum_weight, ← mul_assoc, n, t] using hcard

end E571.Poly.DenseProof
