import Submission.Proof.Work.RootProfile

/-! # Bounded-degree interpolation of all physical pair labels

The coordinate table consists of at most `2*d+2` quadratic polynomials with values in a
common palette. Multiplying their one-coordinate separators gives delta evaluations with
linear (not polynomial) dependence of degree on the number of distances.
-/

noncomputable section
namespace RootInterpolate
open Finset MvPolynomial RootProfile

variable {K σ ι : Type*} [Field K] [Fintype ι]

open Classical in
/-- The separator for profile `u`; no division or normalization of its diagonal value. -/
def sep (S : Finset K) (g : ι → MvPolynomial σ K) (u : ι → K) : MvPolynomial σ K :=
  ∏ i, ∏ a ∈ S.erase (u i), (g i - C a)

theorem degree_sep (S : Finset K) (g : ι → MvPolynomial σ K) (u : ι → K) {k : ℕ}
    (hg : ∀ i, (g i).totalDegree ≤ k) (hu : ∀ i, u i ∈ S) :
    (sep S g u).totalDegree ≤ Fintype.card ι * ((S.card - 1) * k) := by
  classical
  apply (totalDegree_finsetProd ..).trans
  calc
    _ ≤ ∑ i : ι, ((S.erase (u i)).card * k) := sum_le_sum fun i _ ↦ by
      apply (totalDegree_finsetProd ..).trans
      calc
        _ ≤ ∑ _ ∈ S.erase (u i), k := sum_le_sum fun a _ ↦ (totalDegree_sub_C_le ..).trans (hg i)
        _ = _ := by simp
    _ = _ := by simp [card_erase_of_mem, hu]

theorem eval_sep_self (S : Finset K) (g : ι → MvPolynomial σ K) (u : ι → K) (x : σ → K)
    (hx : ∀ i, eval x (g i) = u i) : eval x (sep S g u) ≠ 0 := by
  classical
  simp only [sep, map_prod, map_sub, eval_C, hx]
  exact prod_ne_zero_iff.mpr fun i _ ↦ prod_ne_zero_iff.mpr fun a ha ↦
    sub_ne_zero.mpr (mem_erase.mp ha).1.symm

theorem eval_sep_other (S : Finset K) (g : ι → MvPolynomial σ K) (u w : ι → K) (x : σ → K)
    (hw : ∀ i, w i ∈ S) (hx : ∀ i, eval x (g i) = w i) (hne : w ≠ u) :
    eval x (sep S g u) = 0 := by
  classical
  obtain ⟨i,hi⟩ : ∃ i, w i ≠ u i := Function.ne_iff.mp hne
  simp only [sep, map_prod, map_sub, eval_C, hx]
  exact prod_eq_zero (mem_univ i) <| prod_eq_zero (mem_erase.mpr ⟨hi,hw i⟩) (sub_self _)

/-- Exact uniform degree budget depending only on ambient dimension and the distinct
positive distances (no zero-bucket loss per probe). -/
def budget {d : ℕ} (P : Finset (Point d)) : ℕ := (4*d+4) * distinctDistances P

theorem exists_pair_separators {d : ℕ} (P : Finset (Point d))
    (Z : Finset (Point d × Point d)) (hZ : Z ⊆ P ×ˢ P) :
    ∃ p : Z → MvPolynomial (Fin (2*d)) ℝ, (∀ i, (p i).totalDegree ≤ budget P) ∧
      (∀ i, eval (pairCoords i.val) (p i) ≠ 0) ∧
      ∀ i j, i ≠ j → eval (pairCoords j.val) (p i) = 0 := by
  classical
  obtain ⟨m, hm, F, g, H⟩ := exists_pairProfile P Z hZ
  set S := squaredPalette P with hS
  have hc := card_squaredPalette_le P
  have hc' : S.card - 1 ≤ distinctDistances P := by change (squaredPalette P).card - 1 ≤ _; omega
  refine ⟨fun i ↦ sep S g (F i.val), ?_, ?_, ?_⟩
  · intro i
    apply (degree_sep S g (F i.val) H.degree_le (H.mem i.val i.property)).trans
    rw [Fintype.card_fin, budget]
    calc
      m * ((S.card-1)*2) ≤ (2*d+2)*(distinctDistances P * 2) := by gcongr
      _ = _ := by ring
  · exact fun i ↦ eval_sep_self S g (F i.val) _ (H.eval_eq i.val)
  · intro i j hij
    apply eval_sep_other S g (F i.val) (F j.val) _ (H.mem j.val j.property) (H.eval_eq j.val)
    intro h
    exact hij.symm <| Subtype.ext (H.injOn j.property i.property h)

end RootInterpolate
