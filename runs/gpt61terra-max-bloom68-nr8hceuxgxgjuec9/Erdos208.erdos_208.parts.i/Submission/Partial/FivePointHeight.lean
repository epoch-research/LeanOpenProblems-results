import Submission.Partial.FivePointGeometry
import Mathlib.NumberTheory.SiegelsLemma

/-!
Quantitative auxiliary curves. This module does not import the conjecture specification.
The proof uses the vanishing five-by-five minors to get a rational row-space
of dimension at most four, then Mathlib's quantitative Siegel lemma for a
basis of that row space.
-/

namespace Independent208FivePointHeight
open Independent208FivePointGeometry

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
attribute [local instance] Matrix.seminormedAddCommGroup

/-- A rank-deficient family of bounded integer rows has a bounded integer
common kernel vector. This holds even for an infinite family of rows. -/
theorem bounded_integer_kernel_of_minors_zero {ι : Type*}
    (v : ι → Fin 5 → ℤ) (B : ℝ) (hB : 1 ≤ B)
    (hentry : ∀ x j, |(v x j : ℝ)| ≤ B)
    (hzero : ∀ f : Fin 5 → ι, (Matrix.of fun i j => v (f i) j).det = 0) :
    ∃ c : Fin 5 → ℤ, c ≠ 0 ∧
      (∀ j, |(c j : ℝ)| ≤ (5*B)^4) ∧
      ∀ x, ∑ j, v x j * c j = 0 := by
  classical
  let vQ : ι → Fin 5 → ℚ := fun x j => v x j
  have hzeroQ (f : Fin 5 → ι) : (Matrix.of fun i j => vQ (f i) j).det = 0 := by
    have hh : (((Matrix.of fun i j => v (f i) j).det : ℤ) : ℚ) = 0 := by
      exact_mod_cast hzero f
    rw [Int.cast_det] at hh
    have heq : (Matrix.of fun i j => v (f i) j).map (fun z : ℤ => (z : ℚ)) =
        (Matrix.of fun i j => vQ (f i) j) := by ext i j; rfl
    rwa [heq] at hh
  obtain ⟨cQ, hcQ, hvQ⟩ := common_kernel_of_all_minors_zero vQ hzeroQ
  let W : Submodule ℚ (Fin 5 → ℚ) := Submodule.span ℚ (Set.range vQ)
  let F : (Fin 5 → ℚ) →ₗ[ℚ] ℚ := {
    toFun := fun w => ∑ j, w j * cQ j
    map_add' := by intro w z; simp [add_mul, Finset.sum_add_distrib]
    map_smul' := by intro a w; simp [mul_assoc, Finset.mul_sum] }
  have hWker : W ≤ F.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x, rfl⟩
    exact hvQ x
  have hFne : F ≠ 0 := by
    intro hF
    apply hcQ
    funext i
    have hi := LinearMap.congr_fun hF (Pi.single i (1 : ℚ))
    have hs : (∑ j : Fin 5, (Pi.single i (1 : ℚ) : Fin 5 → ℚ) j * cQ j) = cQ i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j hj hji
        simp [Pi.single_apply, hji, Ne.symm hji]
      · simp
    simpa [F, hs] using hi
  have hWtop : W ≠ ⊤ := by
    intro ht
    have htker : F.ker = ⊤ := top_unique (by simpa [ht] using hWker)
    exact hFne (LinearMap.ker_eq_top.mp htker)
  have hm_lt : Module.finrank ℚ W < 5 := by
    have h := Submodule.finrank_lt hWtop
    simpa [Module.finrank_fintype_fun_eq_card] using h
  by_cases hWbot : W = ⊥
  · have hrows : ∀ x, v x = 0 := by
      intro x
      have hx : vQ x ∈ W := Submodule.subset_span ⟨x, rfl⟩
      rw [hWbot, Submodule.mem_bot] at hx
      funext j
      have hj := congrFun hx j
      apply (Int.cast_injective (α := ℚ))
      simpa [vQ] using hj
    let c : Fin 5 → ℤ := ![1, 0, 0, 0, 0]
    have hbase : (1 : ℝ) ≤ (5*B)^4 := by nlinarith [sq_nonneg (5*B-1), sq_nonneg ((5*B)^2-1)]
    refine ⟨c, ?_, ?_, ?_⟩
    · intro hc
      have := congrFun hc 0
      norm_num [c] at this
    · intro j
      fin_cases j <;> norm_num [c] <;> linarith
    · intro x
      simp [hrows x]
  · have hm_pos : 0 < Module.finrank ℚ W := by
      apply Nat.pos_of_ne_zero
      intro hh
      exact hWbot (Submodule.finrank_eq_zero.mp hh)
    obtain ⟨f, hfmem, hfspan, hfind⟩ :=
      Submodule.exists_fun_fin_finrank_span_eq ℚ (Set.range vQ)
    have hex : ∀ i, ∃ x, vQ x = f i := by simpa only [Set.mem_range] using hfmem
    choose g hg using hex
    have hf : f = fun i => vQ (g i) := funext (fun i => (hg i).symm)
    have hgspan : Submodule.span ℚ (Set.range (fun i => vQ (g i))) = W := by
      rw [← hf]; exact hfspan
    let A : Matrix (Fin (Module.finrank ℚ W)) (Fin 5) ℤ :=
      Matrix.of (fun i j => v (g i) j)
    have hA : ‖A‖ ≤ B := by
      apply (Matrix.norm_le_iff (show 0 ≤ B by linarith)).mpr
      intro i j
      simpa [A, Int.norm_eq_abs] using hentry (g i) j
    have hn : Fintype.card (Fin (Module.finrank ℚ W)) < Fintype.card (Fin 5) := by
      simpa using hm_lt
    have hp : 0 < Fintype.card (Fin (Module.finrank ℚ W)) := by simpa using hm_pos
    obtain ⟨c, hc, hAc, hnorm⟩ := Int.Matrix.exists_ne_zero_int_vec_norm_le A hn hp
    have hmR : (Module.finrank ℚ W : ℝ) ≤ 4 := by
      exact_mod_cast (show Module.finrank ℚ W ≤ 4 by omega)
    have hexp : (Module.finrank ℚ W : ℝ) / (5 - (Module.finrank ℚ W : ℝ)) ≤ 4 := by
      have hd : 0 < 5 - (Module.finrank ℚ W : ℝ) := by linarith
      rw [div_le_iff₀ hd]
      linarith
    have hbase : 1 ≤ 5 * max 1 ‖A‖ := by
      have h := le_max_left (1 : ℝ) ‖A‖
      linarith
    have hnorm' : ‖c‖ ≤ (5*B)^4 := by
      simp only [Fintype.card_fin] at hnorm
      calc
        ‖c‖ ≤ (5 * max 1 ‖A‖) ^ ((Module.finrank ℚ W : ℝ) /
            (5 - (Module.finrank ℚ W : ℝ))) := hnorm
        _ ≤ (5 * max 1 ‖A‖) ^ (4 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hbase hexp
        _ = (5 * max 1 ‖A‖)^4 := by simpa using Real.rpow_natCast (5 * max 1 ‖A‖) 4
        _ ≤ (5*B)^4 := by gcongr; exact max_le hB hA
    let G : (Fin 5 → ℚ) →ₗ[ℚ] ℚ := {
      toFun := fun w => ∑ j, w j * (c j : ℚ)
      map_add' := by intro w z; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by intro a w; simp [mul_assoc, Finset.mul_sum] }
    have hWker' : W ≤ G.ker := by
      rw [← hgspan]
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      have hi : ∑ j, v (g i) j * c j = 0 := by
        have hh := congrFun hAc i
        simpa [A, Matrix.mulVec, dotProduct] using hh
      change (∑ j, vQ (g i) j * (c j : ℚ)) = 0
      dsimp [vQ]
      exact_mod_cast hi
    refine ⟨c, hc, ?_, ?_⟩
    · intro j
      have hj := (norm_le_pi_norm c j).trans hnorm'
      simpa [Int.norm_eq_abs] using hj
    · intro x
      have hx : vQ x ∈ W := Submodule.subset_span ⟨x, rfl⟩
      have hx' : (∑ j, vQ x j * (c j : ℚ)) = 0 := hWker' hx
      dsimp [vQ] at hx'
      exact_mod_cast hx'



/-- A family of witnesses with vanishing full-size minors and `|d| ≤ D`,
`|k| ≤ K` lies on a common integer curve of height at most
`(5*(1+D+K)^2)^4`. The family need not be finite. -/
theorem bounded_curve_of_minors_zero {ι : Type*}
    (d k : ι → ℤ) (D K : ℝ) (hD : 0 ≤ D) (hK : 0 ≤ K)
    (hd : ∀ x, |(d x : ℝ)| ≤ D) (hk : ∀ x, |(k x : ℝ)| ≤ K)
    (hzero : ∀ f : Fin 5 → ι,
      (Independent208FivePoint.witnessMatrix (d ∘ f) (k ∘ f)).det = 0) :
    ∃ A₀ A₁ A₂ B₀ B₁ : ℤ,
      (A₀ ≠ 0 ∨ A₁ ≠ 0 ∨ A₂ ≠ 0 ∨ B₀ ≠ 0 ∨ B₁ ≠ 0) ∧
      (|(A₀ : ℝ)| ≤ (5*(1+D+K)^2)^4 ∧
       |(A₁ : ℝ)| ≤ (5*(1+D+K)^2)^4 ∧
       |(A₂ : ℝ)| ≤ (5*(1+D+K)^2)^4 ∧
       |(B₀ : ℝ)| ≤ (5*(1+D+K)^2)^4 ∧
       |(B₁ : ℝ)| ≤ (5*(1+D+K)^2)^4) ∧
      ∀ x, A₀+A₁*d x+A₂*(d x)^2+(B₀+B₁*d x)*k x = 0 := by
  classical
  let v : ι → Fin 5 → ℤ := fun x => ![1, d x, (d x)^2, k x, d x*k x]
  let B : ℝ := (1+D+K)^2
  have hB : 1 ≤ B := by
    dsimp [B]
    nlinarith [sq_nonneg (D+K), mul_nonneg hD hK]
  have hD' : D ≤ B := by
    dsimp [B]
    nlinarith [sq_nonneg (D-1), sq_nonneg K, mul_nonneg hD hK]
  have hK' : K ≤ B := by
    dsimp [B]
    nlinarith [sq_nonneg (K-1), sq_nonneg D, mul_nonneg hD hK]
  have hD2 : D^2 ≤ B := by
    dsimp [B]
    nlinarith [sq_nonneg K, mul_nonneg hD hK]
  have hDK : D*K ≤ B := by
    dsimp [B]
    nlinarith [sq_nonneg D, sq_nonneg K, mul_nonneg hD hK]
  have hentry : ∀ x j, |(v x j : ℝ)| ≤ B := by
    intro x j
    have hd2 : |(d x : ℝ)|^2 ≤ D^2 := by gcongr; exact hd x
    have hdk : |(d x : ℝ)| * |(k x : ℝ)| ≤ D*K :=
      mul_le_mul (hd x) (hk x) (abs_nonneg _) hD
    fin_cases j
    · simpa [v] using hB
    · simpa [v] using (hd x).trans hD'
    · have hh : (d x : ℝ)^2 ≤ B := by simpa only [sq_abs] using hd2.trans hD2
      simpa [v] using hh
    · simpa [v] using (hk x).trans hK'
    · simpa [v, abs_mul] using hdk.trans hDK
  have hall (f : Fin 5 → ι) : (Matrix.of fun i j => v (f i) j).det = 0 := by
    have hm : Matrix.of (fun i j => v (f i) j) =
        Independent208FivePoint.witnessMatrix (d ∘ f) (k ∘ f) := by
      ext i j
      fin_cases j <;> simp [v, Independent208FivePoint.witnessMatrix]
    rw [hm]
    exact hzero f
  obtain ⟨c, hc, hcb, hv⟩ := bounded_integer_kernel_of_minors_zero v B hB hentry hall
  refine ⟨c 0, c 1, c 2, c 3, c 4, ?_, ?_, ?_⟩
  · by_contra hn
    push Not at hn
    apply hc
    funext i
    fin_cases i <;> simp [hn.1, hn.2.1, hn.2.2.1, hn.2.2.2.1, hn.2.2.2.2]
  · exact ⟨hcb 0, hcb 1, hcb 2, hcb 3, hcb 4⟩
  · intro x
    have hx := hv x
    simp only [Fin.sum_univ_five] at hx
    simp [v] at hx
    linarith

/-- Quantitative version of the five-point cell theorem: assuming an upper
bound `K` for the cofactor, one obtains one fixed nonzero integer relation
whose five coefficients all have polynomial height. -/
theorem bounded_curve_of_small {ι : Type*}
    (D L X H K : ℝ) (d k : ι → ℤ)
    (hD : 0 < D) (hL : 0 ≤ L) (hX : 0 ≤ X) (hH : 0 ≤ H) (hK : 0 ≤ K)
    (hroot : ∀ x, D ≤ (d x : ℝ) ∧ (d x : ℝ) ≤ 2*D)
    (hspan : ∀ x y, |(d x : ℝ) - (d y : ℝ)| ≤ L)
    (herr : ∀ x, |(d x : ℝ)^2*(k x : ℝ)-X| ≤ H)
    (hk : ∀ x, |(k x : ℝ)| ≤ K)
    (hsmall : X^2*L^10 + 400*X*H*L^6*D^4 + 640*H^2*L^4*D^6 < D^10) :
    ∃ A₀ A₁ A₂ B₀ B₁ : ℤ,
      (A₀ ≠ 0 ∨ A₁ ≠ 0 ∨ A₂ ≠ 0 ∨ B₀ ≠ 0 ∨ B₁ ≠ 0) ∧
      (|(A₀ : ℝ)| ≤ (5*(1+2*D+K)^2)^4 ∧
       |(A₁ : ℝ)| ≤ (5*(1+2*D+K)^2)^4 ∧
       |(A₂ : ℝ)| ≤ (5*(1+2*D+K)^2)^4 ∧
       |(B₀ : ℝ)| ≤ (5*(1+2*D+K)^2)^4 ∧
       |(B₁ : ℝ)| ≤ (5*(1+2*D+K)^2)^4) ∧
      ∀ x, A₀+A₁*d x+A₂*(d x)^2+(B₀+B₁*d x)*k x = 0 := by
  refine bounded_curve_of_minors_zero d k (2*D) K (by linarith) hK ?_ hk ?_
  · intro x
    rw [abs_of_nonneg (by linarith [(hroot x).1])]
    exact (hroot x).2
  · intro f
    exact Independent208FivePoint.five_point_det_zero_of_small D L X H (d ∘ f) (k ∘ f)
      hD hL hX hH (fun i => hroot (f i)) (fun i j => hspan (f i) (f j))
      (fun i => herr (f i)) hsmall

end Independent208FivePointHeight
