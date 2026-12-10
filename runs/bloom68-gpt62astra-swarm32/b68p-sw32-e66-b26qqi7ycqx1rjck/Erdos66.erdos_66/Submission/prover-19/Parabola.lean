import FormalConjecturesUtil

/-! # Counts for pairs of parabolas in a finite field -/

open scoped BigOperators
open Finset

namespace Erdos66.CR

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Ordered representations by two graphs `(x,x²/u)` and `(y,y²/v)` in `F²`. -/
noncomputable def graphCount (u v s t : F) : ℕ :=
  ((Finset.univ : Finset F).filter fun x ↦ x^2/u + (s-x)^2/v = t).card

omit [Fintype F] [DecidableEq F] in
/-- Completing the square gives the exact CRV discriminant. -/
theorem graph_eq_iff (u v s t x : F) (hu : u ≠ 0) (hv : v ≠ 0) (hsum : u+v ≠ 0) :
    x^2/u+(s-x)^2/v=t ↔ ((u+v)*x-u*s)^2=(u*v)*((u+v)*t-s^2) := by
  field_simp [hu,hv]
  constructor
  · intro h
    linear_combination (u+v)*h
  · intro h
    apply mul_left_cancel₀ hsum
    linear_combination h

/-- Formula for the number of representations by an ordered pair of parabolas. -/
theorem graphCount_formula (hF : ringChar F ≠ 2) (u v s t : F)
    (hu : u ≠ 0) (hv : v ≠ 0) (hsum : u+v ≠ 0) :
    (graphCount u v s t : ℤ) = 1 + quadraticChar F u * quadraticChar F v *
      quadraticChar F ((u+v)*t - s^2) := by
  classical
  let D := (u*v)*((u+v)*t - s^2)
  have heq : graphCount u v s t = #{y : F | y^2=D}.toFinset := by
    apply Finset.card_bij (fun x _ ↦ (u+v)*x-u*s)
    · intro x hx
      simpa [graph_eq_iff u v s t x hu hv hsum, D] using hx
    · intro x hx y hy hxy
      exact mul_left_cancel₀ hsum (sub_left_inj.mp hxy)
    · intro y hy
      have H : (u+v)*((y+u*s)/(u+v))-u*s=y := by
        field_simp [hsum]
        ring
      refine ⟨(y+u*s)/(u+v), ?_, H⟩
      · simp only [mem_filter, mem_univ, true_and]
        rw [graph_eq_iff _ _ _ _ _ hu hv hsum]
        simpa [H,D] using hy
  rw [heq, quadraticChar_card_sqrts hF]
  dsimp only [D]
  rw [map_mul, map_mul, add_comm]

/-- Unconditional pointwise estimate per ordered pair of nonopposite curves. -/
theorem graphCount_le_two (hF : ringChar F ≠ 2) (u v s t : F)
    (hu : u ≠ 0) (hv : v ≠ 0) (hsum : u+v ≠ 0) : graphCount u v s t ≤ 2 := by
  have hd := graphCount_formula hF u v s t hu hv hsum
  rw [← map_mul, ← map_mul] at hd
  by_cases h : u*v*((u+v)*t-s^2)=0
  · simp [h] at hd
    omega
  · rcases quadraticChar_dichotomy h with h' | h' <;> rw [h'] at hd <;> omega

/-- Given finite parameter sets `U`, `V`, signed convolution in a parameter-sum bin. -/
noncomputable def signedBin (U V : Finset F) (h : F) : ℤ :=
  ∑ u ∈ U, ∑ v ∈ V, if u+v=h then quadraticChar F u * quadraticChar F v else 0

/-- The `ℓ¹` norm of the binned signs bounds uniform departure from the main term `#U * #V`.
Here `graphCount` counts a graph pair before removal of the common origin. -/
theorem uniform_bound (hF : ringChar F ≠ 2) (U V : Finset F) (s t : F)
    (hU : ∀ u ∈ U, u ≠ 0) (hV : ∀ v ∈ V, v ≠ 0) (hUV : ∀ u ∈ U, ∀ v ∈ V, u+v ≠ 0) :
    |(∑ u ∈ U, ∑ v ∈ V, (graphCount u v s t : ℤ)) - (#U : ℤ) * #V|
      ≤ ∑ h : F, |signedBin U V h| := by
  let ch := quadraticChar F
  let w : F → ℤ := fun h ↦ ch (h*t-s^2)
  have hw : ∀ h, |w h| ≤ 1 := by
    intro h
    by_cases hz : h*t-s^2 = 0
    · simp [w, ch, hz]
    · change |quadraticChar F (h*t-s^2)| ≤ 1
      rcases quadraticChar_dichotomy hz with hs | hs <;> rw [hs] <;> norm_num
  have hterm : ∀ u ∈ U, ∀ v ∈ V, (graphCount u v s t : ℤ) = 1 + ch u * ch v * w (u+v) := by
    intro u hu v hv
    exact graphCount_formula hF _ _ _ _ (hU u hu) (hV v hv) (hUV u hu v hv)
  have hsum : (∑ u ∈ U, ∑ v ∈ V, (graphCount u v s t : ℤ)) - (#U : ℤ) * #V =
      ∑ h : F, signedBin U V h * w h := by
    simp_rw [Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl (hterm u hu)]
    simp only [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, add_sub_cancel_left]
    simp only [signedBin, sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm (s := (univ : Finset F)) (t := U)]
    apply Finset.sum_congr rfl
    intro u _
    rw [Finset.sum_comm (s := (univ : Finset F)) (t := V)]
    simp [ch]
  rw [hsum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun h _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hw _)

/-- The count after deleting the common origin of each pencil. -/
noncomputable def properCount (u v s t : F) : ℕ :=
  ((univ : Finset F).filter fun x ↦ (x≠0 ∧ x≠s) ∧ x^2/u+(s-x)^2/v=t).card

theorem properCount_le (u v s t : F) : properCount u v s t ≤ graphCount u v s t := by
  exact card_le_card (fun x hx ↦ (mem_filter_univ _).mpr ((mem_filter_univ _).mp hx).2)

/-- Apart from zero, each removed representation had `x=0` or `x=s`. -/
theorem graphCount_le_proper (u v s t : F) :
    graphCount u v s t ≤ properCount u v s t +
      (if s^2/u=t then 1 else 0) + (if s^2/v=t then 1 else 0) := by
  let S := (univ : Finset F).filter fun x ↦ x^2/u+(s-x)^2/v=t
  have hproper : properCount u v s t = ((S.erase s).erase 0).card := by
    unfold properCount
    congr 1
    ext x
    simp only [S, mem_erase, mem_filter, mem_univ, true_and, and_assoc]
  have h1 : S.card ≤ (S.erase s).card + (if s^2/u=t then 1 else 0) := by
    by_cases h : s ∈ S
    · rw [← Finset.card_erase_add_one h, if_pos (by simpa [S] using h)]
    · rw [erase_eq_of_notMem h, if_neg (by simpa [S] using h), add_zero]
  have h2 : (S.erase s).card ≤ ((S.erase s).erase 0).card + (if s^2/v=t then 1 else 0) := by
    by_cases h : 0 ∈ S.erase s
    · have hx := Finset.mem_of_mem_erase h
      rw [← Finset.card_erase_add_one h, if_pos (by simpa [S] using hx)]
    · rw [erase_eq_of_notMem h]
      split_ifs <;> omega
  change S.card ≤ _
  rw [hproper]
  omega

omit [Fintype F] in
/-- For a target other than `(0,0)`, at most one nonzero parameter graph passes through it. -/
theorem count_graphs_through (U : Finset F) (s t : F) (hU : ∀ u ∈ U, u ≠ 0)
    (hst : s ≠ 0 ∨ t ≠ 0) : (∑ u ∈ U, if s^2/u=t then 1 else 0) ≤ 1 := by
  rw [← Finset.card_filter]
  apply Finset.card_le_one.mpr
  intro u hu v hv
  rcases mem_filter.mp hu with ⟨hUu, he⟩
  rcases mem_filter.mp hv with ⟨hUv, hf⟩
  have h₁ := (div_eq_iff (hU u hUu)).mp he
  have h₂ := (div_eq_iff (hU v hUv)).mp hf
  obtain ht | ht := eq_or_ne t 0
  · rcases hst with hs | h <;> simp_all
  · exact mul_left_cancel₀ ht (h₁.symm.trans h₂)

/-- With origin deletion, the unweighted aggregate incurs an additive boundary error. -/
theorem aggregate_proper_lower (U V : Finset F) (s t : F)
    (hU : ∀ u ∈ U, u ≠ 0) (hV : ∀ v ∈ V, v ≠ 0) (hst : s ≠ 0 ∨ t ≠ 0) :
    ∑ u ∈ U, ∑ v ∈ V, graphCount u v s t ≤
      (∑ u ∈ U, ∑ v ∈ V, properCount u v s t) + #U + #V := by
  calc
    _ ≤ ∑ u ∈ U, ∑ v ∈ V, (properCount u v s t +
        (if s^2/u=t then 1 else 0) + (if s^2/v=t then 1 else 0)) := by
      exact sum_le_sum fun _ _ ↦ sum_le_sum fun _ _ ↦ graphCount_le_proper ..
    _ = (∑ u ∈ U, ∑ v ∈ V, properCount u v s t) +
        #V*(∑ u ∈ U, if s^2/u=t then 1 else 0) +
        #U*(∑ v ∈ V, if s^2/v=t then 1 else 0) := by
      simp only [sum_add_distrib, sum_const, nsmul_eq_mul, mul_sum, Nat.cast_id]
    _ ≤ _ := by
      have h₁ := count_graphs_through U s t hU hst
      have h₂ := count_graphs_through V s t hV hst
      calc
        _ ≤ (∑ u ∈ U, ∑ v ∈ V, properCount u v s t) + #V*1 + #U*1 := by gcongr
        _ = _ := by rw [mul_one,mul_one]; omega

end Erdos66.CR
