import Submission.CyclicRows

/-! # Finite, normalized counts of ordered pairs in an actual cyclic cell -/

noncomputable section
namespace Erdos66.Assembly.Design
open Finset Schedule NearMean Radix
variable {E r : ℕ → ℕ} {charge : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ} (W : Design E r charge)

private lemma prod_rowDen {s j : ℕ} (h : s ≤ j) :
    (∏ f ∈ range (j+1), W.rowDen s f) = (W.S.boost s:ℝ) := by
  have e : (range (j+1)).filter (W.Active s) = Ico (W.S.start s) (s+1) := by
    ext f; simp only [mem_filter,mem_range,Active,mem_Ico]; omega
  simp only [rowDen,←prod_filter,e,Ladder.boost,Ladder.topEnd,Nat.cast_prod]; rfl

lemma prod_rowScale (s t : ℕ) (u : ℝ) :
    (∏ f ∈ range (max s t+1), W.rowScale s t u f) = u^(W.rowLen s t) := by
  have e : ((range (max s t+1)).filter fun f ↦ ¬ f < W.rowLo s t) = Ico (W.rowLo s t) (max s t+1) := by
    ext f; simp only [mem_filter,mem_range,mem_Ico]; omega
  simp only [rowScale,prod_ite,prod_const_one,e,one_mul,prod_const,Nat.card_Ico,rowLen]

private lemma prefixD (s t : ℕ) : prodBase W.lay.M (W.rowLo s t) = W.S.D (min s t) := by
  rw [W.rowLo_eq]; exact W.aligned.bottom _

/-- Exact cancellation of the tag/physical radix products and *both* density
boosts. It also covers empty or partly disjoint active windows. -/
lemma rowMass_product {s t : ℕ} (h : Adj s t) :
    densityInv W.S s t * (W.midWidth s t:ℝ) * (∏ f ∈ range (max s t+1), W.rowMass s t f) = W.S.B (max s t) := by
  let j := max s t; let C := clipBase W.lay.M (W.rowLo s t)
  have e : W.midWidth s t * (prodBase W.lay.K (j+1) * prodBase C (j+1)) = W.S.B j := by
    rw [←mul_assoc,show prodBase W.lay.K (j+1) = W.S.U j from rfl,midWidth,Nat.div_mul_cancel (W.mid_dvd h),
      ←W.prefixD s t,prodBase_mul_clipBase _ (W.rowLo_le s t)]; exact W.aligned.period _
  have eqmass : (∏ f ∈ range (j+1), W.rowMass s t f) =
      (prodBase W.lay.K (j+1):ℝ) * prodBase C (j+1) / densityInv W.S s t := by
    simp only [rowMass,prod_div_distrib,prod_mul_distrib,W.prod_rowDen (show s ≤ j from le_max_left ..),
      W.prod_rowDen (show t ≤ j from le_max_right ..),densityInv,prodBase,Nat.cast_prod,C]
  have hd : densityInv W.S s t ≠ 0 := (mul_pos (Nat.cast_pos.mpr (W.S.boost_pos _)) (Nat.cast_pos.mpr (W.S.boost_pos _))).ne'
  rw [eqmass]; calc
    _ = (W.midWidth s t:ℝ) * ((prodBase W.lay.K (j+1):ℝ)*prodBase C (j+1)) := by field_simp
    _ = _ := by exact_mod_cast e

/-- Multiplicative row factors, converted to multiplicative factors in the
normalized full cyclic count. Endpoint predicates are not required to agree. -/
theorem normalized_count_bounds {s t n : ℕ} (hst : Adj s t) (A B : ℕ → ℕ → ℕ → Prop) (L H : ℕ → ℝ)
    (hfree : ∀ f < W.rowLo s t, ∀ i < W.lay.K f, ∀ z < W.lay.M f, A f i z ∧ B f i z)
    (hL : ∀ f < max s t+1, 0 ≤ L f)
    (hrow : ∀ f < max s t+1, ∀ b ≤ 1, ∀ c ≤ 1,
      (W.clippedRow s t n f (A f) (B f) b c : ℝ) ∈ Set.Icc (W.rowMass s t f * L f) (W.rowMass s t f * H f)) :
    densityInv W.S s t * cyclicCount W.lay.K W.lay.M A B (max s t+1) n / W.S.B (max s t) ∈ Set.Icc
      ((1-1/(W.midWidth s t:ℝ)) * ∏ f ∈ range (max s t+1), L f)
      ((1+1/(W.midWidth s t:ℝ)) * ∏ f ∈ range (max s t+1), H f) := by
  let j := max s t; let l := W.rowLo s t
  have eK : prodBase W.lay.K (j+1) = W.S.U j := rfl
  have hdvd : prodBase W.lay.K (j+1) ∣ prodBase W.lay.M l := by rw [eK,W.prefixD]; exact W.mid_dvd hst
  obtain ⟨lb,ub⟩ := cyclicCount_bounds W.lay.K W.lay.M A B l (j+1) n _ _ (W.rowLo_le ..) W.lay.hK W.lay.hM hdvd
    hfree (fun f hf ↦ mul_nonneg (W.rowMass_nonneg ..) (hL f hf)) hrow
  have lift {x y : ℝ} (h : x ≤ y) := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left h (show 0 ≤ densityInv W.S s t from mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
    (Nat.cast_nonneg (W.S.B j) (α := ℝ))
  have hw : (W.midWidth s t:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (W.midWidth_pos hst).ne'
  have norm (q y : ℝ) : densityInv W.S s t * (((W.midWidth s t:ℝ)+q)*((∏ f ∈ range (j+1), W.rowMass s t f)*y))/W.S.B j =
      (1+q/(W.midWidth s t:ℝ))*y := by
    apply (div_eq_iff (Nat.cast_ne_zero.mpr (W.S.B_pos j).ne')).2
    rw [←W.rowMass_product hst]; field_simp [hw]; ring
  have em : prodBase W.lay.M l / prodBase W.lay.K (j+1) = W.midWidth s t := by rw [W.prefixD,eK]; rfl
  have lo := lift lb; have hi := lift ub
  simp only [em,prod_mul_distrib,sub_eq_add_neg,norm,neg_div] at lo hi
  exact ⟨by simpa only [sub_eq_add_neg] using lo,hi⟩

/-- Uniform finite bracket for the actual cyclic frozen gates. The exponent
is only the union span; there is no loss at the earlier tag positions. -/
theorem cyclicRaw_bounds {s t n : ℕ} {θ : ℝ} (hst : Adj s t) (h0 : 0 ≤ θ) (h1 : θ ≤ 1)
    (hrow : ∀ f, W.rowLo s t ≤ f → f ≤ max s t → W.flatTol f ≤ θ) :
    densityInv W.S s t * cyclicRaw W.lay s t n / W.S.B (max s t) ∈ Set.Icc
      ((1-1/(W.midWidth s t:ℝ))*(1-θ)^W.rowLen s t) ((1+1/(W.midWidth s t:ℝ))*(1+θ)^W.rowLen s t) := by
  have hl (f : ℕ) : 0 ≤ W.rowScale s t (1-θ) f := by unfold rowScale; split_ifs <;> linarith
  simpa only [cyclicRaw,W.prod_rowScale] using W.normalized_count_bounds (n := n) hst _ _ _ _
    (fun f hf i _ z _ ↦ W.gates_below hf i z) (fun f _ ↦ hl f)
    (fun f hf b hb c hc ↦ W.clipped_gates_bounds hb hc h0 (fun h ↦ hrow f h (by omega)))

/-- First-endpoint exceptional mass. Only factor `d` is restricted; its
cost is relative to a two-active row even if `t < s`. -/
theorem cyclicBadFirst_le {s t n d : ℕ} {θ : ℝ} (hst : Adj s t) (h0 : 0 ≤ θ) (_h1 : θ ≤ 1)
    (hrow : ∀ f, W.rowLo s t ≤ f → f ≤ max s t → W.flatTol f ≤ θ) (hs : W.Active s d) (ht : W.Active t d) :
    densityInv W.S s t * W.cyclicBadFirst s t n d / W.S.B (max s t) ≤
      (1+1/(W.midWidth s t:ℝ))*(1+θ)^W.rowLen s t * W.badTol d := by
  let hit (f : ℕ) : ℝ := if f=d then W.badTol d else 1
  have hd : W.rowLo s t ≤ d := (min_le_left ..).trans hs.1
  have hm : d ∈ range (max s t+1) := mem_range.mpr (hs.2.trans_le (Nat.succ_le_succ (le_max_left ..)))
  have eh : (∏ f ∈ range (max s t+1), hit f) = W.badTol d := by simp only [hit,prod_ite_eq',if_pos hm]
  apply le_trans (W.normalized_count_bounds (n := n) hst (W.badRow s n d) (gateRow W.lay t) (fun _ ↦ 0)
    (fun f ↦ W.rowScale s t (1+θ) f * hit f) (fun f hf i _ z _ ↦ by
      rw [W.badRow_miss _ _ (by omega : f ≠ d)]; exact W.gates_below hf i z)
    (fun _ _ ↦ le_rfl) (fun f hf b hb c hc ↦ ⟨by rw [mul_zero]; positivity,?_⟩)).2
  · simp only [prod_mul_distrib,W.prod_rowScale,eh,mul_assoc,le_refl]
  · by_cases h : f = d
    · subst f; apply (W.clipped_bad_le hs ht hb hc).trans
      apply mul_le_mul_of_nonneg_left _ (W.rowMass_nonneg ..)
      simp only [rowScale,if_neg (not_lt.mpr hd),hit,if_pos rfl]
      exact le_mul_of_one_le_left (W.badTol_nonneg _) (by linarith)
    · rw [W.badRow_miss _ _ h]; simp only [hit,if_neg h,mul_one]
      exact (W.clipped_gates_bounds hb hc h0 (fun h ↦ hrow f h (by omega))).2

/-- Reversing an ordered cyclic pair puts a test on the second endpoint
back in the exact form counted by `cyclicBadFirst_le`. -/
lemma cyclic_bad_right_eq (s t n d : ℕ) :
    cyclicCount W.lay.K W.lay.M (gateRow W.lay s) (W.badRow t n d) (max s t+1) n = W.cyclicBadFirst t s n d := by
  unfold cyclicBadFirst; rw [max_comm t s]; unfold cyclicCount
  apply card_equiv (Equiv.prodComm _ _); rintro ⟨x,y⟩
  change (x,y) ∈ _ ↔ (y,x) ∈ _
  rw [mem_cyclicSet,mem_cyclicSet,add_comm x.val y.val]
  exact and_congr Iff.rfl (forall_congr' fun _ ↦ forall_congr' fun _ ↦ and_comm)

end Erdos66.Assembly.Design
