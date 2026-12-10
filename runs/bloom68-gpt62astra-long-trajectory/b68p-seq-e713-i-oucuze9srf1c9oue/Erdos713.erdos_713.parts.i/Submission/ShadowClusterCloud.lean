import Submission.ShadowClusterGood

/-! A near-full pool of labels within small edit distance of a good block,
obtained by averaging over just **one ordered pair** of that block. -/
namespace Shadow713.Trace.Cluster
open Finset Function LinearRemoval
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {P B : Type*} [Fintype P] [Fintype B] (T : Trace P B)

private def rare (k : ℝ) (b : B) (a : P × P) := (T.block b).filter fun z ↦
  a.1 ≠ z ∧ a.2 ≠ z ∧ (T.mult {a.1,a.2,z} : ℝ) < (1-tiny)*k

private theorem rare_sum (k : ℝ) (b : B) :
    ∑ a ∈ (T.block b).offDiag, ((rare T k b a).card : ℝ) ≤ (T.thinAt k tiny b).card := by
  let f (w : (a : P × P) × P) : Fin 3 → P := ![w.1.1,w.1.2,w.2]
  have hn := card_le_card_of_injOn (s := (T.block b).offDiag.sigma (rare T k b))
    (t := T.thinAt k tiny b) f (by
      rintro ⟨⟨x,y⟩,z⟩ hw; obtain ⟨ha,hz⟩ := mem_sigma.mp hw
      obtain ⟨hx,hy,hxy⟩ := mem_offDiag.mp ha; obtain ⟨hz,hxz,hyz,ht⟩ := mem_filter.mp hz
      refine mem_filter.mpr ⟨mem_univ _,?_,?_,?_⟩
      · intro i j he; fin_cases i <;> fin_cases j <;> simp_all [f,eq_comm]
      · intro i; fin_cases i <;> assumption
      · rw [tripleSet_eq]; exact ht) (by
      rintro ⟨⟨x,y⟩,z⟩ _ ⟨⟨x',y'⟩,z'⟩ _ h
      have h1 : x = x' := congr_fun h 0; have h2 : y = y' := congr_fun h 1; have h3 : z = z' := congr_fun h 2
      subst_vars; rfl)
  rw [card_sigma] at hn; exact_mod_cast hn

structure Cloud (k : ℝ) (b : B) (U : Finset B) : Prop where
  member : b ∈ U
  near : ∀ c ∈ U, (((T.block b) \ T.block c).card : ℝ) ≤ eps*k
  lo : (1-eps)*k ≤ U.card
  hi : (U.card : ℝ) ≤ (1+tiny)*k

variable {T} in
theorem good_cloud {k : ℝ} (hk : Large k) (h : T.AtScale k tiny) {b : B} (hb : b ∈ good T k) :
    ∃ U, Cloud T k b U := by
  obtain ⟨hs,ht⟩ := (mem_filter.mp hb).2
  have kp := large_pos hk; have ep := eps_pos
  have hd := offDiag_lower _ hk (by norm_num [eps]) hs (block_two hk h b) (b := 1/2) (by norm_num [eps])
  have hn : (T.block b).offDiag.Nonempty := card_pos.mp (by exact_mod_cast (lt_of_lt_of_le (by positivity) hd : (0:ℝ) < _))
  have hav : ∑ a ∈ (T.block b).offDiag, ((rare T k b a).card : ℝ) ≤ ∑ _a ∈ (T.block b).offDiag, eps^3*k := by
    calc _ ≤ eps^4*k^3 := (rare_sum T k b).trans ht
         _ ≤ ((1/2)*eps^3)*k^3 := mul_le_mul_of_nonneg_right (by norm_num [eps]) (pow_nonneg kp.le 3)
         _ = (1/2*k^2)*(eps^3*k) := by ring
         _ ≤ _ := by rw [sum_const,nsmul_eq_mul]; gcongr
  obtain ⟨⟨x,y⟩,ha,hrare⟩ := exists_le_of_sum_le hn hav
  obtain ⟨hx,hy,hxy⟩ := mem_offDiag.mp ha
  let D := T.pool {x,y}; let R := rare T k b (x,y)
  have hcap : (D.card : ℝ) ≤ (1+tiny)*k := h.pair_cap x y hxy
  have htwo : (D.card : ℝ) ≤ 2*k := hcap.trans (mul_le_mul_of_nonneg_right (by norm_num [tiny,eps]) kp.le)
  have hr' : (R.card : ℝ) ≤ eps^3*k := hrare
  have hex : ∃ z ∈ T.block b, x ≠ z ∧ y ≠ z ∧ z ∉ R := by
    by_contra! hh
    have hsub : T.block b ⊆ R ∪ {x,y} := by
      intro z hz; by_cases h₁ : x=z <;> by_cases h₂ : y=z <;> simp_all
    have hc : (T.block b).card ≤ R.card + 2 := (card_le_card hsub).trans ((card_union_le ..).trans (Nat.add_le_add_left (card_le_two ..) _))
    have hc' : ((T.block b).card : ℝ) ≤ R.card + 2 := by exact_mod_cast hc
    have hs' := mul_lt_mul_of_pos_right (show eps^3+2*eps < 1-eps by norm_num [eps]) kp
    linarith only [one_le_eps hk,hc',hs,hr',hs']
  obtain ⟨z,hz,hxz,hyz,hrz⟩ := hex
  have full (z) (hz : z ∈ T.block b) (hxz : x ≠ z) (hyz : y ≠ z) (hrz : z ∉ R) :
      (1-tiny)*k ≤ (T.mult {x,y,z} : ℝ) := le_of_not_gt fun lt ↦ hrz (mem_filter.mpr ⟨hz,hxz,hyz,lt⟩)
  have dlo : (1-tiny)*k ≤ D.card := (full z hz hxz hyz hrz).trans (Nat.cast_le.mpr (card_le_card (Repeat.pool_anti T (show ({x,y} : Finset P) ⊆ {x,y,z} by simp))))
  have hm (z) (hz : z ∈ T.block b) : ((D.filter fun c ↦ z ∉ T.block c).card : ℝ) ≤
      (if z ∈ R then 2*k else 0) + 2*tiny*k := by
    by_cases hrz : z ∈ R
    · rw [if_pos hrz]; exact le_trans ((Nat.cast_le.mpr (card_filter_le ..)).trans htwo) (le_add_of_nonneg_right (by have := tiny_pos; positivity))
    rw [if_neg hrz,zero_add]
    by_cases h₁ : x = z ∨ y = z
    · have he : D.filter (fun c ↦ z ∉ T.block c) = ∅ := eq_empty_iff_forall_notMem.mpr fun c hc ↦ by
        obtain ⟨hc,hm⟩ := mem_filter.mp hc; exact hm (Repeat.mem_pool.mp hc (by rcases h₁ with rfl|rfl <;> simp))
      rw [he,card_empty,Nat.cast_zero]; have := tiny_pos; positivity
    · exact Repeat.misses_le T h hxy (Subset.rfl : D ⊆ T.pool {x,y}) (full z hz (fun he ↦ h₁ (.inl he)) (fun he ↦ h₁ (.inr he)) hrz)
  have cost : ∑ c ∈ D, (((T.block b) \ T.block c).card : ℝ) ≤ 4*eps^3*k^2 := by
    have he (c : B) : T.block b \ T.block c = (T.block b).filter fun z ↦ z ∉ T.block c := by ext; simp
    simp_rw [he]
    calc _ = ∑ z ∈ T.block b, ((D.filter fun c ↦ z ∉ T.block c).card : ℝ) := by
           simpa only [card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero] using
             (sum_comm (s := D) (t := T.block b) (f := fun c z ↦ if z ∉ T.block c then (1:ℝ) else 0))
         _ ≤ _ := ?_
    calc _ ≤ _ := sum_le_sum hm
         _ = (R.card : ℝ)*(2*k) + ((T.block b).card : ℝ)*(2*tiny*k) := by
           rw [sum_add_distrib,sum_ite_mem]; simp only [sum_const,nsmul_eq_mul,inter_eq_right.mpr (show R ⊆ T.block b from filter_subset ..)]
         _ ≤ (eps^3*k)*(2*k) + (2*k)*(2*tiny*k) := by have := tiny_pos; gcongr; exact block_two hk h b
         _ = (2*eps^3+4*tiny)*k^2 := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num [tiny,eps]) (sq_nonneg k)
  let U := D.filter fun c ↦ (((T.block b) \ T.block c).card : ℝ) ≤ eps*k
  have eU : D \ U = D.filter fun c ↦ eps*k < (((T.block b) \ T.block c).card : ℝ) := by ext; simp [U]; tauto
  have loss : (((D \ U).card : ℝ)) ≤ 4*eps^2*k := by
    apply le_of_mul_le_mul_right (a := eps*k) _ (by positivity)
    rw [eU]; exact ((filter_markov D _ _ (fun c _ ↦ Nat.cast_nonneg _)).trans cost).trans_eq (by ring)
  have hl' := mul_le_mul_of_nonneg_right (show 4*eps^2+tiny ≤ eps by norm_num [tiny,eps]) kp.le
  have hbD : b ∈ D := Repeat.mem_pool.mpr (insert_subset hx (singleton_subset_iff.mpr hy))
  have hbU : b ∈ U := mem_filter.mpr ⟨hbD,by simpa using mul_nonneg ep.le kp.le⟩
  refine ⟨U,⟨hbU,fun c hc ↦ (mem_filter.mp hc).2,?_,(Nat.cast_le.mpr (card_filter_le ..)).trans hcap⟩⟩
  have := card_loss D U; linarith only [this,loss,dlo,hl']

end
end Shadow713.Trace.Cluster
