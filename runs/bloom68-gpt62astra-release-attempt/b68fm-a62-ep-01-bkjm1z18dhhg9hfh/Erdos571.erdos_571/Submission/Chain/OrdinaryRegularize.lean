import Submission.Chain.OrdinaryMass

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Almost-regularization for any positive real excess. The number of blocks
is fixed by the exponent, **before** specifying the desired density gain. -/
namespace SC.Ordinary
open SimpleGraph Finset Filter
open scoped Classical
noncomputable section

lemma exists_block_scale {θ : ℝ} (hθ : 0 < θ) : ∃ t : ℕ, 2 ≤ t ∧ 16 ≤ (t:ℝ)^θ := by
  have h := (tendsto_rpow_atTop hθ).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  exact ((eventually_ge_atTop 2).and (h.eventually (eventually_ge_atTop 16))).exists

/-- If `4t` is the number of blocks, the shards consisting of one block and
the exceptional vertices have size at most `n/t`. Their total cost is at most
one quarter of the nominal mass, since `t^(1+θ) ≥ 16t`. -/
theorem regularize {V : Type*} [Fintype V] (G : SimpleGraph V) {θ : ℝ} (hθ : 0 < θ)
    {t : ℕ} (ht : 2 ≤ t) (htθ : 16 ≤ (t:ℝ)^θ) (B : ℕ)
    (h : ((4*t + 16*(B+1) : ℕ):ℝ) * (Fintype.card V:ℝ)^(1+θ) < mass G univ univ) :
    ∃ W : Finset V, W.Nonempty ∧ ∃ d : ℕ, ((B:ℝ)+1)*(W.card:ℝ)^θ < d ∧
      ∀ v ∈ W, d ≤ degIn G W v ∧ degIn G W v ≤ (64*t)*d := by
  classical
  let C : ℕ := 4*t + 16*(B+1)
  let α := 1+θ
  have hα : 0 < α := by dsimp [α]; linarith
  let viol := univ.filter (fun U : Finset V ↦ (C:ℝ)*(U.card:ℝ)^α < mass G U U)
  obtain ⟨U,hU,hmin⟩ := viol.exists_min_image Finset.card
    ⟨univ,mem_filter.mpr ⟨mem_univ _,by simpa [C,α] using h⟩⟩
  let n := U.card; let e := mass G U U
  have big : (C:ℝ)*(n:ℝ)^α < e := (mem_filter.mp hU).2
  have minimal (S : Finset V) (hs : S.card < n) : (mass G S S:ℝ) ≤ C*(S.card:ℝ)^α := by
    by_contra! hbad; exact hs.not_ge (hmin S (mem_filter.mpr ⟨mem_univ _,hbad⟩))
  have en : e ≤ n*n := mass_le_prod G U U
  have hn : 0 < n := by
    by_contra! hh; have h0 : n=0 := by omega
    rw [h0] at en; simp only [Nat.zero_mul, Nat.le_zero] at en
    rw [en,Nat.cast_zero] at big; exact (not_lt_of_ge (by positivity : (0:ℝ) ≤ (C:ℝ)*(n:ℝ)^α)) big
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hp1 := Real.one_le_rpow hn1 hθ.le
  have hpow : (n:ℝ)^α = n*(n:ℝ)^θ := by dsimp only [α]; rw [Real.rpow_add hnR,Real.rpow_one]
  have hnC : C < n := by
    have he : (e:ℝ) ≤ (n:ℝ)*n := by exact_mod_cast en
    have hh : (C:ℝ)*n ≤ (C:ℝ)*(n:ℝ)^α := by rw [hpow]; gcongr; exact le_mul_of_one_le_right hnR.le hp1
    exact_mod_cast lt_of_mul_lt_mul_right (hh.trans_lt (big.trans_le he)) hnR.le
  have hn4 : 4*t ≤ n := by dsimp [C] at hnC; omega
  have he0 : 0<e := by exact_mod_cast (lt_of_le_of_lt (by positivity) big : (0:ℝ)<e)
  let H := U.filter fun v ↦ (4*t)*e < n*degIn G U v
  have hHU : H ⊆ U := filter_subset ..
  have hH : H.card*(4*t) ≤ n := by
    have hs := sum_le_sum (fun v (hv : v∈H) ↦ (mem_filter.mp hv).2.le)
    simp only [sum_const,smul_eq_mul,← mul_sum] at hs
    apply Nat.le_of_mul_le_mul_right (c := e) _ he0
    rw [mul_assoc]; exact hs.trans (Nat.mul_le_mul_left n (mass_mono G hHU Subset.rfl))
  obtain ⟨f,hf⟩ := blocks U (k := 4*t) (by omega)
  let shard (i : Fin (4*t)) := H ∪ fib U f i
  have small (i) : (shard i).card*t ≤ n := by
    have hs := (card_union_le H (fib U f i)).trans (Nat.add_le_add_left (hf i) _)
    change (shard i).card ≤ H.card + (n/(4*t)+1) at hs
    have hh := Nat.mul_le_mul_right (4*t) hs
    have hd := Nat.div_mul_le_self n (4*t)
    simp only [Nat.add_mul, Nat.one_mul] at hh
    nlinarith only [hh,hH,hd,hn4]
  have htR : (0:ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have htα : 16*(t:ℝ) ≤ (t:ℝ)^α := by
    dsimp only [α]; rw [Real.rpow_add htR, Real.rpow_one, mul_comm 16]; gcongr
  have bound (i) : (16*(t:ℝ))*(mass G (shard i) (shard i):ℝ) ≤ C*(n:ℝ)^α := by
    have hs := small i
    have hs' : (shard i).card < n := by nlinarith only [hs,hn,Nat.mul_le_mul_left (shard i).card ht]
    have hr : (t:ℝ)*(shard i).card ≤ n := by rw [mul_comm]; exact_mod_cast hs
    calc _ ≤ (t:ℝ)^α * ((C:ℝ)*((shard i).card:ℝ)^α) := by gcongr; exact minimal _ hs'
         _ = (C:ℝ) * ((t:ℝ)*(shard i).card)^α := by rw [Real.mul_rpow htR.le (by positivity)]; ring
         _ ≤ _ := by gcongr
  have cost : 4*(mass G H U:ℝ) ≤ C*(n:ℝ)^α := by
    have hb : (mass G H U:ℝ) ≤ ∑ i, (mass G (shard i) (shard i):ℝ) := by exact_mod_cast mass_blocks G U H f
    have hs := sum_le_sum (s := univ) (fun i _ ↦ bound i)
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum] at hs
    push_cast at hs
    apply le_of_mul_le_mul_left (a := 4*(t:ℝ)) _ (by positivity)
    nlinarith only [hs,mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 16*(t:ℝ))]
  let L := U\H
  have half : e < 2*mass G L L := by
    have cut : (e:ℝ) ≤ mass G L L+2*(mass G H U:ℝ) := by exact_mod_cast mass_cut G hHU
    exact_mod_cast (show (e:ℝ)<2*(mass G L L:ℝ) by linarith only [cut,cost,big])
  let d := e/(8*n)
  have low : d*(8*n) ≤ e := Nat.div_mul_le_self ..
  have high : e < (8*n)*(d+1) := Nat.lt_mul_div_succ e (by omega)
  have hnscale : ((B:ℝ)+1)*(n:ℝ)^θ < d := by
    have hi : (e:ℝ) < (8*(n:ℝ))*(d+1) := by exact_mod_cast high
    have hconst : 16*((B:ℝ)+1) ≤ C := by dsimp [C]; push_cast; linarith [t.cast_nonneg (α := ℝ)]
    have hb := (mul_le_mul_of_nonneg_right hconst (Real.rpow_nonneg n.cast_nonneg α)).trans_lt (big.trans hi)
    rw [hpow] at hb
    have step : 2*(((B:ℝ)+1)*(n:ℝ)^θ) < d+1 := by
      apply lt_of_mul_lt_mul_left (a := 8*(n:ℝ)) _ (by positivity); linarith only [hb]
    have h1 : 1 ≤ ((B:ℝ)+1)*(n:ℝ)^θ := one_le_mul_of_one_le_of_one_le (by linarith [B.cast_nonneg (α := ℝ)]) hp1
    linarith
  have hd : 0 < d := by exact_mod_cast (lt_of_le_of_lt (by positivity) hnscale : (0:ℝ)<d)
  have high' : e ≤ 16*n*d := high.le.trans (by nlinarith only [Nat.mul_le_mul_left (8*n) (show d+1 ≤ 2*d by omega)])
  have hnL : L.card ≤ n := card_le_card sdiff_subset
  have hcore : 2*d*L.card < mass G L L := by nlinarith only [half,low,Nat.mul_le_mul_left (2*d) hnL]
  obtain ⟨W,hW,ne,hminW⟩ := core G L hcore
  have hWn := (card_le_card hW).trans hnL
  refine ⟨W,ne,d,lt_of_le_of_lt ?_ hnscale,fun v hv ↦ ⟨hminW v hv,?_⟩⟩
  · gcongr
  · obtain ⟨hvU,hvH⟩ := mem_sdiff.mp (hW hv)
    have max_ : n*degIn G U v ≤ (4*t)*e := le_of_not_gt fun hh ↦ hvH (mem_filter.mpr ⟨hvU,hh⟩)
    refine (degIn_mono G (hW.trans sdiff_subset) v).trans ?_
    apply Nat.le_of_mul_le_mul_left (c := n) _ hn
    nlinarith only [max_,Nat.mul_le_mul_left (4*t) high']

end
end SC.Ordinary
