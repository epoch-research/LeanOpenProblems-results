import Submission.E66DeckClockEras

/-! # Price of the two macro indices and the installed raw sector

This estimate concerns exactly the factors left out of the residual chart
price. It needs only the size of the monitor set and the physical top slab;
it assumes nothing about monitor locations, disjointness or slot alignment. -/
set_option autoImplicit false
noncomputable section
namespace E66DeckClock
open E66Cohort E66Layout E66ProfilePhysical E66Time Filter Finset
variable {req : Requests} (F : Factory req) (z : Policy) (mon : ℕ → Finset Link) (span : ℕ → ℕ)

private theorem macro_le (j b : ℕ) : 2^j/2^b+1 ≤ 2^(j+1-b) := by
  by_cases h : b ≤ j
  · rw [Nat.pow_div h Nat.two_pos,show j+1-b = (j-b)+1 by omega,pow_succ]
    have := Nat.one_le_two_pow (n := j-b); omega
  · rw [Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : j < b))]
    exact Nat.one_le_two_pow

/-- Binary form with an arbitrary integer saving in the exponent. The square
prices two inclusive quotient ranges, both at the literal left period. -/
theorem installed_macro_raw_binary (hmon : ∀ v, (mon v).card ≤ 32)
    (hspan : ∀ v, span v ≤ 128*F.width (F.schedule.roundOf v)) (m : ℕ) (hm : 0 < m) :
    ∀ᶠ k : ℕ in atTop, ∀ st ∈ pairs (F.physical (installed F z mon span)) k,
      (2^(k+1)/((F.physical (installed F z mon span)).layout st.1).period+1)^2 *
        2^(chart F (installed F z mon span) st.1 st.2).raw.card ≤ 2^(k/m) := by
  -- With allowance u the squared macro costs 14u bits and the raw sector
  -- costs at most 2*(74*2 + 435*(256+4))*u = 226496u bits.
  filter_upwards [era_allowance F (226510*m) (Nat.mul_pos (by decide) hm)] with k hk st hst
  let z' := installed F z mon span
  let P := F.physical z'
  let A := chart F z' st.1 st.2
  let u := k/(226510*m)
  obtain ⟨sl,tl⟩ := mem_product.mp hst
  obtain ⟨sn,sg,sw,sb⟩ := hk z' st.1 sl
  obtain ⟨tn,_,tw,tb⟩ := hk z' st.2 tl
  have tag : A.tagBits ≤ u := by
    change max (2^F.tag (F.schedule.roundOf st.1)).log2 (2^F.tag (F.schedule.roundOf st.2)).log2 ≤ _
    simpa only [Nat.log2_two_pow] using (max_le sb tb)
  let W := max (widthAt F st.1) (widthAt F st.2)
  have hw : W ≤ 2*u := max_le sw tw
  have slab (i : ℕ) (hi : widthAt F i ≤ 2*u) : span i ≤ 256*u := by
    have hi' : F.width (F.schedule.roundOf i) ≤ 2*u := (le_max_left ..).trans hi
    exact (hspan i).trans ((Nat.mul_le_mul_left 128 hi').trans (by omega))
  let V := max A.tagBits (max W (max (span st.1) (span st.2)))
  have hv : V ≤ 256*u := max_le (by omega) (max_le (by omega) (max_le (slab _ sw) (slab _ tw)))
  have hr := installed_raw F z mon span (s := st.1) (t := st.2) (by omega) (by omega) hmon
  change A.raw.card ≤ 2*((2+2*(32+4))*W + (2*(6*(32+4)+1)+1)*(V+2*W)) at hr
  have raw : A.raw.card ≤ 226496*u := by omega
  have macroCount : 2^(k+1)/(P.layout st.1).period+1 ≤ 2^(7*u) :=
    (macro_le (k+1) (2*(F.schedule.layout st.1).half)).trans (Nat.pow_le_pow_right Nat.two_pos sg)
  have paid : 226510*u ≤ k/m := (Nat.le_div_iff_mul_le hm).mpr (by
    simpa only [u,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using Nat.div_mul_le_self k (226510*m))
  calc
    _ ≤ ((2:ℕ)^(7*u))^2 * 2^(226496*u) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left macroCount 2) (Nat.pow_le_pow_right Nat.two_pos raw)
    _ = 2^(226510*u) := by rw [← pow_mul,← pow_add]; congr 1; omega
    _ ≤ 2^(k/m) := Nat.pow_le_pow_right Nat.two_pos paid

/-- Direct real-exponential bound on the macro/raw factor for every actual
pair. For the physical f133 span the `hspan` premise is equality by definition. -/
theorem installed_macro_raw (hmon : ∀ v, (mon v).card ≤ 32)
    (hspan : ∀ v, span v ≤ 128*F.width (F.schedule.roundOf v)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ st ∈ pairs (F.physical (installed F z mon span)) k,
      ((2^(k+1)/((F.physical (installed F z mon span)).layout st.1).period+1 : ℕ):ℝ)^2 *
        (2:ℝ)^(chart F (installed F z mon span) st.1 st.2).raw.card ≤ Real.exp (ε*k) := by
  obtain ⟨m,hm⟩ := exists_nat_ge (1/ε)
  have hmε := (div_le_iff₀ hε).mp hm
  have hmpos : 0 < m := by by_contra! hn; have := Nat.eq_zero_of_le_zero hn; subst m; norm_num at hmε
  filter_upwards [installed_macro_raw_binary F z mon span hmon hspan m hmpos] with k hk st hst
  calc
    _ ≤ (2:ℝ)^(k/m) := by exact_mod_cast hk st hst
    _ ≤ (Real.exp 1)^(k/m) := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le _
    _ ≤ Real.exp (ε*k) := by
      rw [← Real.exp_nat_mul,mul_one,Real.exp_le_exp]
      calc
        ((k/m:ℕ):ℝ) = 1*((k/m:ℕ):ℝ) := (one_mul _).symm
        _ ≤ ((m:ℝ)*ε)*((k/m:ℕ):ℝ) := mul_le_mul_of_nonneg_right hmε (Nat.cast_nonneg _)
        _ = ε*((k/m*m:ℕ):ℝ) := by push_cast; ring
        _ ≤ ε*k := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.div_mul_le_self k m)) hε.le

end E66DeckClock
