import Submission.E66DeckPriceFinite
import Submission.E66NativeRates

/-! Uniform numerical price of every represented target chart. The thresholds
are independent of the policy, so in particular one can use the installed
policy without changing any bound on the root tables, flags or wrappers. -/
set_option autoImplicit false
noncomputable section
namespace E66DeckPrice
open E66Cohort E66Layout E66ProfilePhysical E66NativeMean E66Time Finset Filter
open scoped Classical
variable (F : DefaultFactory)

private theorem era_range : ∀ᶠ k : ℕ in atTop, ∀ (z : Policy) s, s ∈ eras (F.physical z) k →
    firstRound F k ≤ F.schedule.roundOf s ∧ F.schedule.roundOf s ≤ firstRound F k+1 ∧
      2*(F.schedule.layout s).half ≤ k := by
  filter_upwards [F.near_dyads ({} : Policy)] with k hk z s hs
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hs
  obtain ⟨hx₀,hx₁⟩ := mem_Ico.mp hx
  obtain ⟨era,fit⟩ := hk x hx₀ hx₁
  have mono : Monotone F.schedule.roundOf := fun i j h => by rw [F.round_eq,F.round_eq]; exact round_mono _ h
  have Q : (F.schedule.layout (F.time.era x)).period ≤ nearStart k :=
    (Nat.le_mul_of_pos_left _ (pow_pos (by decide : 0<2) _)).trans fit
  refine ⟨mono (F.time.era_mono hx₀),?_,((Nat.pow_le_pow_iff_right (by decide : 1<2)).mp Q).trans (Nat.sub_le k _)⟩
  rcases era with h|h
  · exact (mono h.le).trans (Nat.le_succ _)
  · exact (mono h.le).trans (F.round_next _)

/-- Concrete power envelope at the actual dyadic label: the polynomial term
prices the tag, all wrappers, flags and the fixed part of the glyph alphabet.
Only the color part uses the `+ k`, by the exact sum of stable widths. -/
theorem actual_price : ∀ᶠ k : ℕ in atTop, ∀ (z : Policy) (st : ℕ×ℕ), st∈pairs (F.physical z) k →
    ∀ m ≤ 2^(gain F k), let A := chart F z st.1 st.2
      (residual A F)^m ≤ 2^(512*m*(firstRound F k+1)^2+k) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp F.eventually_fit
  filter_upwards [era_range F,(firstRound_atTop F).eventually_ge_atTop N,
    ((tendsto_add_atTop_nat 1).comp (firstRound_atTop F)).eventually F.tag_count_le,
    (prec_atTop F).eventually_ge_atTop 32] with k hr hN' htag h32 z st hp m hm
  let A := chart F z st.1 st.2
  let r := firstRound F k
  let S := prec F k
  obtain ⟨ls,us,bs⟩ := hr z st.1 (mem_product.mp hp).1
  obtain ⟨_,ut,bt⟩ := hr z st.2 (mem_product.mp hp).2
  have cap : 2^(F.tag (r+1+1)) ≤ r+1 := htag
  have tagle : A.tagBits ≤ F.tag (r+1) := by
    change max (2^F.tag (F.schedule.roundOf st.1)).log2 (2^F.tag (F.schedule.roundOf st.2)).log2 ≤ _
    simpa only [Nat.log2_two_pow] using (show max (F.tag (F.schedule.roundOf st.1)) (F.tag (F.schedule.roundOf st.2)) ≤ _ from max_le (F.tag.mono us) (F.tag.mono ut))
  have hM : A.M ≤ r+1 := (Nat.pow_le_pow_right (by decide : 0<2) (tagle.trans (F.tag.mono (Nat.le_succ _)))).trans cap
  have wide : A.M ≤ 2^(S+1) := Nat.pow_le_pow_right (by decide) (tagle.trans (F.tag.within (a:=r) (by omega)))
  have dims (i : ℕ) (hi : F.schedule.roundOf i ≤ r+1) : (F.schedule.layout i).links.card ≤ r+1 :=
    (F.schedule.layout_card i).2.trans ((Nat.pow_le_pow_right (by decide : 0<2)
      ((F.shape.le_round _).trans (F.tag.mono (Nat.add_le_add_right hi 1)))).trans cap)
  have fits {b : ℕ} (h : F.Seen (F.schedule.roundOf st.1) b) : (F.cohort b).cost ≤ r+1 ∧ (F.cohort b).need ≤ 2^b := by
    obtain ⟨paid,fit⟩ := hN _ (hN'.trans ls) _ h
    exact ⟨paid.trans ((F.birth_spec h).2.trans us),fit⟩
  have wraps (u : A.slots) : A.P.guard u.val.bits * (native A.P.toNative u.val).cap ≤ 2*(r+1) := by
    have seen : F.Seen (F.schedule.roundOf st.1) u.val.bits := by
      obtain ⟨⟨e,w⟩,_,hu⟩ := mem_image.mp u.property
      rw [←hu]; cases w <;> exact F.seen_link (A.stable_left e.property)
    exact (wrapper_price F u.val (fits seen).2).trans (Nat.mul_le_mul_left 2 (fits seen).1)
  have colors (e : A.stable) : (F.colors e.val.bits)^(64*A.M*m) ≤ 2^(2*e.val.bits) := by
    let b := e.val.bits
    have seen : F.Seen (F.schedule.roundOf st.1) b := F.seen_link (A.stable_left e.property)
    have birth : S ≤ F.birthTag b+1 := (F.tag.mono ls).trans (F.lookahead seen (Nat.le_succ _))
    have hE : 64*A.M*m ≤ 2^(F.birthTag b+F.birthTag b/2) := calc
      _ ≤ 2^6*2^(S+1)*2^(gain F k) := Nat.mul_le_mul (Nat.mul_le_mul_left _ wide) hm
      _ = 2^(6+(S+1)+gain F k) := by simp only [pow_add]
      _ ≤ _ := by
        apply Nat.pow_le_pow_right (by decide); change 6+(S+1)+(S-32)/64 ≤ _
        change 32 ≤ S at h32; omega
    have hrep : F.guard b * F.prime b * (F.spec b).H ≤ 2^b := ((F.cohort b).gap.repeat_bounds (F.spec b).h_pos (F.spec b).H_pos (fits seen).2).1
    have prime : F.prime b ≤ 2^b := ((Nat.le_mul_of_pos_left _ (F.spec b).h_pos).trans
      (Nat.le_mul_of_pos_right _ (F.spec b).H_pos)).trans hrep
    calc (F.colors b)^(64*A.M*m) ≤ (F.colors b)^(({}:Requests).exponent (F.birthTag b)) :=
            Nat.pow_le_pow_right ((Nat.zero_le _).trans_lt (F.color_lt e.val 0 0)) hE
         _ ≤ (F.prime b)^2 := F.colors_pow b
         _ ≤ (2^b)^2 := Nat.pow_le_pow_left prime _
         _ = 2^(2*b) := by rw [←pow_mul,Nat.mul_comm b 2]
  have reg : (A.P.layout A.l).Regular := F.schedule.layout_regular _
  have top : A.topBits ≤ k := max_le bs bt
  have ex := A.raw_exact reg
  exact (finite_price A F reg hM (dims _ us) (dims _ ut) wraps colors).trans
    (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left (show 2*bitsum A.stable ≤ k by omega) _))

/-- All terms not explicitly priced by the macro and raw bounds have natural
logarithm `o(k)`, uniformly over the represented pair and the whole policy. -/
theorem residual_small (ε : ℝ) (hε : 0<ε) : ∀ᶠ k : ℕ in atTop, ∀ (z : Policy) (st : ℕ×ℕ),
    st∈pairs (F.physical z) k → (residual (chart F z st.1 st.2) F : ℝ) ≤ Real.exp (ε*k) := by
  obtain ⟨m,hm⟩ := exists_nat_ge (2/ε)
  have hmε := (div_le_iff₀ hε).mp hm
  have hm₀ : m≠0 := by rintro rfl; norm_num at hmε
  have poly : PolyBound (fun n : ℕ => 512*m*(n+1)^2) := ⟨512*m,2,fun _ => le_rfl⟩
  have grow := (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1<(2:ℕ))).comp (gain_atTop F)
  filter_upwards [actual_price F,era_range F,(firstRound_atTop F).eventually (poly.eventually_lt_pow_div (by decide : 0<1)),
    grow.eventually_ge_atTop m] with k hp hs hpoly hgain z st hst
  let A := chart F z st.1 st.2
  let r := firstRound F k
  obtain ⟨hlo,_,hbits⟩ := hs z st.1 (mem_product.mp hst).1
  have hr : 2^r ≤ k := ((Nat.pow_le_pow_right (by decide : 0<2) hlo).trans (F.schedule.layout_half_bounds st.1).1).trans (by omega)
  have hpoly' : 512*m*(firstRound F k+1)^2 ≤ k := (by simpa only [Nat.div_one] using hpoly.le : 512*m*(r+1)^2 ≤ 2^r) |>.trans hr
  have hnat : (residual A F)^m ≤ 2^(2*k) := (hp z st hst m hgain).trans (Nat.pow_le_pow_right (by decide) (by omega))
  apply le_of_pow_le_pow_left₀ hm₀ (by positivity)
  calc
    (residual A F : ℝ)^m ≤ (2:ℝ)^(2*k) := by exact_mod_cast hnat
    _ ≤ (Real.exp 1)^(2*k) := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le _
    _ ≤ (Real.exp (ε*k))^m := by
      rw [←Real.exp_nat_mul,←Real.exp_nat_mul,Real.exp_le_exp]; push_cast; rw [mul_one,←mul_assoc]; gcongr

/-- Direct bound on the actual finite chart cost, for *any* policy. Instantiate
`z` by `installed F z₀ mon span` to leave exactly the two externally priced
terms: the left macro count and the literal raw-sector cardinality. -/
theorem chart_cost (ε : ℝ) (hε : 0<ε) : ∀ᶠ k : ℕ in atTop, ∀ (z : Policy) (st : ℕ×ℕ),
    st∈pairs (F.physical z) k → let A := chart F z st.1 st.2
      (A.cost F (2^(k+1)) : ℝ) ≤ ((2^(k+1)/((F.physical z).layout st.1).period+1 : ℕ):ℝ)^2 *
        (2:ℝ)^A.raw.card * Real.exp (ε*k) := by
  filter_upwards [residual_small F ε hε] with k hk z st hst
  let A := chart F z st.1 st.2
  let L : ℕ := 2^(k+1)
  let Q := ((F.physical z).layout st.1).period
  have qtop : Q ≤ 2^A.topBits := Nat.pow_le_pow_right (by decide) (show A.lg A.l ≤ A.topBits from le_max_left ..)
  have hq : L/2^A.topBits+1 ≤ L/Q+1 := Nat.add_le_add_right (Nat.div_le_div_left qtop (Layout.period_pos _)) 1
  have hres := hk z st hst
  calc
    (A.cost F L:ℝ) = ((L/Q+1:ℕ):ℝ)*((L/2^A.topBits+1:ℕ):ℝ)*(2:ℝ)^A.raw.card*(residual A F:ℝ) := by
      exact_mod_cast cost_split A F L
    _ ≤ ((L/Q+1:ℕ):ℝ)*((L/Q+1:ℕ):ℝ)*(2:ℝ)^A.raw.card*Real.exp (ε*k) := by gcongr
    _ = _ := by rw [sq]

end E66DeckPrice
