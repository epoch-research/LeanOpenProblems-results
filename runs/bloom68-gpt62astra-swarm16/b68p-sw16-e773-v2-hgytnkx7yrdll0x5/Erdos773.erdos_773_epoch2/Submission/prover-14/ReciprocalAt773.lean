import Submission.CubeSelect773
import Submission.RecipPin773
import Submission.RecipStrip773
import Submission.RecipVariation773
import Submission.RowRays773

/-! # Quantitative two-scale reciprocal theorem

The small cubes furnish a single interpolation pin and a single stripped
numerator on an entire positive-density fiber. Two large cubes of the same
color in that fiber then remove the numerator, keeping the `ε/M²` accuracy.
-/

namespace Erdos773.Reciprocal

open Finset CubeSelect

/-! ## Power accounting (all exponents are absolute constants) -/

private theorem widen {K a p q : ℕ} (hK : 2 ≤ K) (ha : a ≤ K^p) (hpq : p ≤ q) :
    a ≤ K^q := ha.trans (Nat.pow_le_pow_right (by omega) hpq)

private theorem cnst {K a p : ℕ} (hK : 2 ≤ K) (ha : a ≤ 2^p) : a ≤ K^p :=
  ha.trans (Nat.pow_le_pow_left hK p)

private theorem times {K a b p q : ℕ} (ha : a ≤ K^p) (hb : b ≤ K^q) :
    a*b ≤ K^(p+q) := (Nat.mul_le_mul ha hb).trans_eq (pow_add K p q).symm

private theorem raised {K a p : ℕ} (ha : a ≤ K^p) (n : ℕ) : a^n ≤ K^(p*n) :=
  (Nat.pow_le_pow_left ha n).trans_eq (pow_mul K p n).symm

private theorem plus {K a b p q : ℕ} (hK : 2 ≤ K) (ha : a ≤ K^p) (hb : b ≤ K^q) :
    a+b ≤ K^(max p q + 1) := calc
  a+b ≤ K^(max p q) + K^(max p q) :=
    Nat.add_le_add (widen hK ha (le_max_left ..)) (widen hK hb (le_max_right ..))
  _ = K^(max p q) * 2 := by omega
  _ ≤ K^(max p q) * K := Nat.mul_le_mul_left _ hK
  _ = _ := (pow_succ _ _).symm

private theorem pin_costs {K : ℕ} (hK : 2 ≤ K) :
    RecipPin.pinDenBound (K^57) (K^27) ≤ K^20000 ∧
    RecipPin.pinLoss (K^57) (K^27) ≤ K^20000 := by
  have one : 1 ≤ K^0 := by simp
  have two : 2 ≤ K^1 := by simpa using hK
  have D := plus hK (le_rfl : K^57 ≤ K^57) one
  have B := le_rfl (a := K^27)
  have B₁ := plus hK B one
  have B₂ := plus hK B two
  have amp := plus hK (plus hK (raised B₁ 16) (raised B 14))
    (times (cnst hK (by decide : 8 ≤ 2^3)) (raised B₁ 14))
  have ext := times (times (times (cnst hK (by decide : 136 ≤ 2^8)) (raised D 272))
    (cnst hK (le_rfl : 2^16 ≤ 2^16))) (raised B₂ 14)
  exact ⟨widen hK (times (times (raised D 272) (raised B 14)) (raised B₁ 16)) (by decide),
    widen hK (times amp ext) (by decide)⟩

/-- Cost of clearing the rational strip. The only two powers of the scale
used here are `16` from clearing denominators and `30` from interpolation. -/
private theorem strip_small {K M d₀ : ℕ} {ε E : ℝ} (hK : 2 ≤ K) (hM : 0 < M)
    (hd : d₀ ≤ K^20000) (hE : E ≤ (K:ℝ)^20000*((M:ℝ)+1)^30*ε)
    (hε : 0 ≤ ε) (hsmall : (K:ℝ)^50000*((M:ℝ)+1)^46*ε < 1) :
    (3*(M:ℝ))^16 * (E + 8*(E+(d₀:ℝ)*ε)/(M:ℝ)^2) < 1 := by
  let F := (K:ℝ)^20000*((M:ℝ)+1)^30*ε
  have hM1 : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hA : (1:ℝ) ≤ ((M:ℝ)+1)^30 := one_le_pow₀ (by linarith only [hM1])
  have hd' : (d₀:ℝ) ≤ (K:ℝ)^20000 := by exact_mod_cast hd
  have F₀ : 0 ≤ F := mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg K) _) ((by norm_num : (0:ℝ) ≤ 1).trans hA)) hε
  have hdF : (d₀:ℝ)*ε ≤ F := mul_le_mul_of_nonneg_right
    (hd'.trans (le_mul_of_one_le_right (by positivity) hA)) hε
  have hF : E + 8*(E+(d₀:ℝ)*ε)/(M:ℝ)^2 ≤ 17*F := calc
    _ ≤ F + 8*(F+F)/(M:ℝ)^2 := by gcongr
    _ ≤ F + 8*(F+F) := add_le_add_right (div_le_self (mul_nonneg (by norm_num) (add_nonneg F₀ F₀)) (one_le_pow₀ hM1)) _
    _ = _ := by ring
  have hc : ((3:ℝ)^16*17)*(K:ℝ)^20000 ≤ (K:ℝ)^50000 := by
    exact_mod_cast widen hK (times (cnst hK (by decide : 3^16*17 ≤ 2^32))
      (le_rfl : K^20000 ≤ K^20000)) (by decide)
  apply lt_of_le_of_lt _ hsmall
  calc
    _ ≤ (3*(M:ℝ))^16 * (17*F) := mul_le_mul_of_nonneg_left hF (by positivity)
    _ ≤ (3*((M:ℝ)+1))^16 * (17*F) := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (by linarith only) 16) (mul_nonneg (by norm_num) F₀)
    _ = (((3:ℝ)^16*17)*(K:ℝ)^20000)*((M:ℝ)+1)^46*ε := by
      rw [mul_pow, show ((M:ℝ)+1)^46 = ((M:ℝ)+1)^16*((M:ℝ)+1)^30 from pow_add _ 16 30]
      have shuffle (a b c d e f : ℝ) : (a*b)*(c*(d*e*f)) = (a*c*d)*(b*e)*f := by ring
      exact shuffle _ _ _ _ _ _
    _ ≤ _ := by gcongr

private theorem residual_small {K M d : ℕ} {ε : ℝ} (hK : 2 ≤ K) (hM : 0 < M)
    (hd : d ≤ K^21000) (hε : 0 ≤ ε) (hsmall : (K:ℝ)^50000*((M:ℝ)+1)^46*ε < 1) :
    (d:ℝ)*ε/(M:ℝ)^2 < 1/32 := by
  have hM1 : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hc : 32*(d:ℝ) ≤ (K:ℝ)^50000 := by
    exact_mod_cast widen hK (times (cnst hK (by decide : 32 ≤ 2^5)) hd) (by decide)
  have h : 32*((d:ℝ)*ε/(M:ℝ)^2) ≤ (K:ℝ)^50000*((M:ℝ)+1)^46*ε := calc
    _ ≤ 32*((d:ℝ)*ε) := by gcongr; exact div_le_self (by positivity) (one_le_pow₀ hM1)
    _ = 32*(d:ℝ)*ε := (mul_assoc ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (hc.trans (le_mul_of_one_le_right
      (by positivity) (one_le_pow₀ (by linarith only [hM1])))) hε
  linarith only [h.trans_lt hsmall]

private theorem final_cost {K M d : ℕ} {ε : ℝ} (hK : 2 ≤ K) (hd : d ≤ K^21000) (hε : 0 ≤ ε) :
    (1+128/15*((K^2600:ℕ):ℝ)^4)*((d:ℝ)*ε/(M:ℝ)^2) ≤ (K^50000:ℕ)*ε/(M:ℝ)^2 := by
  have h1 : (1:ℝ) ≤ ((K^2600:ℕ):ℝ)^4 := by
    exact_mod_cast Nat.one_le_pow 4 (K^2600) (pow_pos (by omega : 0 < K) 2600)
  have hb : 1+(128/15:ℝ)*((K^2600:ℕ):ℝ)^4 ≤ 10*((K^2600:ℕ):ℝ)^4 := by linarith only [h1]
  have hc : (10*((K^2600:ℕ):ℝ)^4)*d ≤ (K^50000:ℕ) := by
    exact_mod_cast widen hK (times (times (cnst hK (by decide : 10 ≤ 2^4))
      (raised (le_rfl : K^2600 ≤ K^2600) 4)) hd) (by decide)
  rw [← mul_div_assoc, ← mul_assoc]
  gcongr
  exact (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg d)).trans hc

/-! ## The short colored cubes -/

private def off (a b c : ℕ) : Fin 8 → ℕ := ![0,a,b,c,a+b,a+c,b+c,a+b+c]
private def sign8 : Fin 8 → ℤ := ![-1,1,1,1,-1,-1,-1,1]

private theorem off_mem {S : Finset ℕ} {x a b c : ℕ} (hx : x ∈ cubeBases S a b c) (i : Fin 8) :
    x + off a b c i ∈ S := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := mem_cubeBases.mp hx
  fin_cases i <;> simp [off, ← Nat.add_assoc, *]

private theorem signed_sum (U : ℕ → ℝ) (x a b c : ℕ) :
    (∑ i, (sign8 i:ℝ)*U (x + off a b c i)) = RecipVariation.thirdDiff U x a b c := by
  simp [sign8, off, Fin.sum_univ_succ, ← Nat.add_assoc, RecipVariation.thirdDiff_eq]
  ring

private theorem cube_mono {S T : Finset ℕ} (h : T ⊆ S) (a b c : ℕ) :
    cubeBases T a b c ⊆ cubeBases S a b c := by
  intro x hx
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := mem_cubeBases.mp hx
  exact mem_cubeBases.mpr ⟨h h₀,h h₁,h h₂,h h₃,h h₄,h h₅,h h₆,h h₇⟩

private theorem nine_le_scale {K M : ℕ} (hK : 2 ≤ K) (hroom : K^3000 ≤ M) : 9 ≤ M :=
  (widen hK (cnst hK (by decide : 9 ≤ 2^4)) (by decide : 4 ≤ 3000)).trans hroom

/-- Select the short cube fiber, pin both phases on 17 of its nodes, then
strip on *every* member with the same integer lift of the pinned constant. -/
private theorem small_strip {M K : ℕ} {S : Finset ℕ} {U : ℕ → ℝ} {C ε : ℝ}
    {V : Finset UnitAddCircle} (hK : 2 ≤ K) (hroom : K^3000 ≤ M)
    (hsmall : (K:ℝ)^50000*((M:ℝ)+1)^46*ε < 1) (hbox : S ⊆ Icc M (2*M))
    (hden : M ≤ K*S.card) (hV : V.card ≤ K)
    (hver : ∀ n ∈ S, RecipPin.NearInt ((n:ℝ)^2*U n - C) ε)
    (hcolors : ∀ x a b c, x ∈ cubeBases S a b c →
      RecipVariation.thirdDiff (fun n => (U n : UnitAddCircle)) x a b c ∈ V) :
    ∃ (T : Finset ℕ) (d : ℕ) (η : ℝ), T ⊆ S ∧ M ≤ K^51*T.card ∧ 0 < d ∧
      d ≤ K^21000 ∧ |η| < 1 ∧ ∀ n ∈ T,
        RecipStrip.NearInt ((d:ℝ)*U n - η/(n:ℝ)^2) ((d:ℝ)*ε/(M:ℝ)^2) := by
  classical
  have hM : 0 < M := (by decide : 0 < 9).trans_le (nine_le_scale hK hroom)
  have k₁ : K ≤ K^1 := by simp
  have span := cubeSpan_le_pow hK
  obtain ⟨a,b,c,ha,hb,hc,ha',hb',hc',hsize⟩ := small_cubes hK
    ((widen hK span (by decide)).trans hroom) hbox hden
  let f (n : ℕ) := RecipVariation.thirdDiff (fun m => (U m : UnitAddCircle)) n a b c
  obtain ⟨v,_,hcol⟩ := dense_color (cubeBases S a b c) V f hM hsize hV
    (fun n hn => hcolors n a b c hn)
  let T := (cubeBases S a b c).filter (fun x => f x = v)
  have hT (n) (hn : n ∈ T) : n ∈ cubeBases S a b c ∧ f n = v := mem_filter.mp hn
  have hTS : T ⊆ S := (filter_subset ..).trans (cubeBases_subset S a b c)
  have hdT : M ≤ K^51*T.card := hcol.trans (Nat.mul_le_mul_right _ (times (cubeLoss_le_pow hK) k₁))
  have hD : 64*K^51 ≤ K^57 := times (cnst hK (by decide : 64 ≤ 2^6)) le_rfl
  obtain ⟨x₀,hx₀,t,hmono,_,ht⟩ := close_seventeen (pow_pos (by omega : 0 < K) 51)
    ((widen hK hD (by decide)).trans hroom) (hTS.trans hbox) hdT
  let x (i : Fin 17) := x₀ + t i
  have hx (i) : x i ∈ T := (ht i).2
  have hinj : Function.Injective x := fun _ _ e => hmono.injective (Nat.add_left_cancel e)
  have hdiam (i j) : Nat.dist (x i) (x j) ≤ K^57 := by
    change Nat.dist (x₀+t i) (x₀+t j) ≤ _
    rw [Nat.dist_add_add_left]
    have hi := (ht i).1.trans_le hD
    have hj := (ht j).1.trans_le hD
    unfold Nat.dist; omega
  let s := off a b c
  have h₀ : s 0 = 0 := rfl
  have hs (i : Fin 8) (hi : i ≠ 0) : 0 < s i := by
    fin_cases i <;> simp_all [s, off]
  have hcap : 3*cubeSpan K ≤ K^27 := times (cnst hK (by decide : 3 ≤ 2^2)) span
  have hs' (i : Fin 8) : s i ≤ K^27 := by
    apply le_trans _ hcap
    fin_cases i <;> simp [s, off] <;> omega
  have hσ (i : Fin 8) : |sign8 i| = 1 := by fin_cases i <;> norm_num [sign8]
  let v₀ : ℝ := (AddCircle.equivIco (1:ℝ) 0 v).val
  have hv₀ : (v₀ : UnitAddCircle) = v := AddCircle.coe_equivIco
  have hcube (n) (hn : n ∈ T) : RecipPin.NearInt ((∑ i, (sign8 i:ℝ)*U (n+s i)) - v₀) 0 := by
    apply RecipVariation.nearInt_sub_zero_iff.mpr
    rw [signed_sum, hv₀]
    simpa only [f, RecipVariation.thirdDiff, RecipVariation.delta, AddCircle.coe_sub] using (hT n hn).2
  have hvtx (n) (hn : n ∈ T) (i) : RecipPin.NearInt (((n+s i:ℕ):ℝ)^2*U (n+s i) - C) ε :=
    hver _ (off_mem (hT n hn).1 i)
  let d₀ := RecipPin.pinDen x s sign8
  let E := ((RecipPin.pinLoss (K^57) (K^27)*(M+1)^30:ℕ):ℝ)*ε
  obtain ⟨hp,hd,hC,hv⟩ := RecipPin.reciprocal_pin hinj (fun i => (mem_Icc.mp (hbox (hTS (hx i)))).2)
    hdiam h₀ hs hs' hσ (fun i => hvtx _ (hx i)) (fun i => hcube _ (hx i))
  obtain ⟨zC,hzC⟩ := hC
  obtain ⟨zv,hzv⟩ := hv
  have dcap : d₀ ≤ K^20000 := hd.trans (pin_costs hK).1
  have hε := (hver x₀ (hTS hx₀)).nonneg
  have hE : E ≤ (K:ℝ)^20000*((M:ℝ)+1)^30*ε := by
    dsimp only [E]; push_cast
    gcongr
    exact_mod_cast (pin_costs hK).2
  have hgap := strip_small hK hM dcap hE hε hsmall
  let d := RecipStrip.stripDen d₀ s
  let η := (RecipStrip.offsetProd s:ℝ)*((d₀:ℝ)*C-zC)
  have strip (n) (hn : n ∈ T) : 1 ≤ d ∧ d ≤ d₀*(K^27)^14 ∧ |η| < 1 ∧
      RecipStrip.NearInt ((d:ℝ)*U n - η/(n:ℝ)^2) ((d:ℝ)*ε/(M:ℝ)^2) := by
    have upper (i) : n+s i ≤ 3*M := by
      have := (mem_Icc.mp (hbox (off_mem (hT n hn).1 i))).2
      change n + s i ≤ 2*M at this
      omega
    simpa only [h₀, add_zero] using RecipStrip.reciprocal_strip (U := fun i => U (n+s i))
      hM (mem_Icc.mp (hbox (hTS hn))).1 hp h₀ hs (fun i _ => hs' i) upper hσ
      (hvtx n hn) (hcube n hn) hzC hzv hgap
  obtain ⟨hd₀,hbound,hη,_⟩ := strip x₀ hx₀
  exact ⟨T,d,η,hTS,hdT,hd₀,hbound.trans (widen hK (times dcap (raised (le_rfl : K^27 ≤ K^27) 14))
    (by decide)),hη,fun n hn => (strip n hn).2.2.2⟩

/-! ## Macroscopic comparison on the stripped fiber -/

/-- The two-scale theorem for arbitrary real lifts. The density and multiplier
are separately bounded. The large cubes are only used to pin `η`: the final
estimate holds throughout the *short*-cube fiber, not just at the two cubes. -/
theorem reciprocal_lifts {M K : ℕ} {S : Finset ℕ} {U : ℕ → ℝ} {C ε : ℝ}
    {V : Finset UnitAddCircle} (hK : 2 ≤ K) (hroom : K^3000 ≤ M)
    (hsmall : (K:ℝ)^50000*((M:ℝ)+1)^46*ε < 1) (hbox : S ⊆ Icc M (2*M))
    (hden : M ≤ K*S.card) (hV : V.card ≤ K)
    (hver : ∀ n ∈ S, RecipPin.NearInt ((n:ℝ)^2*U n - C) ε)
    (hcolors : ∀ x a b c, x ∈ cubeBases S a b c →
      RecipVariation.thirdDiff (fun n => (U n : UnitAddCircle)) x a b c ∈ V) :
    ∃ (d : ℕ) (T : Finset ℕ), 0 < d ∧ d ≤ K^21000 ∧ T ⊆ S ∧ M ≤ K^51*T.card ∧
      ∀ n ∈ T, RecipVariation.NearInt ((d:ℝ)*U n) ((K^50000:ℕ)*ε/(M:ℝ)^2) := by
  classical
  obtain ⟨T,d,η,hTS,hdT,hd₀,hd,hη,hroot⟩ := small_strip hK hroom hsmall hbox hden hV hver hcolors
  have hM8 := nine_le_scale hK hroom
  have hM : 0 < M := by omega
  have k₁ : K ≤ K^1 := by simp
  have hL : 2 ≤ K^51 := hK.trans (widen hK k₁ (by decide))
  have span : cubeSpan (K^51) ≤ K^(51*25) := (cubeSpan_le_pow hL).trans (raised (le_rfl : K^51 ≤ K^51) 25)
  obtain ⟨a,b,c,_,_,_,ha,hb,hc,hcube⟩ := large_cubes hL
    ((widen hK span (by decide)).trans hroom) (hTS.trans hbox) hdT
  let f (n : ℕ) := RecipVariation.thirdDiff (fun m => (U m : UnitAddCircle)) n a b c
  obtain ⟨v,_,hcol⟩ := dense_color (cubeBases T a b c) V f hM hcube hV
    (fun n hn => hcolors n a b c (cube_mono hTS a b c hn))
  let F := (cubeBases T a b c).filter (fun n => f n = v)
  have loss : cubeLoss (K^51)*K ≤ K^(51*50+1) :=
    times ((cubeLoss_le_pow hL).trans (raised (le_rfl : K^51 ≤ K^51) 50)) k₁
  rw [show 51*50+1 = 2551 by decide] at loss
  have hF : M ≤ K^2551*F.card := hcol.trans (Nat.mul_le_mul_right _ loss)
  have hsep : 2*K^2551 ≤ K^2600 := widen hK (times (hK.trans k₁)
    (le_rfl : K^2551 ≤ K^2551)) (by decide)
  obtain ⟨x,hx,y,hy,hxy,hfar⟩ := far_pair (pow_pos (by omega : 0 < K) 2551)
    ((widen hK hsep (by decide)).trans hroom) hF
  have hcx : RecipVariation.FullCube (T : Set ℕ) x a b c := mem_cubeBases.mp (mem_filter.mp hx).1
  have hcy : RecipVariation.FullCube (T : Set ℕ) y a b c := mem_cubeBases.mp (mem_filter.mp hy).1
  have hs := (RecipVariation.same_cube_mod_one_iff U x y a b c).mpr
    ((mem_filter.mp hy).2.trans (mem_filter.mp hx).2.symm)
  have low (n) (hn : n ∈ T) : (M:ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp (hbox (hTS hn))).1
  have top : (y:ℝ)+a+b+c ≤ 2*M := by exact_mod_cast (mem_Icc.mp (hbox (hTS hcy.2.2.2.2.2.2.2))).2
  have hB : 0 < ((K^2600:ℕ):ℝ) := by exact_mod_cast pow_pos (by omega : 0 < K) 2600
  have len (t : ℕ) (h : M ≤ K^2600*t) : (M:ℝ)/(K^2600:ℕ) ≤ t := by
    apply (div_le_iff₀ hB).mpr
    exact_mod_cast (mul_comm (K^2600) t ▸ h)
  have dir (t : ℕ) (h : M ≤ cubeSpan (K^51)*t) :=
    len t (h.trans (Nat.mul_le_mul_right t (widen hK span (by decide))))
  have gap := len _ (hfar.trans (Nat.mul_le_mul_right _ hsep))
  rw [Nat.cast_sub hxy.le] at gap
  have hε := (hver _ (hTS hcx.1)).nonneg
  have hpM : (0:ℝ) < M := by exact_mod_cast hM
  have hgap := RecipVariation.no_wrap_gap (by exact_mod_cast hM8 : (8:ℝ) < M) hη.le
    (residual_small hK hM hd hε hsmall)
  have pin := RecipVariation.reciprocal_pin_macroscopic_nat hpM hB (low x hcx.1) top
    (dir a ha) (dir b hb) (dir c hc) gap hroot hcx hcy hs hgap
  refine ⟨d,T,hd₀,hd,hTS,hdT,fun n hn => ?_⟩
  have hn' := RecipVariation.nearInt_of_macroscopic hpM (low n hn) (hroot n hn) pin
  exact RecipPin.NearInt.mono hn' (final_cost hK hd hε)

/-! ## The literal circle interface and its fixed-row consumer -/

private theorem variation_eq_host {G : Type*} [AddCommGroup G] (f : ℕ → G) (x a b c : ℕ) :
    RecipVariation.thirdDiff f x a b c = RayHost.thirdDiff f x a b c := by
  rw [RecipVariation.thirdDiff_eq, RayHost.thirdDiff]; abel

/-- Finite reciprocal theorem on the unit circle, with `J = K^50000`.
No coherent choice of real lifts, non-wrapping of the input, or separate
positivity assumption on `ε` is required. -/
theorem reciprocalAt {M K : ℕ} {ε : ℝ} (hK : 2 ≤ K) (hroom : K^3000 ≤ M)
    (hsmall : (K:ℝ)^50000*((M:ℝ)+1)^46*ε < 1) :
    RowRays.ReciprocalAt M K (K^50000) ε := by
  intro S hbox hden U C V hV hvert hcolors
  let u (n : ℕ) := RayHost.phaseLift (U n)
  have hu (n : ℕ) : (u n : UnitAddCircle) = U n := RayHost.coe_phaseLift _
  have hr (n) (hn : n ∈ S) : RecipPin.NearInt ((n:ℝ)^2*u n - RayHost.phaseLift C) ε := by
    have he : (RowRays.sqZ n : ℝ) = (n:ℝ)^2 := by simp [RowRays.sqZ]
    rw [← he]
    apply (RayHost.near_iff_norm_coe _ _).mpr
    rw [AddCircle.coe_sub, RayHost.coe_int_mul, hu, RayHost.coe_phaseLift]
    exact hvert n hn
  have hc (x a b c : ℕ) (hx : x ∈ cubeBases S a b c) :
      RecipVariation.thirdDiff (fun n => (u n : UnitAddCircle)) x a b c ∈ V := by
    simpa only [variation_eq_host, hu] using!
      hcolors x a b c (RayHost.cubeCorners_subset_iff.mpr (mem_cubeBases.mp hx))
  obtain ⟨d,T,hd₀,hd,hTS,hdT,hs⟩ := reciprocal_lifts hK hroom hsmall hbox hden hV hr hc
  have hL := widen hK (le_rfl : K^51 ≤ K^51) (by decide : 51 ≤ 50000)
  have density := hdT.trans (Nat.mul_le_mul_right T.card hL)
  refine ⟨d,T,hd₀,widen hK hd (by decide),hTS,density,fun n hn => ?_⟩
  have h := (RayHost.near_iff_norm_coe _ _).mp (hs n hn)
  rwa [← nsmul_eq_mul, AddCircle.coe_nsmul, hu] at h

/-- In particular, at row width `1/N` the smallness hypothesis follows from
natural scale room alone. `M^70 ≤ N` allows e.g. `N = M^1000` with room to
spare. Apply with `K` replaced by the row budget to the tenth power. -/
theorem reciprocalAt_unit {M K N : ℕ} (hK : 2 ≤ K) (hroom : K^3000 ≤ M) (hN : M^70 ≤ N) :
    RowRays.ReciprocalAt M K (K^50000) (320*(M:ℝ)^4*(1/(N:ℝ))) := by
  have h9 := nine_le_scale hK hroom
  have hM₁ : 1 < M := by omega
  have hm : M ≤ M^1 := by simp
  have h320 : 320 ≤ M := (widen hK (cnst hK (by decide : 320 ≤ 2^9)) (by decide)).trans hroom
  have h46 : 2^46 ≤ M := (widen hK (cnst hK (le_rfl : 2^46 ≤ 2^46)) (by decide)).trans hroom
  have hJ : K^50000 ≤ M^17 := calc
    _ ≤ K^(3000*17) := widen hK le_rfl (by decide)
    _ = (K^3000)^17 := pow_mul K 3000 17
    _ ≤ _ := Nat.pow_le_pow_left hroom 17
  have hpow : (M+1)^46 ≤ M^47 := calc
    _ ≤ (2*M)^46 := Nat.pow_le_pow_left (by omega) 46
    _ = 2^46*M^46 := mul_pow 2 M 46
    _ ≤ _ := times (h46.trans hm) (le_rfl : M^46 ≤ M^46)
  have scale := times (times hJ hpow) (times (h320.trans hm) (le_rfl : M^4 ≤ M^4))
  have strict : K^50000*(M+1)^46*(320*M^4) < N :=
    scale.trans_lt ((pow_lt_pow_right₀ hM₁ (by decide : (17+47)+(1+4) < 70)).trans_le hN)
  have hN₀ : 0 < (N:ℝ) := by exact_mod_cast (pow_pos (by omega : 0 < M) 70).trans_le hN
  apply reciprocalAt hK hroom
  rw [← mul_assoc, one_div, ← div_eq_mul_inv, div_lt_one hN₀]
  exact_mod_cast strict

open RowRays

/-- The canonical fixed-row theorem, with its reciprocal premise discharged
at the actual row budget `K^10` and the actual row error `320 M⁴ w`. -/
theorem fixed_rows {M K m₁ m₂ : ℕ} {Yp Ym : Host} (bases : Finset ℤ)
    (S : ℤ → Finset ℕ) (p q : ℤ → Row) {w : ℝ} (hK : 2 ≤ K)
    (hroom : (K^10)^3000 ≤ M)
    (hsmall : ((K^10:ℕ):ℝ)^50000*((M:ℝ)+1)^46*(320*(M:ℝ)^4*w) < 1)
    (hm₁ : m₁ ≤ 2*M) (hm₂ : m₂ ≤ 2*M) (hYp : SmallHost Yp K) (hYm : SmallHost Ym K)
    (hbox : ∀ a ∈ bases, S a ⊆ Icc M (2*M)) (hd : ∀ a ∈ bases, M ≤ K*(S a).card)
    (hp : ∀ a ∈ bases, Aligned Yp Ym (sqZ m₁) a (S a) w (p a))
    (hq : ∀ a ∈ bases, Aligned Yp Ym (sqZ m₂) a (S a) w (q a)) :
    let J := (K^10)^50000
    ∃ (d : ℕ) (G : Finset ℤ) (φ : ℤ → Phase) (T : ℤ → Finset ℕ),
      0 < d ∧ d ≤ J ∧ G ⊆ bases ∧ bases.card ≤ J*G.card ∧ ∀ a ∈ G,
        T a ⊆ S a ∧ M ≤ J*(T a).card ∧
        (M:ℝ)^2 ≤ 256*(J:ℝ)^4*(1+Real.log (4*(M:ℝ)))^2*(squareDiffs (T a)).card ∧
        ∀ r ∈ squareDiffs (T a), |r| ≤ 4*(M:ℤ)^2 ∧
          RayHit Yp Ym (d * L (sqZ m₁) (sqZ m₂)) a (φ a) r (832*J*(M:ℝ)^2*w) := by
  have hK' : 2 ≤ K^10 := hK.trans (widen hK (by simp : K ≤ K^1) (by decide))
  have hK₀ : 0 < K := by omega
  have hM : 0 < M := (by decide : 0 < 9).trans_le (nine_le_scale hK' hroom)
  have hJ := widen hK' (by simp : 1 ≤ (K^10)^0) (by decide : 0 ≤ 50000)
  exact RowRays.fixed_rows bases S p q hM hK₀ hJ hm₁ hm₂ hYp hYm hbox hd hp hq
    (reciprocalAt hK' hroom hsmall)

end Erdos773.Reciprocal
