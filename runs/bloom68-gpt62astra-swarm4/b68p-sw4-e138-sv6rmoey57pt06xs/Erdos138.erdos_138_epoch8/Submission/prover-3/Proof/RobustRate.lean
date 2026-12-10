import Submission.Proof.RobustLift

/-! Positive margins at exponential scales: the robust seed and the gain from a refitted word. -/

namespace Erdos138.Bootstrap

open Filter Finset FiberTransfer OrdinaryGain Guide
open scoped Topology

/-- A positive constant ordinary margin on an entire exponential tail. -/
def HasRate (A : ℝ) : Prop := ∃ γ : ℝ, 0<γ ∧ ∀ᶠ k : ℕ in atTop,
    ∃ (L : ℕ) (g : ℕ → Fin 2), A^k ≤ (L:ℝ) ∧ Margin L k ⌊γ*(k:ℝ)⌋₊ g

/-- At every fixed requested accuracy, retain a positive margin independent of k.
It is crucial that the margin may depend on the accuracy, not conversely. -/
def HasRefits (A v : ℝ) : Prop := ∀ δ : ℝ, 0<δ → ∃ γ : ℝ, 0<γ ∧ ∀ᶠ k : ℕ in atTop,
    ∃ (L : ℕ) (g h : ℕ → Fin 2), A^k ≤ (L:ℝ) ∧ Margin L k ⌊γ*(k:ℝ)⌋₊ g ∧
      ((err L g h).card:ℝ) ≤ δ*L ∧ ∀ w : Fin k → ℕ, ((Skew h w).card:ℝ) ≤ v^k

theorem eventual_finite_gain {b C v : ℝ} (hb : 1 < b) (hC : 1 < C) (hv : 1 ≤ v) (hbv : b*v < 2) :
    ∃ δ η : ℝ, 0 < δ ∧ 0 < η ∧ ∀ᶠ k : ℕ in atTop, ∀ N L rV : ℕ, 0 < L → (N:ℝ) ≤ C^k →
      2*(N:ℝ) ≤ b^k * L → ∀ g h : ℕ → Fin 2, Margin L k rV g →
      (∀ w : Fin k → ℕ, ((Skew h w).card:ℝ) ≤ v^k) → ((err L g h).card:ℝ) ≤ δ*L →
      ∃ F : ℕ → Fin 2, Margin N k (min rV ⌊η*(k:ℝ)⌋₊) F := by
  have hb0 : 0 < b := by linarith
  have hv0 : 0 < v := by linarith
  have hC0 : 0 < C := by linarith
  have hb2 := lt_of_le_of_lt (le_mul_of_one_le_right hb0.le hv) hbv
  obtain ⟨_,_,hprimes⟩ := eventually_robust_root hb hb2
  have hcont : Continuous (fun x : ℝ ↦ (b*v)*(Real.exp (Real.binEntropy x))^2) :=
    continuous_const.mul ((Real.continuous_exp.comp Real.binEntropy_continuous).pow 2)
  obtain ⟨η,he,he',hη⟩ : ∃ η : ℝ, 0 < η ∧ η < 1/2 ∧ (b*v)*(Real.exp (Real.binEntropy η))^2<2 := by
    have h : ∀ᶠ x : ℝ in 𝓝[>] 0, (b*v)*(Real.exp (Real.binEntropy x))^2<2 :=
      (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually_lt_const (by simpa)
    have h2 : ∀ᶠ x : ℝ in 𝓝[>] 0, x < 1/2 :=
      (eventually_lt_nhds (by norm_num : (0:ℝ)<1/2)).filter_mono nhdsWithin_le_nhds
    have hpos : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
    exact (hpos.and (h2.and h)).exists
  let z := (b*v)*(Real.exp (Real.binEntropy η))^2
  have hz : 0 < z := by dsimp [z]; positivity
  have hz' : (1:ℝ)<2/z := by rwa [lt_div_iff₀ hz,one_mul]
  have small : ∀ᶠ k : ℕ in atTop, (k:ℝ)^2/(2/z)^k < 1/32 :=
    (tendsto_pow_const_div_const_pow_of_one_lt 2 hz').eventually (gt_mem_nhds (by norm_num))
  have he2 : 0<η/2 := by linarith
  obtain ⟨Q,hQ1,hQ⟩ : ∃ Q : ℕ, 1 ≤ Q ∧ 2*C^2 < (Q:ℝ)^(η/2) := by
    have H := ((tendsto_rpow_atTop he2).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_gt_atTop (2*C^2)
    exact ((eventually_ge_atTop 1).and H).exists
  have hQ0 : 0 < (Q:ℝ) := by exact_mod_cast (by omega : 0<Q)
  have δpos : 0 < 1/(2*(Q:ℝ)) := by positivity
  obtain ⟨K,hK⟩ := exists_nat_gt (2/η)
  refine ⟨_,η,δpos,he,?_⟩
  filter_upwards [hprimes,small,eventually_ge_atTop (2:ℕ),eventually_ge_atTop K] with k hP hsm hk hkK
  intro N L rV hL0 hN hspan g h hgood hlib herr
  obtain ⟨p,hp,hkp,hpg,hpl,-⟩ := hP
  have hnp : 2*N ≤ p*L := by
    exact_mod_cast hspan.trans (mul_le_mul_of_nonneg_right hpg (Nat.cast_nonneg L))
  let S := L-N/p
  have htw : 2*(N/p) ≤ L := by
    apply Nat.le_of_mul_le_mul_left (c:=p) _ hp.pos
    calc p * (2*(N/p)) = 2*((N/p)*p) := by ring
         _ ≤ 2*N := Nat.mul_le_mul_left 2 (Nat.div_mul_le_self N p)
         _ ≤ _ := hnp
  have hS : 0 < S := by dsimp [S]; omega
  have hSL : L ≤ 2*S := by dsimp [S]; omega
  have hsum : S+N/p ≤ L := by dsimp [S]; omega
  let r := ⌊η*(k:ℝ)⌋₊
  have hrle : r ≤ k := by
    have hr : (r:ℝ) ≤ η*k := Nat.floor_le (by positivity)
    exact_mod_cast hr.trans (mul_le_of_le_one_left (Nat.cast_nonneg k) (by linarith))
  have hrf : η/2*(k:ℝ) ≤ (r:ℝ) := by
    have : 2/η ≤ (k:ℝ) := hK.le.trans (by exact_mod_cast hkK)
    linarith [(div_le_iff₀ he).mp this,Nat.lt_floor_add_one (η*(k:ℝ))]
  have hroom : N^2*2^k < Q^r := by
    have hqle : 1 ≤ (Q:ℝ) := by exact_mod_cast hQ1
    have hlt' : (N:ℝ)^2*2^k < (Q:ℝ)^r := calc
      _ ≤ (C^k)^2*2^k := by gcongr
      _ = (2*C^2)^k := by rw [mul_pow,← pow_mul,← pow_mul,Nat.mul_comm k 2,mul_comm]
      _ < ((Q:ℝ)^(η/2))^k := pow_lt_pow_left₀ hQ (by positivity) (by omega)
      _ ≤ _ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hQ0.le]
        exact (Real.rpow_le_rpow_of_exponent_le hqle hrf).trans_eq (Real.rpow_natCast _ _)
    exact_mod_cast hlt'
  have hcheap : Q*(err L g h).card ≤ S := by
    have h' : (err L g h).card ≤ (L:ℝ)/(2*Q) := by simpa only [one_div,div_eq_inv_mul,mul_one] using herr
    have hh := (le_div_iff₀ (by positivity : (0:ℝ)<2*Q)).mp h'
    have hle : (L:ℝ) ≤ 2*S := by exact_mod_cast hSL
    have hqr : (Q:ℝ)*(err L g h).card ≤ S := by linarith only [hh,hle]
    exact_mod_cast hqr
  let B := ⌊v^k⌋₊
  apply finite_robust_lift hp hk hkp hrle g h hgood hS hsum (B:=B) (fun w ↦ Nat.le_floor (hlib w))
  · rcases Nat.eq_zero_or_pos ((err L g h).card^r) with hz0|hz0
    · simp [hz0,pow_pos hS]
    calc N^2*2^k*(err L g h).card^r < Q^r*(err L g h).card^r := Nat.mul_lt_mul_of_pos_right hroom hz0
         _ = (Q*(err L g h).card)^r := (mul_pow ..).symm
         _ ≤ _ := Nat.pow_le_pow_left hcheap _
  · have hB : (B:ℝ) ≤ v^k := Nat.floor_le (by positivity)
    have hR := low_bound (k:=k) he he'
    rw [div_pow,div_div_eq_mul_div] at hsm
    have hh := (div_lt_div_iff₀ (by positivity : (0:ℝ)<2^k) (by norm_num : (0:ℝ)<32)).mp hsm
    have heq : ((b*v)*(Real.exp (Real.binEntropy η))^2)^k = b^k*v^k*((Real.exp (Real.binEntropy η))^k)^2 := by
      rw [mul_pow,mul_pow,← pow_mul,← pow_mul,Nat.mul_comm 2 k]
    dsimp only [z] at hh; rw [heq] at hh
    have hfinal : 4*(p:ℝ)*(k:ℝ)^2*(2*(B:ℝ)*((low k r).card:ℝ)*((low k r).card:ℝ)) ≤ 2^k := calc
      _ ≤ 4*(4*b^k)*(k:ℝ)^2*(2*v^k*Real.exp (Real.binEntropy η)^k*Real.exp (Real.binEntropy η)^k) := by gcongr
      _ ≤ _ := by linarith only [hh]
    exact_mod_cast hfinal

/-- Robust as an output, unlike merely `W(k)>c^k`. -/
theorem refits_gain {A c v : ℝ} (hA : 1≤A) (hc : 1<c) (hv : 1≤v) (hv2 : v<2)
    (hcv : c*v<2*A) (H : HasRefits A v) : HasRate c := by
  have hA0 : 0 < A := by linarith
  have hv0 : 0 < v := by linarith
  have hc0 : 0 < c := by linarith
  have hmax : max 1 (c/A) < 2/v := by
    apply max_lt ((lt_div_iff₀ hv0).mpr (by linarith))
    exact (div_lt_div_iff₀ hA0 hv0).mpr hcv
  obtain ⟨b,hb',hbv'⟩ := exists_between hmax
  have hb : 1 < b := (le_max_left ..).trans_lt hb'
  have hbv := (lt_div_iff₀ hv0).mp hbv'
  have hcb : c < b*A := (div_lt_iff₀ hA0).mp ((le_max_right ..).trans_lt hb')
  have hba0 : 0 < b*A := by positivity
  obtain ⟨δ,η,hδ,hη,hgain⟩ := eventual_finite_gain (C:=2*c) hb (by linarith) hv hbv
  obtain ⟨γ,hγ,hinputs⟩ := H δ hδ
  have hsm : ∀ᶠ k : ℕ in atTop, (c/(b*A))^k < 1/4 :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ((div_lt_one hba0).mpr hcb)).eventually_lt_const (by norm_num)
  refine ⟨min η γ,lt_min hη hγ,?_⟩
  filter_upwards [hgain,hinputs,hsm,eventually_ge_atTop (1:ℕ)] with k hg hin hq hk
  obtain ⟨L,g,h,hLsize,hM,he,hl⟩ := hin
  let N := ⌈c^k⌉₊
  have hNge : c^k ≤ (N:ℝ) := Nat.le_ceil _
  have hc1 := one_le_pow₀ hc.le (n:=k)
  have hNle : (N:ℝ) ≤ 2*c^k := by dsimp [N]; linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ c^k)]
  have hN : (N:ℝ) ≤ (2*c)^k := by
    rw [mul_pow]; exact hNle.trans (mul_le_mul_of_nonneg_right (by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hk) (by positivity))
  have hroom : 2*(N:ℝ) ≤ b^k*L := by
    rw [div_pow,mul_pow] at hq
    have Hq := (div_lt_div_iff₀ (by positivity : 0<b^k*A^k) (by norm_num : (0:ℝ)<4)).mp hq
    have hmul : 2*(N:ℝ) ≤ b^k*A^k := by linarith only [hNle,Hq]
    exact hmul.trans (mul_le_mul_of_nonneg_left hLsize (by positivity))
  have hL : 0 < L := by exact_mod_cast (pow_pos hA0 k).trans_le hLsize
  obtain ⟨F,hF⟩ := hg N L _ hL hN hroom g h hM hl he
  refine ⟨N,F,hNge,fun a d hf c0 ↦ ?_⟩
  apply LE.le.trans (b:=min ⌊γ*(k:ℝ)⌋₊ ⌊η*(k:ℝ)⌋₊) _ (hF a d hf c0)
  exact le_min (Nat.floor_mono (mul_le_mul_of_nonneg_right (min_le_right ..) (by positivity)))
    (Nat.floor_mono (mul_le_mul_of_nonneg_right (min_le_left ..) (by positivity)))

/-- The checked prime-cycle robust words give ordinary seed rates below 2. -/
theorem initial_rate {A : ℝ} (hA : 1<A) (hA2 : A<2) : HasRate A := by
  obtain ⟨η,he,hP⟩ := eventually_robust_root hA hA2
  refine ⟨η,he,?_⟩
  filter_upwards [hP,eventually_ge_atTop (2:ℕ)] with k hpk hk
  obtain ⟨p,hp,_,hpge,_,B,hB⟩ := hpk
  refine ⟨p,fun n ↦ B (n:ZMod p),hpge,?_⟩
  intro a d hf c
  have ha := (mem_Icc.mp (hf.2 ⟨0,by omega⟩)).1
  have had := (mem_Icc.mp (hf.2 ⟨1,by omega⟩)).2
  simp only [zero_mul,add_zero,one_mul] at ha had
  have hd : (d:ZMod p) ≠ 0 := (ZMod.natCast_eq_zero_iff d p).not.mpr (Nat.not_dvd_of_pos_of_lt hf.1 (by omega))
  simpa only [Nat.cast_add,Nat.cast_mul] using hB (a:ZMod p) (d:ZMod p) hd c


end Erdos138.Bootstrap
