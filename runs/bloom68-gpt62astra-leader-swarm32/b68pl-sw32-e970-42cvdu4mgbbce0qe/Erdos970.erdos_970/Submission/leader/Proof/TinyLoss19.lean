import Submission.Proof.TinyDepth19
import Submission.Proof.TinyRows19
import Submission.Proof.TinyCoeff19

/-! # Genuine tiny-cofactor boundary of a rough Selberg square

Both the two dyadic arms and the inner row are counted on actual intervals.
In particular the `J+1` charge does not require an assumed distribution
for the near-boundary observations. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true


open Finset KernelCoeff1 Frontier1 Filter
set_option exponentiation.threshold 1024
namespace Erdos970.TinyLoss19
open TinyRows19 TinyDepth19 TinyCoeff19
noncomputable section

private lemma positive_prefix (W Y : ℕ) (hW : 2≤W) (hY : W^256 ≤ Y) :
    (((Ioc 0 Y).filter fun d ↦ ∀p∈W.primesLE, ¬ p ∣ d).card:ℝ) ≤ (2*volume W)*Y := by
  have hi : (((Ioc 0 Y).filter fun d ↦ ∀p∈W.primesLE, ¬p∣d).card) ≤
      (slots 1 Y W (fun _ ↦ 0)).card := by
    apply card_le_card_of_injOn (fun d : ℕ ↦ (d:ℤ)) _ Nat.cast_injective.injOn
    intro d hd
    obtain ⟨hh, hp⟩ := mem_filter.mp hd
    obtain ⟨hd0, hdY⟩ := mem_Ioc.mp hh
    exact mem_filter.mpr ⟨mem_Ico.mpr (by dsimp; constructor <;> omega),fun p hW he ↦
      hp p hW (Int.natCast_dvd_natCast.mp (Int.modEq_zero_iff_dvd.mp he))⟩
  calc
    _ ≤ ((slots 1 Y W (fun _ ↦ 0)).card:ℝ) := by exact_mod_cast hi
    _ ≤ 2*(Y:ℝ)*volume W := card_slots_le_double_volume 1 Y W (fun _ ↦ 0) hW hY
    _ = _ := by ring

private lemma isrough (P : Finset ℕ) (R W : ℕ) (hP : ∀ p∈P,p.Prime) (hrough : ∀ p∈P,W<p)
    {d : ℕ} (hd : d∈moduli P R) {p : ℕ} (hpp : p.Prime) (hp : p∣d) : W<p := by
  obtain ⟨hd0,_,hh,_⟩ := moduli_spec P R hP hd
  exact hrough _ ((mem_powerset.mp <| mem_filter.mp hh |>.1) (hpp.mem_primeFactors hp hd0.ne'))

private lemma front_arm (P : Finset ℕ) (R W J : ℕ) (hW : 2≤W) (hdeep : W^256 * 2^J ≤ R)
    (hP : ∀p∈P,p.Prime) (hrough : ∀p∈P,W<p) {i : ℕ} (hi : i≤J) :
    arm (moduli P R) 2 R 1 i ≤ 4*volume W := by
  have hp0 : 0<W := by omega
  have hR := lt_of_lt_of_le (Nat.mul_pos (pow_pos hp0 256) (pow_pos (by decide : 0<(2:ℕ)) J)) hdeep
  let Good := fun d : ℕ ↦ ∀p∈W.primesLE, ¬p∣d
  have hD d (hd : d∈moduli P R) := moduli_spec P R hP hd
  have hc := arm_of_count (moduli P R) 2 R 1 i (by decide) Good
    (fun d hd ↦ ⟨(hD d hd).1,(hD d hd).2.1⟩) zero_lt_one hR
    (fun d hd _ p hp hpd ↦ (isrough P R W hP hrough hd (Nat.prime_of_mem_primesLE hp)
      (by simpa using hpd)).not_ge (Nat.mem_primesLE.mp hp).1)
    (2*volume W) (mul_nonneg (by norm_num) (volume_pos W).le) ?_
  · calc arm (moduli P R) 2 R 1 i ≤ _ := hc
         _ = _ := by push_cast;ring
  · apply positive_prefix W _ hW
    rw [Nat.mul_one, Nat.le_div_iff_mul_le (by positivity)]
    exact (Nat.mul_le_mul_left _ <| Nat.pow_le_pow_right (by decide) hi).trans hdeep

/-- The core test set is literally a signed integer interval with all primes ≤W
removed at arbitrary residues. We take multiples of the indicated modulus. -/
def raw (P : Finset ℕ) (R : ℕ) (Z : Finset ℤ) (M : ℝ) (x : ℕ×ℕ) : ℝ :=
  weight P R x.1.primeFactors * weight P R x.2.primeFactors *
  (((Z.filter (fun t ↦ (lcmOf x:ℤ) ∣ t)).card:ℝ)-M/(lcmOf x:ℝ))

lemma slots_adj (a : ℤ) (X m W : ℕ) (r : ℕ → ℤ) :
    ((slots a X W r).filter fun t ↦ (m:ℤ) ∣ t) = apRow a 0 X m W r := by
  ext t
  simp only [slots,Brun18.Deep.avoid,apRow,mem_filter,Int.modEq_zero_iff_dvd]
  tauto

private lemma weight_bound {P : Finset ℕ} {R W : ℕ} {X : ℝ} (hW : 0<W) (hRW : Real.log R ≤ W)
    (hR : (R:ℝ)^2≤X) (hP : ∀p∈P,p.Prime) (hrough : ∀p∈P,W<p) {d e : ℕ}
    (hd : d∈moduli P R) (he : e∈moduli P R) (hn : X/(d.lcm e:ℝ)≤W) :
    |weight P R d.primeFactors| ≤ Real.exp 2 := by
  obtain ⟨hd0,hdR,_⟩ := moduli_spec P R hP hd
  obtain ⟨he0,heR,_⟩ := moduli_spec P R hP he
  have heq := weight_eq_of_cut P R W hP hrough hd (cut_of_panel hd0 he0 heR hR hn)
  rw [heq,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg (by positivity)]
  exact totient_ratio_le R W hd0 hdR hW (fun p hp ↦ isrough P R W hP hrough hd
    (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)) hRW

/-- The finite dyadic budget for all pairs with prelength at most `2^J`.
No distribution hypotheses on any rough pair nor any row are assumed. -/
theorem dyadic (P : Finset ℕ) (R X W J : ℕ) (hW : 2≤W) (hdeep : W^256 * 2^J ≤ R)
    (hcut : 2^J ≤ W) (hRW : Real.log R ≤ W) (hR : R^2≤X)
    (hP : ∀p∈P,p.Prime) (hrough : ∀p∈P,W<p) (a : ℤ) (r : ℕ → ℤ)
    (S : Finset (ℕ×ℕ)) (hS : S ⊆ moduli P R ×ˢ moduli P R)
    (htiny : ∀ v∈S, (X:ℝ)/(lcmOf v:ℝ) ≤ (2:ℝ)^J) :
    ∑ v∈S, |raw P R (slots a X W r) (X*volume W) v| ≤
       65536*(Real.exp 2)^2*X*(volume W)^2*((J:ℝ)+1) := by
  have hR' : (R:ℝ)^2 ≤ (X:ℝ) := by exact_mod_cast hR
  have hd d (h : d∈moduli P R) := moduli_spec P R hP h
  have hfin : S ⊆ frontier (moduli P R) 2 R J := by
    intro ⟨d,e⟩ hv
    obtain ⟨hd',he'⟩ := mem_product.mp (hS hv)
    exact mem_frontier_of_prelength hd' he' (hd d hd').1 (hd e he').1 hR' (htiny _ hv)
  have hinner := inner (moduli P R) 2 R J (by decide) S (4*volume W) hfin
    (fun d hh ↦ ⟨(hd d hh).1,(hd d hh).2.1⟩)
    (fun d hd p hpp hh ↦ lt_of_le_of_lt hcut (isrough P R W hP hrough hd hpp hh))
    (fun _ hi ↦ front_arm P R W J hW hdeep hP hrough hi)
  have hc : ∀v∈S, |raw P R (slots a X W r) (X*volume W) v| ≤
      (4096*(Real.exp 2)^2*X)*(((depth 2 R v:ℝ)+1)⁻¹/(lcmOf v:ℝ)) := by
    intro ⟨d,e⟩ hv
    obtain ⟨hd',he'⟩ := mem_product.mp (hS hv)
    have hn : (X:ℝ)/(d.lcm e:ℝ) ≤ W := (htiny _ hv).trans (by exact_mod_cast hcut)
    have hl : ∀p∈W.primesLE, ¬ p∣d ∧ ¬p∣e := by
      intro p hp
      have hp0 := Nat.prime_of_mem_primesLE hp
      exact ⟨fun h ↦ (isrough P R W hP hrough hd' hp0 h).not_ge (Nat.mem_primesLE.mp hp).1,
        fun h ↦ (isrough P R W hP hrough he' hp0 h).not_ge (Nat.mem_primesLE.mp hp).1⟩
    have hrow := lcm_row_error (depth 2 R (d,e)) W X d e a 0 r (hd _ hd').1 (hd _ he').1 hl
      (pow_depth_le_prelength (hd _ hd').1 (hd _ he').1 (hd _ hd').2.1 (hd _ he').2.1 hR') hn
    have wd := weight_bound (by omega) hRW hR' hP hrough hd' he' hn
    have we := weight_bound (by omega) hRW hR' hP hrough he' hd' (by simpa [Nat.lcm_comm] using hn)
    rw [raw,slots_adj,abs_mul,abs_mul]
    dsimp only [lcmOf,Prod.fst,Prod.snd]
    rw [show (X:ℝ)*volume W/(d.lcm e:ℝ) = (X:ℝ)/(d.lcm e:ℝ)*volume W by ring]
    calc
      _ ≤ (Real.exp 2*Real.exp 2)*(4096*((X:ℝ)/(d.lcm e:ℝ))/(1+depth 2 R (d,e))) := by gcongr
      _ = _ := by ring
  calc
    _ ≤ _ := sum_le_sum hc
    _ = (4096*(Real.exp 2)^2*X)*(∑ v∈S,(((depth 2 R v:ℝ)+1)⁻¹/(lcmOf v:ℝ))) := (mul_sum ..).symm
    _ ≤ (4096*(Real.exp 2)^2*X)*((4*volume W)^2*((J:ℝ)+1)) := mul_le_mul_of_nonneg_left hinner (by positivity)
    _ = _ := by ring

lemma volume_anti {w W : ℕ} (h : w≤W) : volume W ≤ volume w := by
  refine prod_le_prod_of_subset_of_le_one (Nat.primesLE_mono h) ?_ ?_
  · intro p hp
    apply sub_nonneg.mpr
    exact (inv_lt_one_of_one_lt₀ (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_lt)).le
  · intro p _ _
    have : 0 ≤ (p:ℝ)⁻¹ := by positivity
    linarith

/-- The absolute tiny-row price is arbitrarily small in units of `X V(w)`,
uniformly for all true row origins, intervals, core residues, rough Selberg banks,
and subsets of the boundary. A real cutoff `w^c` retains the endpoints exactly. -/
theorem tiny_loss {ε : ℝ} (hε : 0<ε) : ∃ c : ℝ, 0<c ∧ c≤1 ∧ ∀ᶠ w : ℕ in atTop,
    ∀ W R X : ℕ, 2*w≤W → W^257 ≤ R → Real.log R ≤ W → R^2≤X →
    ∀ P : Finset ℕ, (∀p∈P,p.Prime) → (∀p∈P,W<p) → ∀ a : ℤ, ∀ r : ℕ → ℤ,
    ∀ S : Finset (ℕ×ℕ), S ⊆ moduli P R ×ˢ moduli P R →
    (∀v∈S,(X:ℝ)/(lcmOf v:ℝ) ≤ (w:ℝ)^c) →
    ∑ v∈S, |raw P R (slots a X W r) (X * volume W) v| ≤ ε*X*volume w := by
  let B : ℝ := 65536*(Real.exp 2)^2
  have hB : 0<B := by dsimp [B];positivity
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let c : ℝ := min 1 (ε*Real.log 2/(2*B))
  have hc : 0<c := lt_min zero_lt_one (by positivity)
  have hc' : c≤1 := min_le_left ..
  have hcharge : B*c ≤ (ε/2)*Real.log 2 := by
    have hh := (le_div_iff₀ (by positivity : 0<2*B)).mp (min_le_right (1:ℝ) (ε*Real.log 2/(2*B)))
    dsimp [c];linarith only [hh]
  refine ⟨c,hc,hc',?_⟩
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop 2, hlog.eventually_ge_atTop (4*B/ε)] with w hw hrate
  intro W R X hW hdeep hRW hR P hP hrough a r S hS htiny
  change 4*B/ε ≤ Real.log w at hrate
  have hW2 : 2≤W := by omega
  have hw' : 1<(w:ℝ) := by exact_mod_cast hw
  have hW' : 0 < Real.log (w:ℝ) := Real.log_pos hw'
  have hWW := (Real.log_le_log (zero_lt_one.trans hw') (show (w:ℝ)≤W by exact_mod_cast (show w≤W by omega)))
  let u := c*Real.log w/Real.log 2
  have hu : 0≤u := by dsimp [u]; positivity
  let J := ⌈u⌉₊
  have hJ : u≤(J:ℝ) := Nat.le_ceil _
  have hJ' : (J:ℝ) ≤ u+1 := (Nat.ceil_lt_add_one hu).le
  have he : (2:ℝ)^u = (w:ℝ)^c := by
    apply Real.log_injOn_pos (by exact Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos (by positivity) _)
    rw [Real.log_rpow (by norm_num),Real.log_rpow (by positivity)]
    dsimp [u]
    field_simp
  have hhi : (w:ℝ)^c ≤ (2:ℝ)^J := by
    rw [←he,←Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hJ
  have hJ2 : 2^J ≤ W := by
    have hJu := Real.rpow_le_rpow_of_exponent_le (x:=(2:ℝ)) (by norm_num) hJ'
    rw [Real.rpow_natCast, Real.rpow_add (by norm_num),Real.rpow_one,he] at hJu
    have hu1 := Real.rpow_le_rpow_of_exponent_le (x:=(w:ℝ)) hw'.le hc'
    rw [Real.rpow_one] at hu1
    exact_mod_cast hJu.trans ((mul_le_mul_of_nonneg_right hu1 (by norm_num)).trans (show (w:ℝ)*2 ≤ (W:ℝ) by exact_mod_cast (by omega : w*2≤W)))
  have hdy := dyadic P R X W J hW2 (le_trans (Nat.mul_le_mul_left _ hJ2) ((pow_succ W 256).symm.trans_le hdeep)) hJ2 hRW hR hP hrough a r S hS
    (fun v hv ↦ (htiny v hv).trans hhi)
  have hfee : B *((J:ℝ)+1) ≤ ε * Real.log W := by
    have hunc : B*u ≤ ε/2 * Real.log w := by
      dsimp [u]
      rw [← mul_div_assoc,div_le_iff₀ h2]
      linarith only [mul_le_mul_of_nonneg_right hcharge hW'.le]
    have hmain := (div_le_iff₀ hε).mp hrate
    calc
      _ ≤ B*(u+1+1) := mul_le_mul_of_nonneg_left (by linarith) hB.le
      _ ≤ ε * Real.log w := by nlinarith only [hunc,hmain]
      _ ≤ _ := mul_le_mul_of_nonneg_left hWW hε.le
  have hbud : B*((J:ℝ)+1)*volume W ≤ ε := by
    apply le_trans (mul_le_mul_of_nonneg_right hfee (volume_pos W).le)
    calc ε * Real.log W * volume W = ε*(volume W*Real.log W) := by ring
         _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left (volume_mul_log_le_one W) hε.le
  calc
    _ ≤ _ := hdy
    _ = ((B*((J:ℝ)+1))*volume W) * (X*volume W) := by dsimp [B];ring
    _ ≤ ε * (X*volume W) := mul_le_mul_of_nonneg_right hbud (mul_nonneg (by positivity) (volume_pos W).le)
    _ ≤ ε * X * volume w := by rw [←mul_assoc]; gcongr; exact volume_anti (by omega)

/-- The core may be written as the usual integer sifted interval. -/
def sifted (a : ℤ) (X W : ℕ) : Finset ℤ :=
  (Ico a (a+X)).filter fun x ↦ ∀p∈W.primesLE, ¬ (p:ℤ)∣x

lemma slots_zero (a : ℤ) (X W : ℕ) : slots a X W (fun _ ↦ 0) = sifted a X W := by
  simp only [slots,Brun18.Deep.avoid,sifted,Int.modEq_zero_iff_dvd]

/-- Match the natural-index grid used in the middle-range price; the tiny cutoff
may even include two rounded endpoint slots. -/
theorem base_loss {ε : ℝ} (hε : 0<ε) : ∃c:ℝ, 0<c ∧ c<1 ∧ ∀ (N:ℕ), 0<N → ∀ᶠ b:ℕ in atTop,
    let w := b^(500*N); let W := b^(1000*N)
    ∀ R X : ℕ, 2*(b:ℝ)^2≤Real.log R → Real.log R≤(W:ℝ)/b → R^2≤X →
    ∀ P : Finset ℕ, (∀p∈P,p.Prime) → (∀p∈P,W<p) → ∀ a : ℤ,
    ∀ S : Finset (ℕ×ℕ), S ⊆ moduli P R ×ˢ moduli P R →
    (∀v∈S,(X:ℝ)/(lcmOf v:ℝ) ≤ (w:ℝ)^c+2) →
    ∑ v∈S, |raw P R (sifted a X W) (X * volume W) v| ≤ ε*X*volume w := by
  obtain ⟨c,hc,hc',hbig⟩ := tiny_loss hε
  refine ⟨c/2,by positivity,by linarith,?_⟩
  intro N hN
  have ht : Tendsto (fun b:ℕ ↦ b^(500*N)) atTop atTop :=
    tendsto_pow_atTop (by positivity : 500*N≠0)
  have hpos := ((tendsto_rpow_atTop (div_pos hc (by norm_num : (0:ℝ)<2))).comp
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp ht)).eventually_ge_atTop 2
  filter_upwards [eventually_ge_atTop (2:ℕ),eventually_ge_atTop (257000*N), ht.eventually hbig,hpos] with b hb hbN hB hbpos
  let w := b^(500*N); let W := b^(1000*N)
  have hb' : 0<(b:ℝ) := by exact_mod_cast (show 0<b by omega)
  have hw0 : 0<(w:ℝ) := by dsimp [w]; positivity
  have hw2 : 2≤w := hb.trans (Nat.le_self_pow (by positivity : 500*N≠0) b)
  have hWW : w^2 = W := by dsimp [w,W]; rw [←pow_mul];congr 1; omega
  have hW2 : 2*w ≤ W := by rw [←hWW,sq];exact Nat.mul_le_mul_right _ hw2
  have hhi : (w:ℝ)^(c/2)+2 ≤ (w:ℝ)^c := by
    change 2≤(w:ℝ)^(c/2) at hbpos
    have hsplit := Real.rpow_add hw0 (c/2) (c/2)
    rw [show c/2+c/2=c by ring] at hsplit
    rw [hsplit]
    nlinarith [sq_nonneg ((w:ℝ)^(c/2)-2)]
  dsimp only
  intro R X hlo hhiR hR P hP hrough a S hS hs
  have hR0 : 0<(R:ℝ) := by
    by_contra! hh
    have : R=0 := by exact_mod_cast (le_antisymm hh (Nat.cast_nonneg R))
    subst R; simp at hlo; linarith [sq_pos_of_pos hb']
  have hWdeep : W^257 ≤ R := by
    have h0 : 0<(W:ℝ) := by dsimp [W]; positivity
    have hbn : 257000*(N:ℝ)≤b := by exact_mod_cast hbN
    have he : Real.log ((W:ℝ)^257) = (257000*(N:ℝ))*Real.log b := by
      dsimp [W];rw [Real.log_pow,Nat.cast_pow,Real.log_pow];push_cast;ring
    have hl : Real.log ((W:ℝ)^257) ≤ Real.log R := by
      rw [he]
      calc _ ≤ (257000*(N:ℝ))*b := by gcongr; exact Real.log_le_self hb'.le
           _ ≤ (b:ℝ)*b := by gcongr
           _ ≤ _ := by nlinarith [sq_nonneg (b:ℝ)]
    exact_mod_cast (Real.log_le_log_iff (by positivity) hR0).mp hl
  have hRW : Real.log R ≤ (W:ℝ) := hhiR.trans (div_le_self (by positivity) (by exact_mod_cast (show 1≤b by omega)))
  rw [←slots_zero]
  exact hB W R X hW2 hWdeep hRW hR P hP hrough a _ S hS (fun v hv ↦ (hs v hv).trans hhi)

end
end Erdos970.TinyLoss19
