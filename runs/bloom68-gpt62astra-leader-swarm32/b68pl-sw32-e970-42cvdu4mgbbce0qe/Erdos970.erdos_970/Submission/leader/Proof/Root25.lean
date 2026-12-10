import Submission.Proof.Tail25
import Submission.Proof.Sharp25
import Submission.Proof.TargetDefs

/-! Root necessary defect for the one-split quadratic Jacobsthal problem. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

noncomputable section
open Finset Real Filter Actual25
open scoped Classical BigOperators
namespace Root25

def small (H:ℕ) : ℕ := ⌊(H:ℝ)^(1/3:ℝ)⌋₊
def edge (H:ℕ) : ℝ := exp (log H/2)*log H
def middle (P:Finset ℕ) (H:ℕ) : Finset ℕ := P.filter fun p=>small H < p ∧ (p:ℝ) ≤ edge H
def far (P:Finset ℕ) (H:ℕ) : Finset ℕ := P.filter fun p=> edge H < (p:ℝ)
def rows (H:ℕ) (a:ℤ) (p:ℕ) : Finset ℤ := (intRough (small H) H a).filter fun x=>(p:ℤ)∣x

def cover (P:Finset ℕ) (a:ℤ) (H:ℕ) := ∀ x∈Ico a (a+H), ∃p∈P,(p:ℤ)∣x

def price (β:ℝ) (H p:ℕ) : ℝ :=
    2*(H:ℝ)/((p:ℝ)*(log H-log p+β*log (log H)))

def surplus (β:ℝ) (P:Finset ℕ) (a:ℤ) (H:ℕ) : ℝ :=
  ∑p∈middle P H, (((rows H a p).card:ℝ)-price β H p)

private lemma base_le {P:Finset ℕ} (hp:∀p∈P,p.Prime) {a:ℤ} {H:ℕ} (hc:cover P a H) :
    (↑(intRough (small H) H a).card:ℝ) ≤ (∑p∈middle P H,((rows H a p).card:ℝ)) + ∑p∈far P H,((rows H a p).card:ℝ) := by
  let A := intRough (small H) H a
  have hsub : A ⊆ ((middle P H).biUnion (rows H a)) ∪ ((far P H).biUnion (rows H a)) := by
    intro x hx
    have ha := mem_filter.mp (show x∈intRough (small H) H a from hx)
    obtain ⟨p,hp',hd⟩ := hc x ha.1
    have hy : small H < p := by by_contra! hy;exact ha.2 p (Nat.mem_primesLE.mpr ⟨hy,hp p hp'⟩) hd
    have hr : x∈rows H a p := mem_filter.mpr ⟨hx,hd⟩
    rcases le_or_gt (p:ℝ) (edge H) with h | h
    · exact mem_union_left _ (mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨hp',hy,h⟩,hr⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨hp',h⟩,hr⟩)
  have h' := (card_le_card hsub).trans ((card_union_le ..).trans (add_le_add card_biUnion_le card_biUnion_le))
  exact_mod_cast h'

private lemma row_le (H z:ℕ) (a:ℤ) {p:ℕ} (hp:0<p) :
    #((intRough z H a).filter fun x=>(p:ℤ)∣x) ≤ #(rough z (((a:ℝ)-1)/p) ((H:ℝ)/p)) := by
  have hp' : 0<(p:ℝ) := by exact_mod_cast hp
  apply (card_le_card (t:=(rough z (((a:ℝ)-1)/p) ((H:ℝ)/p)).image (fun y:ℤ=>(p:ℤ)*y)) ?_).trans card_image_le
  intro x hx
  obtain ⟨hx,y,rfl⟩ := mem_filter.mp hx
  refine mem_image.mpr ⟨y,?_,rfl⟩
  obtain ⟨hx,hQ⟩ := mem_filter.mp hx
  obtain ⟨hya,hyb⟩ := mem_Ico.mp hx
  rw [mem_rough,div_lt_iff₀ hp',←add_div,le_div_iff₀ hp']
  constructor
  · have hya' : (a:ℝ) ≤ (p:ℝ)*y := by exact_mod_cast hya
    have hyb' : (p:ℝ)*y ≤ (a:ℝ)+H-1 := by exact_mod_cast (show (p:ℤ)*y ≤ a+H-1 by omega)
    constructor <;> linarith only [hya',hyb']
  · exact fun q hq hdiv=>hQ q hq (dvd_mul_of_dvd_right hdiv _)

private lemma trivial_rough (z:ℕ) (a X:ℝ) (hX:0 ≤ X) :
    (↑(rough z a X).card:ℝ) ≤ X+1 := by
  have hsub : rough z a X ⊆ rough 0 a X := by intro x hx;rw [mem_rough] at *;simpa using hx.1
  have h := (abs_le.mp (discrepancy 0 a X hX)).2
  simp [volume] at h
  linarith [show (↑(rough z a X).card:ℝ) ≤ ↑(rough 0 a X).card by exact_mod_cast card_le_card hsub]

private lemma log_small {H:ℕ} (hp:0<(H:ℝ)) (hL:12 ≤ log H) : 4 ≤ small H ∧ log H/3-1 ≤ log (small H) := by
  have he : (H:ℝ)^(1/3:ℝ)=exp (log H/3) := by rw [rpow_def_of_pos hp];congr 1;ring
  unfold small;rw [he]
  have hx := add_one_le_exp (log H/3)
  constructor
  · exact (Nat.le_floor_iff (exp_pos _).le).mpr (by norm_num;linarith)
  · have hh : exp (log H/3)/2 ≤ (⌊exp (log H/3)⌋₊:ℝ) := by linarith [Nat.lt_floor_add_one (exp (log H/3))]
    have h := log_le_log (by positivity:0 < exp (log H/3)/2) hh
    rw [log_div (exp_pos _).ne' (by norm_num),log_exp] at h
    linarith [log_two_lt_d9]

/-- Beyond `sqrt H log H` the aggregate occupancy of `sqrt H` selected rows
is at most a constant times `H/log²H`. Both very short rows and negative
integer phases are included. -/
theorem far_sum (hBT:Critical) : ∃ A > (0:ℝ), ∀ H:ℕ, 12 ≤ log H →
    ∀ P:Finset ℕ, P.card^2 ≤ H → ∀a:ℤ,
      ∑p∈far P H, ((rows H a p).card:ℝ) ≤ A*(H:ℝ)/(log H)^2 := by
  obtain ⟨B,hB,hcap⟩ := real_BT hBT 1 one_pos
  let A := 64+8*(2+B)
  have hA : 0<A := by dsimp [A];positivity
  refine ⟨A,hA,?_⟩
  intro H hL P hcnt a
  have hHp : 0<(H:ℝ) := by by_contra! hh;have := le_antisymm hh (Nat.cast_nonneg H);simp only [this,log_zero] at hL;linarith
  let L := log H
  let G := exp (L/2)
  have hLp : 0<L := by dsimp [L];linarith
  have hG : 0<G := exp_pos _
  have hsq : G^2=(H:ℝ) := by dsimp [G];rw [pow_two,←exp_add,show L/2+L/2=L by ring,exp_log hHp]
  have hcnt' : (P.card:ℝ) ≤ G := by
    apply (sq_le_sq₀ (Nat.cast_nonneg _) hG.le).mp;rw [hsq];exact_mod_cast hcnt
  have hsmall := log_small hHp hL
  have hL12 : 12 ≤ L := hL
  have hrow (p:ℕ) (hp:p∈far P H) : ((rows H a p).card:ℝ) ≤ A*G/L^2 := by
    have hedge : G*L < p := (mem_filter.mp hp).2
    have hpR : 0<(p:ℝ) := (mul_pos hG hLp).trans hedge
    let Y := (H:ℝ)/p
    let t := log Y
    let b := ((a:ℝ)-1)/p
    have hYu : Y ≤ G/L := (div_le_div_iff₀ hpR hLp).mpr (by rw [←hsq];nlinarith [mul_le_mul_of_nonneg_left hedge.le hG.le])
    have hYpos : 0<Y := div_pos hHp hpR
    have hExp : exp t=Y := exp_log hYpos
    have hobs : (↑(rows H a p).card:ℝ) ≤ (↑(rough (small H) b Y).card:ℝ) := Nat.cast_le.mpr (row_le H (small H) a (by exact_mod_cast hpR : 0<p))
    by_cases ht : L/4 ≤ t
    · have hloglow : 1 ≤ t := by linarith
      have hlogup : t ≤ L/2 := by
        apply exp_le_exp.mp;rw [hExp];apply hYu.trans;apply div_le_self hG.le;linarith
      have hz' : t/2 ≤ log (small H)+1 := by linarith only [hlogup,hsmall.2, hLp]
      have hv := hcap (small H) b t hsmall.1 hloglow hz'
      have htpos : 0<t := by linarith
      have hd : obs (small H) t b ≤ (2+B)/t := by
        have hh := (le_div_iff₀ (sq_pos_of_pos htpos)).mpr (show (obs (small H) t b-2/t)*t^2 ≤ B by linarith only [hv])
        have hbt : B/t^2 ≤ B/t := div_le_div_of_nonneg_left hB.le htpos (by nlinarith)
        rw [add_div]; linarith
      have hf := (div_le_iff₀ hYpos).mp (show (↑(rough (small H) b Y).card:ℝ)/Y ≤ (2+B)/t by simpa only [obs,hExp] using hd)
      have hr : (2+B)/t ≤ 4*(2+B)/L := (div_le_div_iff₀ htpos hLp).mpr (by nlinarith [mul_le_mul_of_nonneg_right ht (by positivity: 0 ≤ 2+B)])
      calc _ ≤ (2+B)/t * Y := hobs.trans hf
           _ ≤ (4*(2+B)/L)*(G/L) := mul_le_mul hr hYu hYpos.le (by positivity)
           _ ≤ A*G/L^2 := by rw [div_mul_div_comm,←sq];apply div_le_div_of_nonneg_right _ (sq_nonneg _);dsimp [A]; nlinarith [mul_nonneg hB.le hG.le]
    · have hY' : Y ≤ exp (L/4) := hExp ▸ exp_le_exp.mpr (le_of_not_ge ht)
      have he := Real.pow_div_factorial_le_exp (L/4) (by linarith) 2
      norm_num [Nat.factorial] at he
      have hlow : 1 ≤ exp (L/4) := one_le_exp_iff.mpr (by linarith)
      have hsq' : exp (L/4)^2=G := by dsimp [G];rw [pow_two,←exp_add];congr 1;ring
      apply hobs.trans;apply (trivial_rough _ _ _ hYpos.le).trans
      apply (le_div_iff₀ (sq_pos_of_pos hLp)).mpr
      calc (Y+1)*L^2 ≤ (2*exp (L/4))*(32*exp (L/4)) := mul_le_mul (by linarith) (by nlinarith) (sq_nonneg _) (by positivity)
           _ = 64*G := by rw [←hsq'];ring
           _ ≤ A*G := mul_le_mul_of_nonneg_right (by dsimp [A];linarith) hG.le
  have hn : ((far P H).card:ℝ) ≤ G := (show ((far P H).card:ℝ) ≤ (P.card:ℝ) by exact_mod_cast card_filter_le ..).trans hcnt'
  calc _ ≤ ∑_p∈far P H,A*G/L^2 := sum_le_sum hrow
       _ = ((far P H).card:ℝ)*(A*G/L^2) := by simp
       _ ≤ G*(A*G/L^2) := mul_le_mul_of_nonneg_right hn (by positivity)
       _ = _ := by change G*(A*G/L^2)=A*(H:ℝ)/L^2;rw [←hsq];ring

/-- Baseline lower in the exact signed integral interval. This is the
conclusion of `Actual25.sharp_three`. -/
def Base : Prop := ∃ C > (0:ℝ), ∀ᶠ H:ℕ in atTop, ∀a:ℤ,
  (H:ℝ)*(2*log 2)/log H - C*(H:ℝ)/(log H)^2 ≤ (↑(intRough (small H) H a).card:ℝ)

private lemma price_eq (β:ℝ) {H:ℕ} (hH:1 < (H:ℝ)) (p:ℕ) :
    price β H p = (2*(H:ℝ)/log H)*((p:ℝ)⁻¹/(1+β*(log (log H)/log H)-log p/log H)) := by
  have hL := log_pos hH
  have h : log H - log p + β*log (log H) = log H*(1+β*(log (log H)/log H)-log p/log H) := by field_simp;ring
  rw [price,h];simp only [div_eq_mul_inv,mul_inv_rev];ring

/-- Quantitative actual-interval certificate. ANY hypothetical complete cover
at `card(P)^2 ≤ H` must incur a *signed aggregate excess* of size
`η H loglog H / log²H` on exactly the macroscopic band, against the
boosted BT row price. No statement about co-hosts or other row structure is
assumed or concluded. -/
theorem necessary (hbase:Base) (hBT:Critical) (β:ℝ) (hβ:4 < β*(log 2+1/2)) :
    ∃ η > (0:ℝ), ∀ᶠ H:ℕ in atTop, ∀P:Finset ℕ, (∀p∈P,p.Prime) → P.card^2 ≤ H →
      ∀a:ℤ, cover P a H → η*(H:ℝ)*log (log H)/(log H)^2 ≤ surplus β P a H := by
  obtain ⟨C,hC,hC'⟩ := hbase
  obtain ⟨A,hA,hA'⟩ := far_sum hBT
  obtain ⟨η,hη,hS⟩ := Tail25.price_saving β hβ
  refine ⟨η,hη,?_⟩
  have hT := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hC',hT.eventually hS,hT.eventually_ge_atTop 12,(Real.tendsto_log_atTop.comp hT).eventually_ge_atTop ((C+A)/η),eventually_ge_atTop (2:ℕ)] with H hb hS hL hCA ht
  intro P hP hcnt a hc
  let L := log H
  let X := (H:ℝ)
  let h := log L
  let U := X/L^2
  let M := 2*X/L*log 2
  have hX : (1:ℝ)<H := by exact_mod_cast (show 1<H by omega)
  have hXp : 0<X := lt_trans one_pos hX
  have hLp : 0<L := log_pos hX
  have hbase' : M-C*U ≤ (↑(intRough (small H) H a).card:ℝ) := by convert! hb a using 1;dsimp [M,U,X,L];ring
  have hfar : ∑p∈far P H, ((rows H a p).card:ℝ) ≤ A*U := by
    convert! hA' H hL P hcnt a using 1;dsimp [U,X,L];ring
  have hband : ∑p∈middle P H,(p:ℝ)⁻¹/(1+β*(h/L)-log p/L) ≤ log 2-η*(h/L) := by
    apply hS
    intro p hp
    obtain ⟨hp,hs,he⟩ := mem_filter.mp hp
    have hpp := hP p hp
    have hpR : 0<(p:ℝ) := by exact_mod_cast hpp.pos
    have hr : (H:ℝ)^(1/3:ℝ) < p := (Nat.floor_lt (by positivity)).mp hs
    have hlower := (log_lt_log (rpow_pos_of_pos hXp _) hr).le
    rw [log_rpow hXp] at hlower
    have hu := log_le_log hpR he
    unfold edge at hu; rw [log_mul (exp_pos _).ne' hLp.ne',log_exp] at hu
    refine ⟨hpp,(le_div_iff₀ hLp).mpr (by dsimp [L];linarith),?_⟩
    apply (div_le_iff₀ hLp).mpr
    change log p ≤ (1/2+log L/L)*L
    rw [add_mul, div_mul_cancel₀ _ hLp.ne'];dsimp [L];linarith
  have hmid : ∑p∈middle P H,price β H p ≤ M-2*η*h*U := by
    simp_rw [price_eq β hX];rw [←mul_sum]
    have h' := mul_le_mul_of_nonneg_left hband (by positivity : 0 ≤ 2*(H:ℝ)/L)
    convert! h' using 1
    dsimp [U,M,X];ring
  have hcover := base_le hP hc
  have hCA' : (C+A)*U ≤ η*h*U := by
    apply mul_le_mul_of_nonneg_right _ (by dsimp [U];positivity)
    change (C+A)/η ≤ h at hCA
    linarith only [(div_le_iff₀ hη).mp hCA]
  unfold surplus;rw [sum_sub_distrib]
  change η*X*h/L^2 ≤ _
  rw [show η*X*h/L^2=η*h*U by dsimp [U];ring]
  linarith only [hbase',hcover,hmid,hfar,hCA']

/-- Conditional root implication in the precise form of `erdos_970`.
An `o(H loglog H/log²H)` upper bound on the aggregate signed excess for
putative covers (or uniformly for all intervals) would suffice. -/
theorem quadratic_of_small_excess (hbase:Base) (hBT:Critical) (β:ℝ) (hβ:4 < β*(log 2+1/2))
    (hexcess: ∀ ε > (0:ℝ), ∀ᶠ H:ℕ in atTop, ∀P:Finset ℕ, (∀p∈P,p.Prime) → P.card^2 ≤ H →
      ∀a:ℤ, cover P a H → surplus β P a H ≤ ε*(H:ℝ)*log (log H)/(log H)^2) :
    ∃ C > (0:ℝ), ∀k:ℕ, 0 < k → (Erdos970.packedJacobsthalFunction k:ℝ) ≤ C*(k:ℝ)^2 := by
  obtain ⟨η,hη,hreq⟩ := necessary hbase hBT β hβ
  have hbad : ∀ᶠ H:ℕ in atTop, ∀P:Finset ℕ, (∀p∈P,p.Prime) → P.card^2 ≤ H → ∀a:ℤ, ¬cover P a H := by
    filter_upwards [hreq,hexcess (η/2) (by positivity),(Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_gt_atTop 1] with H h1 h2 hH
    intro P hP hcnt a hc
    change 1 < log (H:ℝ) at hH
    have hz : 0<(H:ℝ) := by by_contra! hh;have := le_antisymm hh (Nat.cast_nonneg H);simp only [this,log_zero] at hH;linarith
    have hlog := log_pos hH
    have hL : 0<log H := by linarith
    have h' := (h1 P hP hcnt a hc).trans (h2 P hP hcnt a hc)
    have := (div_le_div_iff_of_pos_right (sq_pos_of_pos hL)).mp h'
    nlinarith [mul_pos (mul_pos hη hz) hlog]
  obtain ⟨H₀,hH⟩ := eventually_atTop.mp hbad
  refine ⟨((H₀:ℝ)+1)^2,by positivity,?_⟩
  intro k hk
  let t := (H₀+1)*k
  have htk : k ≤ t := Nat.le_mul_of_pos_left _ (by omega)
  have htH : H₀ ≤ t^2 := by
    have h₁ : H₀+1 ≤ t := Nat.le_mul_of_pos_right _ hk
    have h₂ : t ≤ t^2 := Nat.le_self_pow (by norm_num) _
    omega
  suffices hb : Erdos970.PackedIsJacobsthalBound k (t^2) by
    have hh : Erdos970.packedJacobsthalFunction k ≤ t^2 := Nat.sInf_le hb
    have hh' : (Erdos970.packedJacobsthalFunction k:ℝ) ≤ (t:ℝ)^2 := by exact_mod_cast hh
    dsimp [t] at hh';push_cast at hh';rwa [mul_pow] at hh'
  intro n hn hnk a
  let P := n.primeFactors
  have hP p (hp:p∈P) := Nat.prime_of_mem_primeFactors hp
  have hh := hH _ htH P hP (Nat.pow_le_pow_left (hnk.trans htk) 2) a
  unfold cover at hh
  push Not at hh
  obtain ⟨x,hx,hxP⟩ := hh
  have hx' := mem_Ico.mp hx
  let i := (x-a).toNat
  have hi : (i:ℤ)=x-a := Int.toNat_of_nonneg (sub_nonneg.mpr hx'.1)
  have hxi : a+(i:ℤ)=x := by omega
  refine ⟨i,?_,?_⟩
  · apply Int.ofNat_lt.mp;omega
  · rw [hxi];by_contra h
    obtain ⟨p,hpp,hp0,hpn⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    exact hxP p (hpp.mem_primeFactors hpn hn.ne') (Int.natCast_dvd.mpr hp0)

#print axioms necessary
#print axioms quadratic_of_small_excess
end Root25
