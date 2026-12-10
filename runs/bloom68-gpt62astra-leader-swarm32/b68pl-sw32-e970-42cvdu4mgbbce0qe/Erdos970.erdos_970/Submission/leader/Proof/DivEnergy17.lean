import Submission.Proof.ShelfFiscal17
/-! A second divisor moment prices the true two-arm multiplicity without using a worst-case
divisor count, preserving the low/high mesoprime separation of host heights. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.DivEnergy17
open Finset Filter ShelfFiscal17 Present17 Curve17
noncomputable section

abbrev Triple := ℕ × ℕ × ℕ
abbrev Source := Σ _:ℕ, ℕ × ℕ
abbrev Target := Σ _:Triple, ℕ

def triple (v:Triple) := v.1*v.2.1*v.2.2

def pack : Source → Target := fun ⟨n,a,b⟩=>
  let g:=a.gcd b
  ⟨(g,a/g,b/g), n/(a.lcm b)⟩

def read (t:Target) : Source := ⟨triple t.1 * t.2,t.1.1*t.1.2.1,t.1.1*t.1.2.2⟩

lemma pack_lcm (a b:ℕ) (ha:0 < a) : triple (a.gcd b,a/(a.gcd b),b/(a.gcd b)) = a.lcm b := by
  unfold triple
  simp only [Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)]
  apply Nat.eq_of_mul_eq_mul_left (Nat.gcd_pos_of_pos_left b ha)
  rw [Nat.gcd_mul_lcm]
  rw [mul_left_comm, Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)]

lemma unpack {n a b:ℕ} (da:a∣n) (db:b∣n) (ha:0 < a) : read (pack ⟨n,a,b⟩)=⟨n,a,b⟩ := by
  dsimp only [read,pack]; rw [pack_lcm a b ha,Nat.mul_div_cancel' (Nat.lcm_dvd da db),
    Nat.mul_div_cancel' (Nat.gcd_dvd_left ..),Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)]

lemma packing {N:ℕ} : ∑ n∈Icc 1 N, (n.divisors.card)^2 ≤
    ∑ t ∈ (Icc 1 N ×ˢ (Icc 1 N ×ˢ Icc 1 N)), N/triple t := by
  classical
  let s := Icc 1 N
  let X:=s.sigma (fun n=>n.divisors ×ˢ n.divisors)
  let Y:=(s ×ˢ (s ×ˢ s)).sigma (fun t=>Icc 1 (N/triple t))
  have args {n a b:ℕ} (h:(⟨n,a,b⟩:Source)∈X) : 1≤n ∧ n≤N ∧ a∣n ∧ b∣n ∧ 0 < a ∧ 0 < b := by
    obtain ⟨hs,hh⟩:=mem_sigma.mp h; obtain ⟨d,e⟩:=mem_product.mp hh
    rcases mem_Icc.mp hs with ⟨u,v⟩; dsimp only at *
    exact ⟨u,v,(Nat.mem_divisors.mp d).1,(Nat.mem_divisors.mp e).1,Nat.pos_of_mem_divisors d,Nat.pos_of_mem_divisors e⟩
  have go : Set.MapsTo pack (X:Set Source) (Y:Set Target) := by
    rintro ⟨n,a,b⟩ ht
    obtain ⟨n1,n2,da,db,ha,hb⟩:=args ht
    have g:=Nat.gcd_pos_of_pos_left b ha
    have av:=Nat.le_of_dvd n1 da; have bv:=Nat.le_of_dvd n1 db
    have a' := Nat.le_of_dvd ha (Nat.gcd_dvd_left a b)
    have b' := Nat.le_of_dvd hb (Nat.gcd_dvd_right a b)
    have l:0 < a.lcm b:=Nat.lcm_pos ha hb
    apply mem_sigma.mpr
    dsimp only [pack]
    refine ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨g,(a'.trans av).trans n2⟩,
      mem_product.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos a' g,(Nat.div_le_self ..).trans (av.trans n2)⟩,
                       mem_Icc.mpr ⟨Nat.div_pos b' g,(Nat.div_le_self ..).trans (bv.trans n2)⟩⟩⟩,?_⟩
    rw [pack_lcm a b ha]
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd n1 (Nat.lcm_dvd da db)) l,Nat.div_le_div_right n2⟩
  have inj : Set.InjOn pack (X:Set Source) := by
    rintro ⟨n,a,b⟩ h ⟨m,c,d⟩ h' eqe
    obtain ⟨_,_,a1,b1,ga,_⟩:=args h; obtain ⟨_,_,a2,b2,gc,_⟩:=args h'
    simpa only [unpack a1 b1 ga,unpack a2 b2 gc] using congrArg read eqe
  simpa only [X,Y,s,card_sigma,card_product,←sq,Nat.card_Icc,Nat.add_sub_cancel] using card_le_card_of_injOn _ go inj

def harm (N:ℕ):ℝ := ∑d∈Icc 1 N,(d:ℝ)⁻¹

lemma harm_bound (N:ℕ) : harm N ≤ 1+Real.log (N:ℝ) := by
  simpa only [harm,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using harmonic_le_one_add_log N

lemma second (N:ℕ) : ∑n∈Icc 1 N, (n.divisors.card:ℝ)^2 ≤ (N:ℝ)*(harm N)^3 := by
  have b:=packing (N:=N)
  calc _ ≤ (∑t∈(Icc 1 N ×ˢ (Icc 1 N ×ˢ Icc 1 N)), ((N/triple t:ℕ):ℝ)) := by exact_mod_cast b
       _ ≤ ∑t∈(Icc 1 N ×ˢ (Icc 1 N ×ˢ Icc 1 N)), (N:ℝ)*((t.1:ℝ)⁻¹*(t.2.1:ℝ)⁻¹*(t.2.2:ℝ)⁻¹) := by
         apply sum_le_sum; intro t ht
         obtain ⟨h1,ht⟩:=mem_product.mp ht; obtain ⟨h2,h3⟩:=mem_product.mp ht
         have tp : 0 < triple t := Nat.mul_pos (Nat.mul_pos (mem_Icc.mp h1).1 (mem_Icc.mp h2).1) (mem_Icc.mp h3).1
         have h: ((N/triple t:ℕ):ℝ) ≤ N/(triple t:ℝ) := (le_div_iff₀ (by exact_mod_cast tp)).mpr (by exact_mod_cast Nat.div_mul_le_self ..)
         simpa only [triple,Nat.cast_mul,div_eq_mul_inv,mul_inv_rev,mul_comm,mul_left_comm,mul_assoc] using h
       _ = _ := by
         unfold harm; simp only [sum_product,←mul_sum,←sum_mul]; ring

/-- Arbitrarily chosen sets: no regularity of the exceptional strides is needed. -/
theorem charge (X:Finset ℕ) {N E:ℕ} (sub:X⊆Icc 1 N) (heavy:E^2*X.card ≤ N) :
    (E:ℝ)*(∑n∈X,(n.divisors.card:ℝ)) ≤ (N:ℝ)*(1+Real.log (N:ℝ))^2 := by
  have cauch : (∑n∈X,(n.divisors.card:ℝ))^2 ≤ (X.card:ℝ)*∑ n∈X,(n.divisors.card:ℝ)^2 := sq_sum_le_card_mul_sum_sq
  have s: (∑n∈X,(n.divisors.card:ℝ)^2) ≤ (N:ℝ)*(harm N)^3 := (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _=>by positivity)).trans (second N)
  have hp : (E:ℝ)^2*X.card ≤ N := by exact_mod_cast heavy
  have hn : 0≤harm N := sum_nonneg (fun _ _=>by positivity)
  have one : 1≤1+Real.log (N:ℝ) := by linarith only [Real.log_natCast_nonneg N]
  have h : ((E:ℝ)*(∑n∈X,(n.divisors.card:ℝ)))^2 ≤ ((N:ℝ)*(1+Real.log (N:ℝ))^2)^2 := by
    rw [mul_pow]
    calc _ ≤ (E:ℝ)^2*((X.card:ℝ)*((N:ℝ)*(harm N)^3)) := by gcongr; exact cauch.trans (mul_le_mul_of_nonneg_left s (by positivity))
         _ = ((E:ℝ)^2*X.card)*((N:ℝ)*(harm N)^3) := by ring
         _ ≤ (N:ℝ)*((N:ℝ)*(1+Real.log (N:ℝ))^4) := by
           gcongr; exact (pow_le_pow_left₀ hn (harm_bound N) 3).trans (pow_le_pow_right₀ one (by decide))
         _ = _ := by ring
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 2 ≠ 0)).mp h

/-- Original parent pairs in any positive fixed-multiplier rectangle. A fiber over an
exceptional stride `n` has at most `τ(n)` possibilities (captured by the first arm). -/
theorem pairs {g:ℕ} (T:Finset (ℕ×ℕ)) (X:Finset ℕ) {N E:ℕ} (sub:X⊆Icc 1 N) (exp:E^2*X.card≤N) :
    (E:ℝ)*((T.filter (fun z=>g*z.1*z.2∈X)).card:ℝ) ≤ (N:ℝ)*(1+Real.log (N:ℝ))^2 := by
  classical
  let val (z:ℕ×ℕ):=g*z.1*z.2
  let bad:= T.filter (fun z=>val z∈X)
  have go:Set.MapsTo val (bad:Set _) (X:Set _) := fun _ h=>(mem_filter.mp h).2
  have cap : bad.card ≤ ∑n∈X,n.divisors.card := by
    rw [card_eq_sum_card_fiberwise go]; apply sum_le_sum; intro n nh
    have n1:0 < n := (mem_Icc.mp (sub nh)).1
    let fiber:=bad.filter (fun z=>val z=n)
    have ok {z:ℕ×ℕ} (h:z∈fiber) : g*z.1*z.2=n := (mem_filter.mp h).2
    change fiber.card≤n.divisors.card
    apply card_le_card_of_injOn Prod.fst
    · intro z hz; apply Nat.mem_divisors.mpr ⟨?_,n1.ne'⟩
      rw [←ok hz]; exact dvd_mul_of_dvd_left (dvd_mul_left ..) _
    · rintro ⟨x,y⟩ h ⟨x',y'⟩ h' e
      change x=x' at e; subst x'
      have e1 : g*x*y=n := ok h; have e2 : g*x*y'=n := ok h'
      have p : 0 < g*x := by by_contra! hn; rw [Nat.le_zero.mp hn,zero_mul] at e1; omega
      exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left p (e1.trans e2.symm))
  apply le_trans _ (charge X sub exp); gcongr; exact_mod_cast cap

/-- Specialization to the `Paid` graph output, requiring only positive natural stride
coordinates (graph point ordinates can have either sign). -/
theorem paid_pairs {S:Finset Pt} {N G E g:ℕ} (w:Paid S N G E) (T:Finset (ℕ×ℕ))
    (box:∀t∈S, 0<t.1 ∧ t.1.natAbs≤N) :
    (E:ℝ)*((T.filter (fun z=>g*z.1*z.2∈(leftOver S w.hosts).image (fun s=>s.1.natAbs))).card:ℝ)
        ≤ (N:ℝ)*(1+Real.log (N:ℝ))^2 := by
  apply pairs
  · intro n hn; obtain ⟨t,ht,rfl⟩:=mem_image.mp hn
    obtain ⟨lo,hi⟩:=box t (mem_leftOver.mp ht).1
    exact mem_Icc.mpr ⟨Int.natAbs_pos.mpr lo.ne',hi⟩
  · exact (Nat.mul_le_mul_left _ card_image_le).trans w.price

open Meso17 ShellPrice17

def low (H:ℕ) := upper 5 (scale H)

/-- `H^o(1)` alone does not imply negligible compared to a high pivot. This narrower
notion supplies that implication and is stable under all finite multiplicity costs above. -/
def LowPoly (f:ℕ→ℕ) : Prop := ∃C:ℕ,∀ᶠ H:ℕ in atTop, f H ≤ (low H)^C

lemma low_tends : Tendsto low atTop atTop := tendsto_atTop.mpr (fun m=>(wheeltop.eventually_ge_atTop m).mono
  (fun H h=>h.trans (w_le_upper 5 H)))

lemma LowPoly.mono {f g} (hf:LowPoly f) (hgf:∀ᶠH:ℕ in atTop,g H≤f H) : LowPoly g := by
  obtain ⟨c,h⟩:=hf; exact ⟨c,EventuallyLE.trans hgf h⟩

lemma lp_const (C:ℕ) : LowPoly (fun _=>C) := ⟨1,by simpa only [pow_one] using low_tends.eventually_ge_atTop C⟩
lemma lp_low : LowPoly low := ⟨1,by simp⟩

lemma LowPoly.mul {f g} (hf:LowPoly f) (hg:LowPoly g) : LowPoly (fun H=>f H*g H) := by
  obtain ⟨a,h⟩:=hf; obtain ⟨b,j⟩:=hg; refine ⟨a+b,?_⟩
  filter_upwards [h,j] with H u v; rw [pow_add]; exact Nat.mul_le_mul u v

lemma LowPoly.add {f g} (hf:LowPoly f) (hg:LowPoly g) : LowPoly (fun H=>f H+g H) := by
  obtain ⟨a,hh⟩:=hf; obtain ⟨b,gg⟩:=hg; refine ⟨a+b+1,?_⟩
  filter_upwards [low_tends.eventually_ge_atTop 2,hh,gg] with H he h1 h2
  have u1 := h1.trans (Nat.pow_le_pow_right (by omega : 0 < low H) (Nat.le_add_right a b))
  have u2 := h2.trans (Nat.pow_le_pow_right (by omega : 0 < low H) (Nat.le_add_left b a))
  rw [pow_succ]; nlinarith only [u1,u2,Nat.mul_le_mul_left (low H^(a+b)) he]

lemma LowPoly.pow {f} (hf:LowPoly f) (r:ℕ) : LowPoly (fun H=>(f H)^r) := by
  obtain ⟨c,h⟩:=hf; refine ⟨c*r,h.mono (fun H h=>?_)⟩
  rw [pow_mul]; exact Nat.pow_le_pow_left h r

lemma LowPoly.small {f} (hf:LowPoly f) : Small f := by
  obtain ⟨c,h⟩:=hf
  exact ((upper_small 5 (by decide)).pow c).mono h

lemma lp_w : LowPoly w := lp_low.mono (Eventually.of_forall (w_le_upper 5))

lemma LowPoly.env {f} (hf:LowPoly f) (A:ℕ) : LowPoly (envelope 5 A f) := by
  have ds:=((lp_const 64).mul (lp_w.pow A)).mul (((lp_const 8).mul lp_low).add (lp_const 1))
  exact (((lp_const (10^9)).add hf).add ds).add ((lp_const 16).mul (lp_w.pow 3))

/-- Periods of the form `exp(C w log²w)` fit the low-power budget for *every* `C`. -/
lemma lp_period {f:ℕ→ℕ} {C:ℕ} (h:∀ᶠH:ℕ in atTop, (f H:ℝ)≤Real.exp (C*(w H:ℝ)*Real.log (w H:ℝ)^2)) : LowPoly f := by
  refine lp_low.mono ?_
  filter_upwards [h,scale_tends.eventually (cheap_core C)] with H h1 h2
  have e:(f H:ℝ)<lower 5 (scale H) := h1.trans_lt h2
  have en:f H≤lower 5 (scale H) := by exact_mod_cast e.le
  exact en.trans (Nat.pow_le_pow_right (by decide) (Nat.factorial_le (show scale H+5 ≤ scale H+5+1 by omega)))

/-- Uniform separation holds even after taking fixed powers and combining all the low
host/presentation catalogues whose number of signatures and estimate prices are low-polynomial. -/
lemma LowPoly.below_high {f} (hf:LowPoly f) (k:ℕ) :
    ∀ᶠH:ℕ in atTop,∀q∈tags 10 (scale H),(f H)^k < q := by
  obtain ⟨c,h⟩:=hf
  filter_upwards [h,scale_tends.eventually (Meso17.above (a:=5) (b:=10) (by decide) (c*k))] with H he hi
  intro q hq
  exact (Nat.pow_le_pow_left he k).trans_lt (by rw [←pow_mul]; exact hi.trans (tags_spec hq).2.1)

/-- Exact stage parameter package: enough to pay *unweighted* losses across arbitrary
low-polynomial families by `.paid_pairs`, without circularly pricing divisors of host heights. -/
theorem low_control {f:ℕ→ℕ} (hf:LowPoly f) (A:ℕ) :
    Small (envelope 5 A f) ∧ (∀ k:ℕ,∀ᶠH:ℕ in atTop,∀q∈tags 10 (scale H),
      (8*envelope 5 A f H ^ 8)^k < q) :=
  ⟨(hf.env A).small,fun k=>((lp_const 8).mul ((hf.env A).pow 8)).below_high k⟩

end
end Erdos970.DivEnergy17
