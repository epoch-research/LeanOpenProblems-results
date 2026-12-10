import Submission.Proof.U23
import Submission.Proof.EndCrt28

/-! Uniform pointwise coefficient cap on the polylog-width upper boundary. All
constants are independent of the orthogonal support. No prime number theorem. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.Masked23
open Finset Real
open Erdos970.Harmonic23 (mass mass_sum_harmonic)
noncomputable section

private def g (p : ℕ) : ℝ := ((p:ℝ)-1)⁻¹
private def wt (s : Finset ℕ) : ℝ := ∏ p∈s,g p
private def idw (s : Finset ℕ) : ℕ := ∏ p∈s,p
private def W (s : Finset ℕ) : ℝ := ∑ p∈s, log p /p

private theorem log_idw (s : Finset ℕ) (hs : ∀ p∈s, p.Prime) :
    log (idw s) = ∑ p∈s, log p := by
  rw [idw,Nat.cast_prod,Real.log_prod (fun p h ↦ by exact_mod_cast (hs p h).ne_zero)]

private theorem log_rad_le {n : ℕ} (h : 0<n) : (∑ p∈n.primeFactors, log p) ≤ log n := by
  rw [←log_idw _ (fun _ hp ↦ Nat.prime_of_mem_primeFactors hp)]
  apply log_le_log (by exact_mod_cast prod_pos (fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).pos))
  exact_mod_cast Nat.le_of_dvd h (Nat.prod_primeFactors_dvd n)

/-- A floor-multiple count bounds the weighted prime drift of an arbitrary subset of
primes through `N`. Only distinct prime divisors of an individual `k` are charged. -/
theorem prime_drift (N : ℕ) (s : Finset ℕ) (hN : 0<N) (hs : s⊆N.primesLE) :
    (∑ p∈s, log p/p) ≤ 2*log N := by
  have sums (p) (hp : p∈s) : ((N/p:ℕ):ℝ)*log p = ∑ k∈Ioc 0 N, if p∣k then log p else 0 := by
    rw [←sum_filter,sum_const,Nat.Ioc_filter_dvd_card_eq_div]; simp
  have hprime := fun p (hp:p∈s) ↦ Nat.prime_of_mem_primesLE (hs hp)
  have hlog k (hk : k∈Ioc 0 N) : (∑ p∈s, if p∣k then log p else 0) ≤ log N := by
    have ⟨hk0,hkN⟩ := mem_Ioc.1 hk
    rw [←sum_filter]
    apply le_trans (sum_le_sum_of_subset_of_nonneg (t:=k.primeFactors) (fun p hp ↦
      (hprime _ (mem_filter.1 hp).1).mem_primeFactors (mem_filter.1 hp).2 hk0.ne') (fun p _ _ ↦ log_natCast_nonneg p))
    exact (log_rad_le hk0).trans (log_le_log (by exact_mod_cast hk0) (by exact_mod_cast hkN))
  have sumle : (∑ p∈s, ((N/p:ℕ):ℝ)*log p) ≤ N*log N := by
    rw [sum_congr rfl sums,sum_comm]
    exact (sum_le_sum hlog).trans_eq (by simp)
  have hf (p) (hp : p∈s) : (N:ℝ)*(log p/p) ≤ 2*(((N/p:ℕ):ℝ)*log p) := by
    obtain ⟨Hp,Hpp⟩ := Nat.mem_primesLE.1 (hs hp)
    have hyp : 1 ≤ N / p := Nat.div_pos Hp Hpp.pos
    have hnn : N ≤ 2*(N / p)*p := by
      have hrem := Nat.mod_lt N Hpp.pos
      have heq := Nat.mod_add_div N p
      nlinarith [Nat.mul_le_mul_right p hyp]
    have hc : (N:ℝ) / p ≤ 2 * ((N/p:ℕ):ℝ) := (div_le_iff₀ (by exact_mod_cast Hpp.pos)).2 (by exact_mod_cast hnn)
    calc
      _ = ((N:ℝ)/p)*log p := by ring
      _ ≤ (2*((N/p:ℕ):ℝ))*log p := mul_le_mul_of_nonneg_right hc (log_natCast_nonneg p)
      _ = _ := by ring
  have h := sum_le_sum hf
  rw [←mul_sum,←mul_sum] at h
  apply le_of_mul_le_mul_left (a:=(N:ℝ)) _ (by exact_mod_cast hN)
  linarith only [h,sumle]

private theorem drift_bound (n : ℕ) (hn : 0<n) : W n.primeFactors ≤ 2 * log (1+log n) + 1 := by
  let L : ℝ := 1+log n
  have hn0 : 0<(n:ℝ) := by exact_mod_cast hn
  have hL : 1≤L := by dsimp [L]; linarith [log_natCast_nonneg n]
  have hL0 : 0<L := by linarith
  let N := ⌊L⌋₊
  have hN : 0<N := Nat.le_floor (by simpa only [Nat.reduceSucc, Nat.cast_one] using hL)
  have hsub : (n.primeFactors.filter (·≤N))⊆N.primesLE := fun p hm ↦
    Nat.mem_primesLE.2 ⟨(mem_filter.1 hm).2,Nat.prime_of_mem_primeFactors (mem_filter.1 hm).1⟩
  have hsmall := prime_drift _ _ hN hsub
  have hNle := log_le_log (by exact_mod_cast hN) (Nat.floor_le hL0.le)
  let S := n.primeFactors.filter (fun p ↦ ¬p≤N)
  have hlarge p (hp : p∈S) : log p/p ≤ log p/L := by
    apply div_le_div_of_nonneg_left (log_natCast_nonneg p) hL0
    exact ((Nat.floor_lt hL0.le).1 (lt_of_not_ge (mem_filter.1 hp).2)).le
  have hh := sum_le_sum hlarge
  rw [←sum_div] at hh
  have htot := (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun p _ _ ↦ log_natCast_nonneg p) : (∑ p∈S,log p) ≤ ∑ p∈n.primeFactors,log p).trans (log_rad_le hn)
  have hOne := (div_le_one hL0).2 (htot.trans (by dsimp [L]; linarith : log n≤L))
  have htot := sum_filter_add_sum_filter_not n.primeFactors (·≤N) (fun p ↦ log p/p)
  dsimp only [W,S,L,N] at *
  linarith only [hsmall,hNle,hh,hOne,htot]


private theorem wt_mass {s : Finset ℕ} (hs : ∀ p∈s, p.Prime) : wt s = mass (idw s) := by
  have hsf : Squarefree (idw s) := by
    apply Finset.squarefree_prod_of_pairwise_isCoprime (f:=id) _ (fun p h ↦ (hs p h).squarefree)
    exact fun p hp q hq hpq ↦ Nat.coprime_iff_isRelPrime.1 ((Nat.coprime_primes (hs p hp) (hs q hq)).2 hpq)
  have hf : (idw s).primeFactors = s := Nat.primeFactors_prod hs
  rw [mass,if_pos hsf,Nat.totient_eq_div_primeFactors_mul,Nat.prod_primeFactors_of_squarefree hsf,Nat.div_self (Nat.pos_of_ne_zero hsf.ne_zero),one_mul,hf,wt,Nat.cast_prod, ←prod_inv_distrib]
  apply prod_congr rfl; intro p hp; rw [Nat.cast_sub (hs p hp).one_le,Nat.cast_one]; rfl

private theorem wt_pos {s : Finset ℕ} (hs : ∀ p∈s, p.Prime) : 0 ≤ wt s := by
  rw [wt_mass hs,mass]; split_ifs <;> positivity

private theorem cumul (s : Finset ℕ) : (∑ t∈s.powerset,wt t) = ∏ p∈s, (1+g p) := (prod_one_add s).symm

private theorem mean (s : Finset ℕ) (hs : ∀ p∈s,p.Prime) :
    (∑ t∈s.powerset,wt t * (∑ p∈t,log p)) = (∏ p∈s,(1+g p))*W s := by
  induction s using Finset.induction_on with
  | empty => simp [wt,W]
  | @insert p s hnot ih =>
    have hp := hs _ (mem_insert_self _ _)
    have hss := fun a ha ↦ hs a (mem_insert_of_mem ha)
    have h1 : (1:ℝ)<p := by exact_mod_cast hp.one_lt
    have h0 : (p:ℝ)≠0 := by exact_mod_cast hp.ne_zero
    have gg : g p * (p:ℝ)=1+g p := by unfold g; field_simp [ne_of_gt (sub_pos.2 h1)]; ring
    have hloc (t) (ht : t∈s.powerset) : wt (insert p t) * (∑ a∈insert p t, log a) =
        (g p*log p)*wt t + g p*(wt t*(∑ a∈t,log a)) := by
      have hnt : p∉t := fun h ↦ hnot ((mem_powerset.1 ht) h)
      simp only [wt,prod_insert hnt,sum_insert hnt]; ring
    rw [sum_powerset_insert hnot,sum_congr rfl hloc,sum_add_distrib,←mul_sum,←mul_sum,ih hss,cumul,prod_insert hnot]
    simp only [W,sum_insert hnot]
    field_simp; linear_combination (∏ q∈s,(1+g q))*log p*gg

/-- A finite mass-capture bound sufficient for all boundary coefficients. The argument
conditions the Euler divisor-product model to `log d≤2(1+Σ log p/p)`, losing at most
half its total product; all retained integers are charged to the global harmonic mass. -/
theorem product_drift_bound : ∃ C> (0:ℝ), ∀ (s : Finset ℕ), (∀ p∈s,p.Prime) →
    (∏ p∈s, (p:ℝ)/(p-1)) ≤ C*(1 + ∑ p∈s, log p/p) := by
  obtain ⟨c,hc,he⟩ := mass_sum_harmonic
  refine ⟨2*(c+3),by positivity,fun s hs ↦ ?_⟩
  have hW : 0≤W s := sum_nonneg (fun p _ ↦ div_nonneg (log_natCast_nonneg p) (Nat.cast_nonneg _))
  let A := 2*(1+W s)
  let X := exp A
  have hX : 1≤X := one_le_exp (by dsimp only [A]; linarith)
  let N := ⌊X⌋₊
  have hN : 0<N := Nat.le_floor (by simpa only [Nat.reduceSucc,Nat.cast_one] using hX)
  have hsg (t : Finset ℕ) (ht : t∈s.powerset) := fun p h ↦ hs p (mem_powerset.1 ht h)
  let S := s.powerset.filter (fun t ↦ idw t≤N)
  let T := s.powerset.filter (fun t ↦ ¬idw t≤N)
  have hT (t) (ht:t∈T) : A * wt t ≤ wt t * (∑ p∈t,log p) := by
    have hts := hsg t (mem_filter.1 ht).1
    have hh : X<(idw t:ℝ) := (Nat.floor_lt (by positivity : 0≤X)).1 (lt_of_not_ge (mem_filter.1 ht).2)
    have hh' := log_le_log (exp_pos A) hh.le
    rw [log_exp,log_idw t hts] at hh'
    simpa only [mul_comm (wt t) _] using mul_le_mul_of_nonneg_left hh' (wt_pos hts)
  have hheavy := (sum_le_sum hT).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun t ht _ ↦ mul_nonneg (wt_pos (hsg t ht)) (sum_nonneg fun p _ ↦ log_natCast_nonneg p)))
  rw [mean s hs,←mul_sum] at hheavy
  have hi : Set.InjOn idw ↑S := fun x hx y hy h ↦
    (Nat.primeFactors_prod (hsg x (mem_filter.1 hx).1)).symm.trans ((congrArg Nat.primeFactors h).trans (Nat.primeFactors_prod (hsg y (mem_filter.1 hy).1)))
  have hsub : S.image idw ⊆ Icc 1 N := by
    intro j hj; obtain ⟨t,ht,rfl⟩ := mem_image.1 hj
    exact mem_Icc.2 ⟨prod_pos (fun p hp ↦ (hsg t (mem_filter.1 ht).1 p hp).pos), (mem_filter.1 ht).2⟩
  have hlight : (∑ t∈S,wt t) ≤ harmonic N + c := calc
    _ = ∑ t∈S,mass (idw t) := sum_congr rfl fun t ht ↦ wt_mass (hsg t (mem_filter.1 ht).1)
    _ = ∑ n∈S.image idw, mass n := (sum_image hi).symm
    _ ≤ ∑ n∈Icc 1 N, mass n := sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ ↦ by unfold mass; split_ifs <;> positivity)
    _ ≤ _ := (he N).2
  have hsplit := sum_filter_add_sum_filter_not s.powerset (fun t ↦ idw t≤N) wt
  change (∑ t∈S,wt t)+(∑ t∈T,wt t)=_ at hsplit; rw [cumul] at hsplit
  have hcmp : 2*(∑ t∈T,wt t) ≤ ∏ p∈s,(1+g p) := by
    apply le_of_mul_le_mul_left (a:=1+W s) _ (by linarith)
    have bound := sum_nonneg (s:=s.powerset) (f:=wt) (fun t ht ↦ wt_pos (hsg t ht)); rw [cumul] at bound
    dsimp only [A] at hheavy; nlinarith only [hheavy,bound]
  have hfac p (hp:p∈s) : (p:ℝ)/(p-1)=1+g p := by
    have hx : (1:ℝ)<p := by exact_mod_cast (hs p hp).one_lt
    unfold g; field_simp [ne_of_gt (sub_pos.2 hx)]; ring
  rw [prod_congr rfl hfac]
  have hlog := log_le_log (by exact_mod_cast hN) (Nat.floor_le (by positivity : 0≤X))
  change log (N:ℝ)≤log (exp A) at hlog; rw [log_exp] at hlog
  have h := harmonic_le_one_add_log N
  change _ ≤ 2*(c+3)*(1+W s)
  dsimp only [A] at hlog; nlinarith only [hsplit,hcmp,hlog,h,hlight,mul_nonneg hc.le hW,hW]


/-- Uniform double-log bound on the ratio, including `n=1`. -/
theorem ratio_loglog : ∃ C> (0:ℝ), ∀ n : ℕ, 0<n →
    (n:ℝ)/n.totient ≤ C*(1+log (1+log n)) := by
  obtain ⟨c,hc,he⟩ := product_drift_bound
  refine ⟨2*c,by positivity,fun n hn ↦ ?_⟩
  have hφ := congrArg (fun q : ℚ ↦ (q:ℝ)) (Nat.totient_eq_mul_prod_factors n)
  push_cast at hφ
  have hn0 : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  have hid : (n:ℝ)/n.totient = ∏ p∈n.primeFactors, (p:ℝ)/(p-1) := by
    rw [hφ,div_mul_eq_div_div,div_self hn0,one_div,←prod_inv_distrib]
    apply prod_congr rfl; intro p hp
    have h0 : (p:ℝ)≠0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
    rw [show 1-(p:ℝ)⁻¹ = ((p:ℝ)-1)/p by field_simp,inv_div]
  rw [hid]
  have h := he n.primeFactors (fun _ hp ↦ Nat.prime_of_mem_primeFactors hp)
  have hW := mul_le_mul_of_nonneg_left (drift_bound n hn) hc.le
  dsimp only [W] at hW; linarith only [h,hW]

private theorem posm (d:ℕ) : 0 ≤ mass d := by unfold mass; split_ifs <;> positivity

/-- The cofactor range may be taken with NATURAL floor, yielding a uniform pointwise
bound until `R/d=1`. No assumptions about the shape of the restricted support. -/
theorem lambda_bound : ∃ C> (0:ℝ), ∀ {D : Finset ℕ} {R d : ℕ},
    D⊆Icc 1 R → 0<d → d≤R →
    |lambda D d| ≤ C*((d:ℝ)/d.totient)*(1+log ((R:ℝ)/d)) := by
  obtain ⟨c,hc,he⟩ := mass_sum_harmonic
  refine ⟨1+c,by positivity,fun {D R d} hD hd hdR ↦ ?_⟩
  have hdpos : 0<(d:ℝ) := by exact_mod_cast hd
  have hN := Nat.div_pos hdR hd
  have hlog : log ((R/d:ℕ):ℝ) ≤ log ((R:ℝ)/d) :=
    log_le_log (by exact_mod_cast hN) ((le_div_iff₀ hdpos).2 (by exact_mod_cast Nat.div_mul_le_self R d))
  have hL : 0 ≤ log ((R:ℝ)/d) := log_nonneg ((one_le_div hdpos).2 (by exact_mod_cast hdR))
  have hmass := (he (R/d)).2.trans (add_le_add_left (harmonic_le_one_add_log (R/d)) c)
  let S := (Icc 1 (R/d)).filter (fun m ↦ m*d∈D)
  have hnon m : 0 ≤ maskedMass d.primeFactors m := by unfold maskedMass; split_ifs <;> first | exact le_rfl | exact posm _
  have hle m : maskedMass d.primeFactors m ≤ mass m := by unfold maskedMass; split_ifs <;> first | exact le_rfl | exact posm _
  have hsum := ((sum_le_sum (s:=S) (fun m _ ↦ hle m)).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun m _ _ ↦ posm m))).trans hmass
  have hh : (∑ m∈S,maskedMass d.primeFactors m) ≤ (1+c)*(1+log ((R:ℝ)/d)) := by nlinarith only [hsum,hlog,mul_nonneg hc.le hL]
  have hd' : (d:ℝ)*mass d ≤ d/d.totient := by
    unfold mass; split_ifs <;> first | exact (div_eq_mul_inv ..).symm.le | simp only [mul_zero]; positivity
  rw [lambda_cofactor hD hd,abs_mul,abs_mul,abs_pow, abs_neg,abs_one,one_pow,one_mul,
    abs_of_nonneg (mul_nonneg hdpos.le (posm _)),abs_of_nonneg (sum_nonneg (fun m _ ↦ hnon m))]
  apply (mul_le_mul hd' hh (sum_nonneg (fun m _ ↦ hnon m)) (by positivity)).trans_eq
  ring

/-- Cap the boundary coefficients after freezing the upper level; only a `loglog R`
factor, times the cofactor logarithm, survives. -/
theorem boundary_lambda : ∃ C> (0:ℝ), ∀ {D : Finset ℕ} {X R : ℕ}, D⊆Icc 1 R → 0<X →
    ∀ d∈Icc X R, |lambda D d| ≤ C*(1+log (1+log R))*(1+log ((R:ℝ)/X)) := by
  obtain ⟨a,ha,he⟩ := lambda_bound
  obtain ⟨b,hb,hφ⟩ := ratio_loglog
  refine ⟨a*b,by positivity,fun {D X R} hD hX d hd ↦ ?_⟩
  obtain ⟨hXd,hdR⟩ := mem_Icc.1 hd
  have hd := hX.trans_le hXd
  have hXd' : (X:ℝ)≤d := by exact_mod_cast hXd
  have hd' : (0:ℝ)<d := by exact_mod_cast hd
  have hX' : (0:ℝ)<X := by exact_mod_cast hX
  have hdR' : (d:ℝ)≤R := by exact_mod_cast hdR
  have hlog := log_le_log (show 0<1+log d by linarith [log_natCast_nonneg d]) (add_le_add_right (log_le_log hd' hdR') 1)
  have hlog' := log_le_log (div_pos (hd'.trans_le hdR') hd') (div_le_div_of_nonneg_left (Nat.cast_nonneg R) hX' hXd')
  have h0 : 0≤log ((R:ℝ)/d) := log_nonneg ((one_le_div hd').2 hdR')
  have h1 : 0≤log (1+log R) := log_nonneg (by linarith [log_natCast_nonneg R])
  apply (he hD hd hdR).trans
  have hphi := (hφ d hd).trans (mul_le_mul_of_nonneg_left (add_le_add_right hlog 1) hb.le)
  have hh := mul_le_mul (mul_le_mul_of_nonneg_left hphi ha.le) (add_le_add_right hlog' 1) (by linarith : 0≤1+log ((R:ℝ)/d)) (by positivity)
  linarith only [hh]

#print axioms product_drift_bound
#print axioms ratio_loglog
#print axioms boundary_lambda
end
end Erdos970.Masked23
