import Submission.Proof.DivEnergy17
/-! Fiscal lemmas for the actual deletion book. All exponents are fixed ahead of selecting
an offending row or dyadic pair. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.BookCost17
set_option exponentiation.threshold 512
open Finset Filter Meso17 ShelfFiscal17 DivEnergy17 ShellPrice17
noncomputable section

lemma telescope (b:ℕ) : ∏p∈Icc 2 (b+1),(1-(p:ℝ)⁻¹) = ((b+1:ℕ):ℝ)⁻¹ := by
  induction b with
  | zero => norm_num
  | succ b ih =>
    rw [prod_Icc_succ_top (by omega),ih]
    push_cast; field_simp; ring

lemma volume_lower (S:Finset ℕ) {b:ℕ} (sup:∀p∈S,p.Prime ∧ p≤b) :
    1 ≤ (b+1:ℝ)*∏p∈S,(1-(p:ℝ)⁻¹) := by
  have sub : S ⊆ Icc 2 (b+1) := fun p h=>mem_Icc.mpr ⟨(sup p h).1.two_le,(sup p h).2.trans (Nat.le_succ _)⟩
  have h := prod_le_prod_of_subset_of_le_one (f:=fun p:ℕ=>1-(p:ℝ)⁻¹) sub
    (fun p hp=>by
      have h:(1:ℝ)≤p := by exact_mod_cast (show 1≤p by have := (mem_Icc.mp hp).1; omega)
      exact sub_nonneg.mpr (inv_le_one_of_one_le₀ h))
    (fun p _ _=>by linarith [inv_nonneg.mpr (Nat.cast_nonneg (α:=ℝ) p)])
  rw [telescope,Nat.cast_add_one,←one_div,div_le_iff₀ (by positivity),mul_comm] at h; exact h

/-- Comparing true natural-interval population with its model only needs a cheap lower
bound in this ledger. -/
lemma population {A b d:ℕ} {v:ℝ} (hv : 1 ≤ (b+1:ℝ)*v) (hd:(A:ℝ)*v/2≤d) : A ≤ 2*(b+1)*d := by
  exact_mod_cast (show (A:ℝ) ≤ 2*(b+1:ℝ)*d by
    nlinarith only [mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α:=ℝ) A),
      mul_le_mul_of_nonneg_left hd (show 0≤(b+1:ℝ) by positivity)])

/-- The cloud-exception expression in `Catalog.cloudBudget`, with every key's true
height bounded by `N` and its output price already paid. No global divisor bound occurs. -/
theorem cloud {ι κ γ:Type*} (I:Finset ι) (J:Finset κ) (K:ι→κ→Finset γ) (Q:ι→Finset ℕ)
    (X:ι→κ→γ→Finset ℕ) {L N A B d e b:ℕ} (l2:2 ≤ L)
    (ci:I.card ≤ L) (cj:J.card ≤ L) (ck:∀i∈I,∀j∈J,(K i j).card ≤ L)
    (cq:∀i∈I,(Q i).card ≤ L) (ht: N≤L*A*B) (ltop:1+Real.log (N:ℝ) ≤ L)
    (xp:∀i∈I,∀j∈J,∀k∈K i j,X i j k ⊆ Icc 1 N ∧ (L^12)^2*(X i j k).card ≤ N)
    (bl:b+1 ≤ L) (dpop:A ≤ 2*(b+1)*d) (epop:B ≤ 2*(b+1)*e) :
    (∑i∈I, (Q i).card * ∑j∈J,∑k∈K i j,∑n∈X i j k,n.divisors.card) ≤ d*e := by
  let F (i:ι) (j:κ) : ℝ := ∑k∈K i j,∑n∈X i j k,(n.divisors.card:ℝ)
  have pp (i) (ii:i∈I) (j) (jj:j∈J) : (L:ℝ)^12*F i j ≤ (L:ℝ)^3 * N := by
    dsimp only [F]; rw [mul_sum]
    have co (k) (hk:k∈K i j) : (L:ℝ)^12*(∑n∈X i j k,(n.divisors.card:ℝ)) ≤ (N:ℝ)*L^2 := by
      have cc:=charge _ (xp i ii j jj k hk).1 (xp i ii j jj k hk).2
      push_cast at cc
      exact cc.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ltop _) (by positivity))
    apply (sum_le_sum co).trans
    rw [sum_const,nsmul_eq_mul]
    have c:((K i j).card:ℝ) ≤ L := by exact_mod_cast ck i ii j jj
    nlinarith only [mul_le_mul_of_nonneg_right c (show 0≤(N:ℝ)*L^2 by positivity)]
  have qq(i) (hi:i∈I) : (L:ℝ)^12*(((Q i).card:ℝ)*∑j∈J,F i j) ≤ (L:ℝ)^5*N := by
    rw [mul_left_comm, mul_sum]
    calc _ ≤ ((Q i).card:ℝ)*∑_∈J,((L:ℝ)^3*N) := mul_le_mul_of_nonneg_left (sum_le_sum (pp i hi)) (by positivity)
         _ ≤ _ := by
           rw [sum_const,nsmul_eq_mul]
           have c1:((Q i).card:ℝ)≤L := by exact_mod_cast cq i hi
           have c2:(J.card:ℝ)≤L := by exact_mod_cast cj
           calc _ ≤ (L:ℝ)*(L*(L^3*N)) := by gcongr
                _ = _ := by ring
  let raw:=∑i∈I, (Q i).card * ∑j∈J,∑k∈K i j,∑n∈X i j k,n.divisors.card
  change raw ≤ d*e
  have norm: ((L^12*raw:ℕ):ℝ) ≤ (L:ℝ)^6*N := by
    dsimp only [raw]; push_cast; rw [mul_sum]
    apply (sum_le_sum qq).trans
    rw [sum_const,nsmul_eq_mul]
    have c:(I.card:ℝ) ≤ L := by exact_mod_cast ci
    nlinarith only [mul_le_mul_of_nonneg_right c (show 0≤(L:ℝ)^5*N by positivity)]
  have pre:L^12*raw ≤ L^6*N := by exact_mod_cast norm
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by omega : 0 < L) : 0 < L^12)
  apply pre.trans
  calc L^6*N ≤ L^6*(L*(2*L*d)*(2*L*e)) := Nat.mul_le_mul_left _ (ht.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (dpop.trans (by gcongr))) (epop.trans (by gcongr))))
       _ = (4*L^9)*(d*e) := by ring
       _ ≤ _ := by
         apply Nat.mul_le_mul_right
         calc _ ≤ L^3*L^9 := Nat.mul_le_mul_right _ (by nlinarith [Nat.pow_le_pow_left l2 3])
              _ = _ := by ring

/-- Uniform maximum of the divisor count on a polynomial height range. -/
def tauTop (K H:ℕ) := (Icc 0 (H^K)).sup (fun d:ℕ=>d.divisors.card)

lemma tauTop_le {K H n:ℕ} (le:n≤H^K) : n.divisors.card ≤ tauTop K H :=
  le_sup (f:=fun d:ℕ=>d.divisors.card) (mem_Icc.mpr ⟨Nat.zero_le n,le⟩)

lemma tauTop_small (K:ℕ)
    (pf:∀m:ℕ,0 < m → ∃C:ℕ,∀n:ℕ,n.divisors.card^m ≤ C*(n+1)) : Small (tauTop K) := by
  intro j
  by_cases h0 : j=0
  · simpa [h0] using eventually_ge_atTop (1:ℕ)
  let p:=K+1
  obtain ⟨C,b⟩:=pf (j*p) (Nat.mul_pos (by omega) (Nat.succ_pos _))
  filter_upwards [eventually_ge_atTop (max 2 (2*C))] with H h
  have he: 0 < H := by omega
  have h' : (2*C)≤H := (le_max_right ..).trans h
  obtain ⟨n,nd,ne⟩:=exists_mem_eq_sup (Icc 0 (H^K)) (nonempty_Icc.mpr (Nat.zero_le _)) (fun x:ℕ=>x.divisors.card)
  unfold tauTop; rw [ne]
  have nle := (mem_Icc.mp nd).2
  apply (Nat.pow_le_pow_iff_left (n:=p) (Nat.succ_ne_zero K)).mp
  rw [←pow_mul,pow_succ]
  have t : 1 ≤ H^K := Nat.one_le_pow _ _ he
  have le:C*(n+1) ≤ (2*C)*H^K := by nlinarith only [Nat.mul_le_mul_left C nle,Nat.mul_le_mul_left C t]
  exact (b n).trans (le.trans (by rw [mul_comm]; exact Nat.mul_le_mul_left _ h'))

/-- Cross-ratio obstructions cost zero density even for many presentations with the same
reduced ratio (only determinants of *distinct* ratios are counted in the deletion theorem). -/
def obcap (K:ℕ) (F:ℕ→ℕ) (H:ℕ) := (F H)^2*(F H+1)^2*tauTop K H

lemma obcap_small {F:ℕ→ℕ} (hf:Small F) {K:ℕ} (ht:Small (tauTop K)) : Small (obcap K F) :=
  ((hf.pow 2).mul ((hf.add (small_const 1)).pow 2)).mul ht

lemma cross_bound {H K N J G:ℕ} (hH:2≤H) (nH:N≤H^K) (ju:J≤H) (G8:8*G^8 ≤ H)
    (f f':ℕ×ℤ) (u:f.1≤4*G^8) (u':f'.1≤4*G^8)
    (a:f.2.natAbs≤8*N*G^8) (a':f'.2.natAbs≤8*N*G^8) {q r:ℕ} (hq:q≤J) (hr:r≤J) :
    (((f.1:ℤ)*f'.2-(f'.1:ℤ)*f.2).natAbs*q*r) ≤ H^(K+5) := by
  have bu:f.1≤H := by omega
  have bu':f'.1≤H := by omega
  have ba:f.2.natAbs≤H^K*H := a.trans (by have := Nat.mul_le_mul nH G8; nlinarith only [this])
  have ba':f'.2.natAbs≤H^K*H := a'.trans (by have := Nat.mul_le_mul nH G8; nlinarith only [this])
  have hh:=Int.natAbs_sub_le ((f.1:ℤ)*f'.2) ((f'.1:ℤ)*f.2)
  simp only [Int.natAbs_mul,Int.natAbs_natCast] at hh
  calc _ ≤ (H*(H^K*H)+H*(H^K*H))*H*H := Nat.mul_le_mul (Nat.mul_le_mul
              (hh.trans (Nat.add_le_add (Nat.mul_le_mul bu ba') (Nat.mul_le_mul bu' ba))) (hq.trans ju)) (hr.trans ju)
       _ = 2*(H^K*H^4) := by ring
       _ ≤ H*(H^K*H^4) := Nat.mul_le_mul_right _ hH
       _ = _ := by rw [pow_add]; ring

lemma negligible_obstruction {O L:ℕ→ℕ} (hO:Small O) (hL:Small L) (K:ℕ) (hk:0 < K) {α:ℝ} (ha:0 < α) :
    ∀ᶠH:ℕ in atTop,∀ A B d e:ℕ, H≤A^K → H≤B^K → A≤2*L H*d → B≤2*L H*e →
    ((O H:ℕ):ℝ)*((d:ℝ)+e) ≤ α/4*d*e := by
  obtain ⟨c,hh⟩:=exists_nat_ge (8/α)
  have cc:8≤(c:ℝ)*α := (div_le_iff₀ ha).mp hh
  have s:=(((small_const c).mul hO).mul ((small_const 2).mul hL)).relative hk 1
  filter_upwards [s,eventually_ge_atTop 1] with H lim Hpos
  intro A B d e hA hB hd he
  have le' (z F:ℕ) (bnd:H≤F^K) (pop:F≤2*L H*z) : c*O H≤z := by
    have h:=lim F bnd; simp only [pow_one] at h
    by_cases p: 0 < L H
    · apply Nat.le_of_mul_le_mul_right (by simpa only [mul_comm (2*L H)] using h.trans pop) (Nat.mul_pos (by decide) p)
    · have lz : L H=0 := by omega
      rw [lz,mul_zero,zero_mul] at pop
      have F0:=Nat.le_zero.mp pop
      rw [F0,zero_pow hk.ne'] at bnd; omega
  have c1:(c:ℝ)*(O H:ℝ)≤d := by exact_mod_cast le' d A hA hd
  have c2:(c:ℝ)*(O H:ℝ)≤e := by exact_mod_cast le' e B hB he
  have l1:8*(O H:ℝ) ≤ α*d := by nlinarith only [mul_le_mul_of_nonneg_right cc (Nat.cast_nonneg (α:=ℝ) (O H)),mul_le_mul_of_nonneg_left c1 ha.le]
  have l2:8*(O H:ℝ) ≤ α*e := by nlinarith only [mul_le_mul_of_nonneg_right cc (Nat.cast_nonneg (α:=ℝ) (O H)),mul_le_mul_of_nonneg_left c2 ha.le]
  nlinarith only [mul_le_mul_of_nonneg_right l1 (Nat.cast_nonneg (α:=ℝ) e),mul_le_mul_of_nonneg_right l2 (Nat.cast_nonneg (α:=ℝ) d)]

/-- Global rental parameter for all per-key paid graphs. The caller need only price the
number of dictionary keys and the ratio `N/(A B)` by `M`. -/
def lease (j:ℕ) (M:ℕ→ℕ) (H:ℕ) := 10^9 + M H + low H + (w H+1)^(j+10)
def rent (j:ℕ) (M:ℕ→ℕ) (H:ℕ) := (lease j M H)^12
def price (j:ℕ) (M:ℕ→ℕ) := envelope 5 (j+2) (rent j M)
def formCap (j:ℕ) (M:ℕ→ℕ) (H:ℕ) := (lease j M H+price j M H+1)^8

lemma lease_poly {M} (h:LowPoly M) (j:ℕ) : LowPoly (lease j M) :=
  (((lp_const (10^9)).add h).add lp_low).add ((lp_w.add (lp_const 1)).pow _)
lemma price_poly {M} (h:LowPoly M) (j:ℕ) : LowPoly (price j M) :=
  ((lease_poly h j).pow 12).env _
lemma formCap_poly {M} (h:LowPoly M) (j:ℕ) : LowPoly (formCap j M) :=
  (((lease_poly h j).add (price_poly h j)).add (lp_const 1)).pow _

lemma lease_nat {g:ℕ} (hg:0 < g) (j:ℕ) (M:ℕ→ℕ) (H:ℕ) :
    let v:=gridW g H
    let L:=lease j M H
    10^9≤L ∧ M H≤L ∧ low H≤L ∧ v^2+1≤L ∧ v^3+1≤L ∧ v^j≤L := by
  dsimp only
  have a:=gridW_le hg H
  let v:=gridW g H
  let W:=w H+1
  have hW:0<W := Nat.succ_pos _
  have vb : v ≤ W := a.trans (Nat.le_succ _)
  have bound (i:ℕ) (ii:i≤j+10) : v^i≤W^(j+10) := (Nat.pow_le_pow_left vb _).trans (Nat.pow_le_pow_right hW ii)
  dsimp only [lease]
  have h1:=bound 2 (by omega); have h2:=bound 3 (by omega); have h3:=bound j (by omega)
  dsimp only [v,W] at h1 h2 h3; omega

lemma bands_size (H:ℕ) : (band 5 H).card≤low H := by
  unfold band
  calc _ ≤ (scale H+5+1).factorial := by rw [Nat.card_Ico]; exact Nat.sub_le _ _
       _ ≤ _ := (Nat.le_of_lt Nat.lt_two_pow_self).trans (Nat.pow_le_pow_left (by decide:2≤16) _)

lemma pool_size (H:ℕ) : (tags 5 (scale H)).card≤low H := card_tags ..
lemma shell_card {H i:ℕ} (ii:i∈band 5 H) : (shell i).card≤low H := by
  apply (card_le_card (show shell i ⊆ tags 5 (scale H) from fun p hp=>mem_biUnion.mpr ⟨i,ii,hp⟩)).trans (pool_size H)
lemma radius_low {H i:ℕ} (ii:i∈band 5 H) : radius i≤low H := (shell_bounds ii).2
lemma qlevel {i q:ℕ} (hq:q∈shell i) : radius i<q ∧ q≤8*radius i := by
  obtain ⟨_,l,u⟩:=shell_info hq; rw [pow_succ] at u; dsimp only [radius]; omega

def threshold (g j H:ℕ):ℝ := ((gridW g H:ℝ)^(j+2))⁻¹

lemma thresholds {g:ℕ} (hg:0 < g) (j:ℕ) {α:ℝ} (ha:0 < α) : ∀ᶠ H:ℕ in atTop,
    0≤threshold g j H ∧ ∀ t:ℕ,t≤(gridW g H)^j → 9*(8:ℝ)*t*threshold g j H≤α/16 := by
  have htop: Tendsto (fun H=> (gridW g H:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp (grid_tends hg)
  filter_upwards [htop.eventually_ge_atTop (max 1 (1152/α))] with H u
  let v:ℝ:=gridW g H
  have u1:1≤v := (le_max_left ..).trans u
  have ub:1152 ≤ v*α := (div_le_iff₀ ha).mp ((le_max_right ..).trans u)
  have v0:0 < v := by linarith
  constructor
  · unfold threshold; positivity
  · intro t h
    have c : (t:ℝ)≤v^j := by dsimp only [v]; exact_mod_cast h
    change 9*8*(t:ℝ)*(v^(j+2))⁻¹ ≤ α/16
    rw [←div_eq_mul_inv,div_le_iff₀ (by positivity),pow_add]
    nlinarith only [c,mul_le_mul_of_nonneg_right (le_trans ub (by nlinarith only [mul_le_mul_of_nonneg_right u1 (mul_nonneg v0.le ha.le)] : v*α≤v^2*α)) (pow_nonneg v0.le j)]

lemma form_cap {I J maxKeys units G L:ℕ} (cI:I≤L) (cJ:J≤L) (cMax:maxKeys≤L) (u:units≤G^3) :
    I*J*maxKeys*units ≤ (L+G+1)^8 := by
  let x:=L+G+1
  have l : L≤x := by dsimp [x]; omega
  have g : G≤x := by dsimp [x]; omega
  have x0:0<x := by dsimp [x]; omega
  calc _ ≤ x*x*x*x^3 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (cI.trans l) (cJ.trans l)) (cMax.trans l)) (u.trans (Nat.pow_le_pow_left g _))
       _ = x^6 := by ring
       _ ≤ _ := Nat.pow_le_pow_right x0 (by decide)

attribute [local irreducible] w low band upper lower head scale gridW meshBase tags lease price envelope rent formCap tauTop obcap threshold

/-- Fiscal conditions uniform in the two microscopic sets of signed residue labels and the
macroscopic box. Takes all actual arm measures, not density surrogates. -/
structure Setup (g j s K:ℕ) (M:ℕ→ℕ) (α:ℝ) (H:ℕ) : Prop where
  outer : 2≤H
  depth : 2≤(gridW g H)^2
  height : 8*(price j M H)^8 ≤ H
  low_le : low H≤H
  pool_mass : 256 ≤ α*Meso17.harm (tags 5 (scale H))
  pool_separate : ∀p∈tags 5 (scale H),(gridW g H)^2 < p
  slot_price : ∀A:ℕ,H≤A^K → ((gridW g H)^2)^384 ≤ A ∧
    ∀i∈band 5 H,((gridW g H)^2)^384 * radius i ≤ A
  concentration : ∀A:ℕ,H≤A^K → ∀z:ℝ,1≤((gridW g H)^2+1:ℝ)*z →
    1600*(((gridW g H)^2:ℕ):ℝ)^(64*(s+2))*((tags 5 (scale H)).card+1:ℝ)^2 ≤ α*(A*z)
  th0 : 0≤threshold g j H
  th_light : ∀t:ℕ,t≤(gridW g H)^j → 9*(8:ℝ)*t*threshold g j H≤α/16
  log_cap : ∀N:ℕ,0<N → N≤H^K → 1+Real.log (N:ℝ)≤lease j M H
  cross_price : ∀A B d e:ℕ,H≤A^K → H≤B^K → A ≤ 2*(lease j M H)*d → B ≤ 2*(lease j M H)*e →
    ((obcap (K+5) (formCap j M) H:ℕ):ℝ)*((d:ℝ)+e) ≤ α/4*d*e

/-- All fixed accuracy and root exponents may be chosen before `H`. The global subpower
divisor law is only used for cross-representation obstructions, *not* for exceptional heights. -/
theorem setup {g K:ℕ} (hg:0 < g) (hk:0 < K) (j s:ℕ) {M:ℕ→ℕ} (hm:LowPoly M) {α:ℝ} (ha:0 < α)
    (tau:Small (tauTop (K+5))) : ∀ᶠH:ℕ in atTop,Setup g j s K M α H := by
  obtain ⟨C,co⟩:=exists_nat_ge (1/α)
  have cc:1 ≤ (C:ℝ)*α := (div_le_iff₀ ha).mp co
  let V:=fun H=>gridW g H
  let L:=lease j M
  let fac:=fun H=>C*1600*(L H)^(64*(s+2))*(L H+1)^2*(L H)
  have ls : Small L := (lease_poly hm j).small
  have fs : Small fac := ((((small_const (C*1600)).mul (ls.pow _)).mul ((ls.add (small_const 1)).pow _))).mul ls
  have dep:=((ls.pow 384).mul lp_low.small).relative hk 1
  have big := ((lp_const 8).mul ((price_poly hm j).pow 8)).small 1
  have mass := (tags_mass_tendsto 5).comp scale_tends
  have obs := negligible_obstruction (obcap_small (formCap_poly hm j).small tau) ls K hk ha
  have Pbig : ∀ᶠH:ℕ in atTop,(w H)^2 < lower 5 (scale H) := by
    filter_upwards [scale_tends.eventually (above_wheel (a:=5) (by decide) 2)] with H h
    calc (w H)^2 ≤ (2^(w H))^2 := Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_two_pow_self) _
         _ = 2^(2*wheel (scale H)) := by unfold w; rw [←pow_mul,mul_comm]
         _ < _ := h
  filter_upwards [eventually_ge_atTop 2,(grid_tends hg).eventually_ge_atTop (max 2 K),
    big,lp_low.small 1,Pbig,dep,fs.relative hk 1,mass.eventually_ge_atTop (256/α),thresholds hg j ha,
    log_outer_grid hg,obs] with H H2 vh hG hlow hp hd hf hmass hth hl ho
  obtain ⟨l0,_,lU,lV1,lV3,_⟩:=lease_nat hg j M H
  have vge : 2 ≤ gridW g H := (le_max_left ..).trans vh
  have Upos : 0 < low H := by unfold low; exact (show 0 < gridW g H by omega).trans_le ((gridW_le hg H).trans (w_le_upper 5 H))
  have v2:2 ≤ ((gridW g H)^2) := by nlinarith only [Nat.pow_le_pow_left vge 2]
  refine ⟨H2,v2,by simpa only [pow_one] using hG,by simpa only [pow_one] using hlow,?_,?_,?_,?_,hth.1,hth.2,?_,ho⟩
  · change 256/α ≤ Meso17.harm (tags 5 (scale H)) at hmass
    linarith only [(div_le_iff₀ ha).mp hmass]
  · intro p hq
    exact ((Nat.pow_le_pow_left (gridW_le hg H) 2).trans_lt hp).trans (tags_spec hq).2.1
  · intro A hA
    have dd: (L H)^384*low H ≤ A := by simpa only [pow_one] using hd A hA
    have core : (gridW g H)^2 ≤ L H := by exact (Nat.le_succ _).trans lV1
    constructor
    ·
      exact (Nat.pow_le_pow_left core _).trans ((Nat.le_mul_of_pos_right _ Upos).trans dd)
    · intro i hi
      exact (Nat.mul_le_mul (Nat.pow_le_pow_left core _) (radius_low hi)).trans dd
  · intro A hA z hz
    let b:ℕ := (gridW g H)^2
    let p:ℕ := (tags 5 (scale H)).card
    have bu : b≤L H := by dsimp only [b]; change (gridW g H)^2+1≤L H at lV1; omega
    have pu : p≤L H := (pool_size H).trans lU
    have r : C*1600*b^(64*(s+2))*(p+1)^2*(b+1)≤A := by
      apply le_trans _ (show fac H ≤ A by simpa only [pow_one] using hf A hA)
      dsimp only [fac]; gcongr
    have r' : (C:ℝ)*(1600*(b:ℝ)^(64*(s+2))*(p+1:ℝ)^2)*(b+1:ℝ)≤A := by push_cast at *; nlinarith only [show (C:ℝ)*1600*b^(64*(s+2))*(p+1:ℝ)^2*(b+1:ℝ)≤A by exact_mod_cast r]
    let T:ℝ := 1600*(b:ℝ)^(64*(s+2))*(p+1:ℝ)^2
    change T ≤ α*((A:ℝ)*z)
    change (C:ℝ)*T*(b+1:ℝ) ≤ A at r'
    have hz' : 1≤((b:ℝ)+1)*z := by dsimp only [b]; push_cast; exact hz
    have z0 : 0 ≤ z := by by_contra! neg; linarith only [mul_nonpos_of_nonneg_of_nonpos (show 0≤(b:ℝ)+1 by positivity) neg.le,hz']
    have t0:0≤T := by dsimp only [T]; positivity
    have f1:=mul_le_mul_of_nonneg_left hz' (mul_nonneg (Nat.cast_nonneg (α:=ℝ) C) t0)
    have f2:=mul_le_mul_of_nonneg_right r' z0
    have f3:(C:ℝ)*T≤(A:ℝ)*z := by nlinarith only [f1,f2]
    nlinarith only [mul_le_mul_of_nonneg_right cc t0,mul_le_mul_of_nonneg_left f3 ha.le]
  · intro N npos nhi
    have kb:= (le_max_right ..).trans vh
    have e:=Real.log_le_log (by exact_mod_cast npos : 0 < (N:ℝ)) (by exact_mod_cast nhi : (N:ℝ) ≤ (H:ℝ)^K)
    rw [Real.log_pow] at e
    have h1 : Real.log (N:ℝ) ≤ (gridW g H:ℝ)^3 := by
      nlinarith only [e,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) K),mul_le_mul_of_nonneg_right (by exact_mod_cast kb : (K:ℝ)≤gridW g H) (sq_nonneg (gridW g H:ℝ))]
    have h2 : (gridW g H:ℝ)^3+1 ≤ lease j M H := by exact_mod_cast lV3
    linarith only [h1,h2]

end
end Erdos970.BookCost17
