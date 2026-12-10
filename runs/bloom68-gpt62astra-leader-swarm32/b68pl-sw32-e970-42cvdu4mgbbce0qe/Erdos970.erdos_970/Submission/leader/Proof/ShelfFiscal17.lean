import Submission.Proof.ShellPrice17
/-! Simultaneous scale and exceptional-point pricing for all finite heavy-parent groups.
A single subpower parameter dominates dictionary, multiplicity and prescribed fiscal losses. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.ShelfFiscal17
open Finset Filter Meso17 ShellPrice17 Curve17 Present17
open scoped Topology
noncomputable section

/-- Integer-height, integer-cost form of `H^o(1)`. -/
def Small (f:ℕ→ℕ) : Prop := ∀r:ℕ,∀ᶠ H:ℕ in atTop,(f H)^r ≤ H

lemma Small.mono {f g} (hf:Small f) (hgf:∀ᶠH:ℕ in atTop,g H ≤ f H) : Small g := by
  intro r; filter_upwards [hf r,hgf] with _ h m; exact (Nat.pow_le_pow_left m r).trans h

lemma small_const (C:ℕ) : Small (fun _=>C) := fun r=>eventually_ge_atTop (C^r)

lemma Small.max {f g} (hf:Small f) (hg:Small g) : Small (fun H=>Max.max (f H) (g H)) := by
  intro r; filter_upwards [hf r,hg r] with H h1 h2; rcases le_total (f H) (g H) with e|e
  · rwa [max_eq_right e]
  · rwa [max_eq_left e]

lemma Small.pow {f} (hf:Small f) (r:ℕ) : Small (fun H=>(f H)^r) := by
  intro n; simpa only [←pow_mul] using hf (r*n)

lemma Small.mul {f g} (hf:Small f) (hg:Small g) : Small (fun H=>f H * g H) := by
  refine ((hf.max hg).pow 2).mono (Eventually.of_forall (fun H=>?_))
  rw [sq]; exact Nat.mul_le_mul (le_max_left ..) (le_max_right ..)

lemma Small.add {f g} (hf:Small f) (hg:Small g) : Small (fun H=>f H + g H) := by
  refine ((small_const 2).mul (hf.max hg)).mono (Eventually.of_forall (fun H=>?_))
  have e1:=le_max_left (f H) (g H); have e2:=le_max_right (f H) (g H); omega

/-- Uniformly for all instances at a given height, not merely a selected sequence. -/
lemma Small.relative {f} (hf:Small f) {K:ℕ} (hK:0 < K) (r:ℕ) :
    ∀ᶠH:ℕ in atTop,∀N:ℕ,H ≤ N^K → (f H)^r ≤ N := by
  filter_upwards [hf (r*K)] with H h N n
  rw [pow_mul] at h; exact (Nat.pow_le_pow_iff_left hK.ne').mp (h.trans n)

def w (H:ℕ) := wheel (scale H)

def band (a H:ℕ) := Ico (scale H+a).factorial (scale H+a+1).factorial

lemma wheeltop : Tendsto w atTop atTop := by
  have hw : Tendsto wheel atTop atTop := tendsto_atTop.mpr (fun b=>
    (eventually_ge_atTop b).mono (fun n hn=> hn.trans n.self_le_factorial))
  exact hw.comp scale_tends

lemma log_outer : ∀ᶠH:ℕ in atTop,Real.log (H:ℝ) ≤ (w H:ℝ)^2 := by
  have lim:=Meso17.wheel_price.eventually (lt_mem_nhds (show (1/2:ℝ)<1 by norm_num))
  have hp := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_gt_atTop 1
  filter_upwards [lim,hp] with H h hL
  change 1/2 < Real.log (w H:ℝ)/Real.log (Real.log (H:ℝ)) at h
  change (1:ℝ)< Real.log (H:ℝ) at hL
  have w0:0<(w H:ℝ) := by dsimp [w,wheel]; positivity
  have hb := (lt_div_iff₀ (Real.log_pos hL)).mp h
  apply (Real.log_le_log_iff (zero_lt_one.trans hL) (by positivity)).mp
  rw [Real.log_pow]; norm_num1; linarith only [hb]

lemma upper_small (a:ℕ) (ha:a+1<16) : Small (fun H=>upper a (scale H)) := by
  intro r; filter_upwards [scale_tends.eventually (small_relative ha r),eventually_ge_atTop (head 0)] with H h e
  exact h.le.trans (scale_covers H e).1

lemma w_le_upper (a H:ℕ) : w H ≤ upper a (scale H) := by
  apply (Nat.factorial_le (show scale H ≤ scale H+a+1 by omega)).trans
  exact (Nat.le_of_lt Nat.lt_two_pow_self).trans (Nat.pow_le_pow_left (by decide:2≤16) _)

lemma w_small : Small w := (upper_small 5 (by decide)).mono (Eventually.of_forall (w_le_upper 5))

lemma shell_bounds {a H i:ℕ} (hi:i∈band a H) :
    lower a (scale H) ≤ radius i ∧ radius i≤upper a (scale H) := by
  obtain ⟨lo,top⟩:=mem_Ico.mp hi
  constructor
  · exact (Nat.pow_le_pow_right (by decide:0<16) lo).trans (Nat.le_mul_of_pos_left _ (by decide))
  · have e:=Nat.pow_le_pow_right (by decide:0<16) (Nat.succ_le_of_lt top)
    rw [pow_succ] at e; dsimp only [radius,upper]; omega

lemma deep_shells (a:ℕ) (ha:0 < a) (c:ℕ) : ∀ᶠH:ℕ in atTop,∀i∈band a H,
    15 ≤ i ∧ (w H)^c ≤ radius i := by
  filter_upwards [scale_tends.eventually_ge_atTop 15,scale_tends.eventually (above_wheel ha c)] with H h hl
  intro i hi
  obtain ⟨ab,_⟩:=mem_Ico.mp hi
  refine ⟨h.trans ((Nat.le_add_right ..).trans ((scale H+a).self_le_factorial.trans ab)),?_⟩
  apply le_trans _ (hl.le.trans (shell_bounds hi).1)
  calc (w H)^c ≤ (2^(w H))^c := Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_two_pow_self) c
       _ = (2:ℕ)^(c*wheel (scale H)) := by rw [←pow_mul,mul_comm]; rfl

lemma cube {N:ℕ} (hN:0 < N) : N ≤ (Nat.nthRoot 3 N+1)^3 ∧ (Nat.nthRoot 3 N+1)^3 ≤ 8*N := by
  have r0 : 1 ≤ Nat.nthRoot 3 N := (Nat.le_nthRoot_iff (by decide)).mpr (by simpa only [one_pow] using (show 1 ≤ N by omega))
  refine ⟨(Nat.lt_pow_nthRoot_add_one (by decide) _).le,?_⟩
  calc _ ≤ (2*Nat.nthRoot 3 N)^3 := Nat.pow_le_pow_left (by omega) _
       _ = 8*(Nat.nthRoot 3 N)^3 := by ring
       _ ≤ _ := Nat.mul_le_mul_left 8 (Nat.pow_nthRoot_le_iff.mpr (Or.inl (by decide)))

/-- For an integer accuracy exponent the real norm price follows from a plain per-list
bound. `8` is the expansion factor of the actual Chebyshev prime shells. -/
lemma pay_degree {w A R h L N:ℕ} (hw:100000 ≤ w) (hh:0 < h) (hh':h ≤ w^A)
    (hc:L*w^(2*A+8) ≤ 8*R) (core:w^(2*A+8) ≤ R) (ln:Real.log (N:ℝ)≤(w:ℝ)^3) :
    32*(h:ℝ)*(degree h L+1)*(1+Real.log (N:ℝ)) ≤ R := by
  let M:=w^(2*A+3)
  have M0 : 0 < M := by dsimp only [M]; positivity
  have wm : w^(2*A+8)=M*w^5 := by rw [show 2*A+8=(2*A+3)+5 by omega,pow_add]
  have w5 : 37440 ≤ w^5 := by
    have w1:=Nat.pow_le_pow_right (n:=w) (by omega) (by decide : 1≤5); simp only [pow_one] at w1; omega
  have cost : 4160*(L+1)*M ≤ R := by
    have h1 : (L+1)*(M*w^5) ≤ 9*R := by rw [←wm,Nat.add_mul,one_mul]; omega
    have h2:=Nat.mul_le_mul_left ((L+1)*M) w5
    nlinarith only [h1,h2]
  suffices pf:32*h*(degree h L+1)*(1+w^3) ≤ R by
    apply le_trans _ (by exact_mod_cast pf : 32*(h:ℝ)*(degree h L+1)*(1+(w:ℝ)^3) ≤ R)
    gcongr
  have h1 : degree h L+1 ≤ 65*h*(L+1) := by unfold degree; nlinarith [Nat.mul_pos hh (Nat.succ_pos L)]
  have h2 : 1+w^3 ≤ 2*w^3 := by have := Nat.pow_pos (by omega : 0 < w) (n:=3); omega
  calc _ ≤ 32*h*(65*h*(L+1))*(2*w^3) := by gcongr
       _ = 4160*h^2*(L+1)*w^3 := by ring
       _ ≤ 4160*(w^A)^2*(L+1)*w^3 := by gcongr
       _ = 4160*(L+1)*M := by dsimp only [M]; rw [pow_add,←pow_mul,mul_comm A 2]; ring
       _ ≤ _ := cost

lemma graph_card {S:Finset Pt} {N:ℕ} (hx:Set.InjOn (Prod.fst:Pt→ℤ) (S:Set Pt))
    (box:∀t∈S,t.1.natAbs≤N) : S.card ≤ 2*N+1 := by
  have go : Set.MapsTo (Prod.fst:Pt→ℤ) (S:Set Pt) (↑(Icc (-(N:ℤ)) (N:ℤ)):Set ℤ) := by
    intro s hs; apply mem_Icc.mpr; rw [←abs_le,←Int.natCast_natAbs]; exact_mod_cast box s hs
  have c:=card_le_card_of_injOn _ go hx; rw [Int.card_Icc] at c; omega

lemma log_rows {S:Finset Pt} {N v:ℕ} (hv:2≤v) (n1:1≤N) (card:S.card≤2*N+1)
    (lng:Real.log (N:ℝ) ≤ (v:ℝ)^3) : Nat.log 2 S.card+1 ≤ 16*v^3 := by
  have h:=Real.natLog_le_logb (2*N+1) 2
  rw [Real.logb] at h
  push_cast at h
  have e := (le_div_iff₀ (Real.log_pos (by norm_num:1<(2:ℝ)))).mp h
  have h4 : Real.log (2*(N:ℝ)+1) ≤ Real.log 4 + Real.log (N:ℝ) := by
    rw [←Real.log_mul (by positivity) (by exact_mod_cast (show N ≠0 by omega))]
    apply Real.log_le_log (by positivity); have : 1≤(N:ℝ) := by exact_mod_cast n1
    linarith
  have l2 : (1/2:ℝ)≤Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have h1 := mul_le_mul_of_nonneg_left l2 (Nat.cast_nonneg (α:=ℝ) (Nat.log 2 (2*N+1)))
  have c : Nat.log 2 (2*N+1)+1 ≤ 16*v^3 := by
    have v0 : (1:ℝ)≤(v:ℝ)^3 := one_le_pow₀ (by exact_mod_cast (show 1≤v by omega))
    exact_mod_cast (show (Nat.log 2 (2*N+1):ℝ)+1 ≤ 16*(v:ℝ)^3 by
      linarith only [v0,e,h4,lng,h1,Real.log_le_sub_one_of_pos (by norm_num:0 < (4:ℝ))])
  exact (Nat.succ_le_succ (Nat.log_mono_right card)).trans c

/-- The paid catalog, intrinsic to this finite graph. Both heights are subpower once `G` is;
the prescribed prefactor on exceptions can absorb *all* counts of dyads, keys and lifts. -/
structure Paid (S:Finset Pt) (N G expense:ℕ) where
  hosts : Finset Form
  count : hosts.card ≤ G^3
  bounded : ∀F∈hosts,0 < F.u ∧ F.s.natAbs.Coprime F.u ∧ F.u≤4*G^8 ∧ F.s.natAbs≤4*G^8 ∧ F.a.natAbs≤8*N*G^8
  price : expense^2*(leftOver S hosts).card ≤ N

def reduce_output {S:Finset Pt} {N G h L E:ℕ} (g0:10^9 ≤ G) (dG:degree h L ≤ G) (eG:E ≤ G)
    (cap:Nat.log 2 S.card+1 ≤ G) (range:G^42 ≤ N)
    (o:Output S h L (N/G^8+1) N (Nat.nthRoot 3 N+1)) : Paid S N G E := by
  let r:=Nat.nthRoot 3 N
  let D:=degree h L
  let k:=anchors h L
  have G0 : 0 < G := by omega
  have rlo : G^14 ≤ r := (Nat.le_nthRoot_iff (by decide)).mpr (by rwa [←pow_mul] : (G^14)^3≤N)
  have gr : G ≤ r := by
    have h:=Nat.pow_le_pow_right G0 (by decide : 1≤14)
    simpa only [pow_one] using h.trans rlo
  have r1 : 1 ≤ r := by omega
  have hi : r^3 ≤ N := Nat.pow_nthRoot_le_iff.mpr (Or.inl (by decide))
  have g8 : G^8 ≤ N := (Nat.pow_le_pow_right G0 (by decide:8≤42)).trans range
  have zpos : 0 < G^8 := Nat.pow_pos G0
  let t:=N/G^8
  have tpos : 0 < t := Nat.div_pos g8 zpos
  have nlt : N < G^8*(t+1) := Nat.lt_mul_div_succ N zpos
  have ht (u:ℕ) (hu:t*u≤2*N) : u≤4*G^8 := by
    apply Nat.le_of_mul_le_mul_left _ tpos
    nlinarith only [hu,nlt,Nat.mul_le_mul_left (G^8) (show 1≤t from tpos)]
  have hc: (Nat.log 2 S.card+1)*D^2 ≤ G^3 := by
    calc _ ≤ G*G^2 := Nat.mul_le_mul cap (Nat.pow_le_pow_left dG _)
         _ = _ := by ring
  refine ⟨o.hosts,o.count.trans hc,fun F f=>?_,?_⟩
  · obtain ⟨u,c,b1,b2,a⟩:=o.bounded F f
    simp only [Nat.add_sub_cancel] at b1 b2
    have b:=ht _ b1; have b':=ht _ b2
    refine ⟨u,c,b,b',a.trans ?_⟩
    calc _ ≤ N*(4*G^8+4*G^8) := Nat.mul_le_mul_left _ (Nat.add_le_add b b')
         _ = _ := by ring
  · let base := 2*(k+D+144*D^2*(1+2*D)*(D+1)*(r+1)^2)
    have k1 : k≤G^2 := by
      have h : 2*k=D^2 := by dsimp only [k,D,anchors,degree]; ring
      have h2 := Nat.pow_le_pow_left dG 2
      change D^2≤G^2 at h2; omega
    have r2 : r+1 ≤ 2*r := by omega
    have d1 : 1+2*D ≤ 3*G := by change D≤G at dG; omega
    have d2 : D+1 ≤ 2*G := by change D≤G at dG; omega
    have baseBound : base ≤ 10000*G^4*r^2 := by
      change 2*(k+D+144*D^2*(1+2*D)*(D+1)*(r+1)^2) ≤ _
      calc _ ≤ 2*(G^2+G+144*G^2*(3*G)*(2*G)*(2*r)^2) := by gcongr
           _ ≤ _ := by
               have v1 : 1≤G^2 := Nat.one_le_pow _ _ G0
               have r2' : 1≤r^2 := Nat.one_le_pow _ _ r1
               have g1 := Nat.pow_le_pow_right G0 (by decide : 2≤4)
               have g2 := Nat.pow_le_pow_right G0 (by decide : 1≤2)
               simp only [pow_one] at g2
               nlinarith only [g1,g2,Nat.mul_le_mul_left (G^4) r2']
    have half1 : 2*E^2*base ≤ N := by
      have g7 : 20000*G^6 ≤ r := by
        calc _ ≤ G*G^6 := Nat.mul_le_mul_right _ (by omega)
             _ = G^7 := by ring
             _ ≤ G^14 := Nat.pow_le_pow_right G0 (by decide)
             _ ≤ _ := rlo
      calc _ ≤ 2*G^2*(10000*G^4*r^2) := by gcongr
           _ = (20000*G^6)*r^2 := by ring
           _ ≤ r*r^2 := Nat.mul_le_mul_right _ g7
           _ = r^3 := by ring
           _ ≤ _ := hi
    have half2 : 2*E^2*((Nat.log 2 S.card+1)*D^2*t) ≤ N := by
      have g5 : 2*G^2*G^3 ≤ G^8 := by
        calc _ ≤ G*G^2*G^3 := by gcongr; omega
             _ = G^6 := by ring
             _ ≤ _ := Nat.pow_le_pow_right G0 (by decide)
      calc _ ≤ 2*G^2*(G^3*t) := by gcongr
           _ = (2*G^2*G^3)*t := by ring
           _ ≤ _ := (Nat.mul_le_mul_right _ g5).trans (Nat.mul_div_le ..)
    have h0 := o.exceptional
    simp only [Nat.add_sub_cancel] at h0
    change (leftOver S o.hosts).card ≤ base+(Nat.log 2 S.card+1)*D^2*t at h0
    nlinarith only [Nat.mul_le_mul_left (2*E^2) h0,half1,half2]

/-- A grid-compatible small wheel which is an exact power, even between successive
factorials. `g` is the fixed grid denominator, such as `500*refinements`. -/
def meshBase (g H:ℕ) := Nat.nthRoot g (w H)
def gridW (g H:ℕ) := (meshBase g H)^g

lemma mesh_tends {g:ℕ} (g0:0 < g) : Tendsto (meshBase g) atTop atTop := by
  apply tendsto_atTop.mpr; intro x
  exact (wheeltop.eventually_ge_atTop (x^g)).mono (fun _ h=>(Nat.le_nthRoot_iff g0.ne').mpr h)

lemma gridW_le {g:ℕ} (g0:0 < g) (H:ℕ) : gridW g H ≤ w H :=
  Nat.pow_nthRoot_le_iff.mpr (Or.inl g0.ne')

lemma mesh_comp {g:ℕ} (g0:0 < g) : ∀ᶠH in atTop,w H ≤ 2^g*gridW g H := by
  filter_upwards [(mesh_tends g0).eventually_ge_atTop 1] with H he
  calc w H ≤ (meshBase g H + 1)^g := (Nat.lt_pow_nthRoot_add_one g0.ne' _).le
       _ ≤ (2*meshBase g H)^g := Nat.pow_le_pow_left (by omega) _
       _ = _ := mul_pow ..

lemma grid_tends {g:ℕ} (g0:0 < g) : Tendsto (gridW g) atTop atTop := by
  apply tendsto_atTop.mpr; intro n
  filter_upwards [(mesh_tends g0).eventually_ge_atTop (max 1 n)] with H he
  refine ((le_max_right ..).trans he).trans ?_
  change meshBase g H ≤ (meshBase g H)^g
  simpa only [pow_one] using Nat.pow_le_pow_right ((le_max_left ..).trans he : 1 ≤ meshBase g H) g0

attribute [local irreducible] w scale head wheel band upper lower tags meshBase gridW

/-- Exact-power rounding of the wheel preserves the sharp logarithmic second-order cost. -/
theorem grid_price {g:ℕ} (g0:0 < g) : Tendsto (fun H:ℕ=>Real.log (gridW g H:ℝ)/Real.log (Real.log (H:ℝ))) atTop (𝓝 1) := by
  have hp := Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  rw [Metric.tendsto_nhds]
  intro e he
  have pos := show 0<e/2 by positivity
  have source : Tendsto (fun H:ℕ=>Real.log (w H:ℝ)/Real.log (Real.log (H:ℝ))) atTop (𝓝 1) := by
    unfold w; exact wheel_price
  filter_upwards [hp.eventually_gt_atTop (max 0 (2*g*Real.log 2/e)),
    Metric.tendsto_nhds.mp source (e/2) pos,mesh_comp g0,(grid_tends g0).eventually_ge_atTop 1] with H hb hsrc hcomp hG
  let den:=Real.log (Real.log (H:ℝ))
  change max 0 (2*g*Real.log 2/e) < den at hb
  have dpos:=lt_of_le_of_lt (le_max_left ..) hb
  have dc : 2*g*Real.log 2 < den*e := (div_lt_iff₀ he).mp ((le_max_right ..).trans_lt hb)
  have h1 : 0 < (gridW g H:ℝ) := by exact_mod_cast (show 0 < gridW g H by omega)
  have h2 : 0 < (w H:ℝ) := h1.trans_le (by exact_mod_cast gridW_le g0 H)
  have lo : Real.log (w H:ℝ) ≤ (g:ℝ)*Real.log 2+Real.log (gridW g H:ℝ) := by
    rw [←Real.log_pow,←Real.log_mul (by positivity) h1.ne']
    exact Real.log_le_log h2 (by exact_mod_cast hcomp)
  have up := Real.log_le_log h1 (by exact_mod_cast gridW_le g0 H : (gridW g H:ℝ) ≤ w H)
  rw [Real.dist_eq,abs_lt] at hsrc ⊢
  change -(e/2) < Real.log (w H:ℝ)/den-1 ∧ _ at hsrc
  change -e < Real.log (gridW g H:ℝ)/den-1 ∧ Real.log (gridW g H:ℝ)/den-1<e
  obtain ⟨a,b⟩:=hsrc
  rw [lt_sub_iff_add_lt,lt_div_iff₀ dpos] at a
  rw [sub_lt_iff_lt_add,div_lt_iff₀ dpos] at b
  rw [lt_sub_iff_add_lt,lt_div_iff₀ dpos,sub_lt_iff_lt_add,div_lt_iff₀ dpos]
  refine ⟨?_,?_⟩ <;> nlinarith only [lo,up,dc,a,b,mul_pos dpos he]

lemma log_outer_grid {g:ℕ} (g0:0 < g) : ∀ᶠH:ℕ in atTop,Real.log (H:ℝ) ≤ (gridW g H:ℝ)^2 := by
  have lim := (grid_price g0).eventually (lt_mem_nhds (show (1/2:ℝ)<1 by norm_num))
  have hp := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_gt_atTop 1
  filter_upwards [lim,hp,(grid_tends g0).eventually_ge_atTop 1] with H h hL h1
  change 1/2 < Real.log (gridW g H:ℝ)/Real.log (Real.log (H:ℝ)) at h
  change (1:ℝ)<Real.log (H:ℝ) at hL
  have w0 : 0 < (gridW g H:ℝ) := by exact_mod_cast (show 0 < gridW g H by omega)
  have hb := (lt_div_iff₀ (Real.log_pos hL)).mp h
  apply (Real.log_le_log_iff (zero_lt_one.trans hL) (by positivity)).mp
  rw [Real.log_pow]; norm_num1; linarith only [hb]

def envelope (a A:ℕ) (E:ℕ→ℕ) (H:ℕ) : ℕ :=
  10^9 + E H + degree ((w H)^A) (8*upper a (scale H)) + 16*(w H)^3

lemma envelope_small {a:ℕ} (ha:a+1<16) (A:ℕ) {E:ℕ→ℕ} (hE:Small E) : Small (envelope a A E) := by
  have du:=((small_const 64).mul (w_small.pow A)).mul (((small_const 8).mul (upper_small a ha)).add (small_const 1))
  exact (((small_const (10^9)).add hE).add du).add ((small_const 16).mul (w_small.pow 3))

/-- Uniform fiscal statement: a `v^-O(1)` heavy fraction per row of one actual shell
opposed to per-prime lists of size `p/v^(2A+8)` forces integer hosts. Here `v` is an exact
power with the required secondary logarithmic cost. The external `E(H)=H^o(1)` can be
chosen BEFORE seeing the shell, rows or one of the polynomially comparable graph heights. -/
theorem funded {a g K:ℕ} (a0:0 < a) (a1:a+1<16) (g0:0 < g) (k0:0 < K)
    (A:ℕ) {E:ℕ→ℕ} (expense:Small E) :
    Small (envelope a A E) ∧ ∀ᶠH:ℕ in atTop,∀i∈band a H,∀N:ℕ,H ≤ N^K → N ≤ H^K →
      ∀h:ℕ,0 < h → h ≤ gridW g H ^ A → ∀S:Finset Pt,Set.InjOn (Prod.fst:Pt→ℤ) S →
      (∀s∈S,s.1.natAbs≤N ∧ s.2.natAbs≤N) →
      ∀(tag:ℕ→Pt→ℕ) (cat:ℕ→Finset ℕ) (r:(p:ℕ)→ZMod p),
      (∀p∈Meso17.shell i,(cat p).card*(gridW g H)^(2*A+8) ≤ p) →
      (∀p∈Meso17.shell i,∀s∈S,tag p s∈cat p → (s.2:ZMod p)=r p-(tag p s:ZMod p)*s.1) →
      (∀s∈S,(Meso17.shell i).card ≤ h*((Meso17.shell i).filter (fun p=>tag p s∈cat p)).card) →
        Nonempty (Paid S N (envelope a A E H) (E H)) := by
  classical
  have hsmall:=envelope_small a1 A expense
  refine ⟨hsmall,?_⟩
  filter_upwards [hsmall.relative k0 42,(grid_tends g0).eventually_ge_atTop (max 100000 K),
    deep_shells a a0 (2*A+8), log_outer_grid g0,eventually_ge_atTop 1] with H rel wh bd lh H1
  intro i ib N nlo nhi h hp hsmall' S hx box tag cat r cap obs hit
  let v:=gridW g H
  let G:=envelope a A E H
  let R:=radius i
  let L:=8*R/v^(2*A+8)
  let B:=Nat.nthRoot 3 N+1
  have vsize:=gridW_le g0 H
  have v0 : 100000 ≤ v := (le_max_left ..).trans wh
  have K1 : K≤v := (le_max_right ..).trans wh
  have G0 : 10^9≤G := by dsimp [G,envelope]; omega
  have GE : E H≤G := by dsimp [G,envelope]; omega
  have gra : G^42≤N := rel N nlo
  have n1 : 1≤N := (Nat.one_le_pow 42 G (by omega)).trans gra
  have vn : 0 < v^(2*A+8) := Nat.pow_pos (by omega)
  have rs:=shell_bounds ib
  have dG : degree h L≤G := by
    have lU : L≤8*upper a (scale H) := (Nat.div_le_self ..).trans (Nat.mul_le_mul_left _ rs.2)
    have vA := (Nat.pow_le_pow_left vsize A)
    change v^A≤(w H)^A at vA
    have bnd : degree h L ≤ degree ((w H)^A) (8*upper a (scale H)) := by unfold degree; gcongr; exact hsmall'.trans vA
    dsimp only [G,envelope]; omega
  have bbig : G ≤ B := by
    apply le_trans _ (Nat.le_succ _ : Nat.nthRoot 3 N ≤ B)
    exact (Nat.le_nthRoot_iff (by decide)).mpr ((Nat.pow_le_pow_right (by omega) (by decide:3≤42)).trans gra)
  have lN : Real.log (N:ℝ) ≤ (v:ℝ)^3 := by
    have e:=Real.log_le_log (by exact_mod_cast (show 0 < N by omega) : 0<(N:ℝ)) (by exact_mod_cast nhi : (N:ℝ)≤(H:ℝ)^K)
    rw [Real.log_pow] at e
    have b : Real.log (H:ℝ)≤(v:ℝ)^2 := lh
    have K1' : (K:ℝ)≤v := by exact_mod_cast K1
    exact e.trans ((mul_le_mul_of_nonneg_left b (Nat.cast_nonneg _)).trans (by nlinarith only [mul_le_mul_of_nonneg_right K1' (sq_nonneg (v:ℝ))]))
  have ca : ∀p∈Meso17.shell i,(cat p).card≤L := by
    intro p hpro
    apply (Nat.le_div_iff_mul_le vn).mpr ((cap p hpro).trans ?_)
    obtain ⟨_,_,hh⟩:=shell_info hpro
    dsimp [R,radius]; rw [pow_succ] at hh; omega
  have dv : v^(2*A+8)≤R := (Nat.pow_le_pow_left vsize _).trans (bd i ib).2
  have lp : L*v^(2*A+8)≤8*R := by rw [mul_comm]; exact Nat.mul_div_le ..
  obtain ⟨o⟩:=present_shell (m:=N/G^8+1) (bd i ib).1 hp (Nat.succ_pos _) (G0.trans bbig) (dG.trans bbig)
    (cube n1).1 n1 (pay_degree v0 hp hsmall' lp dv lN) S hx box tag cat r ca obs hit
  have c:=log_rows (by omega : 2≤v) n1 (graph_card hx (fun t ht=>(box t ht).1)) lN
  have ev := Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left vsize 3)
  exact ⟨reduce_output G0 dG GE (c.trans (ev.trans (by dsimp only [G,envelope]; omega))) gra o⟩

end
end Erdos970.ShelfFiscal17
