import Submission.CloneClusters
import Submission.BookStability11

/-! Relative normalization of nearly uniform quotient blocks. -/

namespace Erdos713.Clustering

open Finset SimpleGraph
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

/-- Elementary normalized scalar bounds. The symbols `z`, `l`, `u`, `k` etc. stand for
cluster count, smallest/largest block sizes, and defect budget relative to their scales. -/
private theorem field_bounds {t z l u k e d : ℝ} (ht : 0 < t) (ht' : t ≤ 1/1000)
    (hz : 0 ≤ z) (hl : 1-t^2 ≤ l) (hu : u ≤ 1+t^2) (hul : 0 ≤ u)
    (hkl : t ≤ k) (hku : k ≤ 2*t) (helo : 0 ≤ e) (hdlo : 0 ≤ d)
    (hzlo : 1-t^2 ≤ z*u) (hzhi : z*l ≤ 1)
    (he : k*(1-t^2) ≤ k*(2*t^2 + 2*z*(u-l)*(1+2*t^2)) + 4*u^2*t^2 +
          k*(u*t^2+u^2*e)) (hd : (l^2-k)*d ≤ u*(1+2*t^2)) :
    (1-3*t^2 ≤ z ∧ z ≤ 1+3*t^2) ∧
    (1-60*t)*z*Real.sqrt z ≤ e ∧ d ≤ (1+60*t)*Real.sqrt z := by
  have ht0 := ht.le
  have hts : t^2 ≤ t := by nlinarith only [mul_nonneg ht0 (show 0≤1-t by linarith only [ht'])]
  have htn : 0 ≤ t^2 := sq_nonneg _
  have hl0 : 0 ≤ l := by linarith
  have hu2 : u ≤ 2 := by linarith
  have hD2 : 1+2*t^2 ≤ 2 := by linarith
  have hkp := ht.trans_le hkl
  have hlp : 0 < 1-t^2 := by linarith
  have hzp : z*(1-t^2) ≤ 1 := (mul_le_mul_of_nonneg_left hl hz).trans hzhi
  have hz2 : z ≤ 2 := by
    by_contra! hgt
    nlinarith only [mul_pos (sub_pos.mpr hgt) hlp,hzp,hts,ht']
  have hzHi : z ≤ 1+3*t^2 := by nlinarith only [mul_le_mul_of_nonneg_right hz2 htn,hzp,htn]
  have hzLo : 1-3*t^2 ≤ z := by nlinarith only [mul_le_mul_of_nonneg_left hu hz, mul_le_mul_of_nonneg_right hz2 htn,hzlo]
  have hroot : 1-3*t^2 ≤ Real.sqrt z := by
    apply (Real.le_sqrt (by linarith only [hts,ht']) hz).mpr
    nlinarith only [hzLo, mul_nonneg (show 0 ≤ 3*t^2 by positivity) (show 0 ≤ 1-3*t^2 by linarith only [hts,ht'])]
  have hroot' : Real.sqrt z ≤ 1+3*t^2 := by
    apply Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    nlinarith only [hzHi,htn,sq_nonneg (t^2)]
  have hvar : 4*u^2*t^2 ≤ k*(16*t) := by
    have hu' : u^2 ≤ (2:ℝ)^2 := by gcongr
    nlinarith only [mul_le_mul_of_nonneg_right hu' htn, mul_le_mul_of_nonneg_right hkl ht0]
  have hhole : 2*z*(u-l)*(1+2*t^2) ≤ 16*t^2 := by
    calc
      _ ≤ 2*z*(2*t^2)*(1+2*t^2) := by gcongr; linarith
      _ ≤ 2*2*(2*t^2)*2 := by gcongr
      _ = _ := by ring
  have hbase : u*t^2 ≤ 2*t^2 := mul_le_mul_of_nonneg_right hu2 htn
  have heK : k*(1-t^2) ≤ k*(2*t^2+16*t^2)+k*(16*t)+k*(2*t^2+u^2*e) := by
    refine he.trans ?_; gcongr
  have heK' : k*(1-t^2) ≤ k*(2*t^2+16*t^2+16*t+(2*t^2+u^2*e)) := by linarith only [heK]
  have he0 : 1-37*t ≤ u^2*e := by nlinarith only [(le_of_mul_le_mul_left heK' hkp),hts]
  have hU : u^2 ≤ 1+3*t^2 := by
    have hhh : u^2 ≤ (1+t^2)^2 := by gcongr
    nlinarith only [hhh, mul_nonneg htn hlp.le]
  have he' : 1-40*t ≤ e := by
    by_cases h1 : 1≤e
    · linarith
    have ee : e * t^2 ≤ t^2 := by nlinarith only [mul_le_mul_of_nonneg_right (le_of_not_ge h1) htn]
    nlinarith only [mul_le_mul_of_nonneg_right hU helo,ee,he0,hts]
  have hzs : z*Real.sqrt z ≤ 1+9*t^2 := by
    have hhh : z*Real.sqrt z ≤ (1+3*t^2)*(1+3*t^2) := by gcongr
    nlinarith only [hhh, mul_nonneg htn (show 0≤3-9*t^2 by linarith only [ht',hts])]
  have hdL : 1-4*t ≤ l^2-k := by
    have h1 : (1-t^2)^2 ≤ l^2 := by gcongr
    nlinarith only [h1,hku,hts,sq_nonneg (t^2)]
  have hdU : u*(1+2*t^2) ≤ 1+5*t^2 := by
    have h1 : u*(1+2*t^2) ≤ (1+t^2)*(1+2*t^2) := by gcongr
    nlinarith only [h1,mul_nonneg htn hlp.le]
  have hD1 : d*(1-4*t) ≤ 1+5*t^2 := by nlinarith only [mul_le_mul_of_nonneg_right hdL hdlo,hd,hdU]
  have hd2 : d ≤ 2 := by
    by_contra! hgt
    nlinarith only [mul_pos (sub_pos.mpr hgt) (show 0<1-4*t by linarith only [ht']),hD1,hts,ht']
  have hd' : d ≤ 1+13*t := by nlinarith only [mul_le_mul_of_nonneg_right hd2 ht0,hD1,hts]
  refine ⟨⟨hzLo,hzHi⟩,?_,?_⟩
  · have ht60 : 0 ≤ 1-60*t := by linarith
    nlinarith only [mul_le_mul_of_nonneg_left hzs ht60,mul_nonneg ht0 htn,he',hts,ht0]
  · have ht60 : (1+60*t)*(1-3*t^2) ≤ (1+60*t)*Real.sqrt z := by gcongr
    nlinarith only [ht60,hd',hts,ht0,mul_nonneg htn (show 0≤1-180*t by linarith only [ht'])]


/-- Numerical normalization, with `q` the nominal quotient order's square root,
`b*q^2 = n` and `b*q` the input degree scale. -/
theorem scalar_estimate {t b q N L U K E d : ℝ}
    (ht : 0 < t) (ht' : t ≤ 1/1000) (hb : 0 < b) (hq : 0 < q) (hq' : 1 ≤ t^2*q)
    (hN : 0 ≤ N) (hE : 0 ≤ E) (hd0 : 0 ≤ d) (hU0 : 0 ≤ U)
    (hl : (1-t^2)*b ≤ L) (hu : U ≤ (1+t^2)*b)
    (hkl : t*b^2 ≤ K) (hku : K ≤ 2*t*b^2)
    (hzlo : (1-t^2)*b*q^2 ≤ N*U) (hzhi : N*L ≤ b*q^2)
    (he : K*((1-t^2)*b^2*q^3) ≤
       K*(2*t^2*b^2*q^3+2*N*(U-L)*((1+2*t^2)*b*q)) + 4*U^2*(t^2*b*q)*(b*q^2) +
       K*(U*(b*q^2) + U^2*E))
    (hd : (L^2-K)*d ≤ U*((1+2*t^2)*b*q)) :
    ((1-3*t^2)*q^2 ≤ N ∧ N ≤ (1+3*t^2)*q^2) ∧
      (1-60*t)*N*Real.sqrt N ≤ E ∧ d ≤ (1+60*t)*Real.sqrt N := by
  let z := N / q^2
  let l := L / b
  let u := U / b
  let k := K / b^2
  let e := E / q^3
  let d' := d / q
  have hK : 0 ≤ K := le_trans (by positivity) hkl
  have hvol : K*(U*(b*q^2)) ≤ K*(U*(b*q^2)*(t^2*q)) := by
    have h := mul_le_mul_of_nonneg_left hq' (show 0≤U*(b*q^2) by positivity)
    exact mul_le_mul_of_nonneg_left (by simpa using h) hK
  have he1 : K*((1-t^2)*b^2*q^3) ≤
       K*(2*t^2*b^2*q^3+2*N*(U-L)*((1+2*t^2)*b*q)) + 4*U^2*(t^2*b*q)*(b*q^2) +
       K*(U*(b*q^2)*(t^2*q) + U^2*E) := by linarith only [he,hvol]
  have hzb : 1 - t^2 ≤ z*u := by
    dsimp [z,u]; field_simp [hq.ne',hb.ne']; nlinarith only [hzlo]
  have hza : z*l ≤ 1 := by
    dsimp [z,l]; field_simp [hq.ne',hb.ne']; nlinarith only [hzhi]
  have he' : k*(1-t^2) ≤ k*(2*t^2+2*z*(u-l)*(1+2*t^2)) + 4*u^2*t^2 + k*(u*t^2+u^2*e) := by
    dsimp [k,z,u,l,e]; field_simp [hb.ne',hq.ne']; nlinarith only [he1]
  have hd' : (l^2-k)*d' ≤ u*(1+2*t^2) := by
    dsimp [l,k,d',u]; field_simp [hb.ne',hq.ne']; nlinarith only [hd]
  have hb' : 0 < b^2 := by positivity
  have hres := field_bounds ht ht' (show 0≤z by dsimp [z]; positivity)
    ((le_div_iff₀ hb).mpr hl) ((div_le_iff₀ hb).mpr hu) (show 0 ≤ u by dsimp [u]; positivity)
    ((le_div_iff₀ hb').mpr hkl) ((div_le_iff₀ hb').mpr hku) (show 0≤e by dsimp [e]; positivity)
    (show 0≤d' by dsimp [d']; positivity) hzb hza he' hd'
  have hroot : Real.sqrt z = Real.sqrt N / q := by simp [z,Real.sqrt_div hN,Real.sqrt_sq hq.le]
  rw [hroot] at hres
  refine ⟨⟨(le_div_iff₀ (sq_pos_of_pos hq)).mp hres.1.1, (div_le_iff₀ (sq_pos_of_pos hq)).mp hres.1.2⟩,?_,?_⟩
  · have h := hres.2.1; dsimp [z,e] at h; field_simp [hq.ne'] at h; nlinarith only [h]
  · have h := hres.2.2; dsimp [d'] at h; field_simp [hq.ne'] at h; nlinarith only [h]


open Filter BookStability

noncomputable section
open scoped Classical symmDiff

def ballR {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) (a : ℝ) :=
  univ.filter fun y => (labelDist (fun v => G.neighborFinset v) x y : ℝ) ≤ a

theorem cross_eq_card_prod {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    cross G A B = #((A ×ˢ B).filter (fun p => G.Adj p.1 p.2)) := by simp only [card_filter, sum_product, cross, aEntry]

theorem packed_good {n b : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) {t ε : ℝ}
    (ht : 0<t) (ht' : t ≤ 1/1000) (heps : 60*t ≤ ε) (hb' : 0<b) (hn' : 0<n)
    (hbigb : 1 ≤ t*(b:ℝ)^2) :
    let D := Real.sqrt ((b:ℝ)*n)
    let s := t^2/100
    1 ≤ t^2*(D/b) →
    ((Sᶜ).card:ℝ) ≤ s*n →
    (∀ i ∈ S, |(G.degree i:ℝ)-D| ≤ s*D) →
    (1-s)*n*D ≤ 2*G.edgeFinset.card → (2:ℝ)*G.edgeFinset.card ≤ (1+s)*n*D →
    (∀ i ∈ S, (1-4*s)*b ≤ ((ballR G i (4*s*D)).card:ℝ) ∧
              ((ballR G i (8*s*D)).card:ℝ) ≤ (1+10*s)*b) →
    ∃ (N:ℕ) (Q:SimpleGraph (Fin N)) (cell:Fin N→Finset (Fin n)),
      GoodQuotient G Q cell b ε := by
  intro D s hqsize hSc htyp hGlo hGhi hballs
  let q := D/(b:ℝ)
  have hn : 0<(n:ℝ) := by exact_mod_cast hn'
  have hb : 0<(b:ℝ) := by exact_mod_cast hb'
  have hDp : 0<D := by dsimp [D]; positivity
  have hqp : 0<q := by dsimp [q]; positivity
  have hDD : D=(b:ℝ)*q := by dsimp [q]; field_simp
  have hnq : (n:ℝ) = (b:ℝ)*q^2 := by
    apply (mul_left_cancel₀ hb.ne'); rw [←Real.sq_sqrt (mul_nonneg hb.le hn.le)]
    change D^2 = _; rw [hDD]; ring
  have hts : t^2 ≤ t := by nlinarith only [mul_nonneg ht.le (show 0≤1-t by linarith only [ht'])]
  have hs0 : 0 < s := by dsimp [s]; positivity
  have hs' : 100*s=t^2 := by dsimp [s]; ring
  have hst : 10*s ≤ t^2 := by linarith only [hs',hs0]
  let r := ⌊4*s*D⌋₊
  let dMax := ⌊(1+5*s)*D⌋₊
  let L := ⌈(1-4*s)*(b:ℝ)⌉₊
  let U := ⌊(1+10*s)*(b:ℝ)⌋₊
  let K := ⌈t*(b:ℝ)^2⌉₊
  let T := univ.filter fun v => G.degree v ≤ dMax
  have hdmax : (dMax:ℝ) ≤ (1+5*s)*D := Nat.floor_le (by positivity)
  have hr : (r:ℝ) ≤ 4*s*D := Nat.floor_le (by positivity)
  have hL : (1-4*s)*(b:ℝ) ≤ L := Nat.le_ceil _
  have hU : (U:ℝ) ≤ (1+10*s)*b := Nat.floor_le (by positivity)
  have hkl : t*(b:ℝ)^2 ≤ K := Nat.le_ceil _
  have hku : (K:ℝ) ≤ 2*t*(b:ℝ)^2 := by
    have := Nat.ceil_lt_add_one (show 0≤t*(b:ℝ)^2 by positivity); dsimp [K]; linarith only [this,hbigb]
  have hLU : L ≤ U := by
    calc
      _ ≤ b := Nat.ceil_le.mpr (by nlinarith only [mul_nonneg hs0.le hb.le])
      _ ≤ U := Nat.le_floor (by nlinarith only [mul_nonneg hs0.le hb.le])
  have hsub : S ⊆ T := by
    intro i hi; apply mem_filter.mpr; refine ⟨mem_univ _, Nat.le_floor ?_⟩
    have hh := (abs_le.mp (htyp i hi)).2
    linarith only [hh,mul_nonneg hs0.le hDp.le]
  have hsl (i : Fin n) (hi : i∈S) : L ≤ #(ball (fun v=>G.neighborFinset v) T r i) := by
    apply Nat.ceil_le.mpr; refine ((hballs i hi).1).trans ?_; apply Nat.cast_le.mpr
    apply card_le_card; intro j hj
    have hdist := (mem_filter.mp hj).2
    change (labelDist (fun v=>G.neighborFinset v) i j : ℝ) ≤ 4*s*D at hdist
    refine mem_ball.mpr ⟨mem_filter.mpr ⟨mem_univ _,Nat.le_floor ?_⟩,Nat.le_floor hdist⟩
    have hh := (abs_le.mp (htyp i hi)).2
    have hj' := degree_sub_dist_le_codeg G j i
    have hcard := card_le_card (inter_subset_right : G.neighborFinset j ∩ G.neighborFinset i ⊆ _)
    rw [card_neighborFinset_eq_degree] at hcard
    rw [labelDist_comm] at hj'
    have hva : G.degree j ≤ labelDist (fun v=>G.neighborFinset v) i j + G.degree i := by omega
    have hvr : (G.degree j:ℝ) ≤ (labelDist (fun v=>G.neighborFinset v) i j : ℝ)+(G.degree i:ℝ) := by exact_mod_cast hva
    linarith only [hvr,hh,hdist]
  have hsu (i : Fin n) (hi : i∈S) : #(ball (fun v=>G.neighborFinset v) univ (2*r) i) ≤ U := by
    apply Nat.le_floor; refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (hballs i hi).2
    intro j hj; have hv := (mem_ball.mp hj).2
    apply mem_filter.mpr; refine ⟨mem_univ _,?_⟩
    have hv' : (labelDist (fun v=>G.neighborFinset v) i j :ℝ) ≤ 2*(r:ℝ) := by exact_mod_cast hv
    change (labelDist (fun v=>G.neighborFinset v) i j :ℝ) ≤ 8*s*D; linarith only [hr,hv']
  obtain ⟨C,B,_hC,hsize0,hsize1,hdis,hblocks,hedge,hdeg⟩ := packed_quotient G S T r L U K dMax hsub hsl hsu
      (fun _ hx=>(mem_filter.mp hx).2)
  let Q := blocksGraph G B K
  have hroot : (1-s)*n ≤ (S.card:ℝ) := by
    have he : ((Sᶜ).card:ℝ)+S.card = n := by exact_mod_cast (show (Sᶜ).card+S.card = n by simp)
    linarith only [he,hSc]
  have hSc' : ((univ \ S).card:ℝ) ≤ s*Fintype.card (Fin n) := by
    have hh : univ \ S = Sᶜ := by ext; simp
    simpa only [hh,Fintype.card_fin] using hSc
  have htail0 := degree_mass_small hDp.le hs0.le (by linarith only [hts,ht',hst,hs0] : s≤1) S Sᶜ
    (d:=fun i=>(G.degree i:ℝ)) (fun _=>by positivity) (fun i hi=>by have := (abs_le.mp (htyp i hi)).1; linarith)
    hSc' (by simpa using hSc) (by simpa only [Fintype.card_fin, ← Nat.cast_sum, sum_degrees_eq_twice_card_edges,
       Nat.cast_mul,Nat.cast_ofNat] using hGhi)
  simp only [Fintype.card_fin] at htail0 hsize1 hedge
  have htail : ((∑ i∈Sᶜ,G.degree i : ℕ):ℝ) ≤ 4*s*n*D := by push_cast; linarith only [htail0]
  have hsize0' : (1-t^2)*(b:ℝ)*q^2 ≤ (C.card:ℝ)*U := by
    have h1 : (S.card:ℝ) ≤ (C.card:ℝ)*U := by exact_mod_cast hsize0
    calc
      _ = (1-t^2)*n := by rw [hnq]; ring
      _ ≤ (1-s)*n := by gcongr; linarith only [hst,hs0]
      _ ≤ _ := hroot.trans h1
  have hsize1' : (C.card:ℝ)*L ≤ (b:ℝ)*q^2 := by rw [←hnq]; exact_mod_cast hsize1
  have hL' : (1-t^2)*(b:ℝ) ≤ L := (mul_le_mul_of_nonneg_right (by linarith only [hst,hs0]) hb.le).trans hL
  have hU' : (U:ℝ) ≤ (1+t^2)*b := hU.trans (mul_le_mul_of_nonneg_right (by linarith only [hst]) hb.le)
  have hDef : (dMax:ℝ) ≤ (1+2*t^2)*b*q := by rw [mul_assoc, ← hDD]; exact hdmax.trans (mul_le_mul_of_nonneg_right (by linarith only [hs',hs0]) hDp.le)
  have hr' : (r:ℝ) ≤ t^2*b*q := by rw [mul_assoc, ←hDD]; refine hr.trans ?_; gcongr; linarith only [hs',hs0]
  have hgw : (1-t^2)*(b:ℝ)^2*q^3 ≤ 2*G.edgeFinset.card := by
    calc _ = (1-t^2)*n*D := by rw [hnq,hDD]; ring
         _ ≤ (1-s)*n*D := by gcongr; linarith only [hst,hs0]
         _ ≤ _ := hGlo
  have htail' : ((∑ x∈Sᶜ,G.degree x:ℕ):ℝ) ≤ t^2*b^2*q^3 := by
    calc _ ≤ 4*s*n*D := htail
         _ ≤ t^2*n*D := by gcongr; linarith only [hst,hs0]
         _ = _ := by rw [hnq,hDD]; ring
  have hE : (K:ℝ)*((1-t^2)*b^2*q^3) ≤
       K*(2*t^2*b^2*q^3+2*(C.card:ℝ)*((U:ℝ)-L)*((1+2*t^2)*b*q)) + 4*U^2*(t^2*b*q)*(b*q^2) +
       K*(U*(b*q^2) + U^2*(2*(Q.edgeFinset.card:ℝ))) := by
    have hR : (K:ℝ)*(2*(G.edgeFinset.card:ℝ)) ≤ K*(2*((∑ i∈Sᶜ,G.degree i : ℕ):ℝ) +
        2*(C.card*((U:ℝ)-L))*(dMax:ℝ)) + 2*(U:ℝ)^2*(2*r)*n + K*((U:ℝ)*n+U^2*(2*(Q.edgeFinset.card:ℝ))) := by
      dsimp only [Q]; convert (Nat.cast_le (α:=ℝ)).mpr hedge using 1 <;> push_cast [Nat.cast_sub hLU] <;> rfl
    refine (mul_le_mul_of_nonneg_left hgw (Nat.cast_nonneg _)).trans (hR.trans ?_)
    calc
      _ ≤ (K:ℝ)*(2*(t^2*b^2*q^3)+2*(C.card*((U:ℝ)-L))*((1+2*t^2)*b*q)) +
            2*(U:ℝ)^2*(2*(t^2*b*q))*n + K*((U:ℝ)*n+U^2*(2*(Q.edgeFinset.card:ℝ))) := by
        refine add_le_add ?_ le_rfl
        apply add_le_add
        · apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _); apply add_le_add
          · exact mul_le_mul_of_nonneg_left htail' (by norm_num)
          · exact mul_le_mul_of_nonneg_left hDef (mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (Nat.cast_le.mpr hLU))))
        · apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr' (by norm_num)) (by positivity)
      _ = _ := by rw [hnq]; ring
  have scalarDeg (v:C) : ((L:ℝ)^2-K)*(Q.degree v:ℝ) ≤ U*((1+2*t^2)*b*q) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hDef (Nat.cast_nonneg _))
    have hdeg' := (Nat.cast_le (α:=ℝ)).mpr (hdeg v)
    simp only [Nat.cast_mul] at hdeg'
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)) hdeg'
    rw [← Nat.cast_pow]; by_cases hk : K ≤ L^2
    · rw [Nat.cast_sub hk]
    · have hlt : ((L^2:ℕ):ℝ) ≤ K := Nat.cast_le.mpr (le_of_not_ge hk)
      exact (sub_nonpos.mpr hlt).trans (Nat.cast_nonneg _)
  have hscalar (v : C) : ((_ ≤ (C.card:ℝ) ∧ (C.card:ℝ) ≤ _) ∧ _ ≤ 2*(Q.edgeFinset.card:ℝ) ∧ (Q.degree v:ℝ) ≤ _) :=
    scalar_estimate ht ht' hb hqp hqsize (Nat.cast_nonneg C.card) (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (Nat.cast_nonneg Q.edgeFinset.card))
      (Nat.cast_nonneg (Q.degree v)) (Nat.cast_nonneg U) hL' hU' hkl hku hsize0' hsize1' hE (scalarDeg v)
  have cpos : 0 < C.card := by
    by_contra! hneg
    have hz := Nat.eq_zero_of_le_zero hneg
    simp only [hz, Nat.cast_zero, zero_mul] at hsize0'
    exact (not_le_of_gt (mul_pos (mul_pos (by linarith only [hts,ht']) hb) (sq_pos_of_pos hqp))) hsize0'
  obtain ⟨w,hw⟩ := Finset.card_pos.mp cpos
  have h0 := hscalar ⟨w,hw⟩
  have hte : t^2 ≤ ε := by linarith only [heps,hts,ht]
  have ht3e : 3*t^2 ≤ ε := by linarith only [heps,hts,ht]
  have hQ : GoodQuotient G Q B b ε := by
    refine ⟨hdis,?_,?_,?_,?_,?_,?_,?_⟩
    · intro i; exact le_trans ((mul_le_mul_of_nonneg_right (by linarith only [hte]) hb.le).trans hL') (Nat.cast_le.mpr (hblocks i).2.1)
    · intro i; exact (Nat.cast_le.mpr (hblocks i).2.2.1).trans (hU'.trans (mul_le_mul_of_nonneg_right (by linarith only [hte]) hb.le))
    · simp only [Fintype.card_fin,Fintype.card_coe]; rw [hnq]
      calc _ = ((1-ε)*q^2)*b := by ring
           _ ≤ _ := mul_le_mul_of_nonneg_right (le_trans (mul_le_mul_of_nonneg_right (by linarith only [ht3e]) (sq_nonneg q)) h0.1.1) hb.le
    · simp only [Fintype.card_fin,Fintype.card_coe]; rw [hnq]
      calc _ ≤ ((1+3*t^2)*q^2)*b := mul_le_mul_of_nonneg_right h0.1.2 hb.le
           _ ≤ ((1+ε)*q^2)*b := by gcongr
           _ = _ := by ring
    · simp only [Fintype.card_coe]
      convert ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (show 1-ε ≤ 1-60*t by linarith only [heps]) (Nat.cast_nonneg C.card)) (Real.sqrt_nonneg _)).trans h0.2.1) using 1 <;> congr!
    · intro v; simp only [Fintype.card_coe]; convert ((hscalar v).2.2.trans (mul_le_mul_of_nonneg_right (show 1+60*t ≤ 1+ε by linarith only [heps]) (Real.sqrt_nonneg _))) using 1 <;> congr!
    · intro i j hij
      have hdef : defect G (B i) (B j) < K := hij.2
      let m := ((B i).card:ℝ)*((B j).card:ℝ)
      have hi0 (a:C) : b/2 ≤ ((B a).card:ℝ) := by
        refine le_trans ?_ (hL'.trans (Nat.cast_le.mpr (hblocks a).2.1))
        nlinarith only [mul_nonneg (show 0 ≤ (1/2:ℝ)-t^2 by linarith only [hts,ht']) hb.le]
      have hprod : (b:ℝ)^2 ≤ 4*m := by
        have h := mul_le_mul (hi0 i) (hi0 j) (show 0≤(b:ℝ)/2 by positivity) (Nat.cast_nonneg _)
        dsimp only [m]; nlinarith only [h]
      have hm0 : 0 ≤ m := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have hk : (K:ℝ) ≤ ε*m := by
        calc
          _ ≤ 2*t*b^2 := hku
          _ ≤ 2*t*(4*m) := mul_le_mul_of_nonneg_left hprod (by positivity)
          _ ≤ ε*m := by nlinarith only [mul_nonneg (show 0≤ε-8*t by linarith only [heps,ht]) hm0]
      have hcross := (Nat.cast_lt (α:=ℝ)).mpr hdef
      simp only [defect, Nat.cast_sub (cross_le G _ _), Nat.cast_mul] at hcross
      have hp : (1-ε)*((B i).card:ℝ)*(B j).card ≤ (cross G (B i) (B j):ℝ) := by
        dsimp only [m] at hk; linarith only [hcross,hk]
      refine hp.trans_eq ?_
      rw [cross_eq_card_prod G (B i) (B j)]

  exact ⟨Fintype.card C,hQ.toFin⟩

/-- From many very close neighborhoods at almost every vertex, and the matching upper
bound at doubled radius, to the near-projective packed quotient at any requested accuracy. -/
theorem quotient_of_ball_data_eventually (ε : ℝ) (hε : 0<ε) :
    ∃ s:ℝ, 0<s ∧ s≤1/100 ∧ ∀ᶠ b:ℕ in atTop, ∀ᶠ n:ℕ in atTop,
      let D := Real.sqrt ((b:ℝ)*n)
      ∀ (G:SimpleGraph (Fin n)) (S:Finset (Fin n)), (Sᶜ.card:ℝ) ≤ s*n →
        (∀ i ∈ S, |(G.degree i:ℝ)-D| ≤ s*D) →
        (1-s)*n*D ≤ 2*G.edgeFinset.card → (2:ℝ)*G.edgeFinset.card ≤ (1+s)*n*D →
        (∀ i ∈ S, (1-4*s)*b ≤ ((ballR G i (4*s*D)).card:ℝ) ∧
                  ((ballR G i (8*s*D)).card:ℝ) ≤ (1+10*s)*b) →
        ∃ (N:ℕ) (Q:SimpleGraph (Fin N)) (cell:Fin N→Finset (Fin n)), GoodQuotient G Q cell b ε := by
  let t := min (ε/100) (1/1000)
  have ht : 0<t := lt_min (by positivity) (by norm_num)
  have ht' : t ≤ 1/1000 := min_le_right _ _
  have heps : 60*t ≤ ε := by linarith only [show t ≤ ε/100 from min_le_left _ _,ht]
  refine ⟨t^2/100,by positivity,by nlinarith only [mul_nonneg ht.le (show 0≤1-t by linarith only [ht']),ht'],?_⟩
  have htB : Tendsto (fun b:ℕ => t*(b:ℝ)^2) atTop atTop :=
    ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop).const_mul_atTop ht
  filter_upwards [htB.eventually_ge_atTop 1, eventually_ge_atTop (1:ℕ)] with b hb hbp
  have hb0 : 0<(b:ℝ) := by exact_mod_cast show 0<b by omega
  have hqN : Tendsto (fun n:ℕ => t^2 * (Real.sqrt ((b:ℝ)*n) / b)) atTop atTop :=
    ((Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hb0)).atTop_div_const hb0).const_mul_atTop (by positivity)
  filter_upwards [hqN.eventually_ge_atTop 1,eventually_ge_atTop (1:ℕ)] with n hq hn
  dsimp only
  intro G S; exact packed_good G S ht ht' heps (by omega) (by omega) hb hq

end

end Erdos713.Clustering
