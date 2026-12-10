import Submission.PolarIntersection
import Submission.StarLock

/-! # Weak pivots and the varying middle spoke

In a triple with three different spoke magnitudes, the middle magnitude is
measured both horizontally and vertically by the two extreme sites. Weak
pivots on the two opposed tails of each middle star either make this
magnitude middle-site-owned or assign it to both extremes simultaneously. -/

namespace Erdos104.StrictSpokes
open Finset StarLock PolarIntersection

section Counting
variable {I A B C Γ : Type*} [LinearOrder Γ] [DecidableEq A] [DecidableEq B] [DecidableEq C]

def down (E : Finset I) (b : I→B) (m : I→Γ) (e : I) : Finset I :=
  (star E b e).filter fun j ↦ m j ≤ m e

def up (E : Finset I) (b : I→B) (m : I→Γ) (e : I) : Finset I :=
  (star E b e).filter fun j ↦ m e ≤ m j

theorem down_bad (E : Finset I) (b : I→B) (m : I→Γ) (g : ℕ) :
    (E.filter fun e ↦ (down E b m e).card<g).card ≤ g*(E.image b).card := by
  classical
  let S := E.filter fun e ↦ (down E b m e).card<g
  refine (S.card_le_mul_card_image (f:=b) g (fun t _ ↦ ?_)).trans
    (Nat.mul_le_mul_left _ (card_le_card (image_subset_image (filter_subset ..))))
  let T := E.filter fun i ↦ b i=t
  apply le_trans _ (few_small T m g)
  apply card_le_card
  intro e he
  obtain ⟨hs,hb⟩ := mem_filter.mp he
  obtain ⟨heE,hd⟩ := mem_filter.mp hs
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨heE,hb⟩,by simpa [down,StarLock.star,hb,T] using hd⟩

theorem up_bad (E : Finset I) (b : I→B) (m : I→Γ) (g : ℕ) :
    (E.filter fun e ↦ (up E b m e).card<g).card ≤ g*(E.image b).card :=
  down_bad (Γ:=Γᵒᵈ) E b m g

/-- One globally chosen opposite-site pair sees both weak tails of many
actual marks. No distinctness of middle levels is required. -/
theorem weak_pivots (E : Finset I) (a : I→A) (b : I→B) (c : I→C) (m : I→Γ) {k h L : ℕ}
    (hE : E.Nonempty) (hk : 0<k) (hh : 0<h) (acap : Cap E a b k) (ccap : Cap E c b k)
    (acard : (E.image a).card ≤ L*h) (ccard : (E.image c).card ≤ L*h)
    (deg : 4*(k*h)*(E.image b).card≤E.card) :
    ∃ a₀∈E.image a, ∃c₀∈E.image c, ∃M⊆E, E.card≤(2*L^2)*M.card ∧
      ∀e∈M, (∃i∈star E b e, a i=a₀ ∧ m i≤ m e) ∧ (∃j∈star E b e, c j=c₀ ∧ m e≤ m j) := by
  classical
  let D := down E b m
  let U := up E b m
  let G := E.filter fun e ↦ k*h≤(D e).card ∧ k*h≤(U e).card
  let A' := E.filter fun e ↦ (D e).card<k*h
  let C' := E.filter fun e ↦ (U e).card<k*h
  have hsub : E\G ⊆ A'∪C' := by
    intro e he
    obtain ⟨heE,hg⟩ := mem_sdiff.mp he
    have hg' : ¬(k*h≤(D e).card ∧ k*h≤(U e).card) := fun h ↦ hg (mem_filter.mpr ⟨heE,h⟩)
    by_cases h : (D e).card<k*h
    · exact mem_union_left _ (mem_filter.mpr ⟨heE,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨heE,by omega⟩)
  have hrem := (card_le_card hsub).trans (card_union_le A' C')
  have hbound : E.card≤2*G.card := by
    have ha : A'.card≤(k*h)*(E.image b).card := down_bad E b m (k*h)
    have hc : C'.card≤(k*h)*(E.image b).card := up_bad E b m (k*h)
    have hsum := card_sdiff_add_card_eq_card (show G⊆E from filter_subset ..)
    rw [mul_assoc] at deg
    omega
  let slots e := ((D e).image a) ×ˢ ((U e).image c)
  let S := (E.image a) ×ˢ (E.image c)
  have hD (e) : D e ⊆ star E b e := filter_subset ..
  have hU (e) : U e ⊆ star E b e := filter_subset ..
  have hslots (e) (_:e∈G) : slots e⊆S := product_subset_product
    (image_subset_image ((hD _).trans (filter_subset ..))) (image_subset_image ((hU _).trans (filter_subset ..)))
  have hq (e) (he:e∈G) : h^2≤(slots e).card := by
    have h := (mem_filter.mp he).2
    simpa only [slots,card_product,pow_two] using Nat.mul_le_mul
      (Nat.le_of_mul_le_mul_left (h.1.trans (image_cap acap (hD e))) hk)
      (Nat.le_of_mul_le_mul_left (h.2.trans (image_cap ccap (hU e))) hk)
  obtain ⟨⟨a₀,c₀⟩,hS,hs⟩ := popular_slot G S ((hE.image _).product (hE.image _)) slots hslots hq
  let M := G.filter fun e ↦ (a₀,c₀)∈slots e
  have hSsz : S.card≤L^2*h^2 := by simpa [S,mul_pow,pow_two,mul_mul_mul_comm] using Nat.mul_le_mul acard ccard
  have hh' : G.card≤L^2*M.card := by
    apply Nat.le_of_mul_le_mul_left (c:=h^2) _ (by positivity)
    calc h^2*G.card = G.card*h^2 := mul_comm ..
         _ ≤ S.card*M.card := hs
         _ ≤ (L^2*h^2)*M.card := Nat.mul_le_mul_right _ hSsz
         _ = _ := by ring
  refine ⟨a₀,(mem_product.mp hS).1,c₀,(mem_product.mp hS).2,M,(filter_subset ..).trans (filter_subset ..),
    hbound.trans ((Nat.mul_le_mul_left 2 hh').trans_eq (mul_assoc ..).symm),?_⟩
  intro e he
  obtain ⟨ha,hc⟩ := mem_product.mp (mem_filter.mp he).2
  obtain ⟨i,hi,hi'⟩ := mem_image.mp ha
  obtain ⟨j,hj,hj'⟩ := mem_image.mp hc
  exact ⟨⟨i,(hD _ hi),hi',(mem_filter.mp hi).2⟩,⟨j,(hU _ hj),hj',(mem_filter.mp hj).2⟩⟩

/-- Assigning one statistic independently to each extreme site forces one
frequent joint value on many genuine marks, by their pair cap. -/
theorem common_level [DecidableEq I] (E : Finset I) (a : I→A) (c : I→C) (f : A→Γ) (g : C→Γ)
    {k h L : ℕ} (hE : E.Nonempty) (hh : 0<h) (cap : Cap E a c k)
    (eqlevel : ∀i∈E, f (a i)=g (c i)) (acard : (E.image a).card≤L*h)
    (deg : 2*(k*h)*(E.image c).card≤E.card) :
    ∃ t:Γ, ∃M⊆E, E.card≤(2*L)*M.card ∧ ∀i∈M, f (a i)=t := by
  classical
  let A' := E.image a
  let freq t := A'.filter fun y ↦ f y=t
  let T := (A'.image f).filter fun t ↦ h≤(freq t).card
  have hsize : T.card≤L := by
    apply Nat.le_of_mul_le_mul_left (c:=h) _ hh
    calc h*T.card = ∑ _∈T,h := by simp [mul_comm]
         _ ≤ ∑t∈T,(freq t).card := sum_le_sum fun t ht ↦ (mem_filter.mp ht).2
         _ = _ := sum_card_fiberwise_eq_card_filter A' T f
         _ ≤ A'.card := card_filter_le ..
         _ ≤ h*L := acard.trans_eq (mul_comm ..)
  let G := E.filter fun i ↦ f (a i)∈T
  let V := E\G
  have vsub : V ⊆ E := sdiff_subset
  have hV (u) (hu:u∈V.image c) : (V.filter fun i ↦ c i=u).card ≤ k*h := by
    obtain ⟨e,he,rfl⟩ := mem_image.mp hu
    let U := V.filter fun i ↦ c i=c e
    have hcount := image_cap cap (show U⊆star E c e from
      fun i hi ↦ mem_filter.mpr ⟨vsub (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩)
    have hkeep : f (a e)∉T := fun hm ↦ (mem_sdiff.mp he).2 (mem_filter.mpr ⟨vsub he,hm⟩)
    have hsmall : (freq (f (a e))).card<h := lt_of_not_ge fun h ↦
      hkeep (mem_filter.mpr ⟨mem_image_of_mem _ (mem_image_of_mem _ (vsub he)),h⟩)
    refine hcount.trans (Nat.mul_le_mul_left k ((card_le_card ?_).trans hsmall.le))
    intro t ht
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
    have hjE := vsub (mem_filter.mp hj).1
    have hfe : f (a j)=f (a e) := by rw [eqlevel _ hjE,eqlevel _ (vsub he),(mem_filter.mp hj).2]
    exact mem_filter.mpr ⟨mem_image_of_mem _ hjE,hfe⟩
  have vcnt := (V.card_le_mul_card_image (k*h) hV).trans
    (Nat.mul_le_mul_left _ (card_le_card (image_subset_image (f:=c) vsub)))
  have hsum : V.card+G.card=E.card := card_sdiff_add_card_eq_card (filter_subset ..)
  have hG : E.card≤2*G.card := by rw [mul_assoc] at deg; omega
  have Gne : G.Nonempty := Finset.card_pos.mp (by have := hE.card_pos; omega)
  obtain ⟨u,hu⟩ := Gne
  have Tne : T.Nonempty := ⟨f (a u),(mem_filter.mp hu).2⟩
  obtain ⟨t,-,hm⟩ := popular_slot G T Tne (fun i ↦ {f (a i)}) (d:=1)
    (fun i hi ↦ singleton_subset_iff.mpr (mem_filter.mp hi).2) (by simp)
  let M := G.filter fun i ↦ f (a i)=t
  have hM : G.card≤L*M.card := by
    simp only [mul_one,mem_singleton] at hm
    simpa only [M,eq_comm (a:=t)] using hm.trans (Nat.mul_le_mul_right _ hsize)
  exact ⟨t,M,(filter_subset ..).trans (filter_subset ..),
    hG.trans ((Nat.mul_le_mul_left _ hM).trans_eq (mul_assoc ..).symm),fun i hi ↦ (mem_filter.mp hi).2⟩

private theorem triple_choice (E : Finset I) (P Q S : I→Prop)
    (covers : ∀i∈E, P i ∨ Q i ∨ S i) :
    ∃M⊆E, E.card≤3*M.card ∧ ((∀i∈M,P i) ∨ (∀i∈M,Q i) ∨ (∀i∈M,S i)) := by
  classical
  let test (i:I) : Fin 3 → Prop := ![P i,Q i,S i]
  let opts i := univ.filter (test i)
  have hcard (i) (hi:i∈E) : 1≤(opts i).card := by
    apply one_le_card.mpr
    rcases covers i hi with h|h|h
    · exact ⟨0,mem_filter.mpr ⟨mem_univ _,h⟩⟩
    · exact ⟨1,mem_filter.mpr ⟨mem_univ _,h⟩⟩
    · exact ⟨2,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  obtain ⟨j,-,hj⟩ := popular_slot E univ univ_nonempty opts (fun _ _ ↦ subset_univ _) hcard
  refine ⟨E.filter (fun i ↦ j∈opts i),filter_subset ..,by simpa using hj,?_⟩
  fin_cases j
  · left; exact fun i hi ↦ (mem_filter.mp (mem_filter.mp hi).2).2
  · right; left; exact fun i hi ↦ (mem_filter.mp (mem_filter.mp hi).2).2
  · right; right; exact fun i hi ↦ (mem_filter.mp (mem_filter.mp hi).2).2

theorem cap_subset {E S : Finset I} {a : I→A} {b : I→B} {k : ℕ}
    (hs : S⊆E) (h : Cap E a b k) : Cap S a b k := fun x y ↦
  (card_le_card (filter_subset_filter _ hs)).trans (h x y)

theorem trim_low (E : Finset I) (b : I→B) (g : ℕ) (cnt : 2*g*(E.image b).card≤E.card) :
    ∃S⊆E, E.card≤2*S.card ∧ ∀ e∈S,g+1≤(star S b e).card := by
  classical
  let S := E.filter fun i ↦ g<(star E b i).card
  let V := E\S
  have vsub : V ⊆ E := sdiff_subset
  have vsz : V.card ≤ g*(E.image b).card := by
    refine (V.card_le_mul_card_image (f:=b) g (fun t ht ↦ ?_)).trans
      (Nat.mul_le_mul_left _ (card_le_card (image_subset_image vsub)))
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    have h : (star E b i).card ≤ g := le_of_not_gt fun hm ↦ (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨vsub hi,hm⟩)
    exact (card_le_card (filter_subset_filter _ vsub)).trans h
  have hsum : V.card+S.card=E.card := card_sdiff_add_card_eq_card (filter_subset ..)
  have hG : E.card≤2*S.card := by rw [mul_assoc] at cnt; omega
  refine ⟨S,filter_subset ..,hG,?_⟩
  intro e he
  have hep := (mem_filter.mp he).2
  have hsame : star E b e ⊆ star S b e := by
    intro i hi
    obtain ⟨hiE,hib⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hiE,by simpa [StarLock.star,hib] using hep⟩,hib⟩
  exact (Nat.succ_le_of_lt hep).trans (card_le_card hsame)

private theorem chunk {r n : ℕ} (hr : 0<r) (hn : r≤n) : ∃h:ℕ,0<h ∧ r*h≤n ∧ n≤(2*r)*h := by
  have hm := Nat.mod_lt n hr
  have h0 : 1≤n/r := (Nat.le_div_iff_mul_le hr).mpr (by simpa using hn)
  have htail : r≤r*(n/r) := by simpa only [mul_one] using Nat.mul_le_mul_left r h0
  exact ⟨n/r,h0,Nat.mul_div_le ..,by rw [mul_assoc]; have := Nat.mod_add_div n r; omega⟩

end Counting
section Geometry
variable {F Γ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ)

def radius (x q : F×F) : Γ := v (x.1-q.1)

theorem radius_pos {x q : F×F} (h : Hit x q) : 0<radius v x q := v.pos_iff.mpr (left_ne_zero_of_mul_eq_one h)

theorem inv_radius {x q : F×F} (h : Hit x q) : v (x.2-q.2) = (radius v x q)⁻¹ := by
  have H : x.2-q.2 = (x.1-q.1)⁻¹ := by
    apply (mul_left_cancel₀ (left_ne_zero_of_mul_eq_one h))
    rw [mul_inv_cancel₀ (left_ne_zero_of_mul_eq_one h)]; exact h
  rw [H,v.map_inv,radius]

/-- The order is from steep (`a`, small z-spoke) through middle (`b`) to
flat (`c`, large z-spoke) in multiplicative valuation conventions. -/
structure Ordered (a b c q : F×F) : Prop where
  ha : Hit a q
  hb : Hit b q
  hc : Hit c q
  ab : radius v a q < radius v b q
  bc : radius v b q < radius v c q

theorem pivot_norms {a b c q : F×F} (h : Ordered v a b c q) :
    v (b.1-a.1)=radius v b q ∧ v (b.2-c.2)=(radius v b q)⁻¹ := by
  refine ⟨shell v b.1 q.1 a.1 (by rw [v.map_sub_swap q.1 a.1]; exact h.ab),?_⟩
  apply (shell v b.2 q.2 c.2 ?_).trans (inv_radius v h.hb)
  rw [v.map_sub_swap q.2 c.2,inv_radius v h.hb,inv_radius v h.hc]
  exact (inv_lt_inv₀ (radius_pos v h.hc) (radius_pos v h.hb)).mpr h.bc

variable {I A B C : Type*} [DecidableEq A] [DecidableEq B] [DecidableEq C]

theorem owned_or_matched (E : Finset I) (a : I→A) (b : I→B) (c : I→C)
    (x : A→F×F) (y : B→F×F) (z : C→F×F) (q : I→F×F) {k h L : ℕ}
    (hE : E.Nonempty) (hk : 0<k) (hh : 0<h) (acap : Cap E a b k) (ccap : Cap E c b k)
    (acard : (E.image a).card≤L*h) (ccard : (E.image c).card≤L*h)
    (deg : 4*(k*h)*(E.image b).card≤E.card)
    (data : ∀e∈E, Ordered v (x (a e)) (y (b e)) (z (c e)) (q e)) :
    let m e := radius v (y (b e)) (q e)
    ∃M⊆E, E.card≤(6*L^2)*M.card ∧
      ((∃u:B→Γ, ∀i∈M,m i=u (b i)) ∨ (∃f:A→Γ, ∃g:C→Γ, ∀i∈M, m i=f (a i) ∧ m i=g (c i))) := by
  classical
  let m (e:I) := radius v (y (b e)) (q e)
  obtain ⟨a₀,-,c₀,-,G,hG,hcnt,htails⟩ := weak_pivots E a b c m hE hk hh acap ccap acard ccard deg
  let d (t:B) := v ((y t).1-(x a₀).1)
  let j (t:B) := v ((y t).2-(z c₀).2)
  let f (t:A) := v ((x t).1-(x a₀).1)
  let g (t:C) := (v ((z t).2-(z c₀).2))⁻¹
  have hcases (e) (he:e∈G) : m e=d (b e) ∨ m e=(j (b e))⁻¹ ∨ (m e=f (a e) ∧ m e=g (c e)) := by
    obtain ⟨⟨u,hu,huA,hule⟩,⟨w,hw,hwC,hew⟩⟩ := htails e he
    have hu' := mem_filter.mp hu
    have hw' := mem_filter.mp hw
    have hx := (pivot_norms v (data u hu'.1)).1
    have hy := (pivot_norms v (data w hw'.1)).2
    change _=m u at hx
    change _=(m w)⁻¹ at hy
    rw [hu'.2,huA] at hx
    rw [hw'.2,hwC] at hy
    have dx : d (b e)≤ m e := hx.le.trans hule
    have jy : j (b e)≤(m e)⁻¹ := hy.le.trans ((inv_le_inv₀ (radius_pos v (data w hw'.1).hb)
      (radius_pos v (data e (hG he)).hb)).mpr hew)
    rcases dx.eq_or_lt with h|hx'
    · exact Or.inl h.symm
    rcases jy.eq_or_lt with h|hy'
    · right; left; rw [h,inv_inv]
    obtain ⟨h1,h2⟩ := pivot_norms v (data e (hG he))
    have ux : v ((x (a e)).1-(y (b e)).1)=m e := (v.map_sub_swap ..).trans h1
    have uy : v ((z (c e)).2-(y (b e)).2)=(m e)⁻¹ := (v.map_sub_swap ..).trans h2
    have hfx := (shell v (x (a e)).1 (y (b e)).1 (x a₀).1 (ux.symm ▸ hx')).trans ux
    have hgy := (shell v (z (c e)).2 (y (b e)).2 (z c₀).2 (uy.symm ▸ hy')).trans uy
    exact Or.inr <| Or.inr ⟨hfx.symm,by simp [g,hgy]⟩
  obtain ⟨M,hM,hmc,hcase⟩ := triple_choice G _ _ _ hcases
  refine ⟨M,hM.trans hG,(hcnt.trans (Nat.mul_le_mul_left _ hmc)).trans_eq (by ring),?_⟩
  rcases hcase with h|h|h
  · exact Or.inl ⟨d,h⟩
  · exact Or.inl ⟨fun t ↦ (j t)⁻¹,h⟩
  · exact Or.inr ⟨f,g,h⟩

/-- A canonical local branch for a vertical/flat site pair; pairs with no
transverse range at all may be assigned any value. -/
noncomputable def slot [IsAlgClosed F] (a c : F×F) : F×F :=
  if h : 1<v (c.1-a.1)*v (a.2-c.2) then Classical.choose (star_windows v a c h) else (0,0)

theorem local_speed {b p q : F×F} (hp : Hit b p) (hq : Hit b q) {R:Γ}
    (hr : radius v b p=R) (hs : radius v b q=R) :
    v (p.2-q.2)=(R^2)⁻¹*v (p.1-q.1) := by
  unfold radius at hr hs
  rw [hit_secant_y v hp hq,hr,hs,pow_two,div_eq_mul_inv,mul_comm]

/-- Across two hits in the same middle star, no matter how its position or
median changes relative to other stars, the crossed extreme pair's single
canonical branch is strictly accurate in the two projected coordinates. -/
theorem local_window [IsAlgClosed F] {a b c p q : F×F}
    (ha : Hit a p) (hp : Hit b p) (hq : Hit b q) (hc : Hit c q) {R D : Γ}
    (hr : radius v b p=R) (hs : radius v b q=R)
    (hz : radius v a p<R) (hw : R<radius v c q) (hx : v (p.1-q.1)≤D) (dpos : 0<D) :
    v (p.1-(slot v a c).1)<D ∧ v (q.2-(slot v a c).2)<(R^2)⁻¹*D := by
  have r0 : 0<R := hr ▸ radius_pos v hp
  have ra := radius_pos v ha
  have rc := radius_pos v hc
  have za : v (q.1-p.1)≤R := by
    apply (ultra v q.1 b.1 p.1).trans
    rw [v.map_sub_swap q.1 b.1,←radius,←radius,hr,hs,max_self]
  have wc : v (p.2-q.2)≤R⁻¹ := by
    apply (ultra v p.2 b.2 q.2).trans
    rw [v.map_sub_swap p.2 b.2,inv_radius v hp,inv_radius v hq,hr,hs,max_self]
  have zq : v (q.1-a.1) ≤ R := by
    refine (ultra v q.1 p.1 a.1).trans (max_le za ?_)
    rw [v.map_sub_swap p.1 a.1]; exact hz.le
  have wp : v (p.2-c.2) ≤ R⁻¹ := by
    refine (ultra v p.2 q.2 c.2).trans (max_le wc ?_)
    rw [v.map_sub_swap q.2 c.2,inv_radius v hc]; exact (inv_le_inv₀ rc r0).mpr hw.le
  have vd := shell v c.1 q.1 a.1 (zq.trans_lt hw)
  have ra' := (inv_lt_inv₀ r0 ra).mpr hz
  have ve : v (a.2-c.2)=(radius v a p)⁻¹ :=
    (shell v a.2 p.2 c.2 ((wp.trans_lt ra').trans_eq (inv_radius v ha).symm)).trans (inv_radius v ha)
  change v (c.1-a.1)=radius v c q at vd
  have gap : 1<v (c.1-a.1)*v (a.2-c.2) := by
    rw [vd,ve,←div_eq_mul_inv]; exact (one_lt_div₀ ra).mpr (hz.trans hw)
  have hl := (Classical.choose_spec (star_windows v a c gap)).2.2.2.2 p q D ((R^2)⁻¹*D) ha hc
    (ve.symm ▸ wp.trans_lt ra') (vd.symm ▸ zq.trans_lt hw) hx
    ((local_speed v hp hq hr hs).trans_le (mul_le_mul' le_rfl hx))
    (by
      apply (div_lt_iff₀ <| pow_pos (ve.trans_gt (inv_pos.mpr ra)) _).mpr
      rw [ve,←inv_pow]
      exact (mul_lt_mul_of_pos_right (pow_lt_pow_left₀ ra' zero_le (n:=2) (by decide)) dpos).trans_eq (mul_comm ..))
    (by
      rw [vd,div_eq_mul_inv,mul_comm D]
      apply mul_lt_mul_of_pos_right _ dpos
      exact (inv_lt_inv₀ (pow_pos rc 2) (pow_pos r0 2)).mpr ((sq_lt_sq₀ zero_le zero_le).mpr hw))
  unfold slot
  rw [dif_pos gap,v.map_sub_swap p.1,v.map_sub_swap q.2]
  exact hl

/-- Purely geometric wrapper around the multiplicity-tolerant combinatorial
capture. All we need is a site-owned median: no positioning condition,
branch-separated assignment, band assumption, or common rescaling. -/
theorem owned_lock [IsAlgClosed F] [DecidableEq I] (E : Finset I) (a : I→A) (b : I→B) (c : I→C)
    (x : A→F×F) (y : B→F×F) (z : C→F×F) (q : I→F×F) (R : B→Γ) {k h L : ℕ}
    (hE : E.Nonempty) (hk : 0<k) (hh : 0<h) (acap : Cap E a b k) (ccap : Cap E c b k)
    (acard : (E.image a).card ≤ L*h) (ccard : (E.image c).card ≤ L*h)
    (minDeg : ∀ e∈E, 2*(2*(k*h))+1 ≤ (star E b e).card)
    (data : ∀e∈E, Ordered v (x (a e)) (y (b e)) (z (c e)) (q e))
    (owns : ∀e∈E, radius v (y (b e)) (q e)=R (b e)) (hq : Set.InjOn q (E:Set I)) :
    ∃ ua:A→Γ, ∃ uc:C→Γ, ∃ M⊆E,
      (∀ e∈M, 0<ua (a e) ∧ 0<uc (c e) ∧ uc (c e)=((R (b e))^2)⁻¹*ua (a e)) ∧
      E.card ≤ (L^3*(L+1)^2)*M.card := by
  classical
  let d (i j:I) := v ((q i).1-(q j).1)
  let s (t:B) := (R t^2)⁻¹
  have hpq {p q' : I} (hm : p∈E) (hstar : q'∈star E b p) :
      v ((q p).2-(q q').2)=s (b p)*d p q' := by
    have hb := (mem_filter.mp hstar).2
    have hqE := (mem_filter.mp hstar).1
    have h1 := (data q' hqE).hb
    have h2 := owns q' hqE
    rw [hb] at h1 h2
    exact local_speed v (data p hm).hb h1 (owns p hm) h2
  apply star_lock v E a b c (fun e ↦ (q e).1) (fun e ↦ (q e).2) s
    (fun e f ↦ (slot v (x e) (z f)).1) (fun e f ↦ (slot v (x e) (z f)).2)
    hE hk hh acap ccap acard ccard minDeg (fun _ hp _ hq ↦ hpq hp hq)
  dsimp only
  intro p hp t ht htp i hi j hj
  have dpos : 0<d p t := by
    apply v.pos_iff.mpr
    intro hx
    have hxy := sub_eq_zero.mp hx
    have hy := hpq hp ht
    simp only [d,hx,map_zero,mul_zero] at hy
    exact htp (hq hp (mem_filter.mp ht).1 (Prod.ext hxy (sub_eq_zero.mp (v.zero_iff.mp hy)))).symm
  have hiS := mem_filter.mp (mem_filter.mp hi).1
  have hjS := mem_filter.mp (mem_filter.mp hj).1
  have Di := data i hiS.1
  have Dj := data j hjS.1
  have roi := owns i hiS.1
  have roj := owns j hjS.1
  rw [hiS.2] at Di roi
  rw [hjS.2] at Dj roj
  have hclose : d i j ≤ d p t := by
    apply (ultra v (q i).1 (q p).1 (q j).1).trans
    rw [v.map_sub_swap (q i).1 (q p).1]; exact max_le (mem_filter.mp hi).2 (mem_filter.mp hj).2
  exact local_window v Di.ha Di.hb Dj.hb Dj.hc roi roj (Di.ab.trans_eq roi) (roj.symm ▸ Dj.bc) hclose dpos

/-- Safe positive scale tags in the additive group of units. Radii outside
used labels (which may be zero) are harmless. -/
noncomputable def addTag (t : Γ) : Additive Γˣ :=
  Additive.ofMul (if h : t=0 then 1 else Units.mk0 t h)

theorem addTag_coe {t : Γ} (ht : 0<t) : (((addTag t).toMul:Γˣ):Γ)=t := by simp [addTag,ht.ne']

noncomputable def decode (u : Additive Γˣ) : Γ := by
  classical
  exact if h : ∃r:Γ,0<r ∧ (r^2)⁻¹=(u.toMul:Γ) then Classical.choose h else 0

theorem decode_owned {r:Γ} (hr : 0<r) : decode (addTag ((r^2)⁻¹))=r := by
  have h : ∃t:Γ,0<t ∧ (t^2)⁻¹=((addTag ((r^2)⁻¹)).toMul:Γ) :=
    ⟨r,hr,(addTag_coe (inv_pos.mpr (pow_pos hr 2))).symm⟩
  rw [decode,dif_pos h]
  have hm := (Classical.choose_spec h).2.trans (addTag_coe (inv_pos.mpr (pow_pos hr 2)))
  have hp : (Classical.choose h)^2 = r^2 := inv_injective hm
  exact (sq_le_sq₀ zero_le zero_le).mp hp.le |>.antisymm ((sq_le_sq₀ zero_le zero_le).mp hp.ge)

/-- Numerical thresholds depending solely on density denominator `J` and
pair cap `k`, not on coordinates or any valuation. -/
def firstSize (k J : ℕ) : ℕ := 4*k*J
def middleCost (k J : ℕ) : ℕ := J*(6*(2*firstSize k J)^2)
def nextSize (k J : ℕ) : ℕ := 8*k*middleCost k J
def cost (k J : ℕ) : ℕ := middleCost k J*(2*((2*nextSize k J)^3*(2*nextSize k J+1)^2)+2*(2*nextSize k J))

/-- Every dense genuine three-strict-spoke diagram (including arbitrary
variation of the scale at a middle site) yields a dense fixed-median
family or a dense family with exact, torsion-free additive tags and a
middle-tag decoder for its true median. All constants uniform in the
algebraically closed field, value group, site labels and valuation. -/
theorem varying [IsAlgClosed F] [DecidableEq I] (E : Finset I) (a : I→A) (b : I→B) (c : I→C)
    (x : A→F×F) (y : B→F×F) (z : C→F×F) (q : I→F×F) {n k J : ℕ}
    (hk : 0<k) (hJ : 0<J) (hn : nextSize k J ≤ n) (hden : n^2 ≤ J*E.card)
    (ab : Cap E a b k) (cb : Cap E c b k) (ac : Cap E a c k)
    (ha : (E.image a).card≤n) (hb : (E.image b).card≤n) (hc : (E.image c).card≤n)
    (hq : Set.InjOn q (E:Set I)) (data : ∀e∈E, Ordered v (x (a e)) (y (b e)) (z (c e)) (q e)) :
    let m e := radius v (y (b e)) (q e)
    ∃ M⊆E, n^2 ≤ cost k J * M.card ∧
     ((∃ r, ∀e∈M, m e=r) ∨ (∃u:A→Additive Γˣ, ∃v':B→Additive Γˣ, ∃w:C→Additive Γˣ,
         ∀e∈M, u (a e)+v' (b e)=w (c e) ∧ m e=decode (v' (b e)))) := by
  classical
  let r := firstSize k J
  let U := middleCost k J
  let s := nextSize k J
  have hr : 0<r := by dsimp [r,firstSize]; positivity
  have hJu : J≤U := by
    dsimp [U,middleCost]; apply Nat.le_mul_of_pos_right _; change 0<6*(2*r)^2; positivity
  have hrs : r≤ s := by
    dsimp [r,s,nextSize,firstSize]; exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide : 4≤8)) hJu
  obtain ⟨h,hpos,hlo,hhi⟩ := chunk hr (hrs.trans hn)
  have nn : 0<n := hr.trans_le (hrs.trans hn)
  have e0 : E.Nonempty := card_pos.mp (by by_contra! h; rw [Nat.le_zero.mp h,mul_zero] at hden; exact hden.not_gt (pow_pos nn _))
  have dg : 4*(k*h)*(E.image b).card≤E.card := by
    apply Nat.le_of_mul_le_mul_left (c:=J) _ hJ
    calc J * (4*(k*h)*(E.image b).card) = (r*h)*(E.image b).card := by dsimp [r,firstSize]; ring
         _ ≤ n*n := Nat.mul_le_mul hlo hb
         _ ≤ _ := by simpa [pow_two] using hden
  obtain ⟨G,hG,hcnt,hcase⟩ := owned_or_matched v E a b c x y z q e0 hk hpos ab cb
    (ha.trans hhi) (hc.trans hhi) dg data
  have sizes : n^2≤U*G.card := hden.trans ((Nat.mul_le_mul_left J hcnt).trans_eq (mul_assoc ..).symm)
  have U0 := hJ.trans_le hJu
  have s0 := hr.trans_le hrs
  obtain ⟨h',hh',hlo',hhi'⟩ := chunk s0 hn
  have G0 : G.Nonempty := card_pos.mp (by by_contra! h; rw [Nat.le_zero.mp h,mul_zero] at sizes; exact sizes.not_gt (pow_pos nn _))
  let L := 2*s
  have sz (g : I→A) (hcard:(E.image g).card≤n) : (G.image g).card≤L*h' :=
    (card_le_card (image_subset_image hG)).trans (hcard.trans hhi')
  have sz' (g : I→C) (hcard:(E.image g).card≤n) : (G.image g).card≤L*h' :=
    (card_le_card (image_subset_image hG)).trans (hcard.trans hhi')
  have bd (f:I→B) (hcard:(E.image f).card≤n) : 2*(2*(2*(k*h')))*(G.image f).card≤G.card := by
    apply Nat.le_of_mul_le_mul_left (c:=U) _ U0
    calc U*(2*(2*(2*(k*h')))*(G.image f).card) = (s*h')*(G.image f).card := by
           dsimp [s,U,nextSize]; ring
         _ ≤ n*n := Nat.mul_le_mul hlo' ((card_le_card (image_subset_image hG)).trans hcard)
         _ ≤ _ := by simpa [pow_two] using sizes
  rcases hcase with ⟨R,owns⟩|⟨f,g,ech⟩
  · obtain ⟨S,hS,hclean,hmindeg⟩ := trim_low G b (2*(2*(k*h'))) (bd b hb)
    have S0 : S.Nonempty := card_pos.mp (by have := G0.card_pos; omega)
    have SE := hS.trans hG
    obtain ⟨ua,uc,M,hM,hlocks,hm⟩ := owned_lock v S a b c x y z q R S0 hk hh'
      (cap_subset SE ab) (cap_subset SE cb) ((card_le_card (image_subset_image hS)).trans (sz _ ha))
      ((card_le_card (image_subset_image hS)).trans (sz' _ hc)) hmindeg (fun e he ↦ data e (SE he))
      (fun e he ↦ owns e (hS he)) (hq.mono (coe_subset.mpr SE))
    let ub (t:B) := ((R t)^2)⁻¹
    refine ⟨M,hM.trans SE,?_,Or.inr ⟨fun i ↦ addTag (ua i),fun j ↦ addTag (ub j),fun t ↦ addTag (uc t),?_⟩⟩
    · refine sizes.trans ((Nat.mul_le_mul_left U (hclean.trans (Nat.mul_le_mul_left 2 hm))).trans ?_)
      change U*(2*((L^3*(L+1)^2)*M.card))≤U*(2*(L^3*(L+1)^2)+2*L)*M.card
      rw [mul_add,add_mul]; apply le_trans _ (Nat.le_add_right ..); apply le_of_eq; ac_rfl
    · intro e he
      obtain ⟨hA,hC,hrel⟩ := hlocks e he
      have hr' : 0<R (b e) := owns e (hS (hM he)) ▸ radius_pos v (data e (SE (hM he))).hb
      constructor
      · change _ = Additive.ofMul _
        apply Additive.toMul.injective
        change (addTag (ua (a e))).toMul * (addTag (ub (b e))).toMul = (addTag (uc (c e))).toMul
        apply Units.ext
        rw [Units.val_mul,addTag_coe hA,addTag_coe hC,addTag_coe (t:=ub (b e)) (inv_pos.mpr (pow_pos hr' 2))]
        exact (mul_comm ..).trans hrel.symm
      · exact (owns e (hS (hM he))).trans (decode_owned hr').symm
  · have cdeg : 2*(k*h')*(G.image c).card ≤ G.card := by
      apply Nat.le_of_mul_le_mul_left (c:=U) _ U0
      calc U*(2*(k*h')*(G.image c).card) ≤ (s*h')*(G.image c).card := by
             rw [←mul_assoc]; apply Nat.mul_le_mul_right
             change U*(2*(k*h'))≤(8*k*U)*h'
             calc U*(2*(k*h')) = 2*(k*U*h') := by ring
                  _ ≤ 8*(k*U*h') := Nat.mul_le_mul_right _ (by decide)
                  _ = _ := by ring
           _ ≤ n*n := Nat.mul_le_mul hlo' ((card_le_card (image_subset_image hG)).trans hc)
           _ ≤ _ := by simpa [pow_two] using sizes
    obtain ⟨t,M,hM,hm,hval⟩ := common_level G a c f g G0 hh' (cap_subset hG ac)
      (fun e he ↦ (ech e he).1.symm.trans (ech e he).2) (sz _ ha) cdeg
    refine ⟨M,hM.trans hG,sizes.trans ((Nat.mul_le_mul_left _ hm).trans ?_),Or.inl ⟨t,fun e he ↦ (ech e (hM he)).1.trans (hval e he)⟩⟩
    change U*((2*L)*M.card)≤U*(_+2*L)*M.card
    rw [mul_add,add_mul]; apply le_trans _ (Nat.le_add_left ..); apply le_of_eq; ac_rfl

end Geometry
end Erdos104.StrictSpokes
