import Mathlib

/-! # Two-pivot capture on ultrametric stars

Each marked triple belongs to its middle label's `star`. Large closed balls
are simultaneously hit by two fixed opposite-role labels on many ordered
pairs. All combinatorics counts the original marks, not their projections. -/

namespace Erdos104.StarLock
open Finset

theorem few_small {I Γ : Type*} [LinearOrder Γ] (s : Finset I) (r : I→Γ) (h : ℕ) :
    (s.filter fun i ↦ (s.filter fun j ↦ r j≤r i).card<h).card ≤ h := by
  classical
  let S := s.filter fun i ↦ (s.filter fun j ↦ r j≤r i).card<h
  by_cases hs : S.Nonempty
  · obtain ⟨i,hi,hmax⟩ := S.exists_max_image r hs
    exact (Finset.card_le_card (show S⊆s.filter fun j ↦ r j≤r i from
      fun j hj ↦ mem_filter.mpr ⟨(mem_filter.mp hj).1,hmax j hj⟩)).trans (mem_filter.mp hi).2.le
  · exact (show S.card=0 from by simpa using hs).le.trans (Nat.zero_le _)

/-- One slot (e.g. an ordered pair of opposite site labels) belongs to at
 least the average number of catalogs. -/
theorem popular_slot {I J : Type*} [DecidableEq J] (s : Finset I) (t : Finset J)
    (ht : t.Nonempty) (f : I→Finset J) {d : ℕ} (hsub : ∀ i∈s, f i⊆t)
    (hcard : ∀ i∈s, d≤(f i).card) :
    ∃ j∈t, s.card*d≤t.card*(s.filter fun i ↦ j∈f i).card := by
  classical
  obtain ⟨j,hj,hmax⟩ := t.exists_max_image (fun j ↦ (s.filter fun i ↦ j∈f i).card) ht
  refine ⟨j,hj,?_⟩
  have hab (i) (hi:i∈s) : (t.bipartiteAbove (fun i j ↦ j∈f i) i) = f i := by
    ext x
    simp only [bipartiteAbove,mem_filter]
    exact and_iff_right_of_imp ((hsub i hi) (x:=x))
  have hh := Finset.card_nsmul_le_card_nsmul (R:=ℕ) (s:=s) (t:=t) (fun i j ↦ j∈f i)
    (fun i hi ↦ (hab i hi).symm ▸ hcard i hi) (fun j hj ↦ hmax j hj)
  simpa only [Nat.nsmul_eq_mul] using hh

section Config
variable {I A B C Γ : Type*} [LinearOrder Γ] [DecidableEq I] [DecidableEq A] [DecidableEq B] [DecidableEq C]

def star (E : Finset I) (b : I→B) (p:I) : Finset I := E.filter fun i ↦ b i=b p

def ball (E : Finset I) (b : I→B) (d : I→I→Γ) (p q:I) : Finset I :=
  (star E b p).filter fun j ↦ d p j≤d p q

def ends (E : Finset I) (b : I→B) (d : I→I→Γ) (g : ℕ) (p:I) : Finset I :=
  ((star E b p).filter fun i ↦ g≤(ball E b d p i).card).erase p

def goodPairs (E : Finset I) (b : I→B) (d : I→I→Γ) (g : ℕ) : Finset (I×I) :=
  (E.product E).filter fun x ↦ x.2∈ends E b d g x.1

theorem ends_large {E : Finset I} {b : I→B} {d : I→I→Γ} {g : ℕ} {p:I}
    (hd : 2*g+1≤(star E b p).card) : g≤(ends E b d g p).card := by
  let S:=star E b p
  have h1 := few_small S (d p) g
  let U := S.filter fun i ↦ g≤(ball E b d p i).card
  have hh : U.card+(S.filter fun i ↦ (ball E b d p i).card<g).card=S.card := by
    convert Finset.card_filter_add_card_filter_not (s:=S) (p:=fun i ↦ g≤(ball E b d p i).card) using 1
    simp [U,not_le]
  change (S.filter fun i ↦ (ball E b d p i).card<g).card≤g at h1
  change 2*g+1≤S.card at hd
  change g≤(U.erase p).card
  have hh' := Finset.card_erase_of_mem (s:=U) (a:=p)
  by_cases he : p∈U
  · rw [hh' he]; omega
  · rw [Finset.erase_eq_of_notMem he]; omega

theorem goodPairs_large (E : Finset I) (b : I→B) (d : I→I→Γ) (g : ℕ)
    (hd : ∀ p∈E, 2*g+1≤(star E b p).card) : E.card*g ≤ (goodPairs E b d g).card := by
  classical
  have hmem {i} {j} (h : j∈ends E b d g i) : j∈E :=
    (mem_filter.mp (mem_filter.mp (mem_of_mem_erase h)).1).1
  unfold goodPairs
  rw [Finset.card_eq_sum_ones ((E.product E).filter _),Finset.sum_filter]
  rw [Finset.product_eq_sprod,E.sum_product]
  calc E.card*g = ∑ _ ∈ E,g := by simp
       _ ≤ ∑ i ∈ E, ∑ j ∈ E, if (i,j).2 ∈ ends E b d g (i,j).1 then (1:ℕ) else 0 := by
         apply sum_le_sum
         intro i hi
         have hsf : E.filter (fun j ↦ j∈ends E b d g i)=ends E b d g i := by
           ext j; simp only [mem_filter]; exact and_iff_right_of_imp hmem
         change g ≤ ∑ j ∈ E, if j∈ends E b d g i then 1 else 0
         rw [←sum_filter,hsf]; simpa using ends_large (d:=d) (hd i hi)

/-- A bounded mark count on each ordered pair of role labels. -/
def Cap (E : Finset I) (a : I→A) (b : I→B) (k : ℕ) : Prop :=
  ∀ x y, (E.filter fun i ↦ a i=x ∧ b i=y).card ≤ k

omit [DecidableEq I] in
theorem image_cap {E U : Finset I} {a : I→A} {b : I→B} {k : ℕ} (cap : Cap E a b k)
    {p : I} (hu : U⊆star E b p) : U.card≤k*(U.image a).card := by
  classical
  apply card_le_mul_card_image
  intro t _
  apply le_trans _ (cap t (b p))
  apply card_le_card
  intro i hi
  have hx := mem_filter.mp hi
  have hy := mem_filter.mp (hu hx.1)
  exact mem_filter.mpr ⟨hy.1,hx.2,hy.2⟩

def edits (E : Finset I) (a : I→A) (b : I→B) (c : I→C) (d : I→I→Γ)
    (g:ℕ) (a₀:A) (c₀:C) : Finset (I×I) := (goodPairs E b d g).filter fun p ↦
      a₀ ∈ (ball E b d p.1 p.2).image a ∧ c₀ ∈ (ball E b d p.1 p.2).image c

/-- Two global pivots simultaneously capture many large directed pairs.
 The role sizes occur separately in the final bound. -/
theorem two_pivots (E : Finset I) (a : I→A) (b : I→B) (c : I→C) (d : I→I→Γ)
    {k h : ℕ} (hE : E.Nonempty) (hk : 0<k) (acap : Cap E a b k) (ccap : Cap E c b k)
    (minDeg : ∀ p∈E, 2*(2*(k*h))+1 ≤ (star E b p).card) :
    ∃ a₀∈E.image a, ∃ c₀∈E.image c,
      E.card * (2*(k*h)) * h^2 ≤ ((E.image a).card * (E.image c).card) *
        (edits E a b c d (2*(k*h)) a₀ c₀).card := by
  classical
  let P := goodPairs E b d (2*(k*h))
  let U (p : I×I) := ball E b d p.1 p.2
  let slots (p : I×I) := ((U p).image a) ×ˢ ((U p).image c)
  let T := (E.image a) ×ˢ (E.image c)
  have hT : T.Nonempty := (hE.image _).product (hE.image _)
  have us (p) : U p⊆star E b p.1 := Finset.filter_subset ..
  have usE (p) : U p ⊆ E := (us p).trans (Finset.filter_subset ..)
  have hsub (p) (_:p∈P) : slots p⊆T :=
    Finset.product_subset_product (image_subset_image <| usE _) (image_subset_image <| usE _)
  have hsz (p) (hp:p∈P) : h^2≤(slots p).card := by
    have he := (mem_filter.mp hp).2
    have hh := (mem_filter.mp (mem_of_mem_erase he)).2
    change 2*(k*h)≤(U p).card at hh
    have hh' : k*h≤(U p).card := by omega
    have ha := Nat.le_of_mul_le_mul_left (hh'.trans (image_cap acap (us p))) hk
    have hc := Nat.le_of_mul_le_mul_left (hh'.trans (image_cap ccap (us p))) hk
    simpa [slots,pow_two] using Nat.mul_le_mul ha hc
  obtain ⟨⟨a₀,c₀⟩,hh,hp⟩ := popular_slot P T hT slots hsub hsz
  refine ⟨a₀,(mem_product.mp hh).1,c₀,(mem_product.mp hh).2,?_⟩
  have hg := goodPairs_large E b d (2*(k*h)) minDeg
  refine (Nat.mul_le_mul_right (h^2) hg).trans ?_
  simpa [edits,T,slots,U,P] using hp

/-- Charging an ordered middle-star pair to either endpoint costs at most two
 copies of its star. Used after selecting the favorable endpoint in each pair. -/
theorem endpoint_count (E S : Finset I) (P : Finset (I×I)) (b : I→B) {N : ℕ}
    (hm : ∀ p∈P, p.1∈E ∧ p.2∈E ∧ b p.1=b p.2)
    (cover : ∀ p∈P, p.1∈S ∨ p.2∈S) (hs : ∀ i∈S, (star E b i).card≤N) :
    P.card ≤ (2*N)*S.card := by
  classical
  let R (p:I×I) (i:I) := p.1=i ∨ p.2=i
  have ha (p) (hp:p∈P) : 1≤(S.bipartiteAbove R p).card := by
    apply Finset.one_le_card.mpr
    rcases cover p hp with h|h
    · exact ⟨p.1,mem_filter.mpr ⟨h,Or.inl rfl⟩⟩
    · exact ⟨p.2,mem_filter.mpr ⟨h,Or.inr rfl⟩⟩
  have hb (i) (hi:i∈S) : (P.bipartiteBelow R i).card ≤ 2*N := by
    let V := star E b i
    have hsub : P.bipartiteBelow R i ⊆ ({i} ×ˢ V) ∪ (V ×ˢ {i}) := by
      intro (j,k) hjk
      rcases mem_filter.mp hjk with ⟨hp,hr⟩
      rcases hm _ hp with ⟨hj,hk,he⟩
      rcases hr with h|h
      · change j=i at h; subst j
        exact mem_union_left _ <| mem_product.mpr ⟨mem_singleton_self _,mem_filter.mpr ⟨hk,he.symm⟩⟩
      · change k=i at h; subst k
        exact mem_union_right _ <| mem_product.mpr ⟨mem_filter.mpr ⟨hj,he⟩,mem_singleton_self _⟩
    have hle := (card_le_card hsub).trans (card_union_le ..)
    simp only [card_product,card_singleton,one_mul,mul_one,V] at hle
    have := hs i hi; omega
  have := Finset.card_nsmul_le_card_nsmul (R:=ℕ) R ha hb
  simpa only [Nat.nsmul_eq_mul,mul_one,mul_comm S.card] using this

end Config
section Popular
variable {A Γ : Type*} [DecidableEq Γ]

def menu (A₀ : Finset A) (D : A→A→Γ) (h : ℕ) (x:A) : Finset Γ :=
  ((A₀.image (D x)).filter fun t ↦ h ≤ (A₀.filter fun y ↦ D x y=t).card)

theorem menu_size (A₀ : Finset A) (D : A→A→Γ) (h : ℕ) (x:A) : h*(menu A₀ D h x).card ≤ A₀.card := by
  let S := menu A₀ D h x
  calc h*S.card = ∑ _∈S,h := by simp [mul_comm]
       _ ≤ ∑ t∈S,(A₀.filter fun y ↦ D x y=t).card := sum_le_sum fun t ht ↦ (mem_filter.mp ht).2
       _ = _ := sum_card_fiberwise_eq_card_filter A₀ S (D x)
       _ ≤ _ := card_filter_le ..

theorem menu_mem (A₀ : Finset A) (D : A→A→Γ) {h : ℕ} (hh : 0<h) {x : A} {t : Γ}
    (hn : h≤(A₀.filter fun y ↦ D x y=t).card) : t∈menu A₀ D h x := by
  obtain ⟨y,hy⟩ := card_pos.mp (hh.trans_le hn)
  exact mem_filter.mpr ⟨mem_image.mpr ⟨y,(mem_filter.mp hy).1,(mem_filter.mp hy).2⟩,hn⟩
omit [DecidableEq Γ] in
private theorem menu_cover [Nonempty Γ] (L : ℕ) (S : Finset Γ) (h : S.card≤L) :
    ∃ f : Fin (L+1)→Γ, ∀x∈S, ∃ i, f i=x := by
  classical
  let g := Fin.castLE (Nat.le_succ_of_le h) ∘ S.equivFin
  have hg : Function.Injective g := (Fin.castLE_injective _).comp S.equivFin.injective
  refine ⟨Function.extend g (fun t : S ↦ (t:Γ)) (fun _ ↦ Classical.choice inferInstance),?_⟩
  intro x hx
  exact ⟨g ⟨x,hx⟩, hg.extend_apply _ _ ⟨x,hx⟩⟩

omit [DecidableEq Γ] in
/-- Simultaneously replace the two per-label lists by one tag per label.
 A common rank in padded lists preserves at least a `1/(L+1)²` fraction. -/
theorem thin {I C : Type*} [Nonempty Γ] (E : Finset I) (a : I→A) (c : I→C)
    (LA : A→Finset Γ) (LC : C→Finset Γ) (test : I→Γ→Γ→Prop)
    {L : ℕ} (ha : ∀ i, (LA i).card≤L) (hc : ∀ j, (LC j).card≤L)
    (hex : ∀ i∈E, ∃x∈LA (a i), ∃y∈LC (c i), test i x y) :
    ∃ ua:A→Γ, ∃ uc:C→Γ, ∃ F⊆E, (∀ i∈F,test i (ua (a i)) (uc (c i))) ∧ E.card ≤ (L+1)^2*F.card := by
  classical
  choose f hf using fun i ↦ menu_cover L (LA i) (ha i)
  choose g hg using fun j ↦ menu_cover L (LC j) (hc j)
  let T := (univ : Finset (Fin (L+1)×Fin (L+1)))
  let ok (i:I) (t : Fin (L+1)×Fin (L+1)) := test i (f (a i) t.1) (g (c i) t.2)
  let slots i := T.filter (ok i)
  have h1 (i) (hi:i∈E) : 1≤(slots i).card := by
    obtain ⟨x,hx,y,hy,hgood⟩ := hex i hi
    obtain ⟨j,hj⟩ := hf _ x hx
    obtain ⟨k,hk⟩ := hg _ y hy
    apply Finset.one_le_card.mpr
    refine ⟨(j,k),mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    change test i _ _; rwa [hj,hk]
  obtain ⟨⟨u,v⟩,-,hq⟩ := popular_slot E T univ_nonempty slots (fun _ _ ↦ filter_subset ..) h1
  refine ⟨fun i ↦ f i u, fun j ↦ g j v,E.filter (fun i ↦ ok i (u,v)),filter_subset ..,
    fun i hi ↦ (mem_filter.mp hi).2,?_⟩
  simpa [T,slots,pow_two] using hq

end Popular

section Ultrametric
variable {F Γ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ)

def sep (x y : F) : Γ := v (x-y)

private theorem small_perturb {p q x : F} (hx : sep v p x < sep v q p) :
    sep v q x= sep v q p := by
  simpa only [sep,sub_add_sub_cancel] using v.map_add_eq_of_lt_left (x:=q-p) (y:=p-x) hx

theorem robust_sep {p q x y : F} (hx : sep v p x < sep v p q) (hy : sep v q y < sep v p q) :
    sep v x y= sep v p q := by
  have hs : sep v p y = sep v p q := small_perturb v hy
  have hxy : sep v x y= sep v y x := v.map_sub_swap x y
  have hyp : sep v y p= sep v p q := (v.map_sub_swap y p).trans hs
  exact hxy.trans ((small_perturb v (hyp.symm ▸ hx)).trans hyp)

private theorem big_fan {I : Type*} (z : I→F) (p q:I) (U : Finset I) {h : ℕ}
    (hn : 2*h ≤ U.card) (hU : ∀ i∈U, sep v (z p) (z i)≤ sep v (z p) (z q)) :
    ∃ r : I, (r=p ∨ r=q) ∧ h ≤ (U.filter fun j ↦ sep v (z r) (z j)= sep v (z p) (z q)).card := by
  classical
  let D := sep v (z p) (z q)
  let S := U.filter fun j ↦ sep v (z p) (z j)=D
  by_cases hf : h≤S.card
  · exact ⟨p,Or.inl rfl,hf⟩
  · refine ⟨q,Or.inr rfl,?_⟩
    let T := U.filter fun j ↦ sep v (z p) (z j)≠D
    have hsum : S.card + T.card=U.card := card_filter_add_card_filter_not ..
    have hT : h≤T.card := by omega
    apply hT.trans (card_le_card ?_)
    intro j hj
    have hj' := mem_filter.mp hj
    have hlt := lt_of_le_of_ne (hU j hj'.1) hj'.2
    have hpq : sep v (z q) (z p)=D := v.map_sub_swap ..
    exact mem_filter.mpr ⟨hj'.1,(small_perturb v (hpq.symm ▸ hlt)).trans hpq⟩

variable {I A B C : Type*} [DecidableEq A] [DecidableEq B] [DecidableEq C]

/-- A single endpoint of an observed star pair is rich at the correct radius
 in *both* projected opposite-role coordinates. The projection error can vary
 arbitrarily among the points of the ball, as long as it is strictly smaller
 than the stated radius at every point. -/
theorem captured_end (E : Finset I) (a : I→A) (b : I→B) (c : I→C)
    (z w : I→F) (x : A→F) (y : C→F) (p q:I) (U : Finset I) (s : Γ) {k h:ℕ}
    (hk : 0<k) (hh : 0<h) (acap : Cap E a b k) (ccap : Cap E c b k)
    (hu : U⊆ star E b p) (hp:p∈U) (hq:q∈U) (hcard : 2*(k*h)≤U.card)
    (hU : ∀j∈U, sep v (z p) (z j)≤ sep v (z p) (z q))
    (hS : ∀i∈U, ∀j∈U, sep v (w i) (w j)=s*sep v (z i) (z j))
    (closeX : ∀j∈U, sep v (z j) (x (a j))< sep v (z p) (z q))
    (closeY : ∀j∈U, sep v (w j) (y (c j))<s*sep v (z p) (z q)) :
    ∃ r:I, (r=p ∨ r=q) ∧
      sep v (z p) (z q)∈ menu (E.image a) (fun i j ↦ sep v (x i) (x j)) h (a r) ∧
      s*sep v (z p) (z q)∈menu (E.image c) (fun i j ↦ sep v (y i) (y j)) h (c r) := by
  classical
  let D := sep v (z p) (z q)
  obtain ⟨r,hr,ht⟩ := big_fan v z p q U hcard hU
  have hru : r∈U := hr.elim (fun e ↦ e.symm ▸ hp) fun e ↦ e.symm ▸ hq
  let V := U.filter fun j ↦ sep v (z r) (z j) = D
  have hvs : V⊆star E b p := (Finset.filter_subset ..).trans hu
  have hvE : V⊆E := hvs.trans (Finset.filter_subset ..)
  have ha := Nat.le_of_mul_le_mul_left (ht.trans (image_cap acap hvs)) hk
  have hc := Nat.le_of_mul_le_mul_left (ht.trans (image_cap ccap hvs)) hk
  have h1 {j} (hj:j∈V) : sep v (x (a r)) (x (a j)) = D := by
    obtain ⟨hju,hjz⟩ := mem_filter.mp hj
    exact (robust_sep v (hjz.symm ▸ closeX r hru) (hjz.symm ▸ closeX j hju)).trans hjz
  have h2 {j} (hj:j∈V) : sep v (y (c r)) (y (c j)) = s*D := by
    obtain ⟨hju,hjz⟩ := mem_filter.mp hj
    have hjs := hS r hru j hju
    rw [hjz] at hjs
    exact (robust_sep v (hjs.symm ▸ closeY r hru) (hjs.symm ▸ closeY j hju)).trans hjs
  refine ⟨r,hr,menu_mem _ _ hh (ha.trans (card_le_card ?_)), menu_mem _ _ hh (hc.trans (card_le_card ?_))⟩
  · intro i hi
    obtain ⟨j,hj,hi'⟩ := mem_image.mp hi
    subst i
    exact mem_filter.mpr ⟨mem_image_of_mem _ (hvE hj),h1 hj⟩
  · intro i hi
    obtain ⟨j,hj,hi'⟩ := mem_image.mp hi
    subst i
    exact mem_filter.mpr ⟨mem_image_of_mem _ (hvE hj),h2 hj⟩

/-- Quantitative median-star lock. Each `b`-star is isometric with speed `s b`
 in two coordinates. A single pair of opposite-site slots approximates BOTH
 coordinates of a pair of marks strictly inside the enclosing star box.
 Pivots need not be initially chosen, and site projections can have arbitrary
 multiplicity. Output: two unary positive scale tags, exactly locked on a
 positive proportion of the *original* marks. -/
theorem star_lock [DecidableEq I] (E : Finset I) (a : I→A) (b : I→B) (c : I→C)
    (z w : I→F) (s : B→Γ) (slotX slotY : A→C→F) {L k h : ℕ}
    (hE : E.Nonempty) (hk : 0<k) (hh : 0<h) (acap : Cap E a b k) (ccap : Cap E c b k)
    (acard : (E.image a).card ≤ L*h) (ccard : (E.image c).card ≤ L*h)
    (minDeg : ∀ p∈E, 2*(2*(k*h))+1 ≤ (star E b p).card)
    (speed : ∀i∈E, ∀j∈star E b i, sep v (w i) (w j)=s (b i)*sep v (z i) (z j))
    (slots : let d := fun p q ↦ sep v (z p) (z q)
             ∀p∈E, ∀q∈star E b p, q≠p → ∀i∈ball E b d p q, ∀j∈ball E b d p q,
               sep v (z i) (slotX (a i) (c j)) < d p q ∧
               sep v (w j) (slotY (a i) (c j)) < s (b p) * d p q) :
    ∃ ua:A→Γ, ∃ uc:C→Γ, ∃ M⊆E,
      (∀ e∈M, 0<ua (a e) ∧ 0<uc (c e) ∧ uc (c e)=s (b e)*ua (a e)) ∧
      E.card ≤ (L^3*(L+1)^2)*M.card := by
  classical
  let d (p q:I) := sep v (z p) (z q)
  obtain ⟨a₀,-,c₀,-,hcount⟩ := two_pivots E a b c d hE hk acap ccap minDeg
  let P := edits E a b c d (2*(k*h)) a₀ c₀
  let x (u:A) := slotX u c₀
  let y (t:C) := slotY a₀ t
  let LA (u:A) := menu (E.image a) (fun i j ↦ sep v (x i) (x j)) h u
  let LC (t:C) := menu (E.image c) (fun i j ↦ sep v (y i) (y j)) h t
  let test (e:I) (D H:Γ) := 0<D ∧ 0<H ∧ H=s (b e)*D
  let S := E.filter fun e ↦ ∃D∈LA (a e), ∃H∈LC (c e), test e D H
  have memP (p:I×I) (hp:p∈P) : p.1∈E ∧ p.2∈E ∧ b p.1=b p.2 := by
    have ht := mem_filter.mp (mem_filter.mp hp).1
    have hmem := mem_product.mp ht.1
    exact ⟨hmem.1,hmem.2,(mem_filter.mp (mem_filter.mp (mem_of_mem_erase ht.2)).1).2.symm⟩
  have cover (t:I×I) (ht:t∈P) : t.1∈S ∨ t.2∈S := by
    obtain ⟨p,q⟩ := t
    let U := ball E b d p q
    have hu : U ⊆ star E b p := filter_subset ..
    have hP := mem_filter.mp ht
    have hG := (mem_filter.mp hP.1).2
    have hn := mem_erase.mp hG
    have hQ := mem_filter.mp hn.2
    have hD := memP (p,q) ht
    have hp : p∈U := mem_filter.mpr ⟨mem_filter.mpr ⟨hD.1,rfl⟩,by simp [d,sep]⟩
    have hq : q∈U := mem_filter.mpr ⟨hQ.1,le_rfl⟩
    obtain ⟨u,huU,hu₀⟩ := mem_image.mp hP.2.1
    obtain ⟨t,htU,ht₀⟩ := mem_image.mp hP.2.2
    have closeX (j) (hj:j∈U) : sep v (z j) (x (a j))<d p q := by
      simpa only [x,ht₀] using (slots p hD.1 q hQ.1 hn.1 j hj t htU).1
    have closeY (j) (hj:j∈U) : sep v (w j) (y (c j))<s (b p)*d p q := by
      simpa only [y,hu₀] using (slots p hD.1 q hQ.1 hn.1 u huU j hj).2
    have hb {j} (hj:j∈U) : b j=b p := (mem_filter.mp (hu hj)).2
    have hsp (i) (hi:i∈U) (j) (hj:j∈U) : sep v (w i) (w j)=s (b p)*d i j := by
      simpa only [hb hi] using speed i (mem_filter.mp (hu hi)).1 j
        (mem_filter.mpr ⟨(mem_filter.mp (hu hj)).1,(hb hj).trans (hb hi).symm⟩)
    obtain ⟨e,he,hA,hC⟩ := captured_end v E a b c z w x y p q U (s (b p)) hk hh acap ccap
      hu hp hq hQ.2 (fun j hj ↦ (mem_filter.mp hj).2) hsp closeX closeY
    have heU : e∈U := he.elim (fun t ↦ t ▸ hp) fun t ↦ t ▸ hq
    have heS : e∈S := mem_filter.mpr ⟨(mem_filter.mp (hu heU)).1,
      d p q,hA,s (b p)*d p q,hC,zero_le.trans_lt (closeX e heU),
      zero_le.trans_lt (closeY e heU),by rw [hb heU]⟩
    rcases he with he|he
    · exact Or.inl (he ▸ heS)
    · exact Or.inr (he ▸ heS)
  have maxDeg (i) (_:i∈S) : (star E b i).card ≤ k*(L*h) := by
    have h1 := image_cap acap (show star E b i⊆star E b i from Subset.rfl)
    exact h1.trans (Nat.mul_le_mul_left k ((card_le_card (image_subset_image (filter_subset ..))).trans acard))
  have charged := endpoint_count E S P b memP cover maxDeg
  have lsize (u) : (LA u).card≤L := Nat.le_of_mul_le_mul_left (by
    rw [mul_comm h L]; exact (menu_size _ _ h u).trans acard) hh
  have rsize (u) : (LC u).card≤L := Nat.le_of_mul_le_mul_left (by
    rw [mul_comm h L]; exact (menu_size _ _ h u).trans ccard) hh
  obtain ⟨ua,uc,M,hM,hlocks,hsize⟩ := thin S a c LA LC test lsize rsize fun i hi ↦ (mem_filter.mp hi).2
  refine ⟨ua,uc,M,hM.trans (filter_subset ..),hlocks,?_⟩
  have h0 := hcount.trans <| Nat.mul_le_mul (Nat.mul_le_mul acard ccard)
    (charged.trans (Nat.mul_le_mul_left _ hsize))
  have h1 : (2*k*h^3)*E.card ≤ (2*k*h^3)*((L^3*(L+1)^2)*M.card) := by
    convert h0 using 1 <;> first | rfl | ring
  exact Nat.le_of_mul_le_mul_left h1 (by positivity)

end Ultrametric
end Erdos104.StarLock
