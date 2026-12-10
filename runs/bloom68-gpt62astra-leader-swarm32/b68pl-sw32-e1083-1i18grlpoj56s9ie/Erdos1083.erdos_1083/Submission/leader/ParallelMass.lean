import Submission.PalettePrune

/-! # Point mass on rich parallel lines in a three-dimensional few-distance set

Observation along an anchor line turns each height/radius signature into a
rich line in a parameter plane. Planar pinned distances for the bases then
control the number and total population of rich parallels. -/
namespace Erdos1083.ParallelMass
open Finset Classical Erdos1083.PlanarST
open scoped InnerProductSpace Pointwise

/-- The set of signatures observed from a fixed line has size O(s²/t), where
`t` heights are tested and at most `s` different squared distances occur. -/
theorem signature_bound (hp : Partition2D) (A D : Finset ℝ) (W : Finset (ℝ×ℝ))
    (hA : 2 ≤ A.card) (hD : A.card ≤ D.card)
    (hW : ∀ w∈W, 0 ≤ w.2)
    (h : ∀ a∈A, ∀ w∈W, (a-w.1)^2 + w.2^2 ∈ D) :
    A.card * W.card ≤ 1000002 * D.card^2 := by
  classical
  let xy (e : ℝ×ℝ) : Point := ![e.1, e.2-e.1^2]
  let Q := (A ×ˢ D).image xy
  let l (w : ℝ×ℝ) : Line := (-2*w.1, w.1^2+w.2^2)
  let L := W.image l
  have hqc : Q.card ≤ A.card*D.card := by simpa only [card_product] using card_image_le (s:=A ×ˢ D) (f:=xy)
  have hinj : Set.InjOn l W := by
    intro w hw v hv he
    have h1 : -(2:ℝ)*w.1 = -2*v.1 := congrArg Prod.fst he
    have h2 : w.1^2+w.2^2 = v.1^2+v.2^2 := congrArg Prod.snd he
    have e : w.1=v.1 := by linarith
    apply Prod.ext e; rw [e] at h2
    exact (sq_eq_sq₀ (hW w hw) (hW v hv)).mp (add_left_cancel h2)
  have hr := richLines_of_partition hp Q L hA (by
    intro j hj; obtain ⟨w,hw,rfl⟩ := mem_image.mp hj
    let enc (a : ℝ) := xy (a,(a-w.1)^2+w.2^2)
    apply card_le_card_of_injOn enc
    · intro a ha; refine mem_incident.mpr ⟨mem_image.mpr ⟨(a,_),mem_product.mpr ⟨ha,h _ ha _ hw⟩,rfl⟩,?_⟩
      change (a-w.1)^2 + w.2^2 - a^2 = (-2*w.1)*a + (w.1^2+w.2^2); ring
    · intro a ha b hb e; exact congrFun e 0)
  change ((W.image l).card : ℝ) ≤ _ at hr; rw [card_image_of_injOn hinj] at hr
  have hQ : (Q.card:ℝ) ≤ (A.card:ℝ)*D.card := by exact_mod_cast hqc
  have hAn : 0 < (A.card:ℝ) := by exact_mod_cast (show 0 < A.card by omega)
  have hD' : (A.card:ℝ) ≤ D.card := by exact_mod_cast hD
  have HH : (W.card:ℝ) ≤ 1000000*((A.card:ℝ)*D.card)^2/(A.card:ℝ)^3+
      2*((A.card:ℝ)*D.card)/A.card := hr.trans (by gcongr)
  have hh : (W.card:ℝ)*A.card ≤ 1000000*(D.card:ℝ)^2 + 2*(A.card:ℝ)*D.card := by
    calc _ ≤ (1000000*((A.card:ℝ)*D.card)^2/(A.card:ℝ)^3+2*((A.card:ℝ)*D.card)/A.card)*A.card := by gcongr
         _ = _ := by field_simp
  have hz := calc (A.card:ℝ) * W.card = (W.card:ℝ)*A.card := mul_comm ..
                  _ ≤ _ := hh
                  _ ≤ 1000002 * (D.card:ℝ)^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hD') (Nat.cast_nonneg (α:=ℝ) D.card)]
  exact_mod_cast hz

/-- Squared observed palette, including distance zero. -/
noncomputable def sqPalette {X : Type*} [MetricSpace X] (P : Finset X) : Finset ℝ :=
  insert 0 ((distanceSet P).image fun r => r^2)

theorem mem_sqPalette {X : Type*} [MetricSpace X] {P : Finset X} {x y : X} (hx : x∈P) (hy : y∈P) :
    (dist x y)^2 ∈ sqPalette P := by
  by_cases he:x=y
  · simp [sqPalette,he]
  · exact mem_insert_of_mem (mem_image_of_mem _ (mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨hx,hy,he⟩,rfl⟩ : dist x y∈distanceSet P))

theorem card_sqPalette {X : Type*} [MetricSpace X] (P : Finset X) : (sqPalette P).card ≤ distinctDistances P+1 :=
  (card_insert_le ..).trans (Nat.add_le_add_right card_image_le 1)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable abbrev Base (u : E) := (ℝ ∙ u)ᗮ
noncomputable def height (u x : E) := ⟪x,u⟫_ℝ
noncomputable def foot (u : E) (hu : ‖u‖=1) (x : E) : Base u :=
  ⟨x-height u x • u, Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (by
    simp [height,inner_sub_left,real_inner_smul_left,hu])⟩

theorem foot_dist (u : E) (hu : ‖u‖=1) (x y:E) :
    dist x y ^ 2 = (height u x-height u y)^2 + (dist (foot u hu x) (foot u hu y))^2 := by
  let v := ((foot u hu x - foot u hu y : Base u) : E)
  have hv : ⟪v,u⟫_ℝ=0 := Submodule.mem_orthogonal_singleton_iff_inner_left.mp (foot u hu x - foot u hu y).property
  have e : x-y = v + (height u x -height u y) • u := by dsimp [v,foot]; module
  rw [dist_eq_norm x y,e,norm_add_sq_real,real_inner_smul_right,hv,norm_smul,hu,Real.norm_eq_abs,mul_one,sq_abs,dist_eq_norm]
  change _ = _ + ‖v‖^2; ring

theorem foot_eq_iff (u:E) (hu : ‖u‖=1) {x y:E} : foot u hu x = foot u hu y ↔ ∃ t:ℝ,x=y+t•u := by
  constructor
  · intro he; have hh := congrArg Subtype.val he
    change x-height u x • u = y-height u y • u at hh
    refine ⟨height u x - height u y,(sub_eq_iff_eq_add.mp hh).trans ?_⟩; module
  · rintro ⟨t,rfl⟩; apply Subtype.ext; simp only [foot,height,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hu,one_pow,mul_one]; module

/-- A single projected base fiber. -/
noncomputable def ray (P : Finset E) (u:E) (hu:‖u‖=1) (b:Base u) := P.filter (foot u hu · = b)

theorem injOn_height (P:Finset E) (u:E) (hu:‖u‖=1) (b:Base u) : Set.InjOn (height u) (ray P u hu b) := by
  intro x hx y hy he
  have e := congrArg Subtype.val ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  change x-height u x • u=y-height u y • u at e
  rw [he] at e; exact sub_left_inj.mp e

/-- Number of different radial values seen by any occupied base of a rich parallel family. -/
theorem base_pin_bound (hp : Partition2D) (P:Finset E) (u:E) (hu:‖u‖=1)
    (Y:Finset (Base u)) {t:ℕ} (ht:2≤t) (hY:∀ b∈Y,t≤(ray P u hu b).card)
    {y: Base u} (hy:y∈Y) : t^2*(Y.image (dist y)).card ≤ 1000002*(distinctDistances P+1)^2 := by
  classical
  let D := sqPalette P
  let A := (ray P u hu y).image (height u)
  have hA : A.card=(ray P u hu y).card := card_image_of_injOn (injOn_height ..)
  have htA : t≤A.card := hA ▸ hY _ hy
  let sig (x:E) : ℝ×ℝ := (height u x,dist y (foot u hu x))
  let W := P.image sig
  have hea {a} (ha:a∈A) {w} (hw:w∈W) : (a-w.1)^2+w.2^2 ∈ D := by
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha; obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
    change (height u b-height u x)^2 + (dist y (foot u hu x))^2 ∈ D
    rw [← (mem_filter.mp hb).2, ← foot_dist]; exact mem_sqPalette (mem_filter.mp hb).1 hx
  have hzero (a) (ha:a∈A) : (a,(0:ℝ))∈W := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    exact mem_image.mpr ⟨x,(mem_filter.mp hx).1,by simp [sig,(mem_filter.mp hx).2]⟩
  let a₀ := A.min' (card_pos.mp (by omega : 0 < A.card))
  have h0 := A.min'_mem (card_pos.mp (by omega : 0 < A.card))
  have hAD : A.card≤D.card := by
    apply card_le_card_of_injOn (fun a:ℝ => (a-a₀)^2)
    · intro a ha; simpa using hea ha (hzero _ h0)
    · intro a ha b hb he
      apply sub_left_inj.mp
      exact (sq_eq_sq₀ (sub_nonneg.mpr (A.min'_le _ ha)) (sub_nonneg.mpr (A.min'_le _ hb))).mp he
  have hsig := signature_bound hp A D W (ht.trans htA) hAD (by
    rintro w hw; obtain ⟨x,_,rfl⟩ := mem_image.mp hw; exact dist_nonneg) (fun _ ha _ hw => hea ha hw)
  let R := Y.image (dist y)
  have hmany : R.card*t ≤ W.card := by
    calc R.card*t = ∑ _r∈R,t := by simp
         _ ≤ ∑ r∈R,(W.filter (·.2=r)).card := by
           apply sum_le_sum; intro r hr; obtain ⟨b,hb,rfl⟩ := mem_image.mp hr
           refine (hY _ hb).trans (card_le_card_of_injOn sig ?_ ?_)
           · intro x hx; exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mp hx).1,congrArg (dist y) (mem_filter.mp hx).2⟩
           · intro x hx z hz e; exact injOn_height _ _ _ b hx hz (congrArg Prod.fst e)
         _ = (W.filter fun w => w.2∈R).card := sum_card_fiberwise_eq_card_filter ..
         _ ≤ _ := card_le_card (filter_subset ..)
  calc _ = t*(R.card*t) := by ring
       _ ≤ A.card*W.card := Nat.mul_le_mul htA hmany
       _ ≤ _ := hsig
       _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (card_sqPalette P) _)

/-- Pinned-distance inequality on a base plane, as a separate input. -/
def PinBound (F : Type*) [MetricSpace F] (K : ℕ) :=
  ∀ Y : Finset F, Y.Nonempty → ∃ y∈Y, Y.card^2 ≤ K * (Y.image (dist y)).card^3

/-- Upper bound on the number of rich fibers in a single fixed direction. -/
theorem parallel_count (hp : Partition2D) (P:Finset E) (u:E) (hu:‖u‖=1)
    {K:ℕ} (hpin : PinBound (Base u) K)
    (Y:Finset (Base u)) {t:ℕ} (ht:2≤t) (hY:∀ b∈Y,t≤(ray P u hu b).card) :
    Y.card * t^3 ≤ (K+1) * 1000002^3 * (distinctDistances P+1)^3 := by
  classical
  rcases Y.eq_empty_or_nonempty with rfl | hy
  · simp
  obtain ⟨y,hy,hc⟩ := hpin Y hy
  have h := base_pin_bound hp P u hu Y ht hY hy
  let s := distinctDistances P+1
  let q := (Y.image (dist y)).card
  change t^2*q ≤ 1000002*s^2 at h; change Y.card^2 ≤ K*q^3 at hc
  have H := calc (Y.card*t^3)^2 = Y.card^2 * t^6 := by ring
                 _ ≤ (K*q^3)*t^6 := Nat.mul_le_mul_right _ hc
                 _ = K*(t^2*q)^3 := by ring
                 _ ≤ K*(1000002*s^2)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 3)
                 _ ≤ ((K+1)*1000002^3*s^3)^2 := by ring_nf; omega
  exact (sq_le_sq₀ (Nat.zero_le _) (Nat.zero_le _)).mp H

noncomputable def heavyPts (P : Finset E) (u:E) (hu:‖u‖=1) (m:ℕ) : Finset E :=
  P.filter (fun x => m ≤ (ray P u hu (foot u hu x)).card)

/-- A population bound, with no dyadic logarithm. It applies to all the
points lying on rich lines in a fixed parallel family at once. -/
theorem parallel_mass (hp : Partition2D) (P:Finset E) (u:E) (hu:‖u‖=1)
    {K:ℕ} (hpin : PinBound (Base u) K) {m:ℕ} (hm : 2 ≤ m) :
    m^2 * (heavyPts P u hu m).card ≤ 3*((K+1)*1000002^3)*(distinctDistances P+1)^3 := by
  classical
  let B := P.image (foot u hu)
  let w (b : Base u) := (ray P u hu b).card
  let I := B.filter fun b => m ≤ w b
  let A := (K+1)*1000002^3*(distinctDistances P+1)^3
  have hA (k:ℕ) (hk : m ≤ k) : (I.filter (fun b => k≤w b)).card * k^3 ≤ A :=
    parallel_count hp P u hu hpin _ (hm.trans hk) (fun _ h => (mem_filter.mp h).2)
  have hi : (∑ b∈I,w b) = (heavyPts P u hu m).card := by
    have he: heavyPts P u hu m = P.filter (fun x => foot u hu x ∈ I) := by
      ext x; simp only [heavyPts,mem_filter,I]; constructor
      · intro h; exact ⟨h.1,mem_image_of_mem _ h.1,h.2⟩
      · intro h; exact ⟨h.1,h.2.2⟩
    rw [he,← sum_card_fiberwise_eq_card_filter]; rfl
  have mpos : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  by_cases hc : m ≤ P.card
  · have HB := RichLinePrune.tail_sq I w (t:=m) (M:=P.card) (A:=(A:ℝ)) (B:=0)
      (by omega) hc (Nat.cast_nonneg _) le_rfl
      (fun b hb => ⟨(mem_filter.mp hb).2,card_filter_le ..⟩) (by
        intro k hk; have hkpos : 0 < (k:ℝ) := mpos.trans_le (by exact_mod_cast hk)
        simp only [zero_div,add_zero]; apply (le_div_iff₀ (by positivity : 0 < (k:ℝ)^3)).mpr
        exact_mod_cast hA k hk)
    simp only [mul_zero,zero_mul,add_zero] at HB
    have H : (m:ℝ) * ∑ b∈I,(w b:ℝ) ≤ ∑ b∈I,(w b:ℝ)^2 := by
      rw [mul_sum]; apply sum_le_sum; intro b hb; rw [sq]
      gcongr; exact_mod_cast (mem_filter.mp hb).2
    have hh := (le_div_iff₀ mpos).mp (H.trans HB)
    have hh' : ((m^2 * (∑ b∈I, w b):ℕ):ℝ) ≤ (3*A:ℕ) := by
      push_cast; nlinarith only [hh]
    rw [hi] at hh'; simpa only [A,Nat.mul_assoc] using (Nat.cast_le.mp hh' : m^2*(heavyPts P u hu m).card ≤ 3*A)
  · have : I=∅ := eq_empty_iff_forall_notMem.mpr (by
      intro b hb; exact hc ((mem_filter.mp hb).2.trans (card_filter_le ..)))
    simp only [this,sum_empty] at hi; simp [← hi]

end Erdos1083.ParallelMass
