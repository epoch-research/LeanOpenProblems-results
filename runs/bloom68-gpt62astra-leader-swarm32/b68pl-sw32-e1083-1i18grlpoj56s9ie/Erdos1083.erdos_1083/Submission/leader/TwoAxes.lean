import FormalConjecturesUtil

/-! # Alternating steps in two plane directions on a sphere

A fiber of a plane is obtained by keeping the quotient by the plane fixed. Distinct
plane sections of a common sphere and tests by a nontrivial direction have at most
two common points. These statements do not assume an ambient dimension.
-/

namespace Erdos1083.TwoAxes
open scoped Finset RealInnerProductSpace
open Finset Module EuclideanGeometry Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Points reached from `a` by displacement in `B`. -/
noncomputable def slice (Y : Finset E) (B : Submodule ℝ E) (a : E) : Finset E :=
  Y.filter fun z => z - a ∈ B

@[simp] theorem mem_slice {Y : Finset E} {B : Submodule ℝ E} {a z : E} :
    z ∈ slice Y B a ↔ z ∈ Y ∧ z - a ∈ B := by simp [slice]

theorem slice_subset (Y : Finset E) (B : Submodule ℝ E) (a : E) : slice Y B a ⊆ Y :=
  fun _ hz => (mem_slice.mp hz).1

variable [FiniteDimensional ℝ E]

/-- A one-dimensional affine section of a cospherical set contains at most two points. -/
theorem card_le_two_of_displacements {F : Finset E} {L : Submodule ℝ E}
    (hS : Cospherical (F : Set E)) (hd : finrank ℝ L ≤ 1)
    (h : ∀ x ∈ F, ∀ y ∈ F, x-y ∈ L) : #F ≤ 2 := by
  classical
  have hsp : vectorSpan ℝ (F : Set E) ≤ L := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨x,hx,y,hy,rfl⟩
    exact h x hx y hy
  have hc : Collinear ℝ (F : Set E) :=
    collinear_iff_finrank_le_one.mpr ((Submodule.finrank_mono hsp).trans hd)
  by_contra! hbad
  obtain ⟨a,b,c,ha,hb,hc',hab,hac,hbc⟩ := two_lt_card_iff.mp hbad
  exact (affineIndependent_iff_not_collinear_set.mp
    (hS.affineIndependent_of_mem_of_ne ha hb hc' hab hac hbc))
    (hc.subset (by simp [Set.insert_subset_iff, ha,hb,hc']))

/-- Distinct two-planes have common direction dimension at most one. -/
theorem finrank_inf_le_one {B C : Submodule ℝ E} (hB : finrank ℝ B ≤ 2) (h : ¬B ≤ C) :
    finrank ℝ (B ⊓ C : Submodule ℝ E) ≤ 1 := by
  have hs : B ⊓ C < B := lt_of_le_of_ne inf_le_left (fun he => h (he ▸ inf_le_right))
  have := Submodule.finrank_lt_finrank_of_lt hs
  omega

/-- A proper second direction cuts a planar sphere fiber in at most two points. -/
theorem card_two_sections {F : Finset E} {B C : Submodule ℝ E} {p q : E}
    (hB : finrank ℝ B ≤ 2) (hBC : ¬B ≤ C) (hS : Cospherical (F : Set E))
    (h1 : ∀ x ∈ F, x - p ∈ B) (h2 : ∀ x ∈ F, x - q ∈ C) : #F ≤ 2 := by
  apply card_le_two_of_displacements hS (finrank_inf_le_one hB hBC)
  intro x hx y hy
  exact ⟨by change x - y ∈ B; simpa only [sub_sub_sub_cancel_right] using B.sub_mem (h1 x hx) (h1 y hy),
    by change x - y ∈ C; simpa only [sub_sub_sub_cancel_right] using C.sub_mem (h2 x hx) (h2 y hy)⟩

/-- A displacement not perpendicular to the full plane determines at most two starting
points on a given sphere fiber whose translate by that displacement is still on the sphere. -/
theorem card_two_translate {F : Finset E} {B : Submodule ℝ E} {p v : E}
    (hB : finrank ℝ B ≤ 2) (hv : v ∉ Bᗮ) (hS : Cospherical (F : Set E))
    (h1 : ∀ x ∈ F, x - p ∈ B) (h2 : ∀ x ∈ F, ‖x + v‖ = ‖x‖) : #F ≤ 2 := by
  let C : Submodule ℝ E := (ℝ ∙ v)ᗮ
  have hBC : ¬B ≤ C := by
    intro h
    apply hv
    rw [Submodule.mem_orthogonal]
    intro x hx
    have hzero := (Submodule.mem_orthogonal _ _).mp (h hx) v (Submodule.mem_span_singleton_self v)
    exact (inner_eq_zero_symm).mp hzero
  have hf (x) (hx : x ∈ F) : 2 * ⟪x,v⟫ + ‖v‖^2 = 0 := by
    have hw := congrArg (fun r : ℝ => r^2) (h2 x hx)
    rw [norm_add_sq_real] at hw
    linarith
  apply card_le_two_of_displacements hS (finrank_inf_le_one hB hBC)
  intro x hx y hy
  refine ⟨?_, ?_⟩
  · change x - y ∈ B
    simpa only [sub_sub_sub_cancel_right] using B.sub_mem (h1 x hx) (h1 y hy)
  · change x-y ∈ (ℝ ∙ v)ᗮ
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
    rw [inner_sub_left]
    linarith [hf x hx, hf y hy]


section Core
variable {α β γ : Type*}

private lemma drop_sparse {S : Finset α} (f : α → β) (g : α → γ) (T : ℕ)
    (h : T * (#(S.image f) + #(S.image g)) < #S) (a : α) (ha : a ∈ S)
    (hs : #{x ∈ S | f x = f a} < T) :
    ∃ S' ⊂ S, T * (#(S'.image f) + #(S'.image g)) < #S' := by
  classical
  let S' := S.filter (fun x => f x ≠ f a)
  have hs' : S' ⊂ S := filter_ssubset.mpr ⟨a, ha, by simp⟩
  have him : S'.image f ⊆ (S.image f).erase (f a) := by
    rintro _ hx
    obtain ⟨x, hxmem, he⟩ := mem_image.mp hx
    subst he
    obtain ⟨hx1, hx2⟩ := mem_filter.mp hxmem
    exact mem_erase.mpr ⟨hx2, mem_image_of_mem _ hx1⟩
  have hdec : #(S'.image f) < #(S.image f) :=
    (card_le_card him).trans_lt (card_erase_lt_of_mem (mem_image_of_mem _ ha))
  have hmon : #(S'.image g) ≤ #(S.image g) := card_le_card (image_subset_image hs'.le)
  have hsum : #(S'.image f) + #(S'.image g) + 1 ≤ #(S.image f) + #(S.image g) := by omega
  have hh := Nat.mul_le_mul_left T hsum
  have hc : #{x ∈ S | f x = f a} + #S' = #S := card_filter_add_card_filter_not ..
  exact ⟨S',hs',by nlinarith⟩

/-- A core on which both equivalence-class sizes are uniformly large. -/
theorem exists_two_fiber_core (S : Finset α) (f : α → β) (g : α → γ) (T : ℕ)
    (h : T * (#(S.image f) + #(S.image g)) < #S) :
    ∃ P ⊆ S, P.Nonempty ∧ (∀ x ∈ P, T ≤ #{y ∈ P | f y = f x}) ∧
      ∀ x ∈ P, T ≤ #{y ∈ P | g y = g x} := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
      by_cases ha : ∀ x ∈ S, T ≤ #{y ∈ S | f y = f x}
      · by_cases hb : ∀ x ∈ S, T ≤ #{y ∈ S | g y = g x}
        · exact ⟨S, fun _ hx => hx, card_pos.mp (by omega), ha, hb⟩
        · push Not at hb
          obtain ⟨a,has,hs⟩ := hb
          obtain ⟨S',hsub,hsmall⟩ := drop_sparse g f T (by rwa [add_comm]) a has hs
          obtain ⟨P,hp,ht⟩ := ih S' hsub (by rwa [add_comm])
          exact ⟨P,hp.trans hsub.le,ht⟩
      · push Not at ha
        obtain ⟨a,has,hs⟩ := ha
        obtain ⟨S',hsub,hsmall⟩ := drop_sparse f g T h a has hs
        obtain ⟨P,hp,ht⟩ := ih S' hsub hsmall
        exact ⟨P,hp.trans hsub.le,ht⟩

end Core

/-- Along one step in each of two distinct planes there are already quadratically many
reachable endpoints on a sphere slice of their sum. -/
theorem two_step {Y : Finset E} {a : E} (ha : a ∈ Y) {B C : Submodule ℝ E} {T : ℕ}
    (hB : finrank ℝ B ≤ 2) (hBC : ¬B ≤ C) (hS : Cospherical (Y : Set E))
    (h1 : ∀ x ∈ Y, T ≤ #(slice Y B x)) (h2 : ∀ x ∈ Y, T ≤ #(slice Y C x)) :
    T^2 ≤ 2 * #(slice Y (B ⊔ C) a) := by
  classical
  let A := slice Y B a
  let Z := slice Y (B ⊔ C) a
  have hex (x) (hx : x ∈ A) (y) (hy : y ∈ slice Y C x) : y ∈ Z := by
    obtain ⟨_,hxB⟩ := mem_slice.mp hx
    obtain ⟨hy,hYC⟩ := mem_slice.mp hy
    refine mem_slice.mpr ⟨hy,?_⟩
    rw [← sub_add_sub_cancel y x a]
    exact Submodule.add_mem _ ((show C ≤ B ⊔ C from le_sup_right) hYC) ((show B ≤ B ⊔ C from le_sup_left) hxB)
  have hreach (x) (hx : x ∈ A) : T ≤ #{y ∈ Z | y-x ∈ C} := by
    refine (h2 x (mem_slice.mp hx).1).trans (card_le_card ?_)
    intro y hy
    exact mem_filter.mpr ⟨hex x hx y hy,(mem_slice.mp hy).2⟩
  have hut (y) : #{x ∈ A | y-x ∈ C} ≤ 2 := by
    apply card_two_sections (p := a) (q := y) hB hBC
    · exact Cospherical.subset (fun x hx => (mem_slice.mp (mem_filter.mp hx).1).1) hS
    · exact fun x hx => (mem_slice.mp (mem_filter.mp hx).1).2
    · intro x hx
      simpa using C.neg_mem (mem_filter.mp hx).2
  calc
    _ ≤ #A * T := by rw [sq]; exact Nat.mul_le_mul_right _ (h1 a ha)
    _ = ∑ _ ∈ A, T := by simp
    _ ≤ ∑ x ∈ A, #{y ∈ Z | y-x ∈ C} := sum_le_sum hreach
    _ = ∑ y ∈ Z, #{x ∈ A | y-x ∈ C} := by simp only [card_filter, Finset.sum_comm (s := A)]
    _ ≤ ∑ _ ∈ Z, 2 := sum_le_sum (fun y _ => hut y)
    _ = _ := by simp [Z, mul_comm]


/-- If the directions of the two circle moves are disjoint two-planes but are not
orthogonal, three alternating moves reach cubically many points in the same sphere slice. -/
theorem three_step {Y : Finset E} {a : E} (ha : a ∈ Y) {B C : Submodule ℝ E} {T : ℕ}
    (hB : finrank ℝ B ≤ 2) (hC : finrank ℝ C ≤ 2) (hdis : Disjoint B C)
    (hnorth : ¬C ≤ Bᗮ) {R : ℝ} (hS : ∀ x ∈ Y, ‖x‖ = R)
    (h1 : ∀ x ∈ Y, T ≤ #(slice Y B x)) (h2 : ∀ x ∈ Y, T ≤ #(slice Y C x)) :
    T^2 * (T-2) ≤ 2 * #(slice Y (B ⊔ C) a) := by
  classical
  let A := slice Y B a
  let Z := slice Y (B ⊔ C) a
  let W (x : E) := (slice Y C x).filter (fun y => y-x ∉ Bᗮ)
  let dirs (x : E) := (W x).image (fun y => y-x)
  let D := A.biUnion dirs
  have hYcos : Cospherical (Y : Set E) := ⟨0, R, fun y hy => by simpa using hS y hy⟩
  have hdirs (x v : E) : v ∈ dirs x ↔ v + x ∈ Y ∧ v ∈ C ∧ v ∉ Bᗮ := by
    simp only [dirs, W, mem_image, mem_filter, mem_slice]
    constructor
    · rintro ⟨y,⟨⟨hy,hC'⟩,hn⟩,rfl⟩; exact ⟨by simpa using hy,hC',hn⟩
    · rintro ⟨hy,hC',hn⟩
      exact ⟨v+x,by simpa using And.intro (And.intro hy hC') hn, by simp⟩
  have hdcount (x) (hx : x ∈ A) : T-2 ≤ #(dirs x) := by
    have hbad : #{y ∈ slice Y C x | y - x ∈ Bᗮ} ≤ 2 := by
      apply card_two_sections (p := x) (q := x) hC hnorth
      · exact Cospherical.subset (fun y hy => (mem_slice.mp (mem_filter.mp hy).1).1) hYcos
      · exact fun y hy => (mem_slice.mp (mem_filter.mp hy).1).2
      · exact fun y hy => (mem_filter.mp hy).2
    have he := card_filter_add_card_filter_not (s := slice Y C x) (fun y => y-x ∈ Bᗮ)
    have hr := h2 _ (mem_slice.mp hx).1
    rw [show #(dirs x) = #(W x) from card_image_of_injOn (by intro u _ v _ h; simpa using h)]
    dsimp [W]
    omega
  have hag (v) (hv : v ∈ D) : #{x ∈ A | v ∈ dirs x} ≤ 2 := by
    obtain ⟨x₀,_,hxv⟩ := mem_biUnion.mp hv
    apply card_two_translate (v := v) (p := a) hB ((hdirs _ _).mp hxv).2.2
    · exact Cospherical.subset (fun y hy => (mem_slice.mp (mem_filter.mp hy).1).1) hYcos
    · exact fun y hy => (mem_slice.mp (mem_filter.mp hy).1).2
    · intro y hy
      obtain ⟨hy,hd⟩ := mem_filter.mp hy
      rw [add_comm, hS _ ((hdirs _ _).mp hd).1, hS _ (mem_slice.mp hy).1]
  have hl1 : T * (T-2) ≤ #D * 2 := calc
    _ ≤ #A * (T-2) := Nat.mul_le_mul_right _ (h1 a ha)
    _ = ∑ _ ∈ A, (T-2) := by simp
    _ ≤ ∑ x ∈ A, #(dirs x) := sum_le_sum hdcount
    _ = ∑ x ∈ A, #{v ∈ D | v ∈ dirs x} := by
      refine sum_congr rfl (fun x hx => ?_)
      congr 1
      ext v
      simp [D, mem_biUnion]
      exact fun h => ⟨x, hx, h⟩
    _ = ∑ v ∈ D, #{x ∈ A | v ∈ dirs x} := by simp only [card_filter, Finset.sum_comm (s := A)]
    _ ≤ ∑ _ ∈ D, 2 := sum_le_sum hag
    _ = _ := by simp
  let ends := fun (v : E) => slice Y B (v+a)
  have hmass (v) (hv : v ∈ D) : T ≤ #(ends v) := by
    obtain ⟨x,hx,hv⟩ := mem_biUnion.mp hv
    have h := h1 (v+x) ((hdirs _ _).mp hv).1
    apply h.trans <| card_le_card ?_
    intro y hy
    obtain ⟨hy,hyB⟩ := mem_slice.mp hy
    refine mem_slice.mpr ⟨hy,?_⟩
    convert B.add_mem hyB (mem_slice.mp hx).2 using 1; abel
  have hsub : D.biUnion ends ⊆ Z := by
    intro y hy
    obtain ⟨v,hv,hy⟩ := mem_biUnion.mp hy
    obtain ⟨x,_,hxv⟩ := mem_biUnion.mp hv
    obtain ⟨hy,hyB⟩ := mem_slice.mp hy
    refine mem_slice.mpr ⟨hy,?_⟩
    have hvC := ((hdirs _ _).mp hxv).2.1
    convert (B ⊔ C).add_mem ((show B ≤ B ⊔ C from le_sup_left) hyB)
      ((show C ≤ B ⊔ C from le_sup_right) hvC) using 1; abel
  have hdis' : (D : Set E).PairwiseDisjoint ends := by
    intro v hv w hw hne
    apply Finset.disjoint_left.mpr
    intro y hyv hyw
    apply hne
    obtain ⟨x, _, hxv⟩ := mem_biUnion.mp hv
    obtain ⟨x', _, hxw⟩ := mem_biUnion.mp hw
    have hB' : v-w ∈ B := by
      convert B.sub_mem (mem_slice.mp hyw).2 (mem_slice.mp hyv).2 using 1; abel
    have hC' := C.sub_mem ((hdirs _ _).mp hxv).2.1 ((hdirs _ _).mp hxw).2.1
    exact sub_eq_zero.mp ((Submodule.disjoint_def.mp hdis) _ hB' hC')
  have hl2 : #D * T ≤ #Z := calc
    _ = ∑ _ ∈ D, T := by simp
    _ ≤ ∑ v ∈ D, #(ends v) := sum_le_sum hmass
    _ = #(D.biUnion ends) := (card_biUnion hdis').symm
    _ ≤ _ := card_le_card hsub
  calc
    _ = (T * (T-2))*T := by ring
    _ ≤ (#D * 2)*T := Nat.mul_le_mul_right T hl1
    _ ≤ 2 * #Z := by nlinarith


/-- Key obstruction for the sphere-shell argument in ambient dimension five. If the two
families of cosets contain a common dense set and all lower-dimensional co-spherical
slices are small, the two distinct heavy kernel planes must be orthogonal. -/
theorem orthogonal_of_small_quotients {Y : Finset E} {T : ℕ} {R : ℝ}
    (hS : ∀ x ∈ Y, ‖x‖ = R)
    (h3 : ∀ a ∈ Y, ∀ U : Submodule ℝ E, finrank ℝ U ≤ 3 → 2 * #(slice Y U a) < T^2)
    (h4 : ∀ a ∈ Y, ∀ U : Submodule ℝ E, finrank ℝ U ≤ 4 →
      2 * #(slice Y U a) < T^2 * (T-2))
    {B C : Submodule ℝ E} (hB : finrank ℝ B = 2) (hC : finrank ℝ C = 2) (hne : B ≠ C)
    (hbad : T * (#(Y.image B.mkQ) + #(Y.image C.mkQ)) < #Y) : C ≤ Bᗮ := by
  classical
  obtain ⟨P, hp, ⟨a,ha⟩, h1, h2⟩ := exists_two_fiber_core Y B.mkQ C.mkQ T hbad
  have heq (U : Submodule ℝ E) (y : E) :
      P.filter (fun x => U.mkQ x = U.mkQ y) = slice P U y := by
    ext x
    simp only [mem_filter, mem_slice, Submodule.mkQ_apply, Submodule.Quotient.eq]
  simp only [heq] at h1 h2
  have hsy : #(slice P (B ⊔ C) a) ≤ #(slice Y (B ⊔ C) a) :=
    card_le_card (filter_subset_filter _ hp)
  have hn (x) (hx : x ∈ P) := hS x (hp hx)
  have hsr := Submodule.finrank_sup_add_finrank_inf_eq B C
  rw [hB,hC] at hsr
  by_contra hnot
  by_cases hdis : Disjoint B C
  · have hlow := three_step ha hB.le hC.le hdis hnot hn h1 h2
    have hhi := h4 a (hp ha) (B ⊔ C) (by omega)
    omega
  · have hip : 0 < finrank ℝ (B ⊓ C : Submodule ℝ E) := by
      by_contra! h
      rw [Nat.le_zero, Submodule.finrank_eq_zero] at h
      exact hdis (disjoint_iff.mpr h)
    have hnle : ¬ B ≤ C := fun h => hne (Submodule.eq_of_le_of_finrank_le h (by omega))
    have hc : Cospherical (P : Set E) := ⟨0, R, fun x hx => by simpa using hn _ hx⟩
    have hlow := two_step ha hB.le hnle hc h1 h2
    have hhi := h3 a (hp ha) (B ⊔ C) (by omega)
    omega

/-- In dimension at most five, a family of pairwise orthogonal two-dimensional rotation
planes contains at most two members. -/
theorem two_planes_only {L : Finset (Submodule ℝ E)} (hE : finrank ℝ E ≤ 5)
    (hL : ∀ B ∈ L, finrank ℝ B = 2) (horth : ∀ B ∈ L, ∀ C ∈ L, B ≠ C → C ≤ Bᗮ) :
    #L ≤ 2 := by
  by_contra! h
  obtain ⟨B,C,D,hb,hc,hd,hbc,hbd,hcd⟩ := two_lt_card_iff.mp h
  have h1 : Disjoint B C := (B.orthogonal_disjoint).mono_right (horth B hb C hc hbc)
  have h2 : Disjoint D (B ⊔ C) := (D.orthogonal_disjoint).mono_right
    (sup_le (horth D hd B hb hbd.symm) (horth D hd C hc hcd.symm))
  have h12 := Submodule.finrank_sup_add_finrank_inf_eq B C
  rw [h1.eq_bot, finrank_bot, add_zero, hL B hb, hL C hc] at h12
  have h3 := Submodule.finrank_add_finrank_le_of_disjoint h2
  rw [hL D hd,h12] at h3
  omega

end Erdos1083.TwoAxes
