import Submission.StudyPointBound
import Submission.DistanceEstimateImports
import Submission.PhysicalRows

/-! # Prepared Direction Tests and its supporting estimates -/

section File_ChartFlats
/-  Uniform bounds for whole flat rows in Euclidean and spherical pin charts. -/
namespace Erdos1083.ChartFlats
open scoped EuclideanGeometry RealInnerProductSpace
attribute [local instance low] Classical.propDecidable
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
theorem tangent_finrank {d : ℕ} {p : E} (hp : ‖p‖ = 1) (hd : Module.finrank ℝ E = d + 1) :
    Module.finrank ℝ (ℝ ∙ p)ᗮ = d := by
  have hp₀ : p ≠ 0 := norm_ne_zero_iff.mp (hp.trans_ne one_ne_zero)
  apply Submodule.finrank_add_finrank_orthogonal'
  rw [finrank_span_singleton hp₀, hd, Nat.add_comm]
theorem euclidean {k : ℕ} (h : DimensionCap.Euclidean k) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (P : Finset E), ∀ p ∈ P, ∀ U : Submodule ℝ E,
      Module.finrank ℝ U ≤ k →
        ((P.filter fun x => x - p ∈ U).card : ℝ) ≤
          C * ((distinctDistances P : ℝ) + 1) ^ ((k : ℝ) / 2 + ε) := by
  obtain ⟨C, hC, cap⟩ := h.flat_bounds (E := E) hε
  refine ⟨C, hC, ?_⟩
  intro P p _ U hU
  exact cap P _ (Finset.filter_subset ..) p U hU (fun _ hx => (Finset.mem_filter.mp hx).2)
theorem spherical {k : ℕ} (h : DimensionCap.Spherical k) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (P : Finset E), (∀ x ∈ P, ‖x‖ = 1) → ∀ p ∈ P,
      ∀ U : Submodule ℝ ((ℝ ∙ p)ᗮ : Submodule ℝ E), Module.finrank ℝ U ≤ k →
        ((P.filter fun x => (ℝ ∙ p)ᗮ.orthogonalProjectionOnto x ∈ U).card : ℝ) ≤
          C * ((distinctDistances P : ℝ) + 1) ^ ((k : ℝ) / 2 + ε) := by
  obtain ⟨C, hC, cap⟩ := h.tangent_bounds (E := E) hε
  refine ⟨C, hC, ?_⟩
  intro P hP p hp U hU
  let V : Submodule ℝ E := (ℝ ∙ p)ᗮ
  apply cap P _ (Finset.filter_subset ..) (fun x hx => hP x (Finset.mem_filter.mp hx).1)
    p (U.map V.subtype) (by simpa only [Submodule.finrank_map_subtype_eq] using hU)
  intro x hx
  refine ⟨V.orthogonalProjectionOnto x, (Finset.mem_filter.mp hx).2, ?_⟩
  change (ℝ ∙ p)ᗮ.starProjection x = x - ⟪p, x⟫ • p
  rw [Submodule.starProjection_orthogonal_val, Submodule.starProjection_unit_singleton ℝ (hP p hp)]
end Erdos1083.ChartFlats
end File_ChartFlats

section File_TwoAxes
/-  # Alternating steps in two plane directions on a sphere -/
namespace Erdos1083.TwoAxes
open scoped Finset RealInnerProductSpace
open Finset Module EuclideanGeometry
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
open scoped Classical in
noncomputable def slice (Y : Finset E) (B : Submodule ℝ E) (a : E) : Finset E :=
  Y.filter fun z => z - a ∈ B
@[simp] theorem mem_slice {Y : Finset E} {B : Submodule ℝ E} {a z : E} :
    z ∈ slice Y B a ↔ z ∈ Y ∧ z - a ∈ B := by simp [slice]
theorem slice_subset (Y : Finset E) (B : Submodule ℝ E) (a : E) : slice Y B a ⊆ Y :=
  fun _ hz => (mem_slice.mp hz).1
variable [FiniteDimensional ℝ E]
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
theorem finrank_inf_le_one {B C : Submodule ℝ E} (hB : finrank ℝ B ≤ 2) (h : ¬B ≤ C) :
    finrank ℝ (B ⊓ C : Submodule ℝ E) ≤ 1 := by
  have hs : B ⊓ C < B := lt_of_le_of_ne inf_le_left (fun he => h (he ▸ inf_le_right))
  have := Submodule.finrank_lt_finrank_of_lt hs
  omega
theorem card_two_sections {F : Finset E} {B C : Submodule ℝ E} {p q : E}
    (hB : finrank ℝ B ≤ 2) (hBC : ¬B ≤ C) (hS : Cospherical (F : Set E))
    (h1 : ∀ x ∈ F, x - p ∈ B) (h2 : ∀ x ∈ F, x - q ∈ C) : #F ≤ 2 := by
  apply card_le_two_of_displacements hS (finrank_inf_le_one hB hBC)
  intro x hx y hy
  exact ⟨by change x - y ∈ B; simpa only [sub_sub_sub_cancel_right] using B.sub_mem (h1 x hx) (h1 y hy),
    by change x - y ∈ C; simpa only [sub_sub_sub_cancel_right] using C.sub_mem (h2 x hx) (h2 y hy)⟩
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
open scoped Classical in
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
open scoped Classical in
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
open scoped Classical in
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
end File_TwoAxes

section File_SphereSlice
/-  # Transport of cospherical affine slices to lower-dimensional unit spheres -/
namespace Erdos1083.SphereSlice
open scoped Finset RealInnerProductSpace
open Finset Module EuclideanGeometry
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
theorem exists_ambient_isometry {k : ℕ} (h : finrank ℝ E ≤ k) :
    ∃ f : E → EuclideanSpace ℝ (Fin k), (∀ x, ‖f x‖ = ‖x‖) ∧
      ∀ x y, dist (f x) (f y) = dist x y := by
  classical
  let b := stdOrthonormalBasis ℝ E
  let v (i : Fin (finrank ℝ E)) := EuclideanSpace.single (Fin.castLE h i) (1:ℝ)
  have hv : Orthonormal ℝ v := EuclideanSpace.orthonormal_single.comp _ (Fin.castLE_injective h)
  let f (x : E) := ∑ i, ⟪b i,x⟫ • v i
  have hf (x : E) : ‖f x‖ = ‖x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    change ⟪∑ i, ⟪b i,x⟫ • v i, ∑ i, ⟪b i,x⟫ • v i⟫ = ⟪x,x⟫
    rw [hv.inner_sum]
    calc
      _ = ∑ i, ⟪x, b i⟫ * ⟪b i, x⟫ := sum_congr rfl (fun i _ => by
        simp only [starRingEnd_apply, star_trivial, real_inner_comm x])
      _ = _ := b.sum_inner_mul_inner _ _
  refine ⟨f,hf,fun x y => ?_⟩
  rw [dist_eq_norm, dist_eq_norm, ← hf (x-y)]
  congr 1
  dsimp [f]
  simp only [inner_sub_right, sub_smul, sum_sub_distrib]
theorem intrinsic_on_slice (Y : Finset E) (V : Submodule ℝ E) (a : E) {R : ℝ}
    (hR : ∀ y ∈ Y, ‖y‖ = R) :
    (∀ x ∈ TwoAxes.slice Y V a, ∀ y ∈ TwoAxes.slice Y V a,
      dist (V.orthogonalProjectionOnto x) (V.orthogonalProjectionOnto y) = dist x y) ∧
    ∀ x ∈ TwoAxes.slice Y V a, ∀ y ∈ TwoAxes.slice Y V a,
      ‖V.orthogonalProjectionOnto x‖ = ‖V.orthogonalProjectionOnto y‖ := by
  classical
  have hm {x y : E} (hx : x ∈ TwoAxes.slice Y V a) (hy : y ∈ TwoAxes.slice Y V a) :
      x-y ∈ V := by
    simpa only [sub_sub_sub_cancel_right] using V.sub_mem
      (TwoAxes.mem_slice.mp hx).2 (TwoAxes.mem_slice.mp hy).2
  constructor
  · intro x hx y hy
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, V.norm_orthogonalProjectionOnto_apply (hm hx hy)]
  · intro x hx y hy
    have hxy : Vᗮ.orthogonalProjectionOnto x = Vᗮ.orthogonalProjectionOnto y := by
      rw [← sub_eq_zero, ← map_sub, Submodule.orthogonalProjectionOnto_eq_zero_iff,
        Submodule.orthogonal_orthogonal]
      exact hm hx hy
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    have hx' := V.norm_sq_eq_add_norm_sq_projection x
    have hy' := V.norm_sq_eq_add_norm_sq_projection y
    rw [hxy, hR x (TwoAxes.mem_slice.mp hx).1] at hx'
    rw [hR y (TwoAxes.mem_slice.mp hy).1] at hy'
    linarith
theorem similar_image {X U : Type*} [MetricSpace X] [MetricSpace U] [DecidableEq U]
    (Z : Finset X) (f : X → U) {c : ℝ} (hc : 0 < c)
    (hf : ∀ x ∈ Z, ∀ y ∈ Z, dist (f x) (f y) = c * dist x y) :
    #(Z.image f) = #Z ∧ distinctDistances (Z.image f) = distinctDistances Z := by
  classical
  have inj : Set.InjOn f Z := by
    intro x hx y hy he
    have hz := hf x hx y hy
    rw [he, dist_self] at hz
    exact dist_eq_zero.mp ((mul_eq_zero.mp hz.symm).resolve_left hc.ne')
  have hD : distanceSet (Z.image f) = (distanceSet Z).image (c * ·) := by
    ext t
    constructor
    · intro h
      obtain ⟨⟨x,y⟩,hm,rfl⟩ := mem_image.mp h
      obtain ⟨hx,hy,hne⟩ := mem_offDiag.mp hm
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
      exact mem_image.mpr ⟨dist a b, mem_image.mpr ⟨(a,b),mem_offDiag.mpr
        ⟨ha,hb,fun h => hne (congrArg f h)⟩,rfl⟩,(hf a ha b hb).symm⟩
    · intro h
      obtain ⟨t, ht,rfl⟩ := mem_image.mp h
      obtain ⟨⟨x,y⟩,hm,rfl⟩ := mem_image.mp ht
      obtain ⟨hx,hy,hne⟩ := mem_offDiag.mp hm
      exact mem_image.mpr ⟨(f x,f y),mem_offDiag.mpr ⟨mem_image_of_mem _ hx,
        mem_image_of_mem _ hy,fun e => hne (inj hx hy e)⟩,hf x hx y hy⟩
  exact ⟨card_image_of_injOn inj, by
    rw [distinctDistances, distinctDistances, hD, card_image_of_injOn]
    exact (mul_right_injective₀ hc.ne').injOn⟩
theorem slice_unit_model {Y : Finset E} {R : ℝ} (hR : ∀ y ∈ Y, ‖y‖ = R)
    (V : Submodule ℝ E) (a : E) {k : ℕ} (hV : finrank ℝ V ≤ k)
    (hn : 1 < #(TwoAxes.slice Y V a)) :
    ∃ Z : Finset (EuclideanSpace ℝ (Fin k)), (∀ z ∈ Z, ‖z‖ = 1) ∧
      #Z = #(TwoAxes.slice Y V a) ∧ distinctDistances Z = distinctDistances (TwoAxes.slice Y V a) := by
  classical
  let S := TwoAxes.slice Y V a
  obtain ⟨x,hx,y,hy,hne⟩ := one_lt_card.mp hn
  obtain ⟨hd,hr⟩ := intrinsic_on_slice Y V a hR
  let π := V.orthogonalProjectionOnto
  let r := ‖π x‖
  have hrad (z) (hz : z ∈ S) : ‖π z‖ = r := hr z hz x hx
  have hp : 0 < r := by
    by_contra! hh
    have hx0 : π x = 0 := norm_eq_zero.mp (le_antisymm hh (norm_nonneg _))
    have hy0 : π y = 0 := norm_eq_zero.mp (le_antisymm ((hrad y hy).le.trans hh) (norm_nonneg _))
    have hz : dist (π x) (π y) = dist x y := hd x hx y hy
    rw [hx0, hy0, dist_self] at hz
    exact hne (dist_eq_zero.mp hz.symm)
  obtain ⟨i, hir, hid⟩ := exists_ambient_isometry hV
  let f := fun x => r⁻¹ • i (π x)
  have hinv : ‖r⁻¹‖ = r⁻¹ := Real.norm_of_nonneg (inv_pos.mpr hp).le
  refine ⟨S.image f, ?_, similar_image S f (inv_pos.mpr hp) ?_⟩
  · intro z hz
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    dsimp only [f]
    rw [norm_smul, hinv, hir, hrad _ hu, inv_mul_cancel₀ hp.ne']
  · intro u hu v hv
    dsimp only [f]
    rw [dist_smul₀, hinv, hid]
    exact congrArg _ (hd u hu v hv)
theorem distinctDistances_mono {X : Type*} [MetricSpace X] {P Q : Finset X} (h : P ⊆ Q) :
    distinctDistances P ≤ distinctDistances Q := by
  classical
  apply card_le_card
  rintro _ ht
  obtain ⟨xy, hxy, rfl⟩ := mem_image.mp ht
  obtain ⟨hx,hy,hn⟩ := mem_offDiag.mp hxy
  exact mem_image.mpr ⟨xy,mem_offDiag.mpr ⟨h hx,h hy,hn⟩,rfl⟩
def SphereCap (k s M : ℕ) : Prop :=
  ∀ Z : Finset (EuclideanSpace ℝ (Fin k)), (∀ z ∈ Z, ‖z‖ = 1) → distinctDistances Z ≤ s → #Z ≤ M
theorem card_slice_le {s M k : ℕ} (hcap : SphereCap k s M) (hM : 1 ≤ M)
    {Y : Finset E} {R : ℝ} (hR : ∀ y ∈ Y, ‖y‖ = R) (hs : distinctDistances Y ≤ s)
    (V : Submodule ℝ E) (a : E) (hV : finrank ℝ V ≤ k) : #(TwoAxes.slice Y V a) ≤ M := by
  by_cases hn : 1 < #(TwoAxes.slice Y V a)
  · obtain ⟨S, hr, hn, hp⟩ := slice_unit_model hR V a hV hn
    rw [← hn]
    exact hcap S hr (hp.le.trans ((distinctDistances_mono (TwoAxes.slice_subset ..)).trans hs))
  · omega
omit [FiniteDimensional ℝ E] in
open scoped Classical in
theorem card_le_cosets_mul (Y : Finset E) (V : Submodule ℝ E) {M : ℕ}
    (h : ∀ a ∈ Y, #(TwoAxes.slice Y V a) ≤ M) : #Y ≤ #(Y.image V.mkQ) * M := by
  classical
  calc
    _ = ∑ z ∈ Y.image V.mkQ, #{a ∈ Y | V.mkQ a = z} := card_eq_sum_card_image _ _
    _ ≤ ∑ _z ∈ Y.image V.mkQ, M := sum_le_sum (fun z hz => by
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hz
      have heq : Y.filter (V.mkQ · = V.mkQ a) = TwoAxes.slice Y V a := by
        ext x
        simp only [mem_filter, TwoAxes.mem_slice, Submodule.mkQ_apply, Submodule.Quotient.eq]
      rw [heq]
      exact h a ha)
    _ = _ := by simp
open scoped Classical in
theorem exists_bad_planes {Y : Finset E} {R : ℝ} (hR : ∀ y ∈ Y, ‖y‖ = R)
    {s T n₀ M₃ M₄ : ℕ} (hE : finrank ℝ E ≤ 5) (hs : distinctDistances Y ≤ s)
    (hs₃ : SphereCap 3 s M₃) (hs₄ : SphereCap 4 s M₄)
    (hM₃ : 1 ≤ M₃) (hM₄ : 1 ≤ M₄) (h₃ : 2 * M₃ < T^2) (h₄ : 2 * M₄ < T^2 * (T-2))
    (hT : T * (2*n₀) < #Y) :
    ∃ L : Finset (Submodule ℝ E), #L ≤ 2 ∧
      ∀ B : Submodule ℝ E, B ∈ L ↔ finrank ℝ B = 2 ∧ #(Y.image B.mkQ) ≤ n₀ := by
  classical
  let D : Set (Submodule ℝ E) := {B | finrank ℝ B = 2 ∧ #(Y.image B.mkQ) ≤ n₀}
  have hA (L : Finset (Submodule ℝ E)) (hL : (L : Set _) ⊆ D) : #L ≤ 2 := by
    apply TwoAxes.two_planes_only hE (fun B hb => (hL hb).1)
    intro B hB C hC hne
    refine TwoAxes.orthogonal_of_small_quotients (T := T) hR ?_ ?_ (hL hB).1 (hL hC).1 hne ?_
    · exact fun a _ U hd => (Nat.mul_le_mul_left 2 (card_slice_le hs₃ hM₃ hR hs U a hd)).trans_lt h₃
    · exact fun a _ U hd => (Nat.mul_le_mul_left 2 (card_slice_le hs₄ hM₄ hR hs U a hd)).trans_lt h₄
    · exact (Nat.mul_le_mul_left T (by linarith [(hL hB).2,(hL hC).2])).trans_lt hT
  have hD : D.Finite := by
    by_contra h
    obtain ⟨L,hL,h3⟩ := Set.Infinite.exists_subset_card_eq h 3
    have := hA L hL
    omega
  exact ⟨hD.toFinset,hA _ (by simp), by simp [D]⟩
theorem card_slice_le_two {Y : Finset E} {R : ℝ} (hR : ∀ y ∈ Y, ‖y‖ = R)
    (B : Submodule ℝ E) (a : E) (hB : finrank ℝ B ≤ 1) : #(TwoAxes.slice Y B a) ≤ 2 := by
  apply TwoAxes.card_le_two_of_displacements (L := B)
  · exact ⟨0,R,fun x hx => by simpa using hR x (TwoAxes.mem_slice.mp hx).1⟩
  · exact hB
  · intro x hx y hy
    simpa only [sub_sub_sub_cancel_right] using B.sub_mem (TwoAxes.mem_slice.mp hx).2
      (TwoAxes.mem_slice.mp hy).2
end Erdos1083.SphereSlice
end File_SphereSlice

section File_AnchorCount
/-  Collision counts for anchored congruence signatures. -/
namespace Erdos1083.AnchorCount
open scoped Finset
open Finset
variable {X A : Type*}
noncomputable def collisions (P : Finset X) (a : X → A) : ℕ := by
  classical exact #{p ∈ P ×ˢ P | a p.1 = a p.2}
open scoped Classical in
theorem collisions_eq_sum {P : Finset X} {a : X → A}
    {S : Finset A} (ha : ∀ x ∈ P, a x ∈ S) :
    collisions P a = ∑ s ∈ S, #{x ∈ P | a x = s} ^ 2 := by
  classical
  let C := (P ×ˢ P).filter (fun p => a p.1 = a p.2)
  change #C = _
  rw [card_eq_sum_card_fiberwise (f := fun p : X × X => a p.1) (t := S)
    (s := C) (fun p hp => ha _ (mem_product.mp (mem_filter.mp hp).1).1)]
  apply sum_congr rfl
  intro s hs
  let T := P.filter (fun x => a x = s)
  have h : C.filter (fun p => a p.1 = s) = T ×ˢ T := by
    ext ⟨x, y⟩
    simp only [C, T, mem_filter, mem_product]
    aesop
  rw [h, card_product, sq]
theorem card_sq_le_mul_collisions {P : Finset X} {a : X → A}
    {S : Finset A} (ha : ∀ x ∈ P, a x ∈ S) :
    #P ^ 2 ≤ #S * collisions P a := by
  classical
  rw [collisions_eq_sum ha, card_eq_sum_card_fiberwise (s := P) (t := S) (f := a) ha]
  simpa using sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℕ)) (fun s => #(P.filter (a · = s)))
end Erdos1083.AnchorCount
end File_AnchorCount

section File_RichShell
/-  # Counting a finite set using bisectors of points on a rich shell -/
namespace Erdos1083.RichShell
open scoped Finset RealInnerProductSpace
open Finset
variable {X Y C : Type*}
open scoped Classical in
noncomputable def offCollisions (s : Finset Y) (f : Y → C) : ℕ :=
  #{p ∈ s.offDiag | f p.1 = f p.2}
private lemma collisions_decomp (s : Finset Y) (f : Y → C) :
    AnchorCount.collisions s f = #s + offCollisions s f := by
  classical
  unfold AnchorCount.collisions offCollisions
  rw [← diag_union_offDiag s, filter_union]
  have h : s.diag.filter (fun p => f p.1 = f p.2) = s.diag :=
    filter_true_of_mem (fun _ hp => congrArg f (mem_diag.mp hp).2)
  rw [h, card_union_of_disjoint (s.disjoint_diag_offDiag.mono_right (filter_subset _ _))]
  simp
theorem card_sq_le_two_mul_offCollisions {s : Finset Y} {f : Y → C} {A : Finset C}
    (hf : ∀ y ∈ s, f y ∈ A) (hA : 2 * #A ≤ #s) :
    #s ^ 2 ≤ 2 * #A * offCollisions s f := by
  have h := AnchorCount.card_sq_le_mul_collisions hf
  rw [collisions_decomp] at h
  nlinarith [Nat.mul_le_mul_left (#s) hA]
open scoped Classical in
theorem card_le_of_bounded_agreements {T : Finset X} {s : Finset Y} {A : Finset C}
    {f : X → Y → C} {K : ℕ} (hs : s.Nonempty) (hA : 2 * #A ≤ #s)
    (hf : ∀ x ∈ T, ∀ y ∈ s, f x y ∈ A)
    (hag : ∀ y ∈ s, ∀ z ∈ s, y ≠ z → #{x ∈ T | f x y = f x z} ≤ K) :
    #T ≤ 2 * #A * K := by
  classical
  have hu : ∑ x ∈ T, offCollisions s (f x) ≤ #s ^ 2 * K := calc
    _ = ∑ yz ∈ s.offDiag, #{x ∈ T | f x yz.1 = f x yz.2} := by
      simp only [offCollisions, card_filter, Finset.sum_comm (s := T)]
    _ ≤ ∑ _ ∈ s.offDiag, K := Finset.sum_le_sum (fun yz hyz => by
      obtain ⟨hy,hz,hne⟩ := mem_offDiag.mp hyz
      exact hag _ hy _ hz hne)
    _ ≤ #s ^ 2 * K := by simp only [sum_const, nsmul_eq_mul, offDiag_card, sq]; exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have hd : #T * #s^2 ≤ (2 * #A * K) * #s^2 := calc
    _ = ∑ _ ∈ T, #s ^ 2 := by simp
    _ ≤ ∑ x ∈ T, 2 * #A * offCollisions s (f x) :=
      Finset.sum_le_sum (fun x hx => card_sq_le_two_mul_offCollisions (hf x hx) hA)
    _ = 2 * #A * ∑ x ∈ T, offCollisions s (f x) := (Finset.mul_sum ..).symm
    _ ≤ 2 * #A * (#s ^ 2 * K) := Nat.mul_le_mul_left _ hu
    _ = _ := by ring
  exact Nat.le_of_mul_le_mul_right hd (pow_pos (card_pos.mpr hs) 2)
section Inner
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
theorem equidistant_iff_inner_eq_zero {p x y z : E} (hp : dist p y = dist p z) :
    dist x y = dist x z ↔ ⟪x - p, y - z⟫ = 0 := by
  have hp' := congrArg (fun r : ℝ => r^2) hp
  simp only [dist_eq_norm, norm_sub_sq_real] at hp'
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_eq_norm, dist_eq_norm, norm_sub_sq_real,
    norm_sub_sq_real, inner_sub_left, inner_sub_right, inner_sub_right]
  constructor <;> intro h <;> linarith
end Inner
end Erdos1083.RichShell
end File_RichShell

section File_ShellChart
/-  # Rich shells in the affine and spherical models -/
namespace Erdos1083.ShellChart
open Finset Module
open scoped Finset RealInnerProductSpace
variable {X E : Type*} [MetricSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
theorem exists_shell (P : Finset X) {p : X} (hp : p ∈ P) :
    ∃ (Y : Finset X) (r : ℝ), Y ⊆ P ∧ Y.Nonempty ∧
      #P ≤ (distinctDistances P + 1) * #Y ∧ ∀ y ∈ Y, dist p y = r := by
  classical
  let A := insert 0 (distanceSet P)
  let bin (t : ℝ) := P.filter (fun y => dist p y = t)
  obtain ⟨r,hr,hm⟩ := exists_max_image A (fun r => #(bin r)) (insert_nonempty ..)
  have hd (y) (hy : y ∈ P) : dist p y ∈ A := by
    by_cases he : p = y
    · simp [A,he]
    · exact mem_insert_of_mem <| mem_image.mpr ⟨(p,y),mem_offDiag.mpr ⟨hp,hy,he⟩,rfl⟩
  have hc : #P ≤ (distinctDistances P + 1) * #(bin r) := calc
    _ = ∑ t ∈ A, #(bin t) := card_eq_sum_card_fiberwise (f := dist p) hd
    _ ≤ ∑ _ ∈ A, #(bin r) := sum_le_sum hm
    _ = #A * #(bin r) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (card_insert_le ..)
  exact ⟨bin r,r, filter_subset ..,card_pos.mp (by
    have h0 : 1 ≤ #(bin 0) := card_pos.mpr ⟨p,mem_filter.mpr ⟨hp,dist_self p⟩⟩
    exact h0.trans (hm 0 (mem_insert_self ..))),hc,
    fun y hy => (mem_filter.mp hy).2⟩
structure Data (P : Finset X) (v : X → E) where
  Y : Finset X
  sub : Y ⊆ P
  rich : #P ≤ (distinctDistances P + 1) * #Y
  normed : ∃ R, ∀ y ∈ Y, ‖v y‖ = R
  iso : ∀ y ∈ Y, ∀ z ∈ Y, dist (v y) (v z) = dist y z
  test : ∀ x ∈ P, ∀ y ∈ Y, ∀ z ∈ Y, dist x y = dist x z ↔ ⟪v x, v y - v z⟫ = 0
theorem exists_euclidean (P : Finset E) {p : E} (hp : p ∈ P) : Nonempty (Data P (· - p)) := by
  obtain ⟨Y,r,hY,_,hr,hR⟩ := exists_shell P hp
  refine ⟨⟨Y,hY,hr,⟨r,fun y hy => ?_⟩,fun y _ z _ => ?_,fun x _ y hy z hz => ?_⟩⟩
  · simpa only [dist_eq_norm, norm_sub_rev y p] using hR y hy
  · simp [dist_eq_norm]
  · simpa only [sub_sub_sub_cancel_right] using
      RichShell.equidistant_iff_inner_eq_zero (x := x) ((hR y hy).trans (hR z hz).symm)
variable [FiniteDimensional ℝ E]
theorem exists_spherical (P : Finset E) {p : E} (hp : p ∈ P) (hS : ∀ y ∈ P, ‖y‖ = 1) :
    Nonempty (Data P ((ℝ ∙ p)ᗮ.orthogonalProjectionOnto)) := by
  classical
  let V : Submodule ℝ E := (ℝ ∙ p)ᗮ
  let pr := V.orthogonalProjectionOnto
  obtain ⟨Y,r,hY,⟨q,hq⟩,hr,hR⟩ := exists_shell P hp
  have hei (x : E) (y) (hy : y ∈ Y) (z) (hz : z ∈ Y) : dist x y = dist x z ↔ ⟪x,y-z⟫ = 0 := by
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_eq_norm, dist_eq_norm, norm_sub_sq_real,
      norm_sub_sq_real,hS _ (hY hy),hS _ (hY hz),inner_sub_right]
    constructor <;> intro h <;> linarith
  have ht (y) (hy : y ∈ Y) (z) (hz : z ∈ Y) : y-z ∈ V := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
    exact inner_eq_zero_symm.mp <| (hei p y hy z hz).mp ((hR y hy).trans (hR z hz).symm)
  have hsub : Y ⊆ TwoAxes.slice P V q := fun y hy => TwoAxes.mem_slice.mpr ⟨hY hy, ht y hy q hq⟩
  obtain ⟨hD,hN⟩ := SphereSlice.intrinsic_on_slice P V q hS
  refine ⟨⟨Y,hY,hr,⟨‖pr q‖,fun y hy => hN y (hsub hy) q (hsub hq)⟩,
    fun y hy z hz => hD y (hsub hy) z (hsub hz),?_⟩⟩
  intro x _ y hy z hz
  rw [hei x y hy z hz]
  rw [← map_sub]
  have he : pr (y-z) = ⟨y-z,ht y hy z hz⟩ := V.orthogonalProjectionOnto_mem_subspace_eq_self ⟨_,_⟩
  change ⟪x, y-z⟫ = 0 ↔ ⟪pr x, pr (y-z)⟫ = 0
  rw [he,Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
structure Budget (d n s : ℕ) : Prop where
  line : (s+1) * (2*(s+1)*2) < n
  regular : ∀ k, 2 ≤ k → k+3 ≤ d → ¬(d=5 ∧ k=2) → ∃ M,
    1 ≤ M ∧ SphereSlice.SphereCap k s M ∧ (s+1) * (2*(s+1)*M) < n
  five : d = 5 → ∃ (T M₃ M₄ : ℕ), 1 ≤ M₃ ∧ 1 ≤ M₄ ∧
    SphereSlice.SphereCap 3 s M₃ ∧ SphereSlice.SphereCap 4 s M₄ ∧
    2*M₃ < T^2 ∧ 2*M₄ < T^2*(T-2) ∧ (s+1)*(T*(2*(2*(s+1)))) < n
theorem representatives {P : Finset X} {v : X → E} (D : Data P v) {s : ℕ}
    (hs : distinctDistances P ≤ s) (h : Budget (finrank ℝ E) (#P) s) :
    ∃ bad : Finset (Submodule ℝ E), #bad ≤ 2 ∧
      (∀ B ∈ bad, finrank ℝ E = 5 ∧ finrank ℝ B = 2) ∧
      ∀ U : Submodule ℝ E, 3 ≤ finrank ℝ U → Uᗮ ∈ bad ∨
        ∃ S : Finset X, S ⊆ D.Y ∧ 2*(s+1) ≤ #S ∧
          ∀ y ∈ S, ∀ z ∈ S, y ≠ z → v y-v z ∉ Uᗮ := by
  classical
  let Z := D.Y.image v
  have hcopy := SphereSlice.similar_image D.Y v (show 0 < (1:ℝ) by norm_num)
    (fun y hy z hz => by simpa only [one_mul] using D.iso y hy z hz)
  have hcard : #Z = #D.Y := hcopy.1
  have hpal : distinctDistances Z ≤ s :=
    hcopy.2.le.trans ((SphereSlice.distinctDistances_mono D.sub).trans hs)
  obtain ⟨R,hR⟩ := D.normed
  have hzR (y) (hy : y ∈ Z) : ‖y‖ = R := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    exact hR z hz
  have rich : #P ≤ (s+1)*#Z := by
    rw [hcard]
    exact D.rich.trans (Nat.mul_le_mul_right _ (by omega))
  have threshold {m} (hm : (s+1)*m < #P) : m < #Z := by
    by_contra! hh
    exact (Nat.not_lt.mpr (rich.trans (Nat.mul_le_mul_left _ hh))) hm
  have badList : ∃ L : Finset (Submodule ℝ E), #L ≤ 2 ∧
      ∀ B : Submodule ℝ E, B ∈ L ↔ finrank ℝ E = 5 ∧
        finrank ℝ B = 2 ∧ #(Z.image B.mkQ) ≤ 2*(s+1) := by
    by_cases he : finrank ℝ E = 5
    · obtain ⟨T,M₃,M₄,hM₃,hM₄,h₃,h₄,hT₃,hT₄,hT⟩ := h.five he
      obtain ⟨L, hL, heq⟩ := SphereSlice.exists_bad_planes hzR he.le hpal h₃ h₄ hM₃ hM₄
        hT₃ hT₄ (threshold hT)
      exact ⟨L,hL,by simp [heq,he]⟩
    · exact ⟨∅,by simp,by simp [he]⟩
  obtain ⟨L,hL,hm⟩ := badList
  refine ⟨L,hL,fun B hb => ⟨((hm B).mp hb).1, ((hm B).mp hb).2.1⟩,?_⟩
  intro U hu
  let B := Uᗮ
  have dim := U.finrank_add_finrank_orthogonal
  have hk : finrank ℝ B + 3 ≤ finrank ℝ E := by dsimp only [B]; omega
  by_cases hbad : B ∈ L
  · exact Or.inl hbad
  right
  have enough {M : ℕ} (ht : 2*(s+1)*M < #Z)
      (hM : ∀ a ∈ Z, #(TwoAxes.slice Z B a) ≤ M) : 2*(s+1) ≤ #(Z.image B.mkQ) := by
    have hc := SphereSlice.card_le_cosets_mul Z B hM
    by_contra! hlt
    exact (Nat.not_lt.mpr (hc.trans (Nat.mul_le_mul_right _ hlt.le))) ht
  have hsz : 2*(s+1) ≤ #(Z.image B.mkQ) := by
    by_cases h₁ : finrank ℝ B ≤ 1
    · exact enough (threshold h.line) (fun a _ => SphereSlice.card_slice_le_two hzR B a h₁)
    by_cases h₂ : finrank ℝ E = 5 ∧ finrank ℝ B = 2
    · by_contra! hsmall
      exact hbad ((hm B).mpr ⟨h₂.1,h₂.2,hsmall.le⟩)
    obtain ⟨M,hM,hC,ht⟩ := h.regular _ (by omega) hk h₂
    exact enough (threshold ht) (fun a _ => SphereSlice.card_slice_le hC hM hzR hpal B a le_rfl)
  let f (x : X) := B.mkQ (v x)
  have hsur : Set.SurjOn f D.Y (Z.image B.mkQ) := by
    intro b hb
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hb
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    exact ⟨a,ha,rfl⟩
  obtain ⟨S,hSY,hinj,him⟩ := exists_subset_injOn_image_eq_of_surjOn _ _ hsur
  refine ⟨S,hSY,(hsz.trans_eq (him ▸ card_image_of_injOn hinj)),?_⟩
  intro y hy z hz hne hn
  exact hne (hinj hy hz (by simpa only [f, Submodule.mkQ_apply, Submodule.Quotient.eq] using hn))
end Erdos1083.ShellChart
end File_ShellChart

section File_ShellBudget
/-  # Finite shell thresholds from lower-dimensional spherical bounds -/
namespace Erdos1083.ShellBudget
open Finset SphereSlice ShellChart
open scoped Finset
def Upper (j : ℕ) (δ C : ℝ) : Prop :=
  ∀ P : Finset (EuclideanSpace ℝ (Fin (j+1))), (∀ x ∈ P, ‖x‖ = 1) →
    (#P : ℝ) ≤ C * ((distinctDistances P : ℝ) + 1) ^ ((j : ℝ)/2+δ)
private lemma square_big {x : ℝ} (h : 1 < x) : x < x^2 := by
  simpa [sq] using mul_lt_mul_of_pos_left h (by linarith : 0<x)
private lemma cube_big {x : ℝ} (h : 1 < x) : x < x^3 := by
  have := mul_lt_mul_of_pos_right h (sq_pos_of_pos (by linarith : 0<x))
  nlinarith [square_big h]
theorem of_uniform {d : ℕ} (hd : 4 ≤ d) {δ C : ℝ} (hδ : 0 ≤ δ) (hC : 1 ≤ C)
    (hlow : ∀ j, 2 ≤ j → j < d → Upper j δ C) (hcircle : ∀ s, SphereCap 2 s (2*(s+1)))
    {n s : ℕ} (hn : 64*C * ((s : ℝ)+1)^((d : ℝ)/2+δ) < n) : Budget d n s := by
  classical
  let x : ℝ := (s:ℝ)+1
  have hx : 1 ≤ x := by dsimp [x]; linarith [Nat.cast_nonneg (α := ℝ) s]
  have hx0 : 0 < x := by linarith
  have hc : 0 < C := by linarith
  let p (j : ℕ) := x ^ ((j:ℝ)/2+δ)
  have hp1 (j : ℕ) : 1 ≤ p j := Real.one_le_rpow hx (by positivity)
  have hp0 (j : ℕ) : 0 < p j := by have := hp1 j; linarith
  let M (j : ℕ) : ℕ := ⌈C*p j⌉₊
  have htM (j : ℕ) : 1 ≤ M j := Nat.ceil_pos.mpr (mul_pos hc (hp0 _))
  have hM (j : ℕ) : (M j:ℝ) < 2 * (C * p j) :=
    Nat.ceil_lt_two_mul (by linarith [one_le_mul_of_one_le_of_one_le hC (hp1 j)])
  have hcap (j) (hj : 2 ≤ j) (hdj : j < d) : SphereCap (j+1) s (M j) := by
    intro Z hr hs
    have hh := hlow j hj hdj Z hr
    have hm : ((distinctDistances Z:ℝ)+1) ≤ x := by dsimp [x]; exact_mod_cast Nat.add_le_add_right hs 1
    have hle : (#Z:ℝ) ≤ (M j:ℝ) := calc
      _ ≤ C * ((distinctDistances Z:ℝ)+1)^((j:ℝ)/2+δ) := hh
      _ ≤ C*p j := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hm (by positivity)) hc.le
      _ ≤ _ := Nat.le_ceil _
    exact_mod_cast hle
  have main : 64*C*p d < n := hn
  have scale (e : ℝ) (he : e ≤ (d:ℝ)/2+δ) : x^e ≤ p d :=
    Real.rpow_le_rpow_of_exponent_le hx he
  have prod (a b : ℝ) : x^a*x^b=x^(a+b) := (Real.rpow_add hx0 a b).symm
  have dx : (4:ℝ) ≤ d := by exact_mod_cast hd
  have hx₂ : x^2 ≤ p d := by rw [← Real.rpow_two]; exact scale _ (by linarith)
  have large (z : ℝ) (hz : z ≤ p d) : 4*z ≤ 64*C*p d := by
    calc
      _ ≤ 4*p d := by linarith
      _ ≤ 64*C*p d := mul_le_mul_of_nonneg_right (by linarith) (hp0 _).le
  constructor
  · have he : 4*x^2 < n := (large _ hx₂).trans_lt main
    exact_mod_cast (show ((s:ℝ)+1)*(2*((s:ℝ)+1)*2) < n by dsimp only [x] at he; nlinarith)
  · intro k hk hk' hn5
    by_cases hk2 : k=2
    · subst k
      have h6 : (6:ℝ) ≤ d := by exact_mod_cast (show 6 ≤ d by omega)
      have hx₃ : x^3 ≤ p d := by rw [← Real.rpow_natCast]; exact scale _ (by norm_num; linarith)
      have he := (large _ hx₃).trans_lt main
      refine ⟨2*(s+1),by omega,hcircle _,?_⟩
      exact_mod_cast (show ((s:ℝ)+1)*(2*((s:ℝ)+1)*(2*((s:ℝ)+1))) < n by dsimp only [x] at he; nlinarith)
    · let j := k-1
      have hj : 2≤j := by dsimp only [j]; omega
      have hjd : j+4≤d := by dsimp only [j]; omega
      have hkj : j+1=k := by dsimp only [j]; omega
      refine ⟨M j,htM j,hkj ▸ hcap j hj (by omega),?_⟩
      have hjd' : (j:ℝ)+4 ≤ d := by exact_mod_cast hjd
      have hfac : x^2*p j ≤ p d := by
        dsimp only [p]
        rw [← Real.rpow_two,prod]
        exact scale _ (by linarith)
      have hh : 2*x^2*(M j:ℝ) < 64*C*p d := calc
        _ < 2*x^2 * (2*(C*p j)) := mul_lt_mul_of_pos_left (hM _) (by positivity)
        _ = (4*C) * (x^2*p j) := by ring
        _ ≤ 4*C*p d := mul_le_mul_of_nonneg_left hfac (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (hp0 _).le
      have he := hh.trans main
      exact_mod_cast (show ((s:ℝ)+1)*(2*((s:ℝ)+1)*(M j:ℝ)) < n by dsimp only [x] at he; nlinarith)
  · rintro rfl
    let a := x^((1:ℝ)/2+δ)
    have ha : 1 ≤ a := Real.one_le_rpow hx (by linarith)
    have ha0 : 0 < a := by linarith
    let T : ℕ := ⌈8*C*a⌉₊
    have ht : 8*C*a ≤ (T:ℝ) := Nat.le_ceil _
    have hu : (T:ℝ) < 2*(8*C*a) := Nat.ceil_lt_two_mul (by nlinarith [one_le_mul_of_one_le_of_one_le hC ha])
    have ht0 : (2:ℝ) ≤ T := by nlinarith [one_le_mul_of_one_le_of_one_le hC ha]
    have ht' : 4*C*a ≤ ((T-2:ℕ):ℝ) := by
      rw [Nat.cast_sub (by exact_mod_cast ht0)]
      push_cast
      nlinarith [one_le_mul_of_one_le_of_one_le hC ha]
    have hl : 4*C*a ≤ (T:ℝ) := by nlinarith [mul_pos hc ha0]
    have h₂ : p 2 ≤ a^2 := by
      dsimp only [p,a]
      rw [← Real.rpow_two (x^_), ← Real.rpow_mul hx0.le]
      exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num; linarith)
    have h₃ : p 3 ≤ a^3 := by
      dsimp only [p,a]
      rw [← Real.rpow_natCast (x^_), ← Real.rpow_mul hx0.le]
      exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num; linarith)
    have hm₂ : 2*(M 2:ℝ) < (T:ℝ)^2 := calc
      _ < 4*C*p 2 := by linarith [hM 2]
      _ ≤ 4*C*a^2 := mul_le_mul_of_nonneg_left h₂ (by positivity)
      _ < (4*C*a)^2 := by rw [mul_pow]; exact mul_lt_mul_of_pos_right (square_big (by linarith)) (by positivity)
      _ ≤ _ := by gcongr
    have hm₃ : 2*(M 3:ℝ) < (T:ℝ)^2*((T-2:ℕ):ℝ) := calc
      _ < 4*C*p 3 := by linarith [hM 3]
      _ ≤ 4*C*a^3 := mul_le_mul_of_nonneg_left h₃ (by positivity)
      _ < (4*C*a)^3 := by rw [mul_pow]; exact mul_lt_mul_of_pos_right (cube_big (by linarith)) (by positivity)
      _ = (4*C*a)^2*(4*C*a) := by ring
      _ ≤ _ := by gcongr
    have hid : x^2*a = p 5 := by
      rw [← Real.rpow_two]
      dsimp only [a,p]
      rw [prod]
      norm_num
      congr 1
      ring
    have he : 4*x^2*(T:ℝ) < n := calc
      _ < 4*x^2*(2*(8*C*a)) := mul_lt_mul_of_pos_left hu (by positivity)
      _ = 64*C*(x^2*a) := by ring
      _ = 64*C*p 5 := by rw [hid]
      _ < n := main
    refine ⟨T,M 2,M 3,htM _,htM _,hcap 2 (by omega) (by omega), hcap 3 (by omega) (by omega),
      by exact_mod_cast hm₂,by exact_mod_cast hm₃,?_⟩
    exact_mod_cast (show ((s:ℝ)+1)*((T:ℝ)*(2*(2*((s:ℝ)+1)))) < n by dsimp only [x] at he; nlinarith)
theorem exists_budget {d : ℕ} (hd : 4 ≤ d) {δ : ℝ} (hδ : 0 ≤ δ)
    (hlow : ∀ j, 2 ≤ j → j < d → ∃ C : ℝ, 1 ≤ C ∧ Upper j δ C)
    (hcircle : ∀ s, SphereCap 2 s (2*(s+1))) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ n s : ℕ, K*((s:ℝ)+1)^((d:ℝ)/2+δ) < n → Budget d n s := by
  classical
  let c (j : ℕ) : ℝ := if hj : 2≤j ∧ j<d then (hlow j hj.1 hj.2).choose else 1
  have hc (j : ℕ) : 1 ≤ c j := by
    dsimp only [c]
    split_ifs with h
    · exact (hlow j h.1 h.2).choose_spec.1
    · rfl
  let C := 1 + ∑ j ∈ range d, c j
  have hC : 1 ≤ C := by
    dsimp only [C]
    linarith [sum_nonneg (s := range d) (f := c) (fun j _ => (by linarith [hc j] : 0 ≤ c j))]
  refine ⟨64*C,by linarith,fun n s hn => of_uniform hd hδ hC (fun j hj hdj => ?_) hcircle hn⟩
  have h : Upper j δ (c j) := by
    dsimp only [c]
    rw [dif_pos ⟨hj,hdj⟩]
    exact (hlow j hj hdj).choose_spec.2
  have hle : c j ≤ C := by
    have hsum := single_le_sum (f := c) (fun i (_hi : i ∈ range d) => (by linarith [hc i] : 0≤c i)) (mem_range.mpr hdj)
    dsimp only [C]
    linarith
  intro Z hZ
  apply (h Z hZ).trans
  exact mul_le_mul_of_nonneg_right hle (by positivity)
end Erdos1083.ShellBudget
end File_ShellBudget

section File_ShellCapAdapter
/-  The lower-dimensional spherical induction hypotheses supply the shell budget. -/
namespace Erdos1083.ShellCapAdapter
theorem unit_circle_cap (s : ℕ) : SphereSlice.SphereCap 2 s (2 * (s + 1)) := by
  intro Q hQ hs
  calc
    Q.card ≤ (distinctDistances Q + 1) * 2 := DistanceSlice.unit_circle_mass Q hQ
    _ ≤ (s + 1) * 2 := Nat.mul_le_mul_right 2 (Nat.add_le_add_right hs 1)
    _ = 2 * (s + 1) := Nat.mul_comm ..
theorem exists_budget {d : ℕ} (hd : 4 ≤ d)
    (ih : ∀ j : ℕ, 2 ≤ j → j < d → DimensionCap.Spherical j) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ n s : ℕ,
      K * ((s : ℝ) + 1) ^ ((d : ℝ) / 2 + ε) < n → ShellChart.Budget d n s :=
  ShellBudget.exists_budget hd hε.le (fun j hj hdj => ih j hj hdj ε hε) unit_circle_cap
end Erdos1083.ShellCapAdapter
end File_ShellCapAdapter

section File_PreparedRows
/-  # A common set of admissible physical pairs in every intrinsic dimension at least four -/
namespace Erdos1083.PreparedRows
open Finset Module PhysicalRows
open scoped EuclideanGeometry RealInnerProductSpace
noncomputable section
attribute [local instance] Classical.propDecidable
abbrev cutoff : ℕ := 100000000
variable {X E : Type*} [MetricSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
structure Ready (P : Finset X) (S : Finset (X×X)) (p : X) (v : X → E) (B : ℝ) where
  shell : ShellChart.Data P v
  regular : ∀ x ∈ row P S p, v x ≠ 0
  small : ∀ U : Submodule ℝ E, finrank ℝ U ≤ 2 →
    (((row P S p).filter fun x => v x ∈ U).card : ℝ) ≤ B
  large : ∀ U : Submodule ℝ E, 3 ≤ finrank ℝ U → (∃ x ∈ row P S p, v x ∈ U) →
    ∃ Y ⊆ shell.Y, 2*(distinctDistances P+1) ≤ Y.card ∧
      ∀ y ∈ Y, ∀ z ∈ Y, y ≠ z → v y-v z ∉ Uᗮ
private def rejected (P : Finset X) (v : X → E) (L : Finset (Submodule ℝ E)) : Finset X :=
  L.biUnion fun B => P.filter (fun x => v x ∈ Bᗮ)
private theorem at_pin (P : Finset X) {p : X} (v : X → E) (D : ShellChart.Data P v)
    (hbudget : ShellChart.Budget (finrank ℝ E) P.card (distinctDistances P)) {B C : ℝ}
    (hc : 0 ≤ C) (hsmall : ∀ U : Submodule ℝ E, finrank ℝ U ≤ 2 →
      ((P.filter fun x => v x ∈ U).card:ℝ) ≤ B)
    (hthree : ∀ U : Submodule ℝ E, finrank ℝ U ≤ 3 →
      ((P.filter fun x => v x ∈ U).card:ℝ) ≤ C)
    (hnz : ∀ x ∈ P, p ≠ x → v x ≠ 0) :
    ∃ Z : Finset X, (Z.card:ℝ) ≤ 2*C ∧ ∀ S : Finset (X×X), S ⊆ P.offDiag →
      (∀ x ∈ row P S p, x ∉ Z) → Nonempty (Ready P S p v B) := by
  obtain ⟨L,hL,hd,hrep⟩ := ShellChart.representatives D le_rfl hbudget
  refine ⟨rejected P v L,?_,?_⟩
  · have hsum : ((rejected P v L).card:ℝ) ≤ ∑ u ∈ L, ((P.filter fun x => v x ∈ uᗮ).card:ℝ) := by
      exact_mod_cast (card_biUnion_le (s:=L) (t:=fun u => P.filter fun x => v x∈uᗮ))
    calc _ ≤ _ := hsum
         _ ≤ ∑ _ ∈ L, C := by
           apply sum_le_sum
           intro U hU
           apply hthree
           have h₁ := hd _ hU
           have h₂ := U.finrank_add_finrank_orthogonal
           omega
         _ ≤ 2*C := by rw [sum_const,nsmul_eq_mul]; gcongr; exact_mod_cast hL
  · intro S hS hs
    refine ⟨⟨D,?_,?_,?_⟩⟩
    · intro x hx
      exact hnz _ (mem_filter.mp hx).1 (mem_offDiag.mp (hS (mem_filter.mp hx).2)).2.2
    · intro U hU
      exact (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (filter_subset ..)))).trans
        (hsmall U hU)
    · intro U hU hw
      rcases hrep U hU with h|h
      · obtain ⟨x,hx,hxU⟩ := hw
        exact False.elim (hs _ hx (mem_biUnion.mpr ⟨Uᗮ,h, mem_filter.mpr ⟨(mem_filter.mp hx).1,
          by simpa only [Submodule.orthogonal_orthogonal] using hxU⟩⟩))
      · exact h
private theorem thresholds {d : ℕ} (hd : 4 ≤ d) {ε A C : ℝ} (hε : 0 < ε) (_hA : 1 ≤ A) (hC : 1 ≤ C) :
    ∃ K : ℝ, 1≤K ∧ ∀ n s : ℕ, K*((s:ℝ)+1)^((d:ℝ)/2+ε) < n →
      A*((s:ℝ)+1)^((d:ℝ)/2+ε) < n ∧ 256*(s+1) ≤ n ∧
      16*(C*((s:ℝ)+1)^((3:ℝ)/2+ε)) ≤ n := by
  refine ⟨max 256 (max A (16*C)),by have := le_max_left (256:ℝ) (max A (16*C)); linarith,?_⟩
  intro n s hn
  let x := (s:ℝ)+1
  have hx : 1 ≤ x := by dsimp only [x]; linarith [Nat.cast_nonneg (α:=ℝ) s]
  have hd' : (4:ℝ)≤d := by exact_mod_cast hd
  let e := (d:ℝ)/2+ε
  have hxle : x ≤ x^e := by
    calc x = x^(1:ℝ) := (Real.rpow_one _).symm
         _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx (by dsimp only [e]; linarith)
  have hdeg : x^((3:ℝ)/2+ε) ≤ x^e := Real.rpow_le_rpow_of_exponent_le hx (by dsimp only [e]; linarith)
  have he : 0 ≤ x^e := Real.rpow_nonneg (by linarith) _
  have h256 := le_max_left (256:ℝ) (max A (16*C))
  have hA' := (le_max_left A (16*C)).trans (le_max_right 256 _)
  have hC' := (le_max_right A (16*C)).trans (le_max_right 256 _)
  change (max 256 (max A (16*C)))*x^e < n at hn
  refine ⟨lt_of_le_of_lt (mul_le_mul_of_nonneg_right hA' he) hn,?_,?_⟩
  · exact_mod_cast (show 256*((s:ℝ)+1) ≤ n from
      (mul_le_mul_of_nonneg_left hxle (by norm_num : (0:ℝ) ≤ 256)).trans <|
        (mul_le_mul_of_nonneg_right h256 he).trans hn.le)
  · change 16*(C*x^_) ≤ n
    rw [←mul_assoc]
    exact (mul_le_mul_of_nonneg_left hdeg (by positivity : 0≤16*C)).trans <|
      (mul_le_mul_of_nonneg_right hC' he).trans hn.le
omit [MetricSpace X] in
private theorem collect {P : Finset X} {T : (p:X) → Finset X → Prop} {C : ℝ} (_hC : 0 ≤ C)
    (h : ∀ p ∈ P, ∃ Z : Finset X, (Z.card:ℝ) ≤ 2*C ∧ T p Z) :
    ∃ bad : X → Finset X, (∀ p ∈ P, ((bad p).card:ℝ) ≤ 2*C) ∧ ∀ p ∈ P, T p (bad p) := by
  choose z hc hz using fun p:P => h p p.2
  let b (x:X) : Finset X := if hx : x∈P then z ⟨x,hx⟩ else ∅
  exact ⟨b,fun p hp => by simpa only [b,dif_pos hp] using hc ⟨p,hp⟩,
    fun p hp => by simpa only [b,dif_pos hp] using hz ⟨p,hp⟩⟩
theorem euclidean {d : ℕ} (hd : 4 ≤ d)
    (ih : ∀ j : ℕ, 2 ≤ j → j < d → DimensionCap.Euclidean j ∧ DimensionCap.Spherical j)
    {ε : ℝ} (hε : 0 < ε) : ∃ K B : ℝ, 1 ≤ K ∧ 1 ≤ B ∧
    ∀ P : Finset (ℝ^d), K*((distinctDistances P:ℝ)+1)^((d:ℝ)/2+ε) < P.card →
      ∃ S ⊆ P.offDiag, P.card^2 ≤ 4*S.card ∧
      (∀ p u, fiber P S p (fun x => unitVec (x-p)) u ≤ cutoff) ∧
      ∀ p ∈ P, Nonempty (Ready P S p (· - p) (B*((distinctDistances P:ℝ)+1)^((1:ℝ)+ε))) := by
  obtain ⟨A,hA,budget⟩ := ShellCapAdapter.exists_budget hd (fun j hj hjd => (ih j hj hjd).2) hε
  obtain ⟨C,hC,cap3⟩ := ChartFlats.euclidean (E:=ℝ^d) (ih 3 (by decide) (by omega)).1 hε
  obtain ⟨B,hB,cap2⟩ := ChartFlats.euclidean (E:=ℝ^d) (ih 2 (by decide) (by omega)).1 hε
  obtain ⟨K,hK,hth⟩ := thresholds hd hε hA hC
  refine ⟨K,B,hK,hB,?_⟩
  intro P hn
  obtain ⟨hnA,hn256,hn16⟩ := hth _ _ hn
  let G := P
  let b := B*((distinctDistances P:ℝ)+1)^((1:ℝ)+ε)
  let c := C*((distinctDistances P:ℝ)+1)^((3:ℝ)/2+ε)
  have hc : 0≤c := by positivity
  have hw : ShellChart.Budget (finrank ℝ (ℝ^d)) P.card (distinctDistances P) := by
    simpa only [finrank_euclideanSpace,Fintype.card_fin] using budget _ _ hnA
  have hp (p) (hp : p∈P) := at_pin P (p:=p) (· - p) (ShellChart.exists_euclidean P hp).some hw hc
    (B:=b) (by simpa only [Nat.cast_ofNat,show (2:ℝ)/2=1 by norm_num,b] using cap2 P p hp)
    (by simpa only [Nat.cast_ofNat,c] using cap3 P p hp) (fun x _ hpx => sub_ne_zero.mpr hpx.symm)
  obtain ⟨bad,hbad,hready⟩ := collect hc hp
  let S := kept P G (RichLinePrune.discarded P cutoff) bad
  have hS : S ⊆ P.offDiag := kept_subset ..
  refine ⟨S,hS,affine_dense P G bad Subset.rfl (by dsimp only [G]; omega) le_rfl hn256 ?_,
    affine_fibers P G bad cutoff,fun p hp => hready p hp S hS (row_avoids P G _ bad p)⟩
  intro p hp
  have := hbad p hp
  exact_mod_cast (show ((bad p).card:ℝ)*8 ≤ P.card by change 16*c ≤ P.card at hn16; linarith)
theorem spherical {d : ℕ} (hd : 4 ≤ d)
    (ih : ∀ j : ℕ, 2 ≤ j → j < d → DimensionCap.Spherical j) {ε : ℝ} (hε : 0 < ε) :
    ∃ K B : ℝ, 1 ≤ K ∧ 1 ≤ B ∧
    ∀ P : Finset (ℝ^(d+1)), (∀ x ∈ P, ‖x‖=1) → (∀ x ∈ P, -x ∉ P) →
      K*((distinctDistances P:ℝ)+1)^((d:ℝ)/2+ε) < P.card →
      ∃ S ⊆ P.offDiag, P.card^2 ≤ 4*S.card ∧
      (∀ p u, fiber P S p (tangentDir p) u ≤ cutoff) ∧
      ∀ p ∈ P, Nonempty (Ready P S p ((ℝ ∙ p)ᗮ.orthogonalProjectionOnto)
        (B*((distinctDistances P:ℝ)+1)^((1:ℝ)+ε))) := by
  obtain ⟨A,hA,budget⟩ := ShellCapAdapter.exists_budget hd ih hε
  obtain ⟨C,hC,cap3⟩ := ChartFlats.spherical (E:=ℝ^(d+1)) (ih 3 (by decide) (by omega)) hε
  obtain ⟨B,hB,cap2⟩ := ChartFlats.spherical (E:=ℝ^(d+1)) (ih 2 (by decide) (by omega)) hε
  obtain ⟨K,hK,hth⟩ := thresholds hd hε hA hC
  refine ⟨K,B,hK,hB,?_⟩
  intro P hu ha hn
  obtain ⟨hnA,hn256,hn16⟩ := hth _ _ hn
  let b := B*((distinctDistances P:ℝ)+1)^((1:ℝ)+ε)
  let c := C*((distinctDistances P:ℝ)+1)^((3:ℝ)/2+ε)
  have hc : 0 ≤ c := by positivity
  have sep := ProjectivePrune.separated_of_unit_noAntipodes P hu ha
  have hreg (p) (hp : p∈P) (x) (hx : x∈P) (hpx : p≠x) :
      (ℝ ∙ p)ᗮ.orthogonalProjectionOnto x ≠ 0 := by
    intro he
    have hh := Submodule.orthogonalProjectionOnto_eq_zero_iff.mp he
    rw [Submodule.orthogonal_orthogonal, Submodule.mem_span_singleton] at hh
    obtain ⟨r,hr⟩ := hh
    exact hpx (sep p hp x hx r hr)
  have hw (p) (hp : p∈P) : ShellChart.Budget (finrank ℝ (ℝ ∙ p)ᗮ) P.card (distinctDistances P) := by
    rw [ChartFlats.tangent_finrank (d:=d) (hu p hp) (by simp [finrank_euclideanSpace])]
    exact budget _ _ hnA
  have hp (p) (hp : p∈P) := at_pin P (p:=p) ((ℝ ∙ p)ᗮ.orthogonalProjectionOnto)
    (ShellChart.exists_spherical P hp hu).some (hw _ hp) hc
    (B:=b) (by simpa only [Nat.cast_ofNat,show (2:ℝ)/2=1 by norm_num,b] using cap2 P hu p hp)
    (by simpa only [Nat.cast_ofNat,c] using cap3 P hu p hp) (hreg p hp)
  obtain ⟨bad,hbad,hready⟩ := collect hc hp
  let S := kept P P (ProjectivePrune.prDiscarded P cutoff) bad
  have hS : S ⊆ P.offDiag := kept_subset ..
  refine ⟨S,hS,spherical_dense P P hu ha bad Subset.rfl (by omega) le_rfl hn256 ?_,
    spherical_fibers P P bad cutoff,fun p hp => hready p hp S hS (row_avoids P P _ bad p)⟩
  intro p hp
  have := hbad p hp
  exact_mod_cast (show ((bad p).card:ℝ)*8 ≤ P.card by change 16*c ≤ P.card at hn16; linarith)
end
end Erdos1083.PreparedRows
end File_PreparedRows

section File_HyperplaneInterp
/-  # Greedy interpolation on finite point sets with dense linear sections -/
namespace Erdos1083.HyperplaneInterp
open MvPolynomial Finset
open scoped Finset
variable {k σ ι : Type*} [Field k]
def AllValues (z : ι → σ → k) (S : Finset ι) (D : ℕ) : Prop :=
  ∀ a : ι → k, ∃ f : MvPolynomial σ k, f.totalDegree ≤ D ∧ ∀ i ∈ S, eval (z i) f = a i
private theorem onepoint (a b : σ → k) : ∃ f : MvPolynomial σ k,
    f.totalDegree ≤ 1 ∧ eval a f = 1 ∧ (a ≠ b → eval b f = 0) := by
  by_cases h : a = b
  · exact ⟨1,by simp,by simp,fun hh => (hh h).elim⟩
  obtain ⟨j,hj⟩ := Function.ne_iff.mp h
  refine ⟨C (a j-b j)⁻¹ * (X j-C (b j)),?_ ,?_,?_⟩
  · refine (totalDegree_mul ..).trans ?_
    simpa only [totalDegree_C, zero_add, totalDegree_X] using totalDegree_sub_C_le (X (R:=k) j) (b j)
  · simp [sub_ne_zero.mpr hj]
  · simp
theorem by_card (z : ι → σ → k) (S : Finset ι) (hinj : Set.InjOn z S) : AllValues z S #S := by
  classical
  choose f deg one sep using fun i j => onepoint (z i) (z j)
  let g (i : ι) := ∏ j ∈ S.erase i, f i j
  have hdeg (i) : (g i).totalDegree ≤ #S := calc
    _ ≤ ∑ j ∈ S.erase i, (f i j).totalDegree := totalDegree_finsetProd ..
    _ ≤ ∑ _j ∈ S.erase i, 1 := sum_le_sum (fun j _ => deg i j)
    _ ≤ _ := by simpa using card_le_card (erase_subset i S)
  have hone (i) : eval (z i) (g i) = 1 := by simp [g,one]
  have hzero (i) (hi : i ∈ S) (j) (hj : j ∈ S) (hij : i ≠ j) : eval (z j) (g i) = 0 := by
    simp only [g, eval_prod]
    exact prod_eq_zero (mem_erase.mpr ⟨hij.symm,hj⟩) (sep i j (fun he => hij (hinj hi hj he)))
  intro a
  refine ⟨∑ i ∈ S, C (a i)*g i, totalDegree_finsetSum_le (fun i _ => ?_),?_⟩
  · exact (totalDegree_mul ..).trans (by simpa using hdeg i)
  · intro x hx
    rw [map_sum,sum_eq_single x]
    · simp [hone]
    · intro y hy hne
      simp [hzero y hy x hx hne]
    · simp [hx]
noncomputable def budget (B n : ℕ) : ℕ := if n=0 then 0 else ⌊(B:ℝ)*Real.log (n:ℝ)⌋₊ + 1
theorem budget_mono (B : ℕ) : Monotone (budget B) := by
  intro a b hab
  by_cases ha : a=0
  · simp [ha,budget]
  have hb : b≠0 := by omega
  simp only [budget,if_neg ha,if_neg hb,Nat.add_le_add_iff_right]
  apply Nat.floor_mono
  exact mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero ha)
    (by exact_mod_cast hab)) (by positivity)
theorem budget_drop {B m h c : ℕ} (hm : 0 < m) (he : c + h = m) (hh : m ≤ B*h) :
    budget B c + 1 ≤ budget B m := by
  by_cases hc : c=0
  · simp [budget,hc,hm.ne']
  have hp : 0<(c:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hc
  have hmp : 0<(m:ℝ) := by exact_mod_cast hm
  have hr := Real.log_le_sub_one_of_pos (div_pos hp hmp)
  rw [Real.log_div hp.ne' hmp.ne'] at hr
  have he' : (c:ℝ)+h=m := by exact_mod_cast he
  have hh' : (m:ℝ)≤B*h := by exact_mod_cast hh
  have hq : (B:ℝ)*((c:ℝ)/(m:ℝ)-1) ≤ -1 := by
    field_simp [hmp]
    nlinarith [congrArg ((B:ℝ)* ·) he']
  have H : (B:ℝ)*Real.log (c:ℝ)+1 ≤ (B:ℝ)*Real.log (m:ℝ) :=
    by linarith [mul_le_mul_of_nonneg_left hr (show (0:ℝ)≤B by positivity)]
  have hg := Nat.floor_mono H
  rw [Nat.floor_add_one (mul_nonneg (by positivity) (Real.log_natCast_nonneg c))] at hg
  simpa only [budget,if_neg hc,if_neg hm.ne',Nat.add_le_add_iff_right] using hg
open scoped Classical in
theorem of_dense_sections (U : Finset ι) (z : ι → σ → k) (hinj : Set.InjOn z U)
    (height : Finset ι → ℕ) (hmono : Monotone height) (B M : ℕ)
    (hc : ∀ S ⊆ U, M < #S → ∃ ℓ : MvPolynomial σ k, ℓ.totalDegree ≤ 1 ∧
      #S ≤ B * #{i ∈ S | eval (z i) ℓ = 0} ∧
      height (S.filter fun i => eval (z i) ℓ = 0) < height S) :
    AllValues z U (M + (height U+1)*budget B #U) := by
  classical
  let L := budget B #U
  let cost (S : Finset ι) := M + height S*L + budget B #S
  have steps (S : Finset ι) (hS : S ⊆ U) : AllValues z S (cost S) := by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      by_cases hsmall : #S≤M
      · intro a
        obtain ⟨f,hf,hv⟩ := by_card z S (hinj.mono hS) a
        exact ⟨f,hf.trans (by dsimp [cost]; omega),hv⟩
      obtain ⟨f,hf,hfrac,hheight⟩ := hc S hS (by omega)
      let T := S.filter fun i => eval (z i) f = 0
      let C := S.filter fun i => eval (z i) f ≠ 0
      have ht : T ⊂ S := (show T ⊆ S from filter_subset ..).lt_of_ne (fun hh => hheight.ne (congrArg height hh))
      have he : #T + #C = #S := card_filter_add_card_filter_not ..
      have hsm : 0<#S := by omega
      have hpos : 0 < #T := by
        change #S ≤ B * #T at hfrac
        by_contra! hn
        exact (Nat.not_le_of_lt hsm) (hfrac.trans_eq (by rw [Nat.eq_zero_of_le_zero hn,Nat.mul_zero]))
      have st : C ⊂ S := filter_ssubset.mpr (by
        obtain ⟨i,hi⟩ := card_pos.mp hpos
        exact ⟨i,(mem_filter.mp hi).1,not_not.mpr (mem_filter.mp hi).2⟩)
      have bt : budget B #T ≤ L := budget_mono B (card_le_card (ht.le.trans hS))
      have bC : budget B #C + 1 ≤ budget B #S := budget_drop (B := B) (h := #T) hsm (by omega) hfrac
      have tc : cost T ≤ cost S := by
        have hw := Nat.mul_le_mul_right L (show height T+1 ≤ height S from hheight)
        dsimp only [cost]
        nlinarith
      have cc : 1 + cost C ≤ cost S := by
        have hw := Nat.mul_le_mul_right L (hmono st.le)
        dsimp only [cost]
        omega
      intro a
      obtain ⟨g,hg,hgval⟩ := ih T ht (ht.le.trans hS) a
      obtain ⟨w,hw,hwval⟩ := ih C st (st.le.trans hS) (fun i => (a i-eval (z i) g)/eval (z i) f)
      refine ⟨g+f*w,(totalDegree_add ..).trans (max_le (hg.trans tc)
        ((totalDegree_mul ..).trans ((Nat.add_le_add hf hw).trans cc))),?_⟩
      intro i hi
      by_cases hfi : eval (z i) f = 0
      · rw [map_add,map_mul,hfi,zero_mul,add_zero,hgval _ (mem_filter.mpr ⟨hi,hfi⟩)]
      · rw [map_add,map_mul,hwval _ (mem_filter.mpr ⟨hi,hfi⟩)]
        field_simp
        ring
  simpa [cost,L,Nat.add_mul,add_assoc] using steps U (by rfl)
end Erdos1083.HyperplaneInterp
end File_HyperplaneInterp

section File_AngularSelectors
/-  # Interpolation on high-dimensional rich-shell directions -/
namespace Erdos1083.AngularSelectors
open Finset Module MvPolynomial
open scoped Finset RealInnerProductSpace
variable {X E σ : Type*} [MetricSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [Fintype σ]
noncomputable def equation (b : OrthonormalBasis σ ℝ E) (w : E) : MvPolynomial σ ℝ :=
  ∑ i, MvPolynomial.X i * C ⟪b i,w⟫
theorem eval_equation (b : OrthonormalBasis σ ℝ E) (w x : E) :
    eval (b.repr x).ofLp (equation b w) = ⟪x,w⟫ := by
  simp only [equation,map_sum,map_mul,eval_X,eval_C,b.repr_apply_apply]
  calc
    _ = ∑ i, ⟪x,b i⟫ * ⟪b i,w⟫ := sum_congr rfl (fun i _ => by rw [real_inner_comm (b i) x])
    _ = _ := b.sum_inner_mul_inner x w
theorem totalDegree_equation (b : OrthonormalBasis σ ℝ E) (w : E) :
    (equation b w).totalDegree ≤ 1 := by
  apply totalDegree_finsetSum_le
  intro i _
  exact (totalDegree_mul ..).trans (by simp)
theorem exists_heavy_bisector {P S R : Finset X} {v : X → E} (D : ShellChart.Data P v)
    (hS : S ⊆ P) (hR : R ⊆ D.Y) {s : ℕ} (hs : distinctDistances P ≤ s)
    (hsize : 2*(s+1) ≤ #R) :
    ∃ y ∈ R, ∃ z ∈ R, y≠z ∧ #S ≤ 2*(s+1)*#{x ∈ S | ⟪v x, v y-v z⟫=0} := by
  classical
  let A := insert 0 (distanceSet P)
  have hcard : #A ≤ s+1 := (card_insert_le ..).trans (Nat.add_le_add_right hs 1)
  have hpal (x) (hx : x ∈ S) (y) (hy : y ∈ R) : dist x y ∈ A := by
    by_cases he : x=y
    · simp [A,he]
    · exact mem_insert_of_mem (mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨hS hx,D.sub (hR hy),he⟩,rfl⟩)
  let count (yz : X×X) := #{x ∈ S | dist x yz.1 = dist x yz.2}
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp (show 1 < #R by omega)
  obtain ⟨⟨y,z⟩,hyz,hm⟩ := exists_max_image R.offDiag count ⟨(a,b),mem_offDiag.mpr ⟨ha,hb,hab⟩⟩
  obtain ⟨hy,hz,hne⟩ := mem_offDiag.mp hyz
  have hd := RichShell.card_le_of_bounded_agreements (T := S) (s := R) ⟨a,ha⟩
    (by omega : 2*#A ≤ #R) hpal (fun r hr t ht ne => hm (r,t) (mem_offDiag.mpr ⟨hr,ht,ne⟩))
  have heq : S.filter (fun x => dist x y = dist x z) = S.filter (fun x => ⟪v x,v y-v z⟫=0) := by
    ext x
    simp only [mem_filter]
    exact and_congr_right (fun hx => D.test x (hS hx) y (hR hy) z (hR hz))
  refine ⟨y,hy,z,hz,hne,hd.trans ?_⟩
  dsimp only [count]
  rw [heq]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hcard)
end Erdos1083.AngularSelectors
end File_AngularSelectors

section File_AngularRow
/-  # Interpolating a prescribed row of retained segments -/
namespace Erdos1083.AngularRow
open AngularSelectors Finset Module MvPolynomial
open scoped Finset RealInnerProductSpace
variable {X E σ : Type*} [MetricSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [Fintype σ]
open scoped Classical in
theorem of_representatives {P G : Finset X} {v : X → E} (D : ShellChart.Data P v)
    (hGP : G ⊆ P) {s : ℕ} (hs : distinctDistances P ≤ s) {B : ℝ}
    (hsmall : ∀ U : Submodule ℝ E, finrank ℝ U ≤ 2 → (#{x ∈ G | v x ∈ U}:ℝ) ≤ B)
    (hlarge : ∀ U : Submodule ℝ E, 3 ≤ finrank ℝ U → (∃ x ∈ G, v x ∈ U) →
      ∃ Y ⊆ D.Y, 2*(s+1) ≤ #Y ∧ ∀ y ∈ Y, ∀ z ∈ Y, y≠z → v y-v z ∉ Uᗮ)
    (u : X → E) (hu : ∀ x ∈ G, ∃ t : ℝ, t≠0 ∧ u x = t • v x) (b : OrthonormalBasis σ ℝ E) :
    HyperplaneInterp.AllValues (fun w => (b.repr w).ofLp) (G.image u)
      (⌊B⌋₊+(finrank ℝ E+1)*HyperplaneInterp.budget (2*(s+1)) #P) := by
  classical
  obtain ⟨Q,hQ,hi,himg⟩ := exists_subset_injOn_image_eq_of_surjOn (G : Set X) (G.image u) (f := u)
    (by rw [coe_image]; exact Set.surjOn_image ..)
  let U (S : Finset X) := Submodule.span ℝ (u '' (S : Set X))
  let z (i : X) := (b.repr (u i)).ofLp
  have hmono {S T : Finset X} (h : S ⊆ T) : U S ≤ U T := Submodule.span_mono (Set.image_mono h)
  have hinj : Set.InjOn z Q := by
    intro x hx y hy he
    exact hi hx hy (b.repr.injective (WithLp.ofLp_injective _ he))
  have hsec (S : Finset X) (hS : S ⊆ Q) (hn : ⌊B⌋₊ < #S) :
      ∃ ℓ : MvPolynomial σ ℝ, ℓ.totalDegree ≤ 1 ∧ #S ≤ 2*(s+1)*#{i ∈ S | eval (z i) ℓ = 0} ∧
        finrank ℝ (U (S.filter fun i => eval (z i) ℓ = 0)) < finrank ℝ (U S) := by
    have sites {x : X} (hx : x∈S) : v x ∈ U S := by
      obtain ⟨t,ht,he⟩ := hu x (hQ (hS hx))
      have hz : u x ∈ U S := Submodule.subset_span (Set.mem_image_of_mem u hx)
      rwa [he,Submodule.smul_mem_iff _ ht] at hz
    have h₃ : 3 ≤ finrank ℝ (U S) := by
      by_contra! hh
      apply hn.not_ge
      exact (card_le_card (fun x (hx : x∈S) => mem_filter.mpr ⟨hQ (hS hx),sites hx⟩)).trans
        (Nat.le_floor (hsmall (U S) (by omega)))
    obtain ⟨i,hi⟩ := card_pos.mp (show 0<#S by omega)
    obtain ⟨R,hRY,hsize,htests⟩ := hlarge (U S) h₃ ⟨i,hQ (hS hi),sites hi⟩
    obtain ⟨y,hy,z',hz,hne,hm⟩ := exists_heavy_bisector D (fun x hx => hGP (hQ (hS hx))) hRY hs hsize
    let w := v y-v z'
    let f := equation b w
    let T := S.filter (fun i => eval (z i) f = 0)
    have hmass : #{x ∈ S | ⟪v x, w⟫=0} ≤ #T := by
      apply card_le_card
      intro i hi
      obtain ⟨his,hzv⟩ := mem_filter.mp hi
      refine mem_filter.mpr ⟨his,?_⟩
      obtain ⟨c,_,hc⟩ := hu i (hQ (hS his))
      change eval (b.repr (u i)).ofLp (equation b w) = 0
      rw [eval_equation,hc,real_inner_smul_left,hzv,mul_zero]
    have hL : U T ≤ (ℝ ∙ w)ᗮ := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨x,hx,rfl⟩
      change u x ∈ (ℝ ∙ w)ᗮ
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
      exact (eval_equation b w (u x)).symm.trans (mem_filter.mp hx).2
    have hnot : ¬ U S ≤ (ℝ ∙ w)ᗮ := by
      intro hc
      apply htests y hy z' hz hne
      exact (Submodule.mem_orthogonal ..).mpr (fun i hi => Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hc hi))
    refine ⟨f,totalDegree_equation ..,hm.trans (Nat.mul_le_mul_left _ hmass),?_⟩
    exact Submodule.finrank_lt_finrank_of_lt <| (hmono (filter_subset ..)).lt_of_ne
      (fun he => hnot (he ▸ hL))
  have hfull := HyperplaneInterp.of_dense_sections Q z hinj (fun S => finrank ℝ (U S))
    (fun _ _ h => Submodule.finrank_mono (hmono h)) (2*(s+1)) ⌊B⌋₊ hsec
  intro a
  obtain ⟨f,hdeg,hf⟩ := hfull (fun i => a (u i))
  refine ⟨f,hdeg.trans (Nat.add_le_add_left (Nat.mul_le_mul
    (Nat.add_le_add_right (U Q).finrank_le 1)
    ((HyperplaneInterp.budget_mono _) (card_le_card (fun x (hx : x∈Q) => hGP (hQ hx))))) _),?_⟩
  intro w hw
  rw [← himg] at hw
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
  exact hf x hx
end Erdos1083.AngularRow
end File_AngularRow

section File_PinDimension
/-  # Pinned interpolation from lower-dimensional distance bounds -/
namespace Erdos1083.PinDimension
open Finset Module
open scoped Finset EuclideanGeometry RealInnerProductSpace
variable {X E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
open scoped Classical in
def FlatCap (P : Finset X) (v : X → E) (k : ℕ) (A : ℝ) : Prop :=
  ∀ W : Submodule ℝ E, finrank ℝ W ≤ k → (#{x ∈ P | v x ∈ W} : ℝ) ≤ A
noncomputable abbrev tangentProjection (p : E) : E → (ℝ ∙ p)ᗮ := (ℝ ∙ p)ᗮ.orthogonalProjectionOnto
theorem coe_tangent_projection {p : E} (hp : ‖p‖ = 1) (x : E) :
    ((ℝ ∙ p)ᗮ.orthogonalProjectionOnto x : E) = x - ⟪p,x⟫ • p := by
  change (ℝ ∙ p)ᗮ.starProjection x = _
  rw [Submodule.starProjection_orthogonal_val, Submodule.starProjection_unit_singleton ℝ hp]
end Erdos1083.PinDimension
end File_PinDimension

section File_PinScope
/-  # Pin scale under a putative power-saving distance palette -/
namespace Erdos1083.PinScope
open Filter Finset HyperplaneInterp PinDimension
open scoped Finset EuclideanGeometry
private theorem absorb (c : ℝ) {p q : ℝ} (hpq : p < q) :
    ∀ᶠ n : ℕ in atTop, c*(n:ℝ)^p < (n:ℝ)^q := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(q-p)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hpq)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_gt_atTop c,eventually_ge_atTop (1:ℕ)] with n hs hn
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hn
  calc
    _ < (n:ℝ)^(q-p) * n^p := mul_lt_mul_of_pos_right hs (Real.rpow_pos_of_pos hn0 _)
    _ = _ := by rw [← Real.rpow_add hn0,sub_add_cancel]
theorem eventual_bounds {d : ℕ} (hd : 4 ≤ d) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (K C : ℝ), 1 ≤ K → 1 ≤ C →
      ∀ᶠ n : ℕ in atTop, ∀ s : ℕ, (s:ℝ) < (n:ℝ)^((2:ℝ)/d-δ) →
      K*((s:ℝ)+1)^((d:ℝ)/2+ε) < n ∧ C*((s:ℝ)+1)^((3:ℝ)/2+ε) ≤ (n:ℝ)/100 ∧
      ⌈C*((s:ℝ)+1)^(1+ε)⌉₊+(d+1)*budget (2*(s+1)) n ≤ ⌊(n:ℝ)^((2:ℝ)/d)⌋₊ := by
  let a := (2:ℝ)/d
  let b₀ := max (a-δ) 0
  let b := (a+b₀)/2
  let ε := (a-b)/(2*(b+1))
  let t := b*ε
  have hd' : (4:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : 0 < (d:ℝ) := by linarith
  have ha : 0 < a := by dsimp only [a]; positivity
  have hba : b₀ < a := max_lt (by linarith) ha
  have hb₀ : 0 ≤ b₀ := le_max_right ..
  have hb : 0 < b := by dsimp only [b]; linarith
  have hbl : b₀ < b := by dsimp only [b]; linarith
  have hbu : b < a := by dsimp only [b]; linarith
  have he : 0 < ε := div_pos (sub_pos.mpr hbu) (by positivity)
  have hbe : 2*(b+1)*ε = a-b := by dsimp only [ε]; field_simp
  have ht : 0 < t := mul_pos hb he
  have hg : b*(1+ε) < a := by nlinarith
  have had : a*((d:ℝ)/2)=1 := by dsimp only [a]; field_simp
  have hgd : b*((d:ℝ)/2+ε) < 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hbu.le) (by linarith : 0 ≤ (d:ℝ)/2-1)]
  refine ⟨ε,he,?_⟩
  intro K C hK hC
  let H := C+1+((d:ℝ)+1)*(2/t+1)
  filter_upwards [absorb 2 hbl,absorb (K+100*C) hgd,absorb H hg,eventually_ge_atTop (1:ℕ)] with n hbdy hnBig hdeg hn
  intro s hs
  let q : ℝ := (s:ℝ)+1
  let V := (n:ℝ)^(b*(1+ε))
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hnp : 0 < (n:ℝ) := by linarith
  have hq : 1 ≤ q := by dsimp [q]; linarith [Nat.cast_nonneg (α:=ℝ) s]
  have hqa : q ≤ (n:ℝ)^b := by
    have hs' := hs.trans_le (Real.rpow_le_rpow_of_exponent_le hn1 (le_max_left (a-δ) 0))
    have := Real.one_le_rpow hn1 hb₀
    change (s:ℝ)<(n:ℝ)^b₀ at hs'
    dsimp only [q]
    linarith
  have pow_le (p : ℝ) (hp : 0≤p) : q^p ≤ (n:ℝ)^(b*p) :=
    (Real.rpow_le_rpow (by linarith) hqa hp).trans_eq (Real.rpow_mul hnp.le b p).symm
  rw [Real.rpow_one] at hnBig
  have hpB : 0 ≤ (n:ℝ)^(b*((d:ℝ)/2+ε)) := by positivity
  have hqD := pow_le ((d:ℝ)/2+ε) (by linarith)
  refine ⟨?_,?_,?_⟩
  · change K*q^_ < (n:ℝ)
    apply lt_of_le_of_lt ?_ hnBig
    exact (mul_le_mul_of_nonneg_left hqD (by linarith)).trans
      (mul_le_mul_of_nonneg_right (by linarith) hpB)
  · change C*q^_ ≤ (n:ℝ)/100
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<100)).mpr
    have hh := (Real.rpow_le_rpow_of_exponent_le hq (by linarith : (3:ℝ)/2+ε ≤ (d:ℝ)/2+ε)).trans hqD
    have := mul_le_mul_of_nonneg_left hh (by linarith : 0 ≤ 100*C)
    nlinarith [mul_nonneg (by linarith : 0 ≤ K) hpB]
  · apply Nat.le_floor
    have hprod : 2*q*Real.log (n:ℝ) ≤ 2/t*V := calc
      _ ≤ 2*(n:ℝ)^b*((n:ℝ)^t/t) := by gcongr; exact Real.log_natCast_le_rpow_div n ht
      _ = (2/t)*((n:ℝ)^b*(n:ℝ)^t) := by ring
      _ = _ := by rw [← Real.rpow_add hnp, show b + t = b*(1+ε) by dsimp only [t]; ring]
    have hV : 1 ≤ V := Real.one_le_rpow hn1 (by positivity)
    have hBu : (budget (2*(s+1)) n : ℝ) ≤ 2/t*V+1 := by
      rw [budget,if_neg (Nat.ne_of_gt (Nat.zero_lt_of_lt hn))]
      push_cast
      apply add_le_add_left
      apply (Nat.floor_le (by positivity : 0 ≤ (((2:ℝ)*(s+1))) * Real.log (n:ℝ))).trans
      exact hprod
    have hQ := Nat.ceil_lt_add_one (by positivity : 0 ≤ C*q^(1+ε))
    have hU : (⌈C*q^(1+ε)⌉₊:ℝ) ≤ (C+1)*V := by
      have := mul_le_mul_of_nonneg_left (pow_le (1+ε) (by linarith)) (show 0≤C by linarith)
      change C*q^(1+ε) ≤ C*V at this
      nlinarith
    push_cast
    change (⌈C*q^(1+ε)⌉₊:ℝ)+((d:ℝ)+1)*_ ≤ _
    have hB' : (budget (2*(s+1)) n:ℝ) ≤ (2/t+1)*V := by linarith
    exact (add_le_add hU (mul_le_mul_of_nonneg_left hB' (by positivity))).trans
      (by dsimp only [H,V] at hdeg ⊢; linarith)
end Erdos1083.PinScope
end File_PinScope

section File_PreparedDirectionTests
/-  # Complete direction tests on the rows of one dense physical edge set -/
namespace Erdos1083.PreparedDirectionTests
open Filter Finset Module PhysicalRows HyperplaneInterp
open scoped EuclideanGeometry RealInnerProductSpace
universe w
variable {X E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
structure Tests [DecidableEq E] (G : Finset X) (v : X → E) (D : ℕ) : Prop where
  regular : ∀ x ∈ G, v x ≠ 0
  allValues : ∀ u : X → E, (∀ x ∈ G, ∃ t : ℝ, t ≠ 0 ∧ u x = t • v x) →
    ∀ {σ : Type w} [Fintype σ] (b : OrthonormalBasis σ ℝ E),
      AllValues (fun z => (b.repr z).ofLp) (G.image u) D
theorem of_ready [de : DecidableEq E] [MetricSpace X] [FiniteDimensional ℝ E]
    {Q : Finset X} {S : Finset (X × X)} {p : X} {v : X → E} {B : ℝ} {D : ℕ}
    (R : PreparedRows.Ready Q S p v B)
    (hD : ⌊B⌋₊ + (finrank ℝ E + 1) * budget (2 * (distinctDistances Q + 1)) Q.card ≤ D) :
    Tests.{w} (row Q S p) v D := by
  have he : de = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim ..
  subst de
  classical
  refine ⟨R.regular, ?_⟩
  intro u hu σ _ b a
  obtain ⟨f, hf, hval⟩ := AngularRow.of_representatives R.shell (filter_subset ..)
    (s := distinctDistances Q) le_rfl R.small R.large u hu b a
  exact ⟨f, hf.trans hD, hval⟩
section Queries
variable [DecidableEq E] {G : Finset X} {v : X → E} {D : ℕ} {σ : Type w} [Fintype σ]
theorem Tests.unit (h : Tests.{w} G v D) (b : OrthonormalBasis σ ℝ E) :
    AllValues (fun z => (b.repr z).ofLp) (G.image fun x => unitVec (v x)) D :=
  h.allValues _ (fun x hx => ⟨_, inv_ne_zero (norm_ne_zero_iff.mpr (h.regular x hx)), rfl⟩) b
end Queries
theorem coe_unit_tangent {p : E} (hp : ‖p‖ = 1) (x : E) :
    (unitVec (PinDimension.tangentProjection p x) : E) = tangentDir p x := by
  change ‖((ℝ ∙ p)ᗮ.orthogonalProjectionOnto x : E)‖⁻¹ •
    ((ℝ ∙ p)ᗮ.orthogonalProjectionOnto x : E) = _
  rw [PinDimension.coe_tangent_projection hp]
  rfl
private theorem dense_bounds {d : ℕ} (hd : 4 ≤ d) {δ : ℝ} (hδ : 0 < δ) (A : ℝ) (hA : 1 ≤ A) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ K B : ℝ, 1 ≤ K → 1 ≤ B → ∀ᶠ n : ℕ in atTop, ∀ q s : ℕ,
      q ≤ n → (n : ℝ) ≤ A*q → (s : ℝ) < (n : ℝ)^((2 : ℝ)/d-δ) →
      K*((s : ℝ)+1)^((d : ℝ)/2+ε) < q ∧
      ⌊B*((s : ℝ)+1)^(1+ε)⌋₊ + (d+1)*budget (2*(s+1)) q ≤ ⌊(n : ℝ)^((2 : ℝ)/d)⌋₊ := by
  obtain ⟨ε, hε, bounds⟩ := PinScope.eventual_bounds hd hδ
  refine ⟨ε, hε, ?_⟩
  intro K B hK hB
  filter_upwards [bounds (A*K) B (one_le_mul_of_one_le_of_one_le hA hK) hB] with n hn
  intro q s hq hden hs
  obtain ⟨hgap, _, hdeg⟩ := hn s hs
  refine ⟨(mul_lt_mul_iff_of_pos_left (show 0 < A by linarith)).mp ?_, ?_⟩
  · exact (mul_assoc ..).symm.trans_lt (hgap.trans_le hden)
  · exact (Nat.add_le_add (Nat.floor_le_ceil _) (Nat.mul_le_mul_left _ (budget_mono _ hq))).trans hdeg
def EuclideanAt (d n : ℕ) (δ A : ℝ) : Prop :=
  ∀ Q : Finset (ℝ^d), Q.card ≤ n → (n : ℝ) ≤ A*Q.card →
    (distinctDistances Q : ℝ) < (n : ℝ)^((2 : ℝ)/d-δ) →
    ∃ S ⊆ Q.offDiag, Q.card^2 ≤ 4*S.card ∧
      (∀ p u, fiber Q S p (fun x => unitVec (x-p)) u ≤ 100000000) ∧
      ∀ p ∈ Q, Tests.{w} (row Q S p) (· - p) ⌊(n : ℝ)^((2 : ℝ)/d)⌋₊
def SphericalAt (d n : ℕ) (δ A : ℝ) : Prop :=
  ∀ Q : Finset (ℝ^(d+1)), (∀ x ∈ Q, ‖x‖ = 1) → (∀ x ∈ Q, -x ∉ Q) →
    Q.card ≤ n → (n : ℝ) ≤ A*Q.card → (distinctDistances Q : ℝ) < (n : ℝ)^((2 : ℝ)/d-δ) →
    ∃ S ⊆ Q.offDiag, Q.card^2 ≤ 4*S.card ∧
      (∀ p u, fiber Q S p (tangentDir p) u ≤ 100000000) ∧
      ∀ p ∈ Q, Tests.{w} (row Q S p) (PinDimension.tangentProjection p) ⌊(n : ℝ)^((2 : ℝ)/d)⌋₊
theorem euclidean {d : ℕ} (hd : 4 ≤ d)
    (ih : ∀ j, 2 ≤ j → j < d → DimensionCap.Euclidean j ∧ DimensionCap.Spherical j)
    {δ : ℝ} (hδ : 0 < δ) (A : ℝ) (hA : 1 ≤ A) : ∀ᶠ n in atTop, EuclideanAt.{w} d n δ A := by
  obtain ⟨ε, hε, bounds⟩ := dense_bounds hd hδ A hA
  obtain ⟨K, B, hK, hB, prepare⟩ := PreparedRows.euclidean hd ih hε
  filter_upwards [bounds K B hK hB] with n hn
  intro Q hq hden hs
  obtain ⟨hgap, hdeg⟩ := hn Q.card (distinctDistances Q) hq hden hs
  obtain ⟨S, hS, hm, hf, hr⟩ := prepare Q hgap
  refine ⟨S, hS, hm, hf, fun p hp => of_ready (hr p hp).some ?_⟩
  simpa only [finrank_euclideanSpace, Fintype.card_fin] using hdeg
theorem spherical {d : ℕ} (hd : 4 ≤ d)
    (ih : ∀ j, 2 ≤ j → j < d → DimensionCap.Spherical j)
    {δ : ℝ} (hδ : 0 < δ) (A : ℝ) (hA : 1 ≤ A) : ∀ᶠ n in atTop, SphericalAt.{w} d n δ A := by
  obtain ⟨ε, hε, bounds⟩ := dense_bounds hd hδ A hA
  obtain ⟨K, B, hK, hB, prepare⟩ := PreparedRows.spherical hd ih hε
  filter_upwards [bounds K B hK hB] with n hn
  intro Q hu ha hq hden hs
  obtain ⟨hgap, hdeg⟩ := hn Q.card (distinctDistances Q) hq hden hs
  obtain ⟨S, hS, hm, hf, hr⟩ := prepare Q hu ha hgap
  refine ⟨S, hS, hm, hf, fun p hp => of_ready (hr p hp).some ?_⟩
  rwa [ChartFlats.tangent_finrank (d := d) (hu p hp) (by simp [finrank_euclideanSpace])]
end Erdos1083.PreparedDirectionTests
end File_PreparedDirectionTests

