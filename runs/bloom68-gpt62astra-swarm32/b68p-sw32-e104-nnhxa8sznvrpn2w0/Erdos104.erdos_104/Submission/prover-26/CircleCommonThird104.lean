import Submission.CommonThird104
import Submission.CircleCollisions8

/-! # Shared-primary and center wires on actual circle collision records

The source Finset may be *any retained subfamily* of f468 true, ordered mark pairs. Actual
marks, density sampler and any prescribed class labels are unchanged. In particular the two
real mark centers need not agree or be different. Only the third primary agrees.
-/

noncomputable section
namespace Erdos104.ESCapture.CircleThird
open Erdos104.CircleCollisions8 Erdos104.ScalarProjection8 Erdos104.CollisionPairs8
open Finset Filter IntermediateField

variable {E : Type*}

/-- Index of the mark in the ordered collision pair: 0 unprimed, 1 primed. -/
def markAt (r : E × E) (t : Fin 2) : E := ![r.1,r.2] t

private theorem mark_mem {M : Marks E} {r : E × E} (hr : r ∈ M.collisions) (t : Fin 2) :
    markAt r t ∈ M.sites := by
  fin_cases t
  · exact (mem_hits.mp hr).1
  · exact (mem_hits.mp hr).2.1

private theorem third_eq {M : Marks E} {r : E × E} (hr : r ∈ M.collisions) (t : Fin 2) :
    M.p 2 (markAt r t) = M.p 2 r.1 := by
  fin_cases t
  · rfl
  · exact (mem_hits.mp hr).2.2.symm

/-- Find a role index and the matching record endpoint in f468's `(x,y,x',y')` order.
In f456 `s.1` instead determines `x,y` and `s.2` determines prime. -/
private def slotIndex (s : Slot) : Fin 4 := ![![0,2],![1,3]] s.1 s.2

/-- The actual scalar wire, including the cast into the field of complex samples. -/
def scalarAt (M : Marks E) (τ : ℝ) (r : E × E) (s : Slot) : ℂ :=
  M.scalar τ (Fin.castSucc s.1) (markAt r s.2)

private theorem scalarAt_four (M : Marks E) (τ : ℝ) (r : E × E) (s : Slot) :
    scalarAt M τ r s = (M.four τ r (slotIndex s) : ℂ) := by
  rcases s with ⟨i,t⟩; fin_cases i <;> fin_cases t <;> rfl

open scoped Classical in
private theorem siteFiber (M : Marks E) {n : ℕ} (hn : (M.sites.image (M.p 0)).card ≤ n) (v : Pt) :
    (M.sites.filter fun e => M.p 2 e = v).card ≤ 2*n := by
  apply le_trans _ (Nat.mul_le_mul_left 2 hn)
  apply card_le_mul_card_image_of_maps_to (f := M.p 0) (fun e he => mem_image_of_mem _ (mem_filter.mp he).1)
  intro a _
  apply (card_le_card ?_).trans (M.pair_cap 0 2 (by decide) a v)
  intro e he
  obtain ⟨he,ha⟩ := mem_filter.mp he
  obtain ⟨hs,hv⟩ := mem_filter.mp he
  exact mem_pairFiber.mpr ⟨hs,ha,hv⟩

open scoped Classical in
/-- Push an arbitrary exceptional set of *marks* back to retained collision pairs. A fixed
mark has at most `2n` true partners. Thus every `O(n)` bad set of marks is invisible on the
cubic collision sampler, without assuming that its marginal is uniform over marks. -/
theorem lift_bad_marks (M : Marks E) {n : ℕ} (hn : (M.sites.image (M.p 0)).card ≤ n)
    {s : Finset (E × E)} (hs : s ⊆ M.collisions) (t : Fin 2) (bad : Finset E) :
    (s.filter fun r => markAt r t ∈ bad).card ≤ 2*n*bad.card := by
  classical
  apply card_le_mul_card_image_of_maps_to (f := fun p => markAt p t) (fun _ h => (mem_filter.mp h).2)
  intro a _
  apply le_trans _ (siteFiber M hn (M.p 2 a))
  apply card_le_card_of_injOn (fun p => markAt p t.rev)
  · intro p hp
    obtain ⟨hp,ha⟩ := mem_filter.mp hp
    have hps := hs (mem_filter.mp hp).1
    exact mem_filter.mpr ⟨mark_mem hps _, (third_eq hps _).trans <|
      (third_eq hps t).symm.trans (congrArg (M.p 2) ha)⟩
  · intro p hp q hq heq
    have he := (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm
    fin_cases t
    · exact Prod.ext he heq
    · exact Prod.ext heq he

/-- Two encodings of primary roles, taken on the same true mark. -/
private def markPair {α : Type*} (M : Marks E) (f g : Pt → α) (a b : Fin 3) (e : E) : Fin 2 → α :=
  ![f (M.p a e),g (M.p b e)]

open scoped Classical in
private theorem pairZeros {α : Type*} [Field α] (M : Marks E) (f g : Pt → α) (a b : Fin 3)
    (hab : a ≠ b) {n d : ℕ} (hf : Set.InjOn f (M.sites.image (M.p a) : Set Pt))
    (hg : Set.InjOn g (M.sites.image (M.p b) : Set Pt)) (hn : ∀ j : Fin 3, (M.sites.image (M.p j)).card ≤ n)
    (P : MvPolynomial (Fin 2) α) (hd : P.totalDegree ≤ d) :
    (M.sites.filter fun e => P ≠ 0 ∧ MvPolynomial.eval (markPair M f g a b e) P = 0).card ≤ 4*d*n := by
  classical
  let alphabet := ((M.sites.image (M.p a)).image f) ∪ ((M.sites.image (M.p b)).image g)
  have hsize : alphabet.card ≤ 2*n := (card_union_le ..).trans <|
    (Nat.add_le_add (card_image_le.trans (hn a)) (card_image_le.trans (hn b))).trans_eq (two_mul n).symm
  have hm (e : E) (he : e ∈ M.sites) (j : Fin 2) : markPair M f g a b e j ∈ alphabet := by
    fin_cases j
    · exact mem_union_left _ (mem_image_of_mem f (mem_image_of_mem _ he))
    · exact mem_union_right _ (mem_image_of_mem g (mem_image_of_mem _ he))
  have hcap (u : Fin 2 → α) : (M.sites.filter fun e => markPair M f g a b e = u).card ≤ 2 := by
    have hh := (M.pair_cap a b hab).comp_of_injOn f g hf hg
    apply (card_le_card ?_).trans (hh (u 0) (u 1))
    intro e he
    obtain ⟨he,h⟩ := mem_filter.mp he
    exact mem_pairFiber.mpr ⟨he, congrFun h 0, congrFun h 1⟩
  apply (fiberZeros_le (d := 1) _ alphabet _ hm hcap P).trans
  rw [pow_one]
  calc
    _ ≤ d*(2*n)*2 := Nat.mul_le_mul_right 2 (Nat.mul_le_mul hd hsize)
    _ = _ := by ring

open scoped Classical in
/-- Each value of an injective encoding of the common third occurs at most `4n²` times
in a subfamily of genuine collision *pairs* (including the diagonal). Only the ordinary
geometric pair cap at roles `(0,2)` and the size of role 0 are used. -/
theorem third_fiber_le (M : Marks E) {n : ℕ} (hn : (M.sites.image (M.p 0)).card ≤ n)
    {s : Finset (E × E)} (hs : s ⊆ M.collisions) {α : Type*} (f : Pt → α)
    (hf : Set.InjOn f (M.sites.image (M.p 2) : Set Pt)) (a : α) :
    (s.filter fun r => f (M.p 2 r.1) = a).card ≤ 4*n^2 := by
  classical
  let bad := s.filter fun r => f (M.p 2 r.1) = a
  change bad.card ≤ _
  obtain h | ⟨r,hr⟩ := bad.eq_empty_or_nonempty
  · simp [h]
  let v := M.p 2 r.1
  let T := M.sites.filter fun e => M.p 2 e = v
  have hsub : bad ⊆ T ×ˢ T := by
    intro p hp
    obtain ⟨h1,h2,hc⟩ := mem_hits.mp (hs (mem_filter.mp hp).1)
    have er : r.1 ∈ M.sites := (mem_hits.mp (hs (mem_filter.mp hr).1)).1
    have he : M.p 2 p.1 = v := hf (mem_image_of_mem _ h1) (mem_image_of_mem _ er)
      ((mem_filter.mp hp).2.trans (mem_filter.mp hr).2.symm)
    exact mem_product.mpr ⟨mem_filter.mpr ⟨h1,he⟩,mem_filter.mpr ⟨h2,hc.symm.trans he⟩⟩
  have ht : T.card ≤ 2*n := siteFiber M hn v
  calc
    bad.card ≤ (T ×ˢ T).card := card_le_card hsub
    _ = T.card * T.card := card_product ..
    _ ≤ (2*n)*(2*n) := Nat.mul_le_mul ht ht
    _ = 4*n^2 := by ring

open scoped Classical in
/-- Fixing either marked center (or any injective encoding of it) fixes that entire mark;
its partners belong to one third-primary fiber. No bound on the number of centers is used. -/
theorem center_fiber_le (M : Marks E) {n : ℕ} (hn : (M.sites.image (M.p 0)).card ≤ n)
    {s : Finset (E × E)} (hs : s ⊆ M.collisions) {α : Type*} (f : Pt → α)
    (hf : Set.InjOn f (M.sites.image M.center : Set Pt)) (t : Fin 2) (a : α) :
    (s.filter fun r => f (M.center (markAt r t)) = a).card ≤ 2*n := by
  classical
  let bad := s.filter fun r => f (M.center (markAt r t)) = a
  change bad.card ≤ _
  obtain h | ⟨r,hr⟩ := bad.eq_empty_or_nonempty
  · simp [h]
  let T := M.sites.filter fun e => M.p 2 e = M.p 2 r.1
  have hmark (p : E × E) (hp : p ∈ bad) : markAt p t = markAt r t := by
    have h1 := mark_mem (hs (mem_filter.mp hp).1) t
    have h2 := mark_mem (hs (mem_filter.mp hr).1) t
    exact M.center_inj h1 h2 (hf (mem_image_of_mem _ h1) (mem_image_of_mem _ h2)
      ((mem_filter.mp hp).2.trans (mem_filter.mp hr).2.symm))
  apply le_trans _ (siteFiber M hn (M.p 2 r.1))
  apply card_le_card_of_injOn (fun p => markAt p t.rev)
  · intro p hp
    have hp' := hs (mem_filter.mp hp).1
    exact mem_filter.mpr ⟨mark_mem hp' _, (third_eq hp' _).trans <| (third_eq hp' t).symm.trans <|
      (congrArg (M.p 2) (hmark p hp)).trans (third_eq (hs (mem_filter.mp hr).1) t)⟩
  · intro p hp q hq heq
    have he := (hmark p hp).trans (hmark q hq).symm
    fin_cases t
    · exact Prod.ext he heq
    · exact Prod.ext heq he

section Samples
variable {I : Type*} {W : I → Type*} {U : Ultrafilter I} {N : I → ℕ}
  (M : (i : I) → Marks (W i)) (s : (i : I) → Finset (W i × W i))

/-- The raw common role-2 point, reported from the first record. -/
abbrev thirdPoint (r : Σ i, ↥(s i)) : Pt := (M r.1).p 2 r.2.val.1

/-- Arbitrary f456 class labels over the same retained true mark pairs. -/
def array (τ : I → ℝ) {L : I → Type*} (lab : (i : I) → ↥(s i) → L i) :
    CollisionArray I ℂ (fun i => ↥(s i)) L where
  coord i r := scalarAt (M i) (τ i) r.val
  label := lab

private theorem omitted (e : Fin 3 ↪ Slot) :
    ∃ i : Fin 4, ∀ a : Fin 3, ∃ b : Fin 3, slotIndex (e b) = i.succAbove a := by
  classical
  let g : Fin 3 → Fin 4 := slotIndex ∘ e
  let T := univ.image g
  have hg : Function.Injective g := (show Function.Injective slotIndex by decide).comp e.injective
  have hc : T.card = 3 := by simp [T, card_image_of_injective _ hg]
  obtain ⟨i, hi⟩ : ∃ i : Fin 4, Tᶜ = {i} := card_eq_one.mp (by simp [card_compl,hc])
  refine ⟨i, fun a => ?_⟩
  have hs : i.succAbove a ∉ Tᶜ := by rw [hi, mem_singleton]; exact Fin.succAbove_ne _ _
  have hm : i.succAbove a ∈ T := by simpa using hs
  simpa only [T, g, Function.comp_apply, mem_image, mem_univ, true_and] using hm

open scoped Classical in
/-- Convert the f468 omitted-index cap on real scalars to the f456 ordered triple cap on the
actual complex scalar coordinates, for arbitrary subfamilies and arbitrary class labels. -/
theorem tripleBounds (τ : I → ℝ) {L : I → Type*} (lab : (i : I) → ↥(s i) → L i) (i : I) {n : ℕ}
    (hs : s i ⊆ (M i).collisions) (ht : Set.InjOn (ell (τ i)) (↑(M i).pool))
    (hn : ∀ j : Fin 3, ((M i).sites.image ((M i).p j)).card ≤ n) :
    (array M s τ lab).TripleBounds i n 4 := by
  classical
  constructor
  · intro j
    let P := (M i).sites.image ((M i).p j.1.castSucc)
    let f (p : Pt) := (ell (τ i) p : ℂ)
    apply (card_le_card (t := P.image f) ?_).trans <| card_image_le.trans <| hn _
    intro v hv
    obtain ⟨r,_,rfl⟩ := mem_image.mp hv
    exact mem_image_of_mem f (mem_image_of_mem _ (mark_mem (hs r.property) j.2))
  · intro e v
    obtain ⟨j,hj⟩ := omitted e
    choose g hg using hj
    let val (a : Fin 3) := (v (g a)).re
    apply le_trans _ ((M i).three_fiber ht j val)
    apply card_le_card_of_injOn (fun r : ↥(s i) => r.val) _ Subtype.val_injective.injOn
    intro r hr
    refine mem_filter.mpr ⟨hs r.property, ?_⟩
    funext a
    have h := congrFun (mem_filter.mp hr).2 (g a)
    change scalarAt (M i) (τ i) r.val (e (g a)) = v (g a) at h
    rw [scalarAt_four, hg a] at h
    exact (Complex.ofReal_re _).symm.trans (congrArg Complex.re h)

variable (S : Sampler U N (fun i => ↥(s i)))

/-- At the chosen actual sample the role-2 point reported from either record is identical,
even when the given arrays are only eventually genuine. This applies to stage-dependent
encodings, including the rational projections produced independently at each stage. -/
theorem wire_third_eq {α : Type*} [Field α] (hs : ∀ᶠ i in U, s i ⊆ (M i).collisions)
    (f : I → Pt → α) (t : Fin 2) :
    S.wire (fun r => f r.1 ((M r.1).p 2 (markAt r.2.val t))) =
      S.wire (fun r => f r.1 (thirdPoint M s r)) := by
  apply Germ.coe_eq.mpr
  filter_upwards [S.toStage.eventually hs] with r hr
  exact congrArg _ (third_eq (hr r.2.property) t)

open scoped Classical in
/-- An injective encoding of the common third point is transcendental at *this* sampler. -/
theorem third_transcendental {α : Type*} [Field α] (hg : Tendsto N U atTop)
    (hs : ∀ᶠ i in U, s i ⊆ (M i).collisions)
    (hn : ∀ᶠ i in U, ((M i).sites.image ((M i).p 0)).card ≤ N i) (f : I → Pt → α)
    (hf : ∀ᶠ i in U, Set.InjOn (f i) ((M i).sites.image ((M i).p 2) : Set Pt)) :
    letI := S.baseTop α
    Transcendental (FieldAt U α) (S.wire (fun r => f r.1 (thirdPoint M s r))) := by
  apply S.transcendental_wire (C := 4) hg
  filter_upwards [hs,hn,hf] with i hsi hni hfi a
  rw [card_subtype_filter (s i) (fun r => f i ((M i).p 2 r.1) = a)]
  exact third_fiber_le _ hni hsi _ hfi a

open scoped Classical in
/-- Center coordinates have even smaller fibers. In particular `f i := ScalarProjection8.z`
works for each of the two records, as needed for f513's pole test. -/
theorem center_transcendental {α : Type*} [Field α] (hg : Tendsto N U atTop)
    (hs : ∀ᶠ i in U, s i ⊆ (M i).collisions)
    (hn : ∀ᶠ i in U, ((M i).sites.image ((M i).p 0)).card ≤ N i) (f : I → Pt → α)
    (hf : ∀ᶠ i in U, Set.InjOn (f i) ((M i).sites.image (M i).center : Set Pt)) (t : Fin 2) :
    letI := S.baseTop α
    Transcendental (FieldAt U α) (S.wire (fun r => f r.1 ((M r.1).center (markAt r.2.val t)))) := by
  apply S.transcendental_wire (C := 2) hg
  filter_upwards [hs,hn,hf] with i hsi hni hfi a
  rw [card_subtype_filter (s i) (fun r => f i ((M i).center (markAt r t)) = a)]
  exact (center_fiber_le _ hni hsi _ hfi t a).trans
    (Nat.mul_le_mul_left 2 (Nat.le_self_pow (by decide) (N i)))

/-- The canonical germ of the shared *scalar* third input (not the local circle center). -/
abbrev commonScalar (τ : I → ℝ) : FieldAt S.V ℂ :=
  S.wire (fun r => (ell (τ r.1) (thirdPoint M s r) : ℂ))

open scoped Classical in
/-- The shared scalar is transcendental over the stage field, with only the f468 role-0 size
bound, the f468 separating projection, and true collisions. -/
theorem commonScalar_trans (τ : I → ℝ) (hg : Tendsto N U atTop)
    (hs : ∀ᶠ i in U, s i ⊆ (M i).collisions)
    (hn : ∀ᶠ i in U, ((M i).sites.image ((M i).p 0)).card ≤ N i)
    (ht : ∀ᶠ i in U, Set.InjOn (ell (τ i)) (↑(M i).pool)) :
    letI := S.baseTop ℂ; Transcendental (FieldAt U ℂ) (commonScalar M s S τ) := by
  apply third_transcendental M s S hg hs hn (fun i p => (ell (τ i) p : ℂ))
  filter_upwards [ht] with i hi
  exact (injOn_coe_ell_iff _ _).mpr (hi.mono ((M i).range_le_pool 2))

/-- Germ of the projected scalar of role `a` from record `t`. -/
abbrev roleScalar (τ : I → ℝ) (t : Fin 2) (a : Fin 3) : FieldAt S.V ℂ :=
  S.wire (fun r => ((M r.1).scalar (τ r.1) a (markAt r.2.val t) : ℂ))

open scoped Classical in
/-- Two distinct roles on one true sampled mark, using arbitrary (possibly stage-dependent,
different) **injective encodings** into any field. No support polynomial, center dominance
or forward algebraicity premise. At most `4*d*n` bad marks, at most `2*n` partners per mark. -/
theorem encodedPair_independent {α : Type*} [Field α] (hg : Tendsto N U atTop)
    (hs : ∀ᶠ i in U, s i ⊆ (M i).collisions)
    (hn : ∀ᶠ i in U, ∀ j : Fin 3, ((M i).sites.image ((M i).p j)).card ≤ N i)
    (t : Fin 2) (a b : Fin 3) (hab : a ≠ b) (f g : I → Pt → α)
    (hf : ∀ᶠ i in U, Set.InjOn (f i) ((M i).sites.image ((M i).p a) : Set Pt))
    (hG : ∀ᶠ i in U, Set.InjOn (g i) ((M i).sites.image ((M i).p b) : Set Pt)) :
    letI := S.baseTop α
    AlgebraicIndependent (FieldAt U α)
      ![S.wire (fun r => f r.1 ((M r.1).p a (markAt r.2.val t))),
        S.wire (fun r => g r.1 ((M r.1).p b (markAt r.2.val t)))] := by
  classical
  let v (r : Σ i, ↥(s i)) := markPair (M r.1) (f r.1) (g r.1) a b (markAt r.2.val t)
  have he : point S.V v = ![S.wire (fun r => f r.1 ((M r.1).p a (markAt r.2.val t))),
      S.wire (fun r => g r.1 ((M r.1).p b (markAt r.2.val t)))] := by
    funext j; fin_cases j <;> rfl
  rw [← he]
  apply independent_of_avoid Sigma.fst S.toStage v
  intro d P hd
  apply S.dense <| mem_coLarge_of_quadratic hg (8*d) ?_
  filter_upwards [hs,hn,hf,hG] with i hsi hni hfi hgi
  let bad := (M i).sites.filter fun e => P i ≠ 0 ∧
    MvPolynomial.eval (markPair (M i) (f i) (g i) a b e) (P i) = 0
  have hb := pairZeros (M i) (f i) (g i) a b hab hfi hgi hni (P i) (hd i)
  have hm := lift_bad_marks (M i) (hni 0) hsi t bad
  simp only [mass, Set.mem_compl_iff, Set.mem_ofPred_eq, Classical.not_imp, ne_eq, not_not, v]
  apply (card_le_card_of_injOn (fun r : ↥(s i) => r.val) ?_ Subtype.val_injective.injOn).trans <| hm.trans _
  · intro r hr
    exact mem_filter.mpr ⟨r.property, mem_filter.mpr ⟨mark_mem (hsi r.property) t, (mem_filter.mp hr).2⟩⟩
  · calc
      2*N i*bad.card ≤ 2*N i*(4*d*N i) := Nat.mul_le_mul_left _ hb
      _ = _ := by ring

open scoped Classical in
/-- The two actual complex casts of the finite role-separating real scalar projections. -/
theorem rolePair_independent (τ : I → ℝ) (hg : Tendsto N U atTop)
    (hs : ∀ᶠ i in U, s i ⊆ (M i).collisions)
    (hn : ∀ᶠ i in U, ∀ j : Fin 3, ((M i).sites.image ((M i).p j)).card ≤ N i)
    (ht : ∀ᶠ i in U, Set.InjOn (ell (τ i)) (↑(M i).pool)) (t : Fin 2) (a b : Fin 3) (hab : a ≠ b) :
    letI := S.baseTop ℂ
    AlgebraicIndependent (FieldAt U ℂ) ![roleScalar M s S τ t a, roleScalar M s S τ t b] := by
  let f (i : I) (p : Pt) := (ell (τ i) p : ℂ)
  have hi (j : Fin 3) : ∀ᶠ i in U, Set.InjOn (f i) ((M i).sites.image ((M i).p j) : Set Pt) :=
    ht.mono fun i h => (injOn_coe_ell_iff _ _).mpr (h.mono ((M i).range_le_pool j))
  exact encodedPair_independent M s S hg hs hn t a b hab f f (hi a) (hi b)

open scoped Classical in
/-- The direct f456/f468 conclusion in the downstream order `![input, common_third]`.
No support or algebraic geometry premise, nor any input-triple/class genericity premise. -/
theorem pair_commonScalar (τ : I → ℝ) {L : I → Type*} (lab : (i : I) → ↥(s i) → L i)
    (hg : Tendsto N U atTop) (hs : ∀ᶠ i in U, s i ⊆ (M i).collisions)
    (hn : ∀ᶠ i in U, ∀ j : Fin 3, ((M i).sites.image ((M i).p j)).card ≤ N i)
    (ht : ∀ᶠ i in U, Set.InjOn (ell (τ i)) (↑(M i).pool)) (a : Slot) :
    letI := S.baseTop ℂ
    AlgebraicIndependent (FieldAt U ℂ) ![(array M s τ lab).z S a, commonScalar M s S τ] := by
  have h := rolePair_independent M s S τ hg hs hn ht a.2 a.1.castSucc 2 (show a.1.castSucc ≠ (2 : Fin 3) from Fin.castSucc_ne_last _)
  have he : roleScalar M s S τ a.2 2 = commonScalar M s S τ :=
    wire_third_eq M s S hs (fun i p => (ell (τ i) p : ℂ)) a.2
  rw [he] at h
  exact h

open scoped Classical in
/-- The actual sampled f468 subarray supplies **all** genericity/exchange conclusions from
just the remaining two forward algebraic geometry wires over the stage field. Works both
before and after class trimming; does not require any class-count or equation hypotheses. -/
theorem commonThird_of_geometry (τ : I → ℝ) {L : I → Type*} (lab : (i : I) → ↥(s i) → L i)
    (hg : Tendsto N U atTop) (hs : ∀ᶠ i in U, s i ⊆ (M i).collisions)
    (hn : ∀ᶠ i in U, ∀ j : Fin 3, ((M i).sites.image ((M i).p j)).card ≤ N i)
    (ht : ∀ᶠ i in U, Set.InjOn (ell (τ i)) (↑(M i).pool)) :
    letI := S.baseTop ℂ
    let u := (array M s τ lab).z S
    let z := commonScalar M s S τ
    (∀ t : Fin 2, IsAlgebraic (adjoin (FieldAt U ℂ) {u (0,t),u (1,t)}) z) →
      CommonThird (FieldAt U ℂ) u z := by
  let := S.baseTop ℂ
  intro u z hz
  apply CommonThird.of_transcendental _ (commonScalar_trans M s S τ hg hs (hn.mono fun i hi => hi 0) ht) hz
  apply (array M s τ lab).triple_independent S hg (M := 4)
  filter_upwards [hs,ht,hn] with i hsi hti hni
  exact tripleBounds M s τ lab i hsi hti hni

end Samples
end Erdos104.ESCapture.CircleThird
