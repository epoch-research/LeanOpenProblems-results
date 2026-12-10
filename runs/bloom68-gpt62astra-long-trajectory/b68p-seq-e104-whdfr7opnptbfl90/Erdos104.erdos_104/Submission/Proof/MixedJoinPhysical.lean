import Submission.Proof.MinorExtractReading
import Submission.Proof.PlaceEqual

/-! Re-key a restriction of the actual labelled frame. Ordinary points index
`O.table M`; the independent field entries are recovered at exactly those
keys. No section of a residue field, separation of residues, or coincidence
between the function-field and ordinary coordinates is needed. -/
namespace MixedJoin
noncomputable section
open Audit104.FollowForce MinorExtract Finset
open scoped Classical ComplexConjugate
variable {I E F k : Type*} [Field F] {D : Frame I E F}

/-- Order in `Ordinary.table`: `(p,q,r)`, not calibration's `(q,r,p)`. -/
def role (D : Frame I E F) (e : E) : Fin 3 → I := ![D.T.p e,D.T.q e,D.T.r e]

theorem role_pool (e : E) (j : Fin 3) : role D e j ∈ D.pool := by
  fin_cases j <;> first | exact D.p_in e | exact D.q_in e | exact D.r_in e

theorem wire (O : Ordinary D) {M : Finset E} {e : E} (he : e ∈ M) (j : Fin 3) :
    (O.table M).w (O.key e) j = O.pos (role D e j) := by
  have ex : ∃ f∈M, O.key f = O.key e := ⟨e,he,rfl⟩
  change (if test : ∃ f∈M, O.key f = O.key e then O.pos (role D test.choose j) else 0) = _
  rw [dif_pos ex,O.sites ex.choose_spec.2]

/-- Ordinary pins USED by the original witnesses lie in the image of the
sublist. In particular we do not pay `(O.table M).pins.card = D.n`. -/
theorem cut_pins (O : Ordinary D) (M : Finset E) (U : Finset I)
    (allIn : ∀ e∈M, ∀ j, role D e j ∈ U) :
    ((O.table M).restrict (O.table M).sites Subset.rfl).pins.card ≤ U.card := by
  suffices ((O.table M).restrict (O.table M).sites Subset.rfl).pins ⊆ U.image O.pos from
    (card_le_card this).trans card_image_le
  intro p hp
  obtain ⟨h,hh,hp⟩ := mem_biUnion.mp hp
  obtain ⟨e,he,rfl⟩ := mem_image.mp hh
  obtain ⟨j,_,rfl⟩ := mem_image.mp hp
  rw [wire O he]; exact mem_image_of_mem _ (allIn _ he j)

/-- Partial inverse of physical labels, filled arbitrarily off the finite
image (works also for empty domains). -/
def liftKeys {A X : Type*} [Zero X] (S : Finset A) (key : A → ℂ) (read : A → X) (z : ℂ) : X :=
  if h : ∃ a ∈ S, key a = z then read h.choose else 0

theorem liftKeys_at {A X : Type*} [Zero X] {S : Finset A} {key : A → ℂ} (inj : Set.InjOn key S)
    (read : A → X) {a : A} (ha : a ∈ S) : liftKeys S key read (key a) = read a := by
  have ex : ∃ b ∈ S, key b = key a := ⟨a,ha,rfl⟩
  rw [liftKeys,dif_pos ex,inj ex.choose_spec.1 ha ex.choose_spec.2]

private theorem lift_inj {A X Y : Type*} [Zero X] {S : Finset A} {key : A → ℂ} {read : A → X}
    (keys : Set.InjOn key S) (f : X → Y) (sep : Set.InjOn (f ∘ read) S) :
    Set.InjOn (fun z ↦ f (liftKeys S key read z)) ↑(S.image key) := by
  intro z hz w hw eq
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hz; obtain ⟨b,hb,rfl⟩ := mem_image.mp hw
  exact congrArg key (sep ha hb (by simpa only [Function.comp_apply,liftKeys_at keys read ha,liftKeys_at keys read hb] using eq))

/-- Pull the actual `D.bars` through the site/nomination map. The two sign
reversals (pin minus site vs. site minus pin) cancel in the product. -/
def frameBars (O : Ordinary D) (M : Finset E)
    (sx : Function.Injective fun e ↦ (D.site e).x) (sy : Function.Injective fun e ↦ (D.site e).y) :
    PlaceOrder.Bars (K:=F) (O.table M) where
  pin := liftKeys D.pool O.pos (pairPt ∘ D.pin)
  site := liftKeys M O.key (pairPt ∘ D.site)
  px := lift_inj O.pins Prod.fst (D.sep .direct)
  py := lift_inj O.pins Prod.snd (D.sep .other)
  sx := lift_inj O.sites.injOn Prod.fst sx.injOn
  sy := lift_inj O.sites.injOn Prod.snd sy.injOn
  bar h hh j := by
    obtain ⟨e,he,rfl⟩ := mem_image.mp hh
    rw [wire O he,liftKeys_at O.sites.injOn _ he,liftKeys_at O.pins _ (role_pool _ _)]
    have H : Audit104.FollowLocal.Bar (D.pin (role D e j)) (D.site e) := by
      fin_cases j <;> first | exact D.bars.hub _ | exact D.bars.left _ | exact D.bars.right _
    change ((D.site e).x-(D.pin (role D e j)).x)*((D.site e).y-(D.pin (role D e j)).y) = 1
    rw [← neg_sub (D.pin _).x,← neg_sub (D.pin _).y,neg_mul_neg]; exact H

/-- In the direct order the single sign reversal also disappears. -/
theorem frame_order [Field k] [Algebra k F] (P : Audit104.Height.Place k F)
    (O : Ordinary D) {M : Finset E} {e : E} (he : e ∈ M) (j : Fin 3)
    (sx : Function.Injective fun g ↦ (D.site g).x) (sy : Function.Injective fun g ↦ (D.site g).y) :
    (frameBars O M sx sy).order (PlaceEqual.placeClock P) (O.key e) j =
      P.ord (Audit104.FollowLocal.spoke (D.pin (role D e j)) (D.site e)) := by
  change P.ord ((liftKeys M O.key (pairPt ∘ D.site) (O.key e)).1 -
    (liftKeys D.pool O.pos (pairPt ∘ D.pin) ((O.table M).w (O.key e) j)).1) = _
  rw [wire O he,liftKeys_at O.pins _ (role_pool _ _),liftKeys_at O.sites.injOn _ he]
  change P.ord ((D.site e).x-(D.pin _).x) = _
  rw [← neg_sub (D.pin _).x,P.ord_neg]; rfl

section Match
open MvPolynomial
variable [CharZero F]

private theorem entry_ne {A : Type*} {x : A → ℂ} {y : A → F} (gen : Generic x y)
    {a b : A} (ne : x a ≠ x b) : y a ≠ y b := by
  have lo : testAt x (X a-X b) ≠ 0 := by simpa only [testAt,map_sub,eval₂Hom_X',sub_ne_zero] using ne
  simpa only [map_sub,eval₂Hom_X',sub_ne_zero,testAt] using gen _ lo

/-- A matched MinorExtract frame does not need an extra field-site
noncollision hypothesis: the two rational tests `X_ej-X_fj` suffice. -/
theorem site_injective (O : Ordinary D) (gen : O.Matched) :
    (Function.Injective fun e ↦ (D.site e).x) ∧ (Function.Injective fun e ↦ (D.site e).y) := by
  constructor
  · intro e f eq; by_contra ne
    exact entry_ne gen (a := (.inr e,0)) (b := (.inr f,0)) (O.sites.ne ne) eq
  · intro e f eq; by_contra ne
    exact entry_ne gen (a := (.inr e,1)) (b := (.inr f,1)) ((starRingEnd ℂ).injective.ne (O.sites.ne ne)) eq

end Match
end
end MixedJoin
