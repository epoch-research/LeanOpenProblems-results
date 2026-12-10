import Submission.Proof.HeightCalibrateSecond

/-! # Two-pass calibrated restriction on the native function field

`parent_first` chooses the parent on the original `q,r` (AB) projection before
any exceptional cut, seed coordinates, or reading. `calibrate` applies to ANY
such parent and ANY good matched reading of its surviving table. `B` is an
integer reciprocal density bound. All loss/price constants are functions of
`B` alone. The only incidence estimate supplied by the client is on two
ordinary Cartesian conics, at the final physical reading.
-/
namespace HeightCalibrate
open Finset Slots Reading MixedMinor Audit104.Height
noncomputable section
open scoped Classical
variable {I E F : Type*} [Field F] {T : Slots I E} {S : Finset E}

/-- The two pieces of data selected *without a field or a height*. -/
structure Active (T : Slots I E) (S : Finset E) (B : ℕ) where
  scale : Scale B T.pins.card
  P : T.Parent S scale.d scale.t scale.s

theorem parent_first (T : Slots I E) (S : Finset E) {B : ℕ} (hb : 0 < B) (big : largeAt B ≤ T.pins.card)
    (density : T.pins.card^2 ≤ B*S.card) : Nonempty (Active T S B) := by
  obtain ⟨sc⟩ := scale_exists hb big; obtain ⟨P⟩ := select_parent sc density hb; exact ⟨⟨sc,P⟩⟩

def Anchored (G : Reading I E F) (T : Slots I E) (C : Finset E) :=
  ∃ o ∈ C, ∃ i : Fin 3, let p := G.pin (marks T o i); (G.site o).x = 0 ∧ (G.site o).y = 0 ∧ p.x = 1 ∧ p.y = 1

structure TwoCarriers (T : Slots I E) (C : Finset E) (pos : I → ℂ) (B price : ℕ) : Prop where
  ab : WallPrice (Conic pos) T.q T.r C price
  ac : WallPrice (Conic pos) T.ac.q T.ac.r C price
  bc : WallPrice (Conic pos) T.bc.q T.bc.r C price
  small : wallMult B*price ≤ T.pins.card^2
  small' : wallMult (secondDen B)*price ≤ T.pins.card^2

variable [Algebra ℂ F] [Algebra (RatFunc ℂ) F] [IsScalarTower ℂ (RatFunc ℂ) F] [FunctionField ℂ F]

/-- Positive derivative of one intersite norm implies this intrinsic hypothesis;
no motion/reality of a new square root on the sliced curve is needed. -/
def Moving (G : Reading I E F) (C : Finset E) := ∃ e ∈ C, ∃ f ∈ C, D (G.site e) (G.site f) ∉ Set.range (algebraMap ℂ F)

def cart (p : Pt F) (axis : Bool) : F := if axis then (p.x-p.y)/algebraMap ℂ F (2*Complex.I) else (p.x+p.y)/algebraMap ℂ F 2

def CapAt (p : Pt F) (b : ℝ) := (height ℂ p.x : ℝ) ≤ b ∧ (height ℂ p.y : ℝ) ≤ b
def heightCost (B : ℕ) := 8*passCost B*factor B

/-- The restriction consists of original SITE keys, not of projected sides.
Prices apply on the entire survivor parent `C`, including erased sites. -/
structure Calibrated (B : ℕ) (T : Slots I E) (C : Finset E) (G : Reading I E F) where
  erased : Finset E
  sub : erased ⊆ C
  erased_count : erased.card = cutSize B T.pins.card
  keep : Finset E
  expensive : keep ⊆ erased
  mass : T.pins.card^2 ≤ 4*quantDen B*keep.card
  j : ℕ
  quantile : (∃ e ∈ C \ erased, primaryHeight G (curveLaw ℂ) T e = j) ∧
    (∀ e ∈ C \ erased, primaryHeight G (curveLaw ℂ) T e ≤ j) ∧ ∀ e ∈ erased, j ≤ primaryHeight G (curveLaw ℂ) T e
  J : ℝ
  synced : J = (j : ℝ)/factor B
  positive : 0 < J
  pins : ∀ i ∈ used T C, CapAt (G.pin i) (heightCost B*J)
  sites : ∀ e ∈ C, CapAt (G.site e) (heightCost B*J)
  seed_entries : ∀ i ∈ used T C, ∀ axis, (height ℂ (cart (G.pin i) axis) : ℝ) ≤ heightCost B*J
  floors : ∀ e ∈ keep, J ≤ primaryHeight G (curveLaw ℂ) T e ∧ J ≤ primaryHeight G (curveLaw ℂ) T.ac e ∧ J ≤ primaryHeight G (curveLaw ℂ) T.bc e

/-- Apply **after** seed formation and slicing. No decoder, chart complexity,
choice of seed labels, high side, or prescribed affine position enters the cut.
The coordinates outside the cleaned parent need not realize any of its bars. -/
theorem calibrate {B : ℕ} (A : Active T S B) (big' : largeAt (secondDen B) ≤ T.pins.card)
    (X : Finset I) (hx : X.card ≤ exceptionCap B T.pins.card)
    (G : Reading I E F) (good : G.Good T (A.P.C X)) (bar : Anchored G T (A.P.C X))
    (motion : Moving G (A.P.C X)) (price : ℕ) (wall : TwoCarriers T (A.P.C X) G.pos B price) :
    Nonempty (Calibrated B T (A.P.C X) G) := by
  let C := A.P.C X; let sc := A.scale; let H : HeightLaw F := curveLaw ℂ; let n := T.pins.card
  let ab := primaryHeight G H T
  have loss := T.clean_loss A.P.A X
  have eq := card_sdiff_add_card_eq_card (filter_subset .. : C ⊆ A.P.A)
  change (A.P.A \ C).card ≤ 3*X.card*n at loss; change (A.P.A \ C).card + C.card = A.P.A.card at eq
  have bill := Nat.mul_le_mul_right n (Nat.mul_le_mul_left 3 hx)
  have sz : cutSize B n < C.card := by
    by_contra! h; have hh := sc.reserve A.P.A.card 0 A.P.mass (by dsimp only [n] at *; omega)
    have p := Nat.pow_pos sc.ambient (n := 2); omega
  obtain ⟨Z,sub,k,j,maxj,low,high⟩ := quantile C ab _ sz
  obtain ⟨U⟩ := pass sc A.P X Z hx (le_of_eq k) G good H j price low (wall.ab.mono sdiff_subset) wall.small
  obtain ⟨o,ho,i,ox,oy,px,py⟩ := bar
  have ret (x : Pt F) (cx : Cap H (passCost B*j) (chart U.a U.z x)) :=
    return_bar H U.apart ox oy px py (U.sites _ ho) (U.pins _ (marks_used ho i)) cx
  have pp (i) (hi : i ∈ used T C) := ret _ (U.pins _ hi)
  have ss (e) (he : e ∈ C) := ret _ (U.sites _ he)
  have pos : 0 < j := by
    obtain ⟨e,he,f,hf,move⟩ := motion; by_contra! no
    have cap := norm_price H (ss e he) (ss f hf); rw [Nat.le_zero.mp no] at cap
    exact move ((height_eq_zero_iff ℂ _).mp (by simpa [H,curveLaw] using cap))
  have top : n^2 ≤ 2*quantDen B*Z.card := k ▸ sc.top
  obtain ⟨Y,sy,half,floors⟩ := second_pass G H C Z sub good j price high top big' wall.ac wall.bc wall.small'
  let J := (j : ℝ)/factor B
  have fact : 0 < (factor B : ℝ) := by unfold factor; positivity
  have back : (heightCost B : ℝ)*J = (8*passCost B*j : ℕ) := by
    dsimp [J,heightCost]; push_cast; field_simp
  have upper {a : F} (h : H.H a ≤ 4*(passCost B*j)) : (height ℂ a : ℝ) ≤ heightCost B*J := by
    rw [back]; exact_mod_cast (show H.H a ≤ 8*passCost B*j by rw [mul_assoc]; omega)
  have lower {w : ℕ} (h : j ≤ factor B*w) : J ≤ w := (div_le_iff₀ fact).2 (by rw [mul_comm]; exact_mod_cast h)
  refine ⟨⟨Z,sub,k,Y,sy,?_,j,⟨maxj,low,high⟩,J,rfl,div_pos (by exact_mod_cast pos) fact,
    fun i hi => ⟨upper (pp i hi).1,upper (pp i hi).2⟩,fun e he => ⟨upper (ss e he).1,upper (ss e he).2⟩,?_,?_⟩⟩
  · nlinarith only [top,Nat.mul_le_mul_left (2*quantDen B) half]
  · intro i hi ax; have ⟨a,b⟩ := pp i hi
    have c (k : ℂ) : H.H (algebraMap ℂ F k) = 0 := height_const ℂ k
    rw [back]; change ((H.H (cart (G.pin i) ax) : ℝ)) ≤ _; apply Nat.cast_le.mpr
    rw [mul_assoc]; cases ax
    · have h := div_le H ((G.pin i).x+(G.pin i).y) (algebraMap ℂ F 2); rw [c] at h
      have h' := H.add (G.pin i).x (G.pin i).y; simpa only [cart,Bool.false_eq_true,if_false] using (show H.H _ ≤ 8*(passCost B*j) from by omega)
    · have h := div_le H ((G.pin i).x-(G.pin i).y) (algebraMap ℂ F (2*Complex.I)); rw [c] at h
      have h' := sub_le H (G.pin i).x (G.pin i).y; simpa only [cart,if_true] using (show H.H _ ≤ 8*(passCost B*j) from by omega)
  · intro e he; obtain ⟨a,b,c⟩ := floors e he; exact ⟨lower a,lower b,lower c⟩
end
end HeightCalibrate
