import Submission.Proof.Group127
import Submission.Proof.LinePack125

/-! # Offset geometry for the same supplying group (no height bound on R) -/
namespace Erdos970.Research.Focus127
open Finset LinePack125 Group127 Packet126
open scoped Classical
noncomputable section

/-- The base-`m` quotient digit of the *physical* `pm` class. -/
def ordinate (m R p : ℕ) : ℤ := ((R/m)%p : ℕ)

theorem origin (m R p : ℕ) : ((R%(p*m):ℕ):ℤ) = (R%m:ℕ) + m*ordinate m R p := by
  rw [Nat.mul_comm p m,Nat.mod_mul]; push_cast; rfl

/-- Two distinct reductions of one actual CRT lift, not arbitrary affine glyphs. -/
theorem offset_eq (m R p q : ℕ) : ((R%m:ℕ):ZMod q) + m*(ordinate m R p:ZMod q) +
    (p*m:ℕ)*glyph m R q p = (R:ZMod q) := by
  have h := congrArg ((↑) : ℤ → ZMod q) (origin m R p); simp only [Int.cast_natCast, Int.cast_add, Int.cast_mul] at h
  rw [← h]; exact glyph_physical ..

theorem owner_digit (m R p : ℕ) : (R:ZMod p) = ((R%m:ℕ):ZMod p) + m*(ordinate m R p:ZMod p) := by
  simpa only [Nat.cast_mul,ZMod.natCast_self,zero_mul,add_zero] using (offset_eq m R p p).symm

def ownerBox (I : Finset ℕ) (P m R : ℕ) (box : ∀ p ∈ I, P≤p ∧ p<2*P) : OwnerBox where
  H := I
  P := P
  a := ordinate m R
  box p hp := ⟨(box p hp).1,(box p hp).2,Int.natCast_nonneg _,by
    unfold ordinate; exact_mod_cast Nat.mod_lt (R/m) (by have := box p hp; omega : 0<p)⟩

/-- Physical matches, in reduced terms, in the PRESCRIBED target population. -/
def matchesIn (T : Finset ℕ) (R : ℕ) (f : ℚ) := T.filter fun q => Matches f q (R:ZMod q)

/-- After clearing rational denominators, a mismatch forces the coefficient of
`p` to be a unit. The factor `m` is included BEFORE solving, so even targets
dividing `m` need no separate divisor allowance. -/
def numeratorAt (l : Line) (m R q : ℕ) : ZMod q :=
  (l.beta.den:ZMod q)*l.slope.den*((R:ZMod q)-(R%m:ℕ)) - m*l.slope.den*l.beta.num

def coeffAt (l : Line) (m q : ℕ) (w : ZMod q) : ZMod q :=
  m*l.beta.den*((l.slope.num:ZMod q)+l.slope.den*w)

def abscissas (l : Line) (m R : ℕ) (menu : Menu) : Menu := fun q =>
  (menu q).image fun w => numeratorAt l m R q * (coeffAt l m q w)⁻¹

theorem line_equation {l : Line} {m R p : ℕ} (hon : l.On (ordinate m R) p) :
    (l.beta.den:ℤ)*l.slope.den*ordinate m R p = l.slope.den*l.beta.num + (l.beta.den:ℤ)*l.slope.num*p := by
  have h : (l.beta.den:ℚ)*l.slope.den*(ordinate m R p:ℚ) =
      l.slope.den*l.beta.num + (l.beta.den:ℚ)*l.slope.num*p := by
    rw [← Rat.den_mul_eq_num l.beta,← Rat.den_mul_eq_num l.slope,hon]; ring
  exact_mod_cast h

theorem hit_equation {l : Line} {m R p : ℕ} (hon : l.On (ordinate m R) p) (q : ℕ) :
    (p:ZMod q)*coeffAt l m q (glyph m R q p) = numeratorAt l m R q := by
  have h := congrArg ((↑) : ℤ → ZMod q) (line_equation hon); push_cast at h
  have eqn := offset_eq m R p q; push_cast at eqn
  unfold coeffAt numeratorAt
  linear_combination (l.beta.den:ZMod q)*l.slope.den*eqn - (m:ZMod q)*h

theorem match_of_zero {l : Line} {m R p q : ℕ} (hon : l.On (ordinate m R) p)
    (pr : q.Prime) (good : ¬q ∣ l.slope.den) (z : numeratorAt l m R q = 0) :
    Matches (l.physical m (R%m:ℕ)) q (R:ZMod q) := by
  let _ : Fact q.Prime := ⟨pr⟩
  let f := l.physical m (R%m:ℕ)
  have bd := Line.beta_den_dvd hon
  have fd := (l.physical_den_dvd m (R%m:ℕ)).trans bd
  have nz {d : ℕ} (hd : d ∣ l.slope.den) : (d:ZMod q) ≠ 0 := fun eqn =>
    good (((ZMod.natCast_eq_zero_iff ..).mp eqn).trans hd)
  have sb := nz (dvd_refl _); have bb := nz bd
  refine ⟨isUnit_iff_ne_zero.mpr (nz fd),?_⟩
  let u := R%m
  have he : (l.beta.den:ℚ)*f.num = (f.den:ℚ)*((l.beta.den:ℚ)*u+m*l.beta.num) := by
    rw [← Rat.den_mul_eq_num f,← Rat.den_mul_eq_num l.beta]; change _ * (_ * ((u:ℤ)+ (m:ℚ)*l.beta)) = _; rw [Int.cast_natCast]; ring
  have iz : (l.beta.den:ℤ)*f.num = (f.den:ℤ)*((l.beta.den:ℤ)*u+m*l.beta.num) := by exact_mod_cast he
  have red := congrArg ((↑) : ℤ → ZMod q) iz; simp only [Int.cast_natCast,Int.cast_mul,Int.cast_add] at red
  dsimp only [u] at red
  unfold numeratorAt at z
  apply mul_left_cancel₀ sb; apply mul_left_cancel₀ bb
  change (l.beta.den:ZMod q)*(l.slope.den*(f.den*R)) = l.beta.den*(l.slope.den*(f.num:ZMod q))
  linear_combination (f.den:ZMod q)*z - (l.slope.den:ZMod q)*red

theorem abscissa_hit {l : Line} {m R p q : ℕ} {menu : Menu} (hon : l.On (ordinate m R) p)
    (pr : q.Prime) (good : ¬q ∣ l.slope.den) (miss : ¬ Matches (l.physical m (R%m:ℕ)) q (R:ZMod q))
    (hit : glyph m R q p ∈ menu q) : (p:ZMod q) ∈ abscissas l m R menu q := by
  let _ : Fact q.Prime := ⟨pr⟩
  have hn := mt (match_of_zero hon pr good) miss
  have eqn := hit_equation hon q
  have hc : coeffAt l m q (glyph m R q p) ≠ 0 := by intro e; rw [e,mul_zero] at eqn; exact hn eqn.symm
  exact mem_image.mpr ⟨_,hit,by rw [←eqn,mul_assoc,mul_inv_cancel₀ hc,mul_one]⟩

end
end Erdos970.Research.Focus127
