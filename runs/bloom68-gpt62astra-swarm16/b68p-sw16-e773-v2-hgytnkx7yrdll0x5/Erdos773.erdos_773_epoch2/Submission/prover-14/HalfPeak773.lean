import Mathlib

/-! # Half-lattice transport of two matched derivative hosts
The derivative is always evaluated at the *old* lag. Only its host point is
relabeled. `push false` doubles just the integer coordinate; `push true`
also undoes one fixed frequency sign. No common host or doubling of a union
is needed. Phases passed to `turn` are real lifts, in turns. -/
namespace Erdos773.HalfPeak
noncomputable section
open Finset
open scoped Pointwise ComplexConjugate

section Host
variable {G : Type*} [AddCommGroup G]

/-- `true` changes the frequency sign, `false` leaves an already signed host alone. -/
def sign (s : Bool) : G ≃+ G := if s then AddEquiv.neg G else AddEquiv.refl G

@[simp] theorem sign_false (x : G) : sign false x = x := rfl
@[simp] theorem sign_true (x : G) : sign true x = -x := rfl
@[simp] theorem sign_sign (s : Bool) (x : G) : sign s (sign s x) = x := by cases s <;> simp

def signedH (s : Bool) : ℤ × G →+ ℤ × G where
  toFun p := (2*p.1, sign s p.2)
  map_zero' := Prod.ext (mul_zero _) (map_zero _)
  map_add' _ _ := Prod.ext (mul_add ..) (map_add ..)

abbrev H : ℤ × G →+ ℤ × G := signedH false
@[simp] theorem H_apply (p : ℤ × G) : H p = (2*p.1, p.2) := rfl

theorem signedH_injective (s : Bool) : Function.Injective (signedH (G := G) s) := by
  intro p q he
  have hh : 2*p.1 = 2*q.1 := congrArg Prod.fst he
  exact Prod.ext (by omega) ((sign s).injective (congrArg Prod.snd he))

theorem H_injective : Function.Injective (H (G := G)) := signedH_injective false

def push (s : Bool) (Y : Finset (ℤ × G)) := Y.map ⟨signedH s, signedH_injective s⟩

@[simp] theorem card_push (s : Bool) (Y : Finset (ℤ × G)) : (push s Y).card = Y.card := card_map _
@[simp] theorem nonempty_push {s : Bool} {Y : Finset (ℤ × G)} :
    (push s Y).Nonempty ↔ Y.Nonempty := map_nonempty

@[simp] theorem mem_push {s : Bool} {Y : Finset (ℤ × G)} {k : ℤ} {y : G} :
    (2*k, sign s y) ∈ push s Y ↔ (k,y) ∈ Y := mem_map' (⟨signedH s, signedH_injective s⟩ : (ℤ × G) ↪ (ℤ × G)) (a := (k,y))

theorem box_push {s : Bool} {Y : Finset (ℤ × G)} {B : ℤ}
    (hY : ∀ p ∈ Y, |p.1| ≤ B) : ∀ p ∈ push s Y, |p.1| ≤ 2*B := by
  intro p hp
  obtain ⟨q,hq,rfl⟩ := mem_map.mp hp
  change |2*q.1| ≤ _
  rw [abs_mul, abs_of_nonneg (by decide : (0:ℤ) ≤ 2)]; gcongr; exact hY q hq

variable [DecidableEq G]

private theorem push_eq (s : Bool) (Y : Finset (ℤ × G)) :
    push s Y = Y.image (signedH s) := map_eq_image ..

theorem push_add (s : Bool) (Y Z : Finset (ℤ × G)) :
    push s (Y+Z) = push s Y + push s Z := by simp only [push_eq, image_add]
theorem push_neg (s : Bool) (Y : Finset (ℤ × G)) : push s (-Y) = -push s Y := by
  simp only [push_eq, image_neg]
theorem push_sub (s : Bool) (Y Z : Finset (ℤ × G)) :
    push s (Y-Z) = push s Y - push s Z := by simp only [sub_eq_add_neg, push_add, push_neg]
theorem push_nsmul (s : Bool) (Y : Finset (ℤ × G)) (j : ℕ) :
    push s (j • Y) = j • push s Y := by simp only [push_eq, image_nsmul]

theorem doubling_iff (s : Bool) (Y : Finset (ℤ × G)) (K : ℕ) :
    ((push s Y + push s Y).card ≤ K*(push s Y).card) ↔ (Y+Y).card ≤ K*Y.card := by
  rw [← push_add, card_push, card_push]

/-- Same definition as `RayHost.vertFiber`. -/
def fiber (Y : Finset (ℤ × G)) (h : ℤ) := (Y.filter (·.1 = h)).image Prod.snd

omit [AddCommGroup G] in
@[simp] theorem mem_fiber {Y : Finset (ℤ × G)} {h : ℤ} {y : G} : y ∈ fiber Y h ↔ (h,y) ∈ Y := by
  constructor
  · rintro hy; obtain ⟨⟨k,z⟩,hp,rfl⟩ := mem_image.mp hy
    obtain ⟨hk,rfl⟩ := mem_filter.mp hp; exact hk
  · intro hy; exact mem_image.mpr ⟨(h,y),mem_filter.mpr ⟨hy,rfl⟩,rfl⟩

theorem fiber_push (s : Bool) (Y : Finset (ℤ × G)) (k : ℤ) :
    fiber (push s Y) (2*k) = (fiber Y k).image (sign s) := by
  ext y
  constructor
  · intro hy
    refine mem_image.mpr ⟨sign s y,mem_fiber.mpr ((mem_push (s := s)).mp ?_),sign_sign ..⟩
    simpa only [sign_sign] using mem_fiber.mp hy
  · intro hy; obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact mem_fiber.mpr (mem_push.mpr (mem_fiber.mp hx))

theorem fiber_push_odd (s : Bool) (Y : Finset (ℤ × G)) (h : ℤ) (ho : ¬ 2 ∣ h) :
    fiber (push s Y) h = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro y hy
  obtain ⟨p,_,hp⟩ := mem_map.mp (mem_fiber.mp hy)
  exact ho ⟨p.1,(congrArg Prod.fst hp).symm⟩

@[simp] theorem card_fiber_push (s : Bool) (Y : Finset (ℤ × G)) (k : ℤ) :
    (fiber (push s Y) (2*k)).card = (fiber Y k).card := by
  rw [fiber_push, card_image_of_injective _ (sign s).injective]

theorem fiber_cap_iff (s : Bool) (Y : Finset (ℤ × G)) (L : ℕ) :
    (∀ h, (fiber (push s Y) h).card ≤ L) ↔ ∀ k, (fiber Y k).card ≤ L := by
  constructor
  · intro h k; simpa using h (2*k)
  · intro h k; by_cases hk : 2 ∣ k
    · obtain ⟨a,rfl⟩ := hk; simpa using h a
    · simp [fiber_push_odd s Y k hk]

def maxFiber (Y : Finset (ℤ × G)) := Y.sup fun p => (fiber Y p.1).card

@[simp] theorem maxFiber_push (s : Bool) (Y : Finset (ℤ × G)) : maxFiber (push s Y) = maxFiber Y := by
  unfold maxFiber
  rw [push, sup_map]
  change (Y.sup fun p => (fiber (push s Y) (2*p.1)).card) = _
  simp only [card_fiber_push]
end Host

section Tubes
variable {G : Type*} [SeminormedAddCommGroup G]

/-- Rounded or exact (width zero) incidence in a host, at an exact integer lag. -/
def Hit (Y : Finset (ℤ × G)) (k : ℤ) (θ : G) (w : ℝ) := ∃ y, (k,y) ∈ Y ∧ ‖y-θ‖ ≤ w

private theorem norm_sign_sub (s : Bool) (x y : G) : ‖sign s x - sign s y‖ = ‖x-y‖ := by
  cases s
  · rfl
  · change ‖-x - -y‖ = _; rw [neg_sub_neg, norm_sub_rev]

@[simp] theorem hit_push (s : Bool) (Y : Finset (ℤ × G)) (k : ℤ) (θ : G) (w : ℝ) :
    Hit (push s Y) (2*k) θ w ↔ Hit Y k (sign s θ) w := by
  constructor
  · rintro ⟨y,hy,hw⟩
    refine ⟨sign s y,(mem_push (s := s)).mp (by simpa only [sign_sign] using hy),?_⟩
    simpa only [norm_sign_sub] using hw
  · rintro ⟨y,hy,hw⟩
    exact ⟨sign s y,mem_push.mpr hy,by rw [← norm_sign_sub s _ θ, sign_sign]; exact hw⟩

/-- Distinct lags, not host points. This unfolds to `RayHost.tubeLags`. -/
def tubeLags (Y : Finset (ℤ × G)) (v b : G) (w : ℝ) : Finset ℤ := by
  classical exact (Y.filter fun p => ‖p.2-(p.1 • v+b)‖ ≤ w).image Prod.fst

@[simp] theorem mem_tubeLags {Y : Finset (ℤ × G)} {v b : G} {w : ℝ} {k : ℤ} :
    k ∈ tubeLags Y v b w ↔ Hit Y k (k • v+b) w := by
  classical
  simp only [tubeLags, mem_image, mem_filter, Prod.exists, Hit]
  constructor
  · rintro ⟨a,y,⟨hy,hw⟩,rfl⟩; exact ⟨y,hy,hw⟩
  · rintro ⟨y,hy,hw⟩; exact ⟨_,y,⟨hy,hw⟩,rfl⟩

theorem tube_push (s : Bool) (Y : Finset (ℤ × G)) (v b : G) (w : ℝ) :
    tubeLags (push s Y) v b w =
      (tubeLags Y (sign s ((2:ℤ) • v)) (sign s b) w).image (2*·) := by
  have h k : 2*k ∈ tubeLags (push s Y) v b w ↔
      k ∈ tubeLags Y (sign s ((2:ℤ) • v)) (sign s b) w := by
    rw [mem_tubeLags, hit_push, mul_comm (2:ℤ) k, mul_zsmul, map_add, map_zsmul, mem_tubeLags]
  ext x; constructor
  · intro hx
    obtain ⟨_,hy,_⟩ := mem_tubeLags.mp hx
    obtain ⟨p,_,he⟩ := mem_map.mp hy
    obtain rfl : 2*p.1 = x := congrArg Prod.fst he
    exact mem_image.mpr ⟨_,(h _).mp hx,rfl⟩
  · intro hx; obtain ⟨k,hk,rfl⟩ := mem_image.mp hx; exact (h k).mpr hk

theorem card_tube_push (s : Bool) (Y : Finset (ℤ × G)) (v b : G) (w : ℝ) :
    (tubeLags (push s Y) v b w).card = (tubeLags Y (sign s ((2:ℤ) • v)) (sign s b) w).card := by
  rw [tube_push, card_image_of_injective _ (by intro a b h; dsimp at h; omega)]
end Tubes

/-- Signed integer steps: std2, std3 (one-based) after killing std4. -/
def eMinus (m n : ℤ) := (m^2-n^2)/2
def ePlus (m n : ℤ) := (m^2+n^2)/2

theorem chart_minors {m n : ℤ} (hp : m%2 = n%2) :
    let a := (m+n)/2; let b := (m-n)/2
    2*a*b = eMinus m n ∧ a^2+b^2 = ePlus m n ∧
    2*eMinus m n = m^2-n^2 ∧ 2*ePlus m n = m^2+n^2 := by
  let a := (m+n)/2; let b := (m-n)/2
  have hm : m = a+b := by dsimp [a,b]; omega
  have hn : n = a-b := by dsimp [a,b]; omega
  have h₁ : m^2-n^2 = 2*(2*a*b) := by rw [hm,hn]; ring
  have h₂ : m^2+n^2 = 2*(a^2+b^2) := by rw [hm,hn]; ring
  change 2*a*b = _ ∧ a^2+b^2 = _ ∧ _
  simp only [eMinus,ePlus,h₁,h₂,Int.mul_ediv_cancel_left _ (by decide : (2:ℤ) ≠ 0), and_self]

/-- Take the product in real turns before reducing mod one. -/
def turn (d : ℤ) (t : ℝ) : UnitAddCircle := ((d:ℝ)*t : ℝ)

theorem turn_zsmul (d : ℤ) (t : ℝ) : turn d t = d • (t : UnitAddCircle) := by
  rw [turn, ← zsmul_eq_mul, AddCircle.coe_zsmul]

theorem lift_turn (u : UnitAddCircle) : ∃ t : ℝ, (t : UnitAddCircle) = u ∧ ∀ d : ℤ, turn d t = d • u := by
  obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective u
  exact ⟨t,rfl,fun d => turn_zsmul d t⟩

private theorem coe_sign (s : Bool) (t : ℝ) :
    ((sign s t : ℝ) : UnitAddCircle) = sign s (t : UnitAddCircle) := by cases s <;> rfl

/-- Real-lift version; the final existential is precisely `RadixSlope773.Near (y-t) w`. -/
theorem hit_iff_near (Y : Finset (ℤ × UnitAddCircle)) (k : ℤ) (t w : ℝ) :
    Hit Y k (t : UnitAddCircle) w ↔
    ∃ y : ℝ, (k,(y : UnitAddCircle)) ∈ Y ∧ ∃ j : ℤ, |y-t-j| ≤ w := by
  have eqn (y : ℝ) : ‖(y : UnitAddCircle)-(t : UnitAddCircle)‖ = |y-t-round (y-t)| :=
    UnitAddCircle.norm_eq (x := y-t)
  constructor
  · rintro ⟨a,ha,hw⟩; obtain ⟨y,rfl⟩ := QuotientAddGroup.mk_surjective a
    exact ⟨y,ha,round (y-t), (eqn y) ▸ hw⟩
  · rintro ⟨y,hy,j,hj⟩; exact ⟨_,hy,(eqn y).le.trans ((round_le _ _).trans hj)⟩

theorem hit_half_iff (s : Bool) (Y : Finset (ℤ × UnitAddCircle)) {d e : ℤ}
    (hd : 2*e=d) (z : ℤ) (t w : ℝ) :
    Hit (push s Y) (d*z) (turn d (t/2)) w ↔ Hit Y (e*z) (sign s (turn e t)) w := by
  subst d
  have ht : turn (2*e) (t/2) = turn e t := by unfold turn; congr 1; push_cast; ring
  rw [ht,mul_assoc,hit_push]

/-- Same rows, same width, two independent fixed hosts and one REAL half-phase per row.
`R` may be the entire retained triple set (no reindexing or pigeonholing). -/
theorem matched_rows {ι : Type*} (R : Finset ι) (m n z : ι → ℤ)
    (sm sp : Bool) (Ym Yp : Finset (ℤ × UnitAddCircle)) (w : ℝ)
    (hp : ∀ i ∈ R, m i % 2 = n i % 2) (t : ι → ℝ)
    (hits : ∀ i ∈ R, Hit Ym (eMinus (m i) (n i)*z i) (sign sm (turn (eMinus (m i) (n i)) (t i))) w ∧
                     Hit Yp (ePlus (m i) (n i)*z i) (sign sp (turn (ePlus (m i) (n i)) (t i))) w) :
    ∀ i ∈ R, Hit (push sm Ym) ((m i^2-n i^2)*z i) (turn (m i^2-n i^2) (t i/2)) w ∧
             Hit (push sp Yp) ((m i^2+n i^2)*z i) (turn (m i^2+n i^2) (t i/2)) w := by
  intro i hi
  obtain ⟨_,_,hm,hn⟩ := chart_minors (hp i hi)
  rw [hit_half_iff sm Ym hm, hit_half_iff sp Yp hn]; exact hits i hi

/-- The positive-exponential, radian `Bias.derivSum`, expanded to keep this file standalone. -/
def derivSum (N : ℕ) (f : ℤ → ℂ) (h : ℤ) (ω : ℝ) : ℂ :=
  ∑ x ∈ Icc (-(N:ℤ)) N, f (x+h) * conj (f x) * Complex.exp (((ω*x:ℝ):ℂ)*Complex.I)

/-- Reflection in std2 flips BOTH the lag and the frequency, without conjugating the sum. -/
theorem derivSum_reflect (N : ℕ) (f : ℤ → ℂ) (h : ℤ) (ω : ℝ) :
    derivSum N (fun x => f (-x)) h ω = derivSum N f (-h) (-ω) := by
  apply sum_nbij' (fun x : ℤ => -x) (fun x : ℤ => -x)
  · intro x hx; simp only [mem_Icc] at *; omega
  · intro x hx; simp only [mem_Icc] at *; omega
  · simp
  · simp
  · intro x _; simp only [Int.cast_neg, neg_mul_neg, neg_add_rev, add_comm (-h) (-x)]

theorem derivSum_reflect_even (N : ℕ) {f : ℤ → ℂ} (hf : ∀ x, f (-x) = f x) (h : ℤ) (ω : ℝ) :
    derivSum N (fun x => f (-x)) h ω = derivSum N f h ω := by rw [show (fun x => f (-x)) = f from funext hf]

/-- A genuine peak in *turns* (the sum itself uses radians). -/
def peak (N : ℕ) (f : ℤ → ℂ) (h : ℤ) (t : ℝ) := ‖derivSum N f h (2*Real.pi*t)‖ / N

theorem peak_reflect (N : ℕ) (f : ℤ → ℂ) (h : ℤ) (t : ℝ) :
    peak N (fun x => f (-x)) h t = peak N f (-h) (-t) := by
  simp only [peak, derivSum_reflect, mul_neg]

/-- Evidence for the ORIGINAL lag/word. `r=true` decodes an already sign-reflected ordinate. -/
def PeakHost (r : Bool) (Y : Finset (ℤ × UnitAddCircle)) (N : ℕ) (f : ℤ → ℂ) (τ : ℝ) :=
  ∀ p ∈ Y, ∃ t : ℝ, (t : UnitAddCircle) = sign r p.2 ∧ τ ≤ peak N f p.1 t

/-- Package a fixed word's constructed global peaks as an actual finite host. Apply to each of
std2 and std3 with the SAME `t` and `R`. This does not assert small doubling before peeling. -/
theorem host_of_peaks {ι : Type*} (R : Finset ι) (e z : ι → ℤ) (s : Bool) (t : ι → ℝ)
    (N : ℕ) (f : ℤ → ℂ) (τ : ℝ)
    (hp : ∀ i ∈ R, τ ≤ peak N f (e i*z i) (sign s ((e i:ℝ)*t i))) :
    ∃ Y : Finset (ℤ × UnitAddCircle), PeakHost false Y N f τ ∧
      ∀ i ∈ R, Hit Y (e i*z i) (sign s (turn (e i) (t i))) 0 := by
  classical
  let p (i : ι) : ℤ × UnitAddCircle := (e i*z i,sign s (turn (e i) (t i)))
  refine ⟨R.image p,?_,?_⟩
  · intro q hq; obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
    exact ⟨_,coe_sign s _,hp i hi⟩
  · intro i hi; exact ⟨_,mem_image_of_mem p hi,by simp⟩

/-- Pull an affine tube on a pushed host back to actual, fixed-word derivative witnesses at
DISTINCT old lags, with exactly the original count and width. The last two bounds are in the
format of `Bias.exists_quadPeak_of_tube_mod_one`. `r` is the stored sign, `s` the push sign. -/
theorem pullback_peaks {Y : Finset (ℤ × UnitAddCircle)} {N : ℕ} {f : ℤ → ℂ} {τ : ℝ}
    {r : Bool} (hp : PeakHost r Y N f τ) (s : Bool) (v b w : ℝ) :
    ∃ (A : Finset ℤ) (ω : ℤ → ℝ), A.card = (tubeLags (push s Y) (v : UnitAddCircle) b w).card ∧
      (∀ k ∈ A, ‖((ω k - (sign r (sign s (2*v))*k + sign r (sign s b)) : ℝ) : UnitAddCircle)‖ ≤ w) ∧
      ∀ k ∈ A, τ ≤ peak N f k (ω k) := by
  let A := tubeLags Y (sign s ((2:ℤ) • (v : UnitAddCircle))) (sign s (b : UnitAddCircle)) w
  have hw (k) (hk : k ∈ A) : ∃ t : ℝ,
      ‖((t - (sign r (sign s (2*v))*k + sign r (sign s b)) : ℝ) : UnitAddCircle)‖ ≤ w ∧
      τ ≤ peak N f k t := by
    obtain ⟨y,hy,he⟩ := mem_tubeLags.mp hk
    obtain ⟨t,ht,hp'⟩ := hp (k,y) hy
    refine ⟨t,?_,hp'⟩
    rw [AddCircle.coe_sub, AddCircle.coe_add, mul_comm _ (k:ℝ), ← zsmul_eq_mul, AddCircle.coe_zsmul,
      coe_sign, coe_sign, coe_sign, coe_sign, ht]
    have h2 : ((2*v : ℝ) : UnitAddCircle) = (2:ℤ) • (v : UnitAddCircle) := turn_zsmul 2 v
    simpa only [h2, ← map_zsmul, ← map_add, norm_sign_sub] using he
  choose! ω hω using hw
  exact ⟨A,ω,(card_tube_push ..).symm,fun k hk => (hω k hk).1,fun k hk => (hω k hk).2⟩

end
end Erdos773.HalfPeak
