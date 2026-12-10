import Submission.E66Site
import Submission.PrimeBranchBad

/-!
# Actual near rows of the integer site host

Fix `a + b = n`. Across each bit boundary we use the carry from the two actual
low prefixes. On a physical slot, the public pose consists of just its **outgoing**
bit and its pad carry (the latter includes the incoming bit). The field target
first divides the ordinary `D + W*C` by the guard in `ℕ`, then subtracts the
pad carry in `ZMod p`. There is no divisibility assumption on the slot radix.

On a common unshifted link these targets give a literal `E66Parabola.fiber`.
The observed color below is `SitePlan.color` on the unnormalized native digit;
any slope normalization used by the separator belongs *inside* that coloring.
-/

namespace E66NearRow
open E66Layout

/-- The native moduli are already prime by the definition of the host. -/
scoped instance primeFact (P : Native) (w : ℕ) : Fact (P.prime w).Prime := ⟨P.isPrime w⟩

/-- True carry into bit `j`, from the low prefixes (as in `E66CarryProduct.trueBit`). -/
def carryAt (a b j : ℕ) : Fin 2 := ⟨(a % 2^j + b % 2^j) / 2^j, by
  have hp : 0 < (2 : ℕ)^j := by positivity
  apply (Nat.div_lt_iff_lt_mul hp).2
  have := Nat.mod_lt a hp
  have := Nat.mod_lt b hp
  omega⟩

abbrev incoming (s : Slot) (a b : ℕ) : Fin 2 := carryAt a b s.start
abbrev outgoing (s : Slot) (a b : ℕ) : Fin 2 := carryAt a b s.stop

@[simp] theorem carryAt_zero (a b : ℕ) : carryAt a b 0 = 0 := by
  apply Fin.ext; simp [carryAt, Nat.mod_one]

theorem carryAt_comm (a b j : ℕ) : carryAt a b j = carryAt b a j := by
  apply Fin.ext; simp only [carryAt, Nat.add_comm]

private theorem div_add_carry (a b c : ℕ) {h : ℕ} (hh : 0 < h) :
    (a + b + c) / h = a / h + b / h + (a % h + b % h + c) / h := by
  have he : a + b + c = a % h + b % h + c + h * (a / h + b / h) := by
    rw [Nat.mul_add]
    have := Nat.mod_add_div a h
    have := Nat.mod_add_div b h
    omega
  rw [he, Nat.add_mul_div_left _ _ hh, Nat.add_comm]

/-- Ordinary integer equation on an actual physical slot, for arbitrary summands,
including coincident summands and the bottom or zero-width slot. -/
theorem ordinary (s : Slot) {a b n : ℕ} (hn : a + b = n) :
    s.value a + s.value b + (incoming s a b).val = s.value n + s.radix * (outgoing s a b).val := by
  have H (j : ℕ) : a / 2^j + b / 2^j + (carryAt a b j).val = n / 2^j := by
    simpa only [carryAt, Nat.add_zero, hn] using
      (div_add_carry a b 0 (h := 2^j) (by positivity)).symm
  have Q (z : ℕ) : s.value z + s.radix * (z / 2^s.stop) = z / 2^s.start := by
    rw [Slot.stop, pow_add, ← Nat.div_div_eq_div_mul]
    exact Nat.mod_add_div ..
  have hi := H s.start
  have ho := congrArg (s.radix * ·) (H s.stop)
  simp only [Nat.mul_add] at ho
  have := Q a
  have := Q b
  have := Q n
  change _ + (carryAt a b s.start).val = _ + s.radix * (carryAt a b s.stop).val
  omega

theorem outgoing_eq_div (s : Slot) (a b : ℕ) :
    (outgoing s a b).val = (s.value a + s.value b + (incoming s a b).val) / s.radix := by
  rw [ordinary s (n := a + b) rfl, Nat.add_mul_div_left _ _ s.radix_pos,
    Nat.div_eq_of_lt (s.value_lt _), Nat.zero_add]

/-- The inner carry from the *two low pads and the incoming physical carry*. -/
def inner (P : SitePlan) (s : Slot) (a b : ℕ) : Fin 2 :=
  ⟨(P.pad s a + P.pad s b + (incoming s a b).val) / P.guard s.bits, by
    have hh := P.guard_pos s.bits
    apply (Nat.div_lt_iff_lt_mul hh).2
    have ha : P.pad s a < P.guard s.bits := Nat.mod_lt _ hh
    have hb : P.pad s b < P.guard s.bits := Nat.mod_lt _ hh
    have hc := (incoming s a b).isLt
    omega⟩

/-- `(outgoing outer carry, inner pad carry)`; the incoming bit is not a third address. -/
abbrev Pose := Fin 2 × Fin 2

def pose (P : SitePlan) (s : Slot) (a b : ℕ) : Pose := (outgoing s a b, inner P s a b)

theorem pose_comm (P : SitePlan) (s : Slot) (a b : ℕ) : pose P s a b = pose P s b a := by
  apply Prod.ext (carryAt_comm ..)
  apply Fin.ext
  simp only [pose, inner, incoming, carryAt_comm a b s.start, Nat.add_comm (P.pad s a)]

/-- Field target at one of the four poses. In particular, the minus is NOT `Nat.sub`. -/
def target (P : SitePlan) (s : Slot) (n : ℕ) (q : Pose) : ZMod (P.prime s.bits) :=
  (((s.value n + s.radix * q.1.val) / P.guard s.bits : ℕ) : ZMod (P.prime s.bits)) -
    (q.2.val : ZMod (P.prime s.bits))

/-- The actual native coordinate in the host's own field (not divided by the slope). -/
def actual (P : SitePlan) (s : Slot) (a : ℕ) : ZMod (P.prime s.bits) := P.dat s a

@[simp] theorem actual_val (P : SitePlan) (s : Slot) (a : ℕ) : (actual P s a).val = P.dat s a :=
  ZMod.val_natCast_of_lt (Nat.mod_lt _ (P.isPrime s.bits).pos)

/-- The integer key and the field-coordinate reading really query the same color. -/
@[simp] theorem actual_color (P : SitePlan) (e : Link) (i a : ℕ) :
    P.color e i (actual P e.xs a).val = P.color e i (P.dat e.xs a) := by rw [actual_val]

/-- The sum of the two *actual* field digits equals the canonical target. -/
theorem actual_add (P : SitePlan) (s : Slot) {a b n : ℕ} (hn : a + b = n) :
    actual P s a + actual P s b = target P s n (pose P s a b) := by
  have hd := div_add_carry (s.value a) (s.value b) (incoming s a b).val (P.guard_pos s.bits)
  rw [ordinary s hn] at hd
  apply eq_sub_iff_add_eq.mpr
  unfold actual Native.dat E66Slot.data
  erw [ZMod.natCast_mod, ZMod.natCast_mod]
  rw [← Nat.cast_add, ← Nat.cast_add]
  exact congrArg (fun k : ℕ ↦ (k : ZMod (P.prime s.bits))) hd.symm

/-- At a fixed target there are at most four field targets for this slot. -/
def targets (P : SitePlan) (s : Slot) (n : ℕ) : Finset (ZMod (P.prime s.bits)) :=
  Finset.univ.image (target P s n)

theorem card_targets_le_four (P : SitePlan) (s : Slot) (n : ℕ) : (targets P s n).card ≤ 4 :=
  (Finset.card_image_le).trans_eq (by decide : (Finset.univ : Finset Pose).card = 4)

theorem actual_add_mem (P : SitePlan) (s : Slot) {a b n : ℕ} (hn : a + b = n) :
    actual P s a + actual P s b ∈ targets P s n := by
  rw [actual_add P s hn]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)

/-- Link projections with the common modulus `P.prime e.bits` explicit in their types. -/
abbrev actualX (P : SitePlan) (e : Link) (a : ℕ) : ZMod (P.prime e.bits) := actual P e.xs a
abbrev actualY (P : SitePlan) (e : Link) (a : ℕ) : ZMod (P.prime e.bits) := actual P e.ys a

@[simp] theorem actualX_val (P : SitePlan) (e : Link) (a : ℕ) :
    (actualX P e a).val = P.dat e.xs a := actual_val P e.xs a

@[simp] theorem actualY_val (P : SitePlan) (e : Link) (a : ℕ) :
    (actualY P e a).val = P.dat e.ys a := actual_val P e.ys a

abbrev targetX (P : SitePlan) (e : Link) (n : ℕ) (q : Pose) : ZMod (P.prime e.bits) := target P e.xs n q
abbrev targetY (P : SitePlan) (e : Link) (n : ℕ) (q : Pose) : ZMod (P.prime e.bits) := target P e.ys n q

/-- Field denominator at the *actual host* tag. -/
def slope (P : SitePlan) (e : Link) (i : ℕ) : ZMod (P.prime e.bits) := P.denom e i

theorem curve_iff (P : SitePlan) (τ : Shift) (e : Link) (t j i x y : ℕ) :
    P.curve τ t j i e x y ↔ slope P e i * (y : ZMod (P.prime e.bits)) =
      (x : ZMod (P.prime e.bits))^2 + slope P e i * (P.offset τ t j i e : ZMod (P.prime e.bits)) := by
  unfold SitePlan.curve slope
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast
  rfl

/-- The hypotheses on **one** endpoint of a common stable link. No regularity or
conditions on the other links of either snapshot are needed here. -/
structure AtUnshifted (P : SitePlan) (τ : Shift) (e : Link) (t a : ℕ) : Prop where
  allowed : P.allowedAt τ t a
  mem : e ∈ (P.layout t).links
  zero_offset : P.offset τ t (P.idx t a) (P.tag t a) e = 0
  denom_ne : slope P e (P.tag t a) ≠ 0

variable {P : SitePlan} {τ : Shift} {e : Link} {t u a b n : ℕ}

/-- Build the actual endpoint hypotheses from membership in the integer carrier. -/
theorem AtUnshifted.of_carrier (ha : a ∈ P.carrier τ) (he : e ∈ (P.layout (P.era a)).links)
    (hinactive : e ∉ P.active (P.era a)) (hA : slope P e (P.tag (P.era a) a) ≠ 0) :
    AtUnshifted P τ e (P.era a) a := ⟨ha, he, by simp [SitePlan.offset, hinactive], hA⟩

/-- In its own field the actual `y` is determined by its own `x` and tag. -/
theorem AtUnshifted.y_eq (ha : AtUnshifted P τ e t a) :
    actualY P e a = actualX P e a ^ 2 / slope P e (P.tag t a) := by
  have h := (curve_iff P τ e _ _ _ _ _).1 (ha.allowed e ha.mem)
  rw [ha.zero_offset, Nat.cast_zero, mul_zero, add_zero] at h
  exact (eq_div_iff ha.denom_ne).2 ((mul_comm ..).trans h)

/-- Both endpoints contribute to the *same* `X,Y`. The own input is an actual
member of the existing ordered field fiber, with the exact (possibly different) denominators. -/
theorem actual_mem_fiber (hn : a + b = n) (ha : AtUnshifted P τ e t a)
    (hb : AtUnshifted P τ e u b) :
    actualX P e a ∈ E66Parabola.fiber (slope P e (P.tag t a)) (slope P e (P.tag u b))
      (targetX P e n (pose P e.xs a b)) (targetY P e n (pose P e.ys a b)) := by
  have hX : actualX P e a + actualX P e b = targetX P e n (pose P e.xs a b) := actual_add P e.xs hn
  rw [E66Parabola.mem_fiber, ← hX, add_sub_cancel_left, ← ha.y_eq, ← hb.y_eq]
  exact actual_add P e.ys hn

/-- The fixed local row. Both target coordinates are determined by `n` and a pose
at each slot (`4 * 4` possibilities), *not* by a fresh choice of field elements. -/
abbrev row (P : SitePlan) (e : Link) (i j n : ℕ) (qx qy : Pose) :=
  E66Parabola.fiber (slope P e i) (slope P e j) (targetX P e n qx) (targetY P e n qy)

/-- The two-root bound for any prescribed poses, whether realized or not. The
nonzero **sum** hypothesis matters: `B=-A` and `X=Y=0` can give the entire field. -/
theorem card_row_le_two (P : SitePlan) (e : Link) (i j n : ℕ) (qx qy : Pose)
    (hA : slope P e i ≠ 0) (hB : slope P e j ≠ 0) (hAB : slope P e i + slope P e j ≠ 0) :
    (row P e i j n qx qy).card ≤ 2 := by
  by_cases hp : P.prime e.bits = 2
  · exact (Finset.card_le_univ _).trans_eq ((ZMod.card _).trans hp)
  exact E66Parabola.fiber_card_le_two (by rwa [ZMod.ringChar_zmod_n]) hA hB hAB _ _

/-- The two natural labels stored at this slot, in the order used by `obsAt`. -/
def wrap (P : SitePlan) (s : Slot) (a : ℕ) : ℕ × ℕ := (P.pad s a, P.rep s a)

@[simp] theorem wrap_eq_iff (P : SitePlan) (s : Slot) (a c : ℕ) :
    wrap P s a = wrap P s c ↔ P.pad s a = P.pad s c ∧ P.rep s a = P.rep s c := by
  simp only [wrap, Prod.mk.injEq]

@[simp] theorem pose_eq_iff (P : SitePlan) (s : Slot) (a b c d : ℕ) :
    pose P s a b = pose P s c d ↔ outgoing s a b = outgoing s c d ∧ inner P s a b = inner P s c d :=
  by simp only [pose, Prod.mk.injEq]

/-- Pack a slot using the canonical natural representative of the field digit. -/
def packActual (P : SitePlan) (s : Slot) (w : ℕ × ℕ) (z : ZMod (P.prime s.bits)) : ℕ :=
  E66Slot.pack (P.guard s.bits) (P.prime s.bits) w.2 w.1 z.val

@[simp] theorem packActual_actual (P : SitePlan) (s : Slot) (a : ℕ) :
    packActual P s (wrap P s a) (actual P s a) = s.value a := by
  rw [packActual, actual_val]; exact E66Slot.pack_digits ..

/-- Decode the ordered pair of own physical readings from own wrappers and the one own root. -/
def valuesOfRoot (P : SitePlan) (e : Link) (i : ℕ) (wx wy : ℕ × ℕ)
    (x : ZMod (P.prime e.bits)) : ℕ × ℕ :=
  (packActual P e.xs wx x, packActual P e.ys wy (x^2 / slope P e i))

theorem valuesOfRoot_injective (P : SitePlan) (e : Link) (i : ℕ) (wx wy : ℕ × ℕ) :
    Function.Injective (valuesOfRoot P e i wx wy) := by
  intro x y he
  have hx := congrArg Prod.fst he
  change wx.1 + P.guard e.bits * x.val + _ = wx.1 + P.guard e.bits * y.val + _ at hx
  apply ZMod.val_injective _
  exact (Nat.mul_left_cancel_iff (P.guard_pos _)).1 (Nat.add_left_cancel (Nat.add_right_cancel hx))

theorem AtUnshifted.reconstruct (ha : AtUnshifted P τ e t a) :
    valuesOfRoot P e (P.tag t a) (wrap P e.xs a) (wrap P e.ys a) (actualX P e a) =
      (e.xs.value a, e.ys.value a) := by
  refine Prod.ext (packActual_actual P e.xs a) ?_
  exact (congrArg (fun y : ZMod (P.prime e.bits) ↦ packActual P e.ys (wrap P e.ys a) y)
    ha.y_eq.symm).trans (packActual_actual P e.ys a)

/-- In particular, even without any color separation there are at most two
candidate pairs of raw own readings once wrappers, tags and poses are fixed. -/
theorem card_values_le_two (P : SitePlan) (e : Link) (i j n : ℕ) (qx qy : Pose) (wx wy : ℕ × ℕ)
    (hA : slope P e i ≠ 0) (hB : slope P e j ≠ 0) (hAB : slope P e i + slope P e j ≠ 0) :
    ((row P e i j n qx qy).image (valuesOfRoot P e i wx wy)).card ≤ 2 :=
  Finset.card_image_le.trans (card_row_le_two P e i j n qx qy hA hB hAB)

theorem values_mem_image (hn : a + b = n) (ha : AtUnshifted P τ e t a) (hb : AtUnshifted P τ e u b) :
    (e.xs.value a, e.ys.value a) ∈
      (row P e (P.tag t a) (P.tag u b) n (pose P e.xs a b) (pose P e.ys a b)).image
        (valuesOfRoot P e (P.tag t a) (wrap P e.xs a) (wrap P e.ys a)) :=
  Finset.mem_image.mpr ⟨_, actual_mem_fiber hn ha hb, ha.reconstruct⟩

/-- Collision on the own end: two DISTINCT roots of this literal fiber have the
same natural color in the site's key. No choice or ordering of roots is involved. -/
def ownCollision (P : SitePlan) (e : Link) (i j : ℕ) (X Y : ZMod (P.prime e.bits)) : Prop :=
  ∃ x ∈ E66Parabola.fiber (slope P e i) (slope P e j) X Y,
    ∃ y ∈ E66Parabola.fiber (slope P e i) (slope P e j) X Y,
      x ≠ y ∧ P.color e i x.val = P.color e i y.val

/-- Exact `PrimeColor.BadLeft` test for the host, undoing the normalization in
its color argument. Holds for *every* natural-valued `SitePlan.color`. -/
theorem ownCollision_iff_badLeft_native (P : SitePlan) (e : Link) (i j : ℕ)
    (X Y : ZMod (P.prime e.bits)) (hA : slope P e i ≠ 0) :
    ownCollision P e i j X Y ↔ PrimeColor.BadLeft (fun z ↦ P.color e i (z * slope P e i).val)
      (slope P e i) (slope P e j) X Y := by
  simp only [ownCollision, PrimeColor.BadLeft, div_mul_cancel₀ _ hA]

/-- In the normalized prime-grid implementation, the key stores the `Fin` color
as a natural. The host's bad-row predicate is *equivalent* to the separator's test. -/
theorem ownCollision_iff_badLeft (P : SitePlan) (e : Link) (i j : ℕ) (X Y : ZMod (P.prime e.bits))
    {k : ℕ} (col : ZMod (P.prime e.bits) → Fin k)
    (hcol : ∀ x : ZMod (P.prime e.bits), P.color e i x.val = (col (x / slope P e i)).val) :
    ownCollision P e i j X Y ↔ PrimeColor.BadLeft col (slope P e i) (slope P e j) X Y := by
  simp only [ownCollision, PrimeColor.BadLeft, hcol, Fin.val_inj]

/-- The same bridge for the other end of an ordered row, by actually reversing that row. -/
theorem ownCollision_swap_iff_badRight (P : SitePlan) (e : Link) (i j : ℕ) (X Y : ZMod (P.prime e.bits))
    {k : ℕ} (col : ZMod (P.prime e.bits) → Fin k)
    (hcol : ∀ x : ZMod (P.prime e.bits), P.color e j x.val = (col (x / slope P e j)).val) :
    ownCollision P e j i X Y ↔ PrimeColor.BadRight col (slope P e i) (slope P e j) X Y :=
  (ownCollision_iff_badLeft P e j i X Y col hcol).trans PrimeColor.badRight_iff_swap.symm

/-- Exactly on a good row, equality of the natural colors identifies a root. -/
theorem not_ownCollision_iff (P : SitePlan) (e : Link) (i j : ℕ) (X Y : ZMod (P.prime e.bits)) :
    ¬ownCollision P e i j X Y ↔ Set.InjOn (fun x : ZMod (P.prime e.bits) ↦ P.color e i x.val)
      (E66Parabola.fiber (slope P e i) (slope P e j) X Y : Set (ZMod (P.prime e.bits))) := by
  constructor
  · intro h x hx y hy hc
    by_contra hne
    exact h ⟨x, hx, y, hy, hne, hc⟩
  · rintro h ⟨x, hx, y, hy, hne, hc⟩
    exact hne (h hx hy hc)

/-- Bad row on this instance, determined by the two actual tags and two actual poses. -/
abbrev collisionAt (P : SitePlan) (e : Link) (t u n a b : ℕ) : Prop :=
  ownCollision P e (P.tag t a) (P.tag u b) (targetX P e n (pose P e.xs a b))
    (targetY P e n (pose P e.ys a b))

variable {t' u' c d : ℕ} {τ' : Shift}

/-- Injective reconstruction on actual slots: no partner data needed once the own root is known. -/
theorem eq_values_of_same_root (ha : AtUnshifted P τ e t a) (hc : AtUnshifted P τ' e t' c)
    (hi : P.tag t a = P.tag t' c) (hx : wrap P e.xs a = wrap P e.xs c)
    (hy : wrap P e.ys a = wrap P e.ys c) (hr : actualX P e a = actualX P e c) :
    e.xs.value a = e.xs.value c ∧ e.ys.value a = e.ys.value c := by
  apply Prod.mk.inj
  rw [← ha.reconstruct, ← hc.reconstruct, hi, hx, hy, hr]

/-- Per-link comparison for two ordered sums of the same target. A good row is
required only for the FIRST instance and only at the OWN end. Neither equal partner
wrappers nor distinct colors of the partner's roots are assumed. -/
theorem eq_values_of_same_row (hab : a + b = n) (hcd : c + d = n)
    (ha : AtUnshifted P τ e t a) (hb : AtUnshifted P τ e u b)
    (hc : AtUnshifted P τ' e t' c) (hd : AtUnshifted P τ' e u' d)
    (hi : P.tag t a = P.tag t' c) (hj : P.tag u b = P.tag u' d)
    (hqx : pose P e.xs a b = pose P e.xs c d) (hqy : pose P e.ys a b = pose P e.ys c d)
    (hwx : wrap P e.xs a = wrap P e.xs c) (hwy : wrap P e.ys a = wrap P e.ys c)
    (hcolor : P.color e (P.tag t a) (P.dat e.xs a) = P.color e (P.tag t' c) (P.dat e.xs c))
    (hgood : ¬collisionAt P e t u n a b) :
    e.xs.value a = e.xs.value c ∧ e.ys.value a = e.ys.value c := by
  have hxc := actual_mem_fiber hcd hc hd
  rw [← hi, ← hj, ← hqx, ← hqy] at hxc
  apply eq_values_of_same_root ha hc hi hwx hwy
  apply (not_ownCollision_iff ..).mp hgood (actual_mem_fiber hab ha hb) hxc
  simpa only [actualX_val, ← hi] using hcolor

private theorem read_image_eq {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    {I J : Finset α} {id : α → β} (hi : Function.Injective id) {f g : α → γ}
    (h : I.image (fun z ↦ (id z, f z)) = J.image (fun z ↦ (id z, g z))) {s : α} (hs : s ∈ I) :
    f s = g s := by
  have hm := Finset.mem_image_of_mem (fun z ↦ (id z, f z)) hs
  rw [h] at hm
  obtain ⟨s', _, eq⟩ := Finset.mem_image.mp hm
  have h' := hi (congrArg Prod.fst eq)
  subst s'
  exact (congrArg Prod.snd eq).symm

/-- Extraction from the literal f59 encoded observations, not an extra oracle for colors. -/
theorem color_of_keyAt_eq (hk : P.keyAt t a = P.keyAt t' c) (he : e ∈ (P.layout t).links) :
    P.color e (P.tag t a) (P.dat e.xs a) = P.color e (P.tag t' c) (P.dat e.xs c) := by
  have h := congrArg (fun o : Observation ↦ o.2.2.2.2.1) ((P.keyAt_eq_iff ..).mp hk)
  exact read_image_eq Link.id_injective (f := fun l ↦ P.color l (P.tag t a) (P.dat l.xs a))
    (g := fun l ↦ P.color l (P.tag t' c) (P.dat l.xs c)) h he

theorem wrap_of_keyAt_eq (hk : P.keyAt t a = P.keyAt t' c) {s : Slot} (hs : s ∈ (P.layout t).slots) :
    wrap P s a = wrap P s c := by
  have h := congrArg (fun o : Observation ↦ o.2.2.2.1) ((P.keyAt_eq_iff ..).mp hk)
  exact read_image_eq Slot.id_injective (f := fun s ↦ wrap P s a) (g := fun s ↦ wrap P s c) h hs

/-- An equality of the two OWN integer keys supplies wrappers, own color, and own tag. -/
theorem eq_values_of_keyAt (hab : a + b = n) (hcd : c + d = n)
    (ha : AtUnshifted P τ e t a) (hb : AtUnshifted P τ e u b)
    (hc : AtUnshifted P τ' e t' c) (hd : AtUnshifted P τ' e u' d)
    (hk : P.keyAt t a = P.keyAt t' c) (hj : P.tag u b = P.tag u' d)
    (hqx : pose P e.xs a b = pose P e.xs c d) (hqy : pose P e.ys a b = pose P e.ys c d)
    (hgood : ¬collisionAt P e t u n a b) :
    e.xs.value a = e.xs.value c ∧ e.ys.value a = e.ys.value c := by
  apply eq_values_of_same_row hab hcd ha hb hc hd (SitePlan.keyAt_info hk).2.2 hj hqx hqy
  · exact wrap_of_keyAt_eq hk (Finset.mem_union_left _ (Finset.mem_image_of_mem Link.xs ha.mem))
  · exact wrap_of_keyAt_eq hk (Finset.mem_union_right _ (Finset.mem_image_of_mem Link.ys ha.mem))
  · exact color_of_keyAt_eq hk ha.mem
  · exact hgood

/-- Actual global endpoints with the host's own eras and `SitePlan.key`. This can
be applied independently to each stable link (and with the endpoint order reversed). -/
theorem eq_values_of_key (hab : a + b = n) (hcd : c + d = n)
    (ha : AtUnshifted P τ e (P.era a) a) (hb : AtUnshifted P τ e (P.era b) b)
    (hc : AtUnshifted P τ' e (P.era c) c) (hd : AtUnshifted P τ' e (P.era d) d)
    (hk : P.key a = P.key c) (hj : P.tag (P.era b) b = P.tag (P.era d) d)
    (hqx : pose P e.xs a b = pose P e.xs c d) (hqy : pose P e.ys a b = pose P e.ys c d)
    (hgood : ¬collisionAt P e (P.era a) (P.era b) n a b) :
    e.xs.value a = e.xs.value c ∧ e.ys.value a = e.ys.value c :=
  eq_values_of_keyAt hab hcd ha hb hc hd hk hj hqx hqy hgood

end E66NearRow
