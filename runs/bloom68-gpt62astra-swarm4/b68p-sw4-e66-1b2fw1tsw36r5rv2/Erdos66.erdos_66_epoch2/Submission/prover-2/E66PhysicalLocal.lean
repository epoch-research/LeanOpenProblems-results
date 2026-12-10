import Submission.E66Site
import Submission.E66LinkCount
import Submission.E66CarryProduct

/-! Local physical relations for far comparisons. The variables below are actual binary-slot
values, not native digits. In particular, no divisibility of the physical radix by `h*p`
is used, and a truncated final repeat is allowed. -/
noncomputable section
namespace E66PhysicalGraph

open E66Layout

abbrev Raw (w : ℕ) := Fin (2^w)
def read (s : Slot) (a : ℕ) : Raw s.bits := ⟨s.value a, s.value_lt _⟩

/-- A *fixed* shift-table row; different ends may even use different shift tables. -/
structure Row where
  t : ℕ
  q : ℕ
  tag : ℕ
  τ : Shift

def Row.atAddr (r : Row) (P : SitePlan) (a : ℕ) := P.idx r.t a = r.q ∧ P.tag r.t a = r.tag

def Row.rel (r : Row) (P : SitePlan) (e : Link) (x y : Raw e.bits) : Prop :=
  P.curve r.τ r.t r.q r.tag e
    (E66Slot.data (P.guard e.bits) (P.prime e.bits) x.val)
    (E66Slot.data (P.guard e.bits) (P.prime e.bits) y.val)

def Row.tests (r : Row) (P : SitePlan) (tested : Finset Link) (a : ℕ) : Prop :=
  ∀ e ∈ tested, r.rel P e (read e.xs a) (read e.ys a)

theorem Row.tests_iff (r : Row) (P : SitePlan) {a : ℕ} (h : r.atAddr P a) :
    r.tests P (P.layout r.t).links a ↔ P.allowedAt r.τ r.t a := by
  unfold SitePlan.allowedAt
  rw [h.1, h.2]
  rfl

abbrev FieldAt (P : SitePlan) (w : ℕ) := ZMod (P.prime w)
instance fieldAtPrime (P : SitePlan) (w : ℕ) : Fact (P.prime w).Prime := ⟨P.isPrime w⟩

def digit (P : SitePlan) {w : ℕ} (v : Raw w) : FieldAt P w :=
  (E66Slot.data (P.guard w) (P.prime w) v.val : ℕ)

def Row.slope (r : Row) (P : SitePlan) (e : Link) : FieldAt P e.bits := P.denom e r.tag
def Row.off (r : Row) (P : SitePlan) (e : Link) : FieldAt P e.bits := P.offset r.τ r.t r.q r.tag e

theorem Row.equation (r : Row) (P : SitePlan) {e : Link} {x y : Raw e.bits}
    (hu : r.slope P e ≠ 0) (hr : r.rel P e x y) :
    digit P y = digit P x ^ 2 / r.slope P e + r.off P e := by
  have h := (ZMod.natCast_eq_natCast_iff ..).2 hr
  push_cast at h
  change r.slope P e * digit P y = digit P x ^ 2 + r.slope P e * r.off P e at h
  field_simp [hu]
  linear_combination h

def repeats (P : SitePlan) (w : ℕ) := 1 + 2^w / (P.guard w * P.prime w)
abbrev Wrapper (P : SitePlan) (w : ℕ) := Fin (repeats P w) × Fin (P.guard w)
def wrappers (P : SitePlan) (w : ℕ) := repeats P w * P.guard w

def wrapper (P : SitePlan) {w : ℕ} (v : Raw w) : Wrapper P w :=
  (⟨E66Slot.coarse (P.guard w) (P.prime w) v.val, by
    have := Nat.div_le_div_right (c := P.guard w * P.prime w) v.isLt.le
    unfold repeats E66Slot.coarse; omega⟩,
   ⟨E66Slot.pad (P.guard w) v.val, Nat.mod_lt _ (P.guard_pos _)⟩)

@[simp] theorem card_wrapper (P : SitePlan) (w : ℕ) : Fintype.card (Wrapper P w) = wrappers P w := by
  simp [wrappers]

theorem raw_ext (P : SitePlan) {w : ℕ} {u v : Raw w}
    (hd : digit P u = digit P v) (hw : wrapper P u = wrapper P v) : u = v := by
  have hd' := congrArg ZMod.val hd
  have ltD (z : Raw w) : E66Slot.data (P.guard w) (P.prime w) z.val < P.prime w := Nat.mod_lt _ (P.isPrime w).pos
  simp only [digit, ZMod.val_natCast_of_lt (ltD _)] at hd'
  exact Fin.ext (E66Slot.key_injective (P.guard w) (P.prime w) (Prod.ext
    (congrArg (fun k : Wrapper P w => k.1.val) hw) (Prod.ext
      (congrArg (fun k : Wrapper P w => k.2.val) hw) hd')))

/-- Lifting a field solution set pays only for the pad and repeat of this raw slot. -/
theorem lift_le (P : SitePlan) {w : ℕ} (S : Set (Raw w)) (Z : Set (FieldAt P w))
    (h : Set.MapsTo (digit P) S Z) : S.ncard ≤ Z.ncard * wrappers P w := by
  have H := Set.ncard_le_ncard_of_injOn (s := S) (t := Z ×ˢ (Set.univ : Set (Wrapper P w)))
    (fun v => (digit P v, wrapper P v)) (fun v hv => ⟨h hv, Set.mem_univ _⟩)
    (fun _ _ _ _ he => raw_ext P (congrArg Prod.fst he) (congrArg Prod.snd he))
  simpa [Set.ncard_prod, wrappers] using H

structure BiDeg {A B : Type*} (R : A → B → Prop) (b : ℕ) : Prop where
  row : E66LinkCount.OutDegreeLE R b
  col : E66LinkCount.OutDegreeLE (fun y x => R x y) b

theorem BiDeg.mono {A B : Type*} {R : A → B → Prop} {c b : ℕ} (hr : BiDeg R c) (h : c ≤ b) :
    BiDeg R b := ⟨fun x => (hr.row x).trans h, fun y => (hr.col y).trans h⟩
theorem BiDeg.flip {A B : Type*} {R : A → B → Prop} {b : ℕ} (hr : BiDeg R b) :
    BiDeg (fun y x => R x y) b := ⟨hr.col, hr.row⟩

theorem BiDeg.pull {A B U V : Type*} [Finite U] [Finite V] {R : U → V → Prop} {b : ℕ}
    (hr : BiDeg R b) {f : A → U} {g : B → V} (hf : Function.Injective f) (hg : Function.Injective g) :
    BiDeg (fun x y => R (f x) (g y)) b := by
  constructor
  · intro x; exact (Set.ncard_le_ncard_of_injOn g (t := {v | R (f x) v}) (fun _ h => h) hg.injOn).trans (hr.row _)
  · intro y; exact (Set.ncard_le_ncard_of_injOn f (t := {u | R u (g y)}) (fun _ h => h) hf.injOn).trans (hr.col _)

/-- Pointwise bound, uniform in the two row addresses and the vertical shifts. -/
theorem Row.biDeg (r : Row) (P : SitePlan) (e : Link) (hu : r.slope P e ≠ 0) :
    BiDeg (r.rel P e) (2 * wrappers P e.bits) := by
  constructor
  · intro x
    have H := lift_le P {y | r.rel P e x y} {digit P x ^ 2 / r.slope P e + r.off P e}
      (fun _ hy => r.equation P hu hy)
    simp only [Set.ncard_singleton, one_mul] at H; omega
  · intro y
    apply (lift_le P _ {x : FieldAt P e.bits | x ^ 2 / r.slope P e = digit P y - r.off P e} ?_).trans
      (Nat.mul_le_mul_right _ (E66Cycle.ncard_parabola_fiber _ _ hu))
    intro x hx
    exact eq_sub_of_add_eq (r.equation P hu hx).symm

/-- Read the two aligned half chunks in a single raw word. -/
def halves (h : ℕ) (v : Raw (h+h)) : Raw h × Raw h :=
  (⟨v.val % 2^h, Nat.mod_lt _ (pow_pos (by decide) _)⟩,
   ⟨v.val / 2^h, (Nat.div_lt_iff_lt_mul (pow_pos (by decide) _)).2 (by simpa [pow_add] using v.isLt)⟩)

theorem halves_injective (h : ℕ) : Function.Injective (halves h) := by
  intro u v he; apply Fin.ext
  simpa [halves, Nat.mod_add_div] using congrArg (fun k : Raw h × Raw h => k.1.val + 2^h*k.2.val) he

/-- The half coordinates above are the *actual two ordinary slots* at every bit position. -/
theorem halves_read (lo h a : ℕ) : halves h (read ⟨lo,h+h⟩ a) =
    (read ⟨lo,h⟩ a, read ⟨lo+h,h⟩ a) := by
  have hs := Slot.value_split lo h h a
  have hl : (Slot.mk lo h).value a < 2^h := (Slot.mk lo h).value_lt a
  apply Prod.ext <;> apply Fin.ext
  · change (Slot.mk lo (h+h)).value a % 2^h = _
    rw [hs, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hl]; rfl
  · change (Slot.mk lo (h+h)).value a / 2^h = _
    rw [hs, Nat.add_mul_div_left _ _ (pow_pos (by decide) _), Nat.div_eq_of_lt hl, Nat.zero_add]; rfl

/-- Works unchanged for two unrelated multivalued half-link relations (including inverses). -/
theorem halves_biDeg {h b c : ℕ} {R S : Raw h → Raw h → Prop} (hr : BiDeg R b) (hs : BiDeg S c) :
    BiDeg (fun u v : Raw (h+h) => R (halves h u).1 (halves h v).1 ∧ S (halves h u).2 (halves h v).2) (b*c) :=
  (BiDeg.mk (hr.row.prod hs.row) (hr.col.prod hs.col)).pull (halves_injective _) (halves_injective _)

/-- A surviving physical edge. `two` groups two adjacent old tests, not a parabola over
an invented larger field. `reverse` is scan orientation, not a change in the site test. -/
inductive NativeEdge (P : SitePlan) (r : Row) (keep : Finset Link) (U : ℕ) : Slot → Slot → Prop
  | one (e : Link) (mem : e ∈ keep) (unit : r.slope P e ≠ 0) (cap : wrappers P e.bits ≤ U) :
      NativeEdge P r keep U e.xs e.ys
  | two (x y h : ℕ) (lo : (⟨x,y,h⟩ : Link) ∈ keep) (hi : (⟨x+h,y+h,h⟩ : Link) ∈ keep)
      (unitLo : r.slope P ⟨x,y,h⟩ ≠ 0) (unitHi : r.slope P ⟨x+h,y+h,h⟩ ≠ 0)
      (cap : wrappers P h ≤ U) : NativeEdge P r keep U ⟨x,h+h⟩ ⟨y,h+h⟩
  | reverse {s t} : NativeEdge P r keep U s t → NativeEdge P r keep U t s

theorem NativeEdge.spec {P : SitePlan} {r : Row} {keep : Finset Link} {U : ℕ} {s t : Slot}
    (e : NativeEdge P r keep U s t) :
    ∃ R : Raw s.bits → Raw t.bits → Prop, BiDeg R ((2*U)^2) ∧
      ∀ a, r.tests P keep a → R (read s a) (read t a) := by
  induction e with
  | one e hm hu hcap =>
    exact ⟨_, (r.biDeg P e hu).mono ((Nat.mul_le_mul_left 2 hcap).trans (Nat.le_self_pow (by decide) _)), fun _ ha => ha _ hm⟩
  | two x y h hl hh ul uh hc =>
    have H := halves_biDeg (r.biDeg P ⟨x,y,h⟩ ul) (r.biDeg P ⟨x+h,y+h,h⟩ uh)
    refine ⟨_, H.mono (by simpa only [pow_two] using Nat.mul_le_mul (Nat.mul_le_mul_left 2 hc) (Nat.mul_le_mul_left 2 hc)), ?_⟩
    intro a ha
    dsimp only
    rw [halves_read, halves_read]
    exact ⟨ha _ hl, ha _ hh⟩
  | reverse _ ih =>
    obtain ⟨R,hd,he⟩ := ih
    exact ⟨_, hd.flip, he⟩

end E66PhysicalGraph
