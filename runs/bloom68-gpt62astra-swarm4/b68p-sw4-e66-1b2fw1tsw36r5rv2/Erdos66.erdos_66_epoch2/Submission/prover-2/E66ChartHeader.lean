import Submission.E66PrimeChart

/-! # An actual bounded header for macro, raw gap, guards and interval bounds

`read` samples the target and all clipped site cutoffs; no native field-data digit is
exposed on a stable slot. `card_read` bounds the number of all headers by lengths of
the raw atoms, not their absolute bit positions. The root tables in `card_key_sets`
are *in addition* to this header and are indexed only by the wide tag and 16 poses.
-/
set_option autoImplicit false
noncomputable section
namespace E66ChartHeader
open Finset

/-- The divisor at the start of a bit interval and its radix. For an f58 `Slot s`,
use `unit=2^s.start`, `width=s.radix`, whence `value` is literally `s.value`. -/
structure Atom where
  unit : ℕ
  width : ℕ
  positive : 0<width

def Atom.value (s : Atom) (a : ℕ) : ℕ := (a/s.unit)%s.width
@[simp] theorem Atom.value_lt (s : Atom) (a : ℕ) : s.value a<s.width := Nat.mod_lt _ s.positive

structure Native extends Atom where
  h : ℕ
  p : ℕ
  hpos : 0<h
  ppos : 0<p

/-- Covers both possible outgoing physical carries, including a partial top repeat. -/
def Native.cap (s : Native) := 2*(s.width/(s.h*s.p)+1)

theorem Native.coarse_lt (s : Native) (D : ℕ) (hD : D<s.width) (c : Fin 2) :
    (D+s.width*c.val)/(s.h*s.p)<s.cap := by
  have ho : D+s.width*c.val < 2*s.width := by
    fin_cases c <;> simp <;> omega
  have hh := Nat.lt_mul_div_succ s.width (Nat.mul_pos s.hpos s.ppos)
  rw [Nat.div_lt_iff_lt_mul (Nat.mul_pos s.hpos s.ppos)]
  apply ho.trans_le
  calc
    2*s.width ≤ 2*((s.h*s.p)*(s.width/(s.h*s.p)+1)) := Nat.mul_le_mul_left _ hh.le
    _ = s.cap*(s.h*s.p) := by unfold Native.cap; ring

abbrev Wrapper (s : Native) := Fin s.h × Fin s.cap

def Native.read (s : Native) (n : ℕ) (c : Fin 2) : Wrapper s :=
  let T := s.value n + s.width*c.val
  (⟨T%s.h,Nat.mod_lt _ s.hpos⟩,⟨T/(s.h*s.p),s.coarse_lt _ (s.value_lt n) c⟩)

theorem Native.read_eq (s : Native) (n : ℕ) (c : Fin 2) :
    (((s.read n c).1.val,(s.read n c).2.val) : ℕ × ℕ) =
      E66ChartDigits.header s.h s.p (s.value n+s.width*c.val) := rfl

variable {A S : Type*}
/-- The target and the O(1) nonconstant cutoff words all use this same representation.
The physical bound `F=W` itself is a fixed chart constant, not an additional sample. -/
abbrev Word (top : ℕ) (a : A → Atom) (s : S → Native) :=
  Fin top × ((i : A) → Fin (a i).width) × ((i : S) → Fin 2 → Wrapper (s i))

abbrev Head (m top B : ℕ) (a : A → Atom) (s : S → Native) :=
  Fin m × (Fin B → Word top a s)

/-- Reading a word known to be ≤L. `q` = the *larger* physical macroperiod. -/
def word (L q x : ℕ) (hx : x≤L) (a : A → Atom) (s : S → Native) : Word (L/q+1) a s :=
  (⟨x/q,Nat.lt_succ_of_le (Nat.div_le_div_right hx)⟩,fun i ↦ ⟨(a i).value x,(a i).value_lt x⟩,
    fun i ↦ (s i).read x)

/-- Supply the target itself (once) among the samples, as well as the interval
boundaries. `min` makes this total even off the target band. On the band use `L=2N+1`. -/
def read {m B : ℕ} (hm : 0 < m) (L q n : ℕ) (samples : Fin B → ℕ) (a : A → Atom) (s : S → Native) :
    Head m (L/q+1) B a s :=
  (⟨n%m,Nat.mod_lt _ hm⟩,fun j ↦ word L q (min (samples j) L) (min_le_right ..) a s)

theorem card_head [Fintype A] [Fintype S] [DecidableEq A] [DecidableEq S] (m top B : ℕ) (a : A → Atom) (s : S → Native) :
    Fintype.card (Head m top B a s) =
      m*(top*((∏ i, (a i).width)*∏ i, ((s i).h*(s i).cap)^2))^B := by
  classical simp only [Head,Word,Wrapper,Fintype.card_prod,Fintype.card_pi,Fintype.card_fin,
    prod_const,card_univ]

open Classical in
theorem card_read [Fintype A] [Fintype S] [DecidableEq A] [DecidableEq S]
    {m B : ℕ} (hm : 0 < m) (L q : ℕ) (samples : ℕ → Fin B → ℕ) (a : A → Atom) (s : S → Native)
    (band : Finset ℕ) :
    (band.image (fun n ↦ read hm L q n (samples n) a s)).card ≤
      m*((L/q+1)*((∏ i, (a i).width)*∏ i, ((s i).h*(s i).cap)^2))^B :=
  (card_le_univ _).trans_eq (card_head ..)

open Classical E66PrimeChart E66ProfileCode in
/-- Explicit complete bound for one chart: no small-image hypothesis about a black-box
header is needed. `B` words consist of the target and cutoff words. `cuts i` counts
the native comparison flags per endpoint (can include the constant slot truncation).
All powers of guard/repeat/raw sizes occur only in the first, public factor. -/
theorem card_primitive_sets {I V : Type*} [Fintype I] [Fintype A] [Fintype S]
    [DecidableEq A] [DecidableEq S]
    (p cL cR cuts : I → ℕ) [∀ i, Fact (p i).Prime] {m B : ℕ} (hm : 0 < m)
    (a : A → Atom) (s : S → Native) (L Q : ℕ) (samples : ℕ → Fin B → ℕ)
    (band : Finset ℕ) (menu : Head m (L/Q+1) B a s → Finset V)
    (addr : Head m (L/Q+1) B a s → V → I → Addr m)
    (frames : ℕ → (i : I) → Frame (p i) m (cL i) (cR i) (cuts i))
    (hp : ∀ i, p i≠2)
    (ha : ∀ n∈band, ∀ i z, (frames n i).left z≠0 ∧ (frames n i).right z≠0 ∧
      (frames n i).left z + (frames n i).right z ≠ 0)
    (emit : Head m (L/Q+1) B a s → Table (fun _ : I ↦ Addr m)
      (fun i ↦ Glyph (cL i) (cR i) (cuts i)) (fun _ ↦ 2) →
      V → ((i : I) → Glyph (cL i) (cR i) (cuts i)) → Finset (ℕ × ℕ)) :
    let H := fun n ↦ read hm L Q n (samples n) a s
    let R := fun n i ↦ (frames n i).roots
    let O := fun n i ↦ (frames n i).glyph
    (band.image (fun n ↦ join (menu (H n)) (addr (H n)) (R n) (O n)
      (emit (H n) (observe (fun _ ↦ 2) (R n) (O n))))).card ≤
      (m*((L/Q+1)*((∏ i, (a i).width)*∏ i, ((s i).h*(s i).cap)^2))^B) *
      ∏ i, ((cL i*cR i*(6*3^(cuts i)*3^(cuts i))^2+1)^2)^(16*m) :=
  (card_key_sets p cL cR cuts m band _ menu addr frames hp ha emit).trans
    (Nat.mul_le_mul_right _ (card_read hm L Q samples a s band))

end E66ChartHeader
