import Submission.E66ProfileCode
import Submission.E66ChartDigits
import Submission.E66Parabola

/-! # Stable prime-field links in a primitive integer key chart

`physical_pair_iff` checks an actual two-slot, two-parabola link from its one local
row. The observation does not retain either hidden target digit, either integer root,
or a coefficient per primitive chart record. `card_key_sets` specializes sparse-table
coding to these actual root fibers; it is uniform in all public non-stable sectors.
-/
set_option autoImplicit false
noncomputable section
namespace E66PrimeChart
open Finset E66ChartDigits E66ProfileCode

/-- Both outgoing slot carries and carries out of the bottom pads. Incoming physical
carries are used in the pad sum, not as extra table indices. -/
abbrev Addr (m : ℕ) := Fin m × (Fin 2 × Fin 2) × (Fin 2 × Fin 2)
abbrev Pose := Fin 2 × Fin 2

structure SlotTarget (k : ℕ) where
  W : ℕ
  h : ℕ
  D : ℕ
  /-- Physical slot digits of the chosen interval endpoints. Can include `W` itself
  to test truncated last repeats. -/
  cut : Fin k → ℕ

def SlotTarget.total {k : ℕ} (s : SlotTarget k) (pose : Pose) : ℕ := s.D + s.W*pose.1

def SlotTarget.target {k : ℕ} (s : SlotTarget k) (p : ℕ) (pose : Pose) : ZMod p :=
  (↑(s.total pose / s.h) : ZMod p) - (pose.2.val : ZMod p)

/-- Paired observations from ONE and the SAME root at the two endpoints: wrap,
left-right order, and endpoint orders relative to the cut digits. -/
abbrev SlotObs (k : ℕ) := Fin 2 × Ordering × (Fin k → Ordering) × (Fin k → Ordering)
abbrev Glyph (cL cR k : ℕ) := (Fin cL × Fin cR) × SlotObs k × SlotObs k

def SlotTarget.see {p k : ℕ} [NeZero p] (s : SlotTarget k) (pose : Pose) (x y : ZMod p) : SlotObs k :=
  (⟨(x.val+y.val+pose.2)/p,bit_carry x.val_lt y.val_lt (by omega : pose.2.val≤1)⟩,
   compare x.val y.val,
   (fun j ↦ compare x.val (s.cut j / s.h % p)),(fun j ↦ compare y.val (s.cut j / s.h % p)))

/-- Both endpoints' public wrappers and the physical carry entering this slot. -/
structure Wrapper where
  r : ℕ
  r' : ℕ
  u : ℕ
  u' : ℕ
  cin : ℕ

def ordinary {p k : ℕ} (s : SlotTarget k) (q : Pose) (w : Wrapper) (x y : ZMod p) : Prop :=
  pack s.h p w.r x.val w.u + pack s.h p w.r' y.val w.u' + w.cin = s.total q

def passed (h : ℕ) (H : ℕ × ℕ) (w : Wrapper) {k : ℕ} (v : SlotObs k) : Prop :=
  accepts h H w.u w.u' w.cin w.r w.r' v.1

theorem ordinary_iff {p k : ℕ} [NeZero p] (s : SlotTarget k) (q : Pose) (w : Wrapper)
    (x y : ZMod p) (hh : 0<s.h) (he : (w.u+w.u'+w.cin)/s.h=q.2) :
    ordinary s q w x y ↔ x+y=s.target p q ∧
      passed s.h (header s.h p (s.total q)) w (s.see q x y) := by
  unfold ordinary
  rw [slot_iff hh (NeZero.pos p),he]
  dsimp only
  rw [field_iff]
  simp only [ZMod.natCast_zmod_val,SlotTarget.target,passed,SlotTarget.see]

/-- Exact application of the orientation and interval flags. No `D/h%p` is used. -/
theorem read_cuts {p k : ℕ} [NeZero p] (s : SlotTarget k) (q : Pose) (w : Wrapper)
    (x y : ZMod p) (hu : w.u<s.h) (hv : w.u'<s.h) (j : Fin k) :
    let v := s.see q x y
    let a := pack s.h p w.r x.val w.u
    let b := pack s.h p w.r' y.val w.u'
    compare a b = ((compare w.r w.r').then v.2.1).then (compare w.u w.u') ∧
    compare a (s.cut j) = ((compare w.r (s.cut j/(s.h*p))).then (v.2.2.1 j)).then (compare w.u (s.cut j%s.h)) ∧
    compare b (s.cut j) = ((compare w.r' (s.cut j/(s.h*p))).then (v.2.2.2 j)).then (compare w.u' (s.cut j%s.h)) :=
  ⟨compare_pack hu hv x.val_lt y.val_lt _ _,compare_cut hu x.val_lt _ _,compare_cut hv y.val_lt _ _⟩

/-- The prime and row/color conventions are fixed for a width cohort. For a comparison,
`right z` already uses the reflected/reduced tag at that endpoint. Only `m` such pairs
are listed. Inactive rows, other layouts, repeats and macro indices are not new tags. -/
structure Frame (p m cL cR k : ℕ) where
  xs : SlotTarget k
  ys : SlotTarget k
  left : Fin m → ZMod p
  right : Fin m → ZMod p
  /-- The argument is the actual native x. Put normalization by the chosen slope
  *inside* these adapters, as in `SitePlan.color`. -/
  colL : Fin m → ZMod p → Fin cL
  colR : Fin m → ZMod p → Fin cR

namespace Frame
variable {p m cL cR k : ℕ} [Fact p.Prime]
variable (f : Frame p m cL cR k)

def roots (q : Addr m) : Finset (ZMod p) :=
  E66Parabola.fiber (f.left q.1) (f.right q.1) (f.xs.target p q.2.1) (f.ys.target p q.2.2)

def glyph (q : Addr m) (x : ZMod p) : Glyph cL cR k :=
  let y := f.xs.target p q.2.1 - x
  ((f.colL q.1 x, f.colR q.1 y),
   f.xs.see q.2.1 x y, f.ys.see q.2.2 (x^2 / f.left q.1) (y^2 / f.right q.1))

theorem roots_le (hp : p≠2) (q : Addr m) (hl : f.left q.1≠0) (hr : f.right q.1≠0)
    (hs : f.left q.1+f.right q.1≠0) : (f.roots q).card≤2 :=
  E66Parabola.fiber_card_le_two (by rwa [ZMod.ringChar_zmod_n]) hl hr hs _ _

/-- Exact two-slot primitive: ordinary sums and actual graph membership on the left
are equivalent to the coupled prime-field root and the two `passed` tests. Coarse and
pad guards, cut comparisons and normalized colors are read in separate public tests. -/
theorem physical_pair_iff (q : Addr m) (wX wY : Wrapper) (x y x' y' : ZMod p)
    (hx : 0<f.xs.h) (hy : 0<f.ys.h)
    (hex : (wX.u+wX.u'+wX.cin)/f.xs.h = q.2.1.2) (hey : (wY.u+wY.u'+wY.cin)/f.ys.h = q.2.2.2) :
    (y=x^2/f.left q.1 ∧ y'=x'^2/f.right q.1 ∧ ordinary f.xs q.2.1 wX x x' ∧ ordinary f.ys q.2.2 wY y y') ↔
    (x∈f.roots q ∧ x'=f.xs.target p q.2.1-x ∧ y=x^2/f.left q.1 ∧ y'=x'^2/f.right q.1 ∧
      passed f.xs.h (header f.xs.h p (f.xs.total q.2.1)) wX (f.glyph q x).2.1 ∧
      passed f.ys.h (header f.ys.h p (f.ys.total q.2.2)) wY (f.glyph q x).2.2) := by
  rw [ordinary_iff _ _ _ _ _ hx hex,ordinary_iff _ _ _ _ _ hy hey]
  simp only [roots,E66Parabola.mem_fiber,glyph]
  constructor
  · rintro ⟨rfl,rfl,⟨he,hw⟩,hf,hv⟩
    have hr : x'=f.xs.target p q.2.1-x := by rw [← he]; abel
    subst x'
    exact ⟨hf,rfl,rfl,rfl,hw,hv⟩
  · rintro ⟨hf,rfl,rfl,rfl,hw,hv⟩
    exact ⟨rfl,rfl,⟨by abel,hw⟩,hf,hv⟩

end Frame

@[simp] theorem card_addr (m : ℕ) : Fintype.card (Addr m) = 16*m := by simp [Addr]; ring

/-- The cost of `k` cutoff digits is per local lookup, not per macro/wrapper cell. -/
@[simp] theorem card_glyph (a b k : ℕ) : Fintype.card (Glyph a b k) = a*b*(6*3^k*3^k)^2 := by
  have h : Fintype.card Ordering = 3 := by decide
  simp only [Glyph,SlotObs,Fintype.card_prod,Fintype.card_fin,Fintype.card_fun,h]; ring

/-- Actual sparse root-table bound for *sets of key pairs* of the primitive chart.
`menu` may sweep all high quotient pairs, raw volatile coordinates, wrappers and
carry vectors; `emit` may query arbitrary fixed tables on them. It is not given the
target `n`. All target dependence outside `head` comes only from the prime rows. -/
theorem card_key_sets {I N H V : Type*} [Fintype I] [DecidableEq H]
    (p cL cR cuts : I → ℕ) [∀ i, Fact (p i).Prime] (m : ℕ)
    (band : Finset N) (head : N → H) (menu : H → Finset V) (addr : H → V → I → Addr m)
    (frames : N → (i : I) → Frame (p i) m (cL i) (cR i) (cuts i))
    (hp : ∀ i, p i≠2)
    (ha : ∀ n∈band, ∀ i z, (frames n i).left z≠0 ∧ (frames n i).right z≠0 ∧
      (frames n i).left z + (frames n i).right z ≠ 0)
    (emit : H → Table (fun _ : I ↦ Addr m) (fun i ↦ Glyph (cL i) (cR i) (cuts i)) (fun _ ↦ 2) →
      V → ((i : I) → Glyph (cL i) (cR i) (cuts i)) → Finset (ℕ × ℕ)) :
    let R := fun n i ↦ (frames n i).roots
    let O := fun n i ↦ (frames n i).glyph
    (band.image (fun n ↦ join (menu (head n)) (addr (head n)) (R n) (O n)
      (emit (head n) (observe (fun _ ↦ 2) (R n) (O n))))).card ≤
      (band.image head).card * ∏ i, ((cL i*cR i*(6*3^(cuts i)*3^(cuts i))^2+1)^2)^(16*m) := by
  dsimp only
  simpa only [card_glyph,card_addr] using
    (card_joins band head menu addr (fun _ ↦ 2) (fun n i ↦ (frames n i).roots)
      (fun n i ↦ (frames n i).glyph) (fun n hn i q ↦ (frames n i).roots_le (hp i) q
        (ha n hn i q.1).1 (ha n hn i q.1).2.1 (ha n hn i q.1).2.2) emit)

end E66PrimeChart
