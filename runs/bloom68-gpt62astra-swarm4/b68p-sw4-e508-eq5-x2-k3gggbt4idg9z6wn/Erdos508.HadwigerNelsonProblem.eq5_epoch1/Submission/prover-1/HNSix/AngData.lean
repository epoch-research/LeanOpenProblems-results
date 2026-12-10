import Mathlib
import Submission.HNSix.AngWords

/-! # Coloring on the real lift and rigidity of a repeated pair

Angles have period 6. The hypotheses distinguish the closure exclusions
for P,D from the strictly weaker exclusion on actual E marks. `regular`
contains exactly the angles marked simultaneously at all integer shifts.
-/
namespace HNSix.Angular
open Set

structure Coloring where
  P : Set ℝ
  D : Set ℝ
  E : Set ℝ
  openP : IsOpen P
  openD : IsOpen D
  openE : IsOpen E
  denseMarks : Dense (P ∪ D ∪ E)
  perP : ∀ x : ℝ, x + 6 ∈ P ↔ x ∈ P
  perD : ∀ x : ℝ, x + 6 ∈ D ↔ x ∈ D
  perE : ∀ x : ℝ, x + 6 ∈ E ↔ x ∈ E
  adjP : ∀ x ∈ closure P, x + 1 ∉ closure P
  adjD : ∀ x ∈ closure D, x + 1 ∉ closure D
  anti : ∀ x ∈ closure P, x + 3 ∉ closure D
  adjE : ∀ x ∈ E, x + 1 ∉ E

/-- Projective separation written as exclusions from open complementary
intervals on the real lift. The endpoints are deliberately unregulated. -/
def Separated (C : Coloring) (u a : ℝ) : Prop :=
  (∀ k : ℤ, ∀ x ∈ Ioo (u + a + 3 * (k : ℝ)) (u + 3 + 3 * (k : ℝ)), x ∉ C.P) ∧
  (∀ k : ℤ, ∀ x ∈ Ioo (u + 3 * (k : ℝ)) (u + a + 3 * (k : ℝ)), x ∉ C.D)

namespace Coloring

variable (C : Coloring)

/-- Open marks may overlap. -/
def carrier : Mark → Set ℝ | .P => C.P | .D => C.D | .E => C.E
abbrev marks := C.P ∪ C.D ∪ C.E

theorem marks_iff (x : ℝ) : x ∈ C.marks ↔ ∃ m, x ∈ C.carrier m := by
  constructor
  · rintro ((h|h)|h)
    · exact ⟨.P,h⟩
    · exact ⟨.D,h⟩
    · exact ⟨.E,h⟩
  · rintro ⟨m,h⟩; cases m with
    | P => exact Or.inl (Or.inl h)
    | D => exact Or.inl (Or.inr h)
    | E => exact Or.inr h

/-- Joint regularity is derived, not assumed. -/
def regular : Set ℝ := ⋂ k : ℤ, (fun x : ℝ => x + (k : ℝ)) ⁻¹' C.marks

theorem dense_regular : Dense C.regular :=
  dense_iInter_of_isOpen
    (fun k : ℤ => ((C.openP.union C.openD).union C.openE).preimage (continuous_add_const (k : ℝ)))
    (fun k : ℤ => C.denseMarks.preimage (isOpenMap_add_right (k : ℝ)))

theorem regular_at {x : ℝ} (hx : x ∈ C.regular) (k : ℤ) : x + (k : ℝ) ∈ C.marks :=
  mem_iInter.mp hx k

theorem regular_shift {x : ℝ} (hx : x ∈ C.regular) (k : ℤ) : x + (k : ℝ) ∈ C.regular := by
  apply mem_iInter.mpr
  intro j
  simpa only [mem_preimage, Int.cast_add, add_assoc] using C.regular_at hx (k + j)

/-- Although defined using all integer translates, the regular set is a
    finite open intersection because the coloring has period six. -/
theorem regular_eq_six : C.regular = ⋂ j : Slot, (fun x : ℝ => x + (j.val:ℝ)) ⁻¹' C.marks := by
  ext x
  simp only [regular, mem_iInter, mem_preimage]
  constructor
  · intro h j
    simpa only [Int.cast_natCast] using h (j.val:ℤ)
  · intro h k
    let j : Slot := ⟨(k%6).toNat, by omega⟩
    have hj : (j.val:ℤ) = k%6 := by dsimp [j]; omega
    have hk : (k:ℝ) = (j.val:ℝ) + ((k/6:ℤ):ℝ) * 6 := by
      exact_mod_cast (show k = (j.val:ℤ) + k/6*6 by rw [hj, Int.emod_add_ediv_mul])
    have per : Function.Periodic (fun z : ℝ => z ∈ C.marks) 6 := fun z =>
      propext (by simp only [marks, mem_union, C.perP, C.perD, C.perE])
    rw [hk, ← add_assoc]
    exact (per.int_mul (k/6) (x + (j.val:ℝ))).mpr (h j)

theorem isOpen_regular : IsOpen C.regular := by
  rw [C.regular_eq_six]
  exact isOpen_iInter_of_finite fun j => ((C.openP.union C.openD).union C.openE).preimage
    (continuous_add_const (j.val:ℝ))

theorem carrier_period (m : Mark) : ∀ x : ℝ, x+6 ∈ C.carrier m ↔ x ∈ C.carrier m := by
  cases m with
  | P => exact C.perP
  | D => exact C.perD
  | E => exact C.perE

theorem closure_period (m : Mark) : ∀ x : ℝ, x+6 ∈ closure (C.carrier m) ↔ x ∈ closure (C.carrier m) := by
  have hp : (fun x : ℝ => x + 6) ⁻¹' C.carrier m = C.carrier m := Set.ext (C.carrier_period m)
  have hcl := (isOpenMap_add_right (6:ℝ)).preimage_closure_eq_closure_preimage
    (continuous_add_const _) (C.carrier m)
  rw [hp] at hcl
  exact fun x => Set.ext_iff.mp hcl x

theorem adjClosed (m : Mark) (hm : m ≠ .E) : ∀ x ∈ closure (C.carrier m), x+1 ∉ closure (C.carrier m) := by
  cases m with
  | P => exact C.adjP
  | D => exact C.adjD
  | E => exact (hm rfl).elim

theorem adjActual (m : Mark) : ∀ x ∈ C.carrier m, x+1 ∉ C.carrier m := by
  rcases eq_or_ne m .E with rfl | hne
  · exact C.adjE
  · intro x hx hy
    exact C.adjClosed m hne x (subset_closure hx) (subset_closure hy)

/-- Promote a closed condition on regular points in the *open* interval
    to all points of the *closed* interval. Positive width matters. -/
theorem extend_Icc {l r : ℝ} (hlr : l < r) {K : Set ℝ} (hK : IsClosed K)
    (h : ∀ x ∈ Ioo l r, x ∈ C.regular → x ∈ K) : Icc l r ⊆ K := by
  rw [← closure_Ioo hlr.ne]
  exact closure_minimal
    ((C.dense_regular.open_subset_closure_inter isOpen_Ioo).trans
      (closure_minimal (fun x hx => h x hx.1 hx.2) hK)) hK

/-- Lock one slot of a neighboring pair throughout the strip. Dense
    pointwise coverage by a primary letter is enough; no slot choices
    or constancy assumption are made. Both endpoints are included. -/
theorem lock_pair {l r : ℝ} (hlr : l < r) (z : ℝ) (m : Mark) (hm : m ≠ .E)
    (h : ∀ x ∈ Ioo l r, x ∈ C.regular →
      x+z ∈ C.carrier m ∨ x+z+1 ∈ C.carrier m) :
    (∀ x ∈ Icc l r, x+z ∈ closure (C.carrier m)) ∨
    (∀ x ∈ Icc l r, x+z+1 ∈ closure (C.carrier m)) := by
  let X := (fun x : ℝ => x+z) ⁻¹' closure (C.carrier m)
  let Y := (fun x : ℝ => x+z+1) ⁻¹' closure (C.carrier m)
  have hX : IsClosed X := isClosed_closure.preimage (continuous_add_const _)
  have hY : IsClosed Y := isClosed_closure.preimage ((continuous_add_const z).add_const 1)
  have hxy : Disjoint X Y := disjoint_left.mpr (fun {x} hx hy => C.adjClosed m hm (x+z) hx hy)
  have hcov : Icc l r ⊆ X ∪ Y := C.extend_Icc hlr (hX.union hY) <| by
    intro x hx hreg
    exact (h x hx hreg).imp (fun h => subset_closure h) (fun h => subset_closure h)
  exact (isPreconnected_iff_subset_of_fully_disjoint_closed isClosed_Icc).mp isPreconnected_Icc
    X Y hX hY hcov hxy

/-- A primary/E-only band cannot have length greater than 2. -/
theorem band_width {b c : ℝ} (m : Mark) (hm : m ≠ .E)
    (onBand : ∀ x ∈ Ioo b c, x ∈ C.marks → x ∈ C.carrier m ∨ x ∈ C.E) : c-b ≤ 2 := by
  by_contra! hc
  have hw : b < c-1 := by linarith
  have h : ∀ x ∈ Ioo b (c-1), x ∈ C.regular →
      x+0 ∈ C.carrier m ∨ x+0+1 ∈ C.carrier m := by
    intro x ⟨hbx, hxc⟩ hx
    have h0 : x ∈ C.marks := by simpa using C.regular_at hx 0
    have h1 : x+1 ∈ C.marks := by simpa using C.regular_at hx 1
    rcases onBand x ⟨hbx,by linarith⟩ h0 with h | h
    · exact Or.inl (by simpa)
    rcases onBand (x+1) ⟨by linarith,by linarith⟩ h1 with h' | h'
    · exact Or.inr (by simpa)
    exact (C.adjE x h h').elim
  have hb : b ∈ Icc b (c-1) := ⟨le_rfl,hw.le⟩
  have hb' : b+1 ∈ Icc b (c-1) := ⟨by linarith,by linarith⟩
  rcases C.lock_pair hw 0 m hm h with hl | hr
  · exact C.adjClosed m hm b (by simpa using hl b hb) (by simpa using hl (b+1) hb')
  · exact C.adjClosed m hm (b+1) (by simpa using hr b hb) (by simpa using hr (b+1) hb')

/-- Eliminate both long and short choices of the first projective band. -/
theorem bandwidths {u a : ℝ} (hsep : Separated C u a) : 1 ≤ a ∧ a ≤ 2 := by
  have hP := C.band_width (b:=u) (c:=u+a) .P (by decide) <| by
    intro x hx h
    have hnd := hsep.2 0 x (by simpa using hx)
    rcases h with (h | h) | h
    · exact Or.inl h
    · exact (hnd h).elim
    · exact Or.inr h
  have hD := C.band_width (b:=u+a) (c:=u+3) .D (by decide) <| by
    intro x hx h
    have hnp := hsep.1 0 x (by simpa using hx)
    rcases h with (h | h) | h
    · exact (hnp h).elim
    · exact Or.inl h
    · exact Or.inr h
  constructor <;> linarith

end Coloring
end HNSix.Angular
