import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sym.Sym2
import Mathlib.Algebra.BigOperators.Group.Finset.Pi

/-!
# Real nonnegative weights on actual ordinary squares

A square is keyed by its unordered pair of unordered opposite-vertex pairs.
This identifies precisely the eight cyclic orientations, NOT all cycles on a
four-set: K4 has three different keys. No nonedge/chord condition is imposed.
-/
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
namespace Balance713
attribute [local instance] Classical.propDecidable
open Finset SimpleGraph
universe u
variable {V : Type u}

abbrev Rung (V : Type u) := V × V
abbrev SquareKey (V : Type u) := Sym2 (Sym2 V)

def squareKey (r s : Rung V) : SquareKey V := s(s(r.1, s.2), s(r.2, s.1))

/-- The six inequalities and four actual edges of x--y--v--u--x. -/
def IsSquare (G : SimpleGraph V) (r s : Rung V) : Prop :=
  r.1 ≠ r.2 ∧ r.1 ≠ s.1 ∧ r.1 ≠ s.2 ∧ r.2 ≠ s.1 ∧ r.2 ≠ s.2 ∧ s.1 ≠ s.2 ∧
  G.Adj r.1 r.2 ∧ G.Adj s.1 s.2 ∧ G.Adj r.1 s.1 ∧ G.Adj r.2 s.2

namespace IsSquare
variable {G : SimpleGraph V} {r s : Rung V}
theorem symm (h : IsSquare G r s) : IsSquare G s r := by
  rcases r with ⟨a,b⟩; rcases s with ⟨c,d⟩
  simp only [IsSquare] at *
  rcases h with ⟨h1,h2,h3,h4,h5,h6,e1,e2,e3,e4⟩
  exact ⟨h6,h2.symm,h4.symm,h3.symm,h5.symm,h1,e2,e1,e3.symm,e4.symm⟩
theorem swap (h : IsSquare G r s) : IsSquare G r.swap s.swap := by
  rcases r with ⟨a,b⟩; rcases s with ⟨c,d⟩
  simp only [IsSquare, Prod.swap] at *
  rcases h with ⟨h1,h2,h3,h4,h5,h6,e1,e2,e3,e4⟩
  exact ⟨h1.symm,h5,h4,h3,h2,h6.symm,e1.symm,e2.symm,e4,e3⟩
theorem transpose (h : IsSquare G r s) : IsSquare G (r.1,s.1) (r.2,s.2) := by
  rcases h with ⟨h1,h2,h3,h4,h5,h6,e1,e2,e3,e4⟩
  exact ⟨h2,h1,h3,h4.symm,h6,h5,e3,e4,e1,e2⟩
end IsSquare

@[simp] theorem squareKey_symm (r s : Rung V) : squareKey s r = squareKey r s := by
  simp only [squareKey, Sym2.eq_iff]; tauto
@[simp] theorem squareKey_swap (r s : Rung V) : squareKey r.swap s.swap = squareKey r s := by
  exact Sym2.eq_swap
@[simp] theorem squareKey_transpose (r s : Rung V) :
    squareKey (r.1,s.1) (r.2,s.2) = squareKey r s := by
  simp only [squareKey, Sym2.eq_iff]; tauto

noncomputable def orientations [Fintype V] (G : SimpleGraph V) : Finset (Rung V × Rung V) :=
  {p | IsSquare G p.1 p.2}
noncomputable def squares [Fintype V] (G : SimpleGraph V) : Finset (SquareKey V) :=
  (orientations G).image (fun p => squareKey p.1 p.2)

/-- The eight and only eight orientations of an actual square. -/
noncomputable def orbit (r s : Rung V) : Finset (Rung V × Rung V) := by
  classical
  exact {(r,s), (r.swap,s.swap), (s,r), (s.swap,r.swap),
    ((r.1,s.1),(r.2,s.2)), ((s.1,r.1),(s.2,r.2)),
    ((r.2,s.2),(r.1,s.1)), ((s.2,r.2),(s.1,r.1))}

theorem key_eq_iff_mem_orbit (r s a b : Rung V) :
    squareKey a b = squareKey r s ↔ (a,b) ∈ orbit r s := by
  classical
  rcases r with ⟨r₀,r₁⟩; rcases s with ⟨s₀,s₁⟩
  rcases a with ⟨a₀,a₁⟩; rcases b with ⟨b₀,b₁⟩
  constructor
  · intro h
    simp only [squareKey, Sym2.eq_iff] at h
    rcases h with (⟨(⟨rfl,rfl⟩ | ⟨rfl,rfl⟩), (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)⟩ |
      ⟨(⟨rfl,rfl⟩ | ⟨rfl,rfl⟩), (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)⟩) <;> simp [orbit, Prod.swap]
  · intro h
    simp only [orbit, mem_insert, mem_singleton] at h
    rcases h with h | h | h | h | h | h | h | h <;>
      cases h <;> simp [squareKey]

theorem orbit_isSquare {G : SimpleGraph V} {r s : Rung V} (h : IsSquare G r s)
    {p : Rung V × Rung V} (hp : p ∈ orbit r s) : IsSquare G p.1 p.2 := by
  classical
  simp only [orbit, mem_insert, mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h
  · exact h.swap
  · exact h.symm
  · exact h.swap.symm
  · exact h.transpose
  · exact h.transpose.swap
  · exact h.transpose.symm
  · exact h.transpose.swap.symm

theorem orbit_card {G : SimpleGraph V} {r s : Rung V} (h : IsSquare G r s) :
    (orbit r s).card = 8 := by
  classical
  rcases r with ⟨a,b⟩; rcases s with ⟨c,d⟩
  rcases h with ⟨h1,h2,h3,h4,h5,h6,_⟩
  simp [orbit, Prod.swap, h1, h2, h3, h4, h5, h6, Ne.symm h1, Ne.symm h2,
    Ne.symm h3, Ne.symm h4, Ne.symm h5, Ne.symm h6]

theorem fiber_eq_orbit [Fintype V] {G : SimpleGraph V} {r s : Rung V}
    (h : IsSquare G r s) :
    ((orientations G).filter (fun p => squareKey p.1 p.2 = squareKey r s)) = orbit r s := by
  classical
  ext p
  simp only [mem_filter, orientations, mem_univ, true_and]
  exact ⟨fun hp => (key_eq_iff_mem_orbit r s p.1 p.2).mp hp.2,
    fun hp => ⟨orbit_isSquare h hp, (key_eq_iff_mem_orbit r s p.1 p.2).mpr hp⟩⟩

/-- Real square weights; values off the finite actual-square set are ignored. -/
structure SquareWeight (G : SimpleGraph V) where
  weight : SquareKey V → ℝ
  nonneg : ∀ q, 0 ≤ weight q

namespace SquareWeight
variable [Fintype V] {G : SimpleGraph V} (w : SquareWeight G)

noncomputable def mass : ℝ := ∑ q ∈ squares G, w.weight q
noncomputable def kernel (r s : Rung V) : ℝ := by
  classical
  exact if IsSquare G r s then w.weight (squareKey r s) else 0
noncomputable def load (r : Rung V) : ℝ := ∑ s, w.kernel r s
noncomputable def transition (r s : Rung V) : ℝ := w.kernel r s / w.load r

@[simp] theorem kernel_symm (r s : Rung V) : w.kernel s r = w.kernel r s := by
  classical
  simp only [kernel, squareKey_symm]
  congr 1
  exact propext ⟨IsSquare.symm, IsSquare.symm⟩
@[simp] theorem kernel_swap (r s : Rung V) : w.kernel r.swap s.swap = w.kernel r s := by
  classical
  simp only [kernel, squareKey_swap]
  congr 1
  exact propext ⟨fun h => by simpa using h.swap, IsSquare.swap⟩

theorem kernel_nonneg (r s : Rung V) : 0 ≤ w.kernel r s := by
  classical
  unfold kernel
  split_ifs <;> [exact w.nonneg _; exact le_rfl]
theorem load_nonneg (r : Rung V) : 0 ≤ w.load r :=
  sum_nonneg (fun s _ => w.kernel_nonneg r s)
theorem mass_nonneg : 0 ≤ w.mass := sum_nonneg (fun q _ => w.nonneg q)
theorem transition_nonneg (r s : Rung V) : 0 ≤ w.transition r s :=
  div_nonneg (w.kernel_nonneg r s) (w.load_nonneg r)
theorem kernel_le_load (r s : Rung V) : w.kernel r s ≤ w.load r :=
  single_le_sum (fun a _ => w.kernel_nonneg r a) (mem_univ s)
theorem kernel_pos_square {r s : Rung V} (h : 0 < w.kernel r s) : IsSquare G r s := by
  classical
  by_contra hn
  simp [kernel, hn] at h

theorem total_kernel : (∑ r, ∑ s, w.kernel r s) = 8 * w.mass := by
  classical
  have hf : ∀ q ∈ squares G,
      (((orientations G).filter (fun p => squareKey p.1 p.2 = q)).card : ℝ) = 8 := by
    intro q hq
    obtain ⟨⟨r,s⟩, hp, rfl⟩ := mem_image.mp hq
    have h : IsSquare G r s := by simpa only [orientations, mem_filter, mem_univ, true_and] using hp
    rw [fiber_eq_orbit h, orbit_card h]
    norm_num
  have hfiber := Finset.sum_fiberwise_of_maps_to'
    (s := orientations G) (t := squares G) (g := fun p => squareKey p.1 p.2)
    (fun p hp => mem_image_of_mem _ hp) w.weight
  simp only [sum_const, nsmul_eq_mul] at hfiber
  have hsum : (∑ p ∈ orientations G, w.weight (squareKey p.1 p.2)) = 8 * w.mass := by
    rw [← hfiber]
    rw [mass, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q hq
    rw [hf q hq]
  simpa only [orientations, sum_filter, Fintype.sum_prod_type, kernel] using hsum

theorem total_load : (∑ r, w.load r) = 8 * w.mass := w.total_kernel

@[simp] theorem load_swap (r : Rung V) : w.load r.swap = w.load r := by
  have h := (Equiv.prodComm V V).sum_comp (fun s => w.kernel r.swap s)
  simpa only [Equiv.prodComm_apply, w.kernel_swap, load] using h.symm

/-- Zero loads have no positive outgoing squares: no division by a nonpositive load. -/
theorem kernel_zero_of_load_zero {r : Rung V} (hr : w.load r = 0) (s : Rung V) :
    w.kernel r s = 0 := le_antisymm (by simpa [hr] using w.kernel_le_load r s)
      (w.kernel_nonneg r s)

theorem load_pos_adj {r : Rung V} (hr : 0 < w.load r) : G.Adj r.1 r.2 := by
  obtain ⟨s, _, hs⟩ := (Finset.sum_pos_iff_of_nonneg (fun s _ => w.kernel_nonneg r s)).mp hr
  exact (w.kernel_pos_square hs).2.2.2.2.2.2.1

theorem transition_pos_square {r s : Rung V} (h : 0 < w.transition r s) : IsSquare G r s := by
  have hk : 0 < w.kernel r s := (div_pos_iff.mp h).resolve_right (by
    intro hn; exact not_lt_of_ge (w.kernel_nonneg r s) hn.1) |>.1
  exact w.kernel_pos_square hk

theorem flow (r s : Rung V) : w.load r * w.transition r s = w.kernel r s := by
  by_cases h : w.load r = 0
  · simp [transition, h, w.kernel_zero_of_load_zero h s]
  · exact mul_div_cancel₀ _ h

theorem detailed_balance (r s : Rung V) :
    w.load r * w.transition r s = w.load s * w.transition s r := by
  rw [w.flow, w.flow, w.kernel_symm]

theorem stationary (s : Rung V) : (∑ r, w.load r * w.transition r s) = w.load s := by
  simp_rw [w.flow, w.kernel_symm]; rfl

theorem row_sum {r : Rung V} (hr : 0 < w.load r) : (∑ s, w.transition r s) = 1 := by
  simp only [transition, ← sum_div]
  change w.load r / w.load r = 1
  exact div_self (ne_of_gt hr)

theorem row_sum_le_one (r : Rung V) : (∑ s, w.transition r s) ≤ 1 := by
  by_cases hr : w.load r = 0
  · simp [transition, hr]
  · exact le_of_eq (w.row_sum (lt_of_le_of_ne (w.load_nonneg r) (Ne.symm hr)))

/-- The actual finite state space: oriented positive-load physical edges. -/
abbrev PositiveRung := {r : Rung V // 0 < w.load r}
noncomputable instance : Fintype w.PositiveRung := Fintype.ofFinite _
noncomputable def pi (r : w.PositiveRung) : ℝ := w.load r / (8 * w.mass)

end SquareWeight
end Balance713
