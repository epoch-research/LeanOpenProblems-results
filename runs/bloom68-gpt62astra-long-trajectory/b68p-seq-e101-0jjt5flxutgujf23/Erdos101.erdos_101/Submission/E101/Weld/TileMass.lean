import Submission.E101.Weld.TileBill
import Submission.E101.Stationary.Cross

/-! # The counted pair bill is a crossing mass

One atom per **name**, including distinct names with identical marks. The
finite-bank bill is monotone under extension to the full stationary lists.
Only the two separated ports occur. -/
namespace E101.Weld
open MeasureTheory Stationary Set Finset
open scoped Classical ENNReal
noncomputable section

@[fun_prop] theorem measurable_addr (s : ℕ) : Measurable (addr s) := by unfold addr; fun_prop

def physicalTile (s : ℕ) (u : Tile) : Set CrossPlane := addr s ⁻¹' {u}

theorem measurableSet_physicalTile (s : ℕ) (u : Tile) : MeasurableSet (physicalTile s u) :=
  (measurableSet_singleton u).preimage (measurable_addr s)

theorem physicalTile_zero {s : ℕ} (hs : 0 < s) : physicalTile s (0,0) = crossSquare s := by
  ext q; have pos : (0:ℝ) < s := by exact_mod_cast hs
  simp only [physicalTile,Set.mem_preimage,Set.mem_singleton_iff,addr,Prod.mk.injEq,Int.floor_eq_iff,Int.cast_zero,
    zero_add,crossSquare,mem_prod,Set.mem_Ico,le_div_iff₀ pos,div_lt_iff₀ pos,zero_mul,one_mul]

namespace Patch
variable {W P A B : Type*} [MeasurableSpace A] [MeasurableSpace B] (D : Patch W P)

def atoms {a : Fin 4} (mark : D.ports a → A) :=
  Measure.sum fun i : D.ports a => Measure.dirac (D.off i.val,mark i)

/-- Exact even with repeated crossing positions (including grid corners). -/
theorem contacts_eq_crossMass (s : ℕ) (u : Tile) (α : D.ports 0 → A) (β : D.ports 1 → B)
    {v : A → ℝ} {w : B → ℝ} (hv : Measurable v) (hw : Measurable w)
    (av : ∀ i, v (α i) = D.vel i.val) (bw : ∀ i, w (β i) = D.vel i.val) :
    crossing v w (D.atoms α) (D.atoms β) (physicalTile s u ×ˢ univ) = ((D.contacts s u).card : ℝ≥0∞) := by
  have hm : MeasurableSet (physicalTile s u ×ˢ (Set.univ : Set (A × B))) := (measurableSet_physicalTile s u).prod (MeasurableSet.univ (α := A × B))
  rw [atoms,atoms,crossing_sum_dirac hv hw,Measure.sum_apply _ hm,tsum_fintype,Fintype.sum_prod_type]
  simp only [crossMap,av,bw]
  rw [contacts,Finset.natCast_card_filter,sum_product]
  rw [Finset.sum_subtype (D.ports 0) (fun _ => Iff.rfl)]
  apply sum_congr rfl; intro i _
  rw [Finset.sum_subtype (D.ports 1) (fun _ => Iff.rfl)]
  apply sum_congr rfl; intro j _; rw [Measure.dirac_apply' _ hm]; simp [physicalTile,Set.indicator_apply,cross]; congr

/-- Upper comparison with full (possibly nonfinite) strip samples. To use
`toReal` on the consumer side, explicitly supply local finiteness. -/
theorem contacts_le_full (s : ℕ) (u : Tile) (α : D.ports 0 → A) (β : D.ports 1 → B)
    {v : A → ℝ} {w : B → ℝ} (hv : Measurable v) (hw : Measurable w)
    (av : ∀ i, v (α i) = D.vel i.val) (bw : ∀ i, w (β i) = D.vel i.val)
    {ν : Measure (ℝ × A)} {κ : Measure (ℝ × B)} [SFinite κ]
    (a : D.atoms α ≤ ν) (b : D.atoms β ≤ κ)
    (fin : crossing v w ν κ (physicalTile s u ×ˢ univ) ≠ ∞) :
    ((D.contacts s u).card:ℝ) ≤ (crossing v w ν κ).real (physicalTile s u ×ˢ univ) := by
  rw [← ENNReal.toReal_natCast,← D.contacts_eq_crossMass s u α β hv hw av bw]
  exact ENNReal.toReal_mono fin ((Measure.map_mono (Measure.prod_mono a b) (measurable_crossMap hv hw)) _)

end Patch
end
end E101.Weld
