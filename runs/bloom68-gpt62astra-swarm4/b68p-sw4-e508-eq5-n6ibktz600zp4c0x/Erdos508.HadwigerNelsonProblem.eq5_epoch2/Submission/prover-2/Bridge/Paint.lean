import Mathlib

/-!
Independent kernel checks for two non-geometric implications in SURGERY.md.
These lemmas do not assume saturation and do not purport to formalize the whole
circle analysis or the full chromatic-number argument.
-/

namespace BPmin

open MeasureTheory Set Filter

/-- Nonnegative continuous `F` dominated a.e. by an old degree which vanishes
on color `A` vanishes on *every* point of the essential support of `A`. -/
theorem zero_on_essential_support {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) (A : Set X) (F degree : X → ℝ)
    (hcont : Continuous F) (hn : ∀ x, 0 ≤ F x)
    (hle : ∀ᵐ x ∂μ, F x ≤ degree x)
    (hdeg : ∀ᵐ x ∂μ.restrict A, degree x = 0) :
    (μ.restrict A).support ⊆ {x | F x = 0} := by
  apply Measure.support_subset_of_isClosed (isClosed_eq hcont continuous_const)
  have hl : ∀ᵐ x ∂μ.restrict A, F x ≤ degree x := ae_restrict_of_ae hle
  filter_upwards [hl, hdeg] with x hx he
  exact le_antisymm (he ▸ hx) (hn x)

open scoped ENNReal

/-- For the kernel application `F = T h`, `w = T 1_W`. The symmetry identity
and positivity of `w` on the halo `N` propagate the equality on `W` to an
almost-everywhere zero on the **whole** halo. -/
theorem halo_transfer {X : Type*} [MeasurableSpace X] (μ : Measure X) (W N : Set X)
    (F h w : X → ℝ≥0∞) (hW : MeasurableSet W)
    (hw : ∀ x ∈ N, 0 < w x) (hprod : Measurable (fun x ↦ h x * w x))
    (symm : ∫⁻ x in W, F x ∂μ = ∫⁻ x, h x * w x ∂μ)
    (zeroW : EqOn F 0 W) : ∀ᵐ x ∂μ, x ∈ N → h x = 0 := by
  have z : ∫⁻ x, h x * w x ∂μ = 0 := symm.symm.trans (setLIntegral_eq_zero hW zeroW)
  have hz := (lintegral_eq_zero_iff hprod).mp z
  filter_upwards [hz] with x he
  intro hx
  exact (mul_eq_zero.mp he).resolve_right (ne_of_gt (hw x hx))

/-- Paint `W` in `i`, reassign only old `i` on `N`, and keep all other sites. -/
noncomputable def paint {X L : Type*} (W N : Set X) (i : L) (old alt : X → L) : X → L := by
  classical exact fun x ↦ if x ∈ W then i else if x ∈ N ∧ old x = i then alt x else old x

/-- Pointwise combinatorial verification of the simultaneous reassignment on
one good edge. Missing-old-color hypotheses are needed only at repainted sites. -/
theorem paint_edge {X L : Type*} {W N : Set X} (i : L) (old alt : X → L) (x y : X)
    (sep : Disjoint W N) (hwx : x ∈ W → y ∈ N) (hwy : y ∈ W → x ∈ N)
    (old_edge : old x ≠ old y)
    (hx : x ∈ N → old x = i → alt x ≠ i ∧ alt x ≠ old y)
    (hy : y ∈ N → old y = i → alt y ≠ i ∧ alt y ≠ old x) :
    paint W N i old alt x ≠ paint W N i old alt y := by
  classical
  have hsx : x ∈ W → x ∉ N := fun hw hn ↦ Set.disjoint_left.mp sep hw hn
  have hsy : y ∈ W → y ∉ N := fun hw hn ↦ Set.disjoint_left.mp sep hw hn
  simp only [paint]
  split_ifs <;> grind

/-- The implication lifts to an arbitrary measure on ordered incidences. -/
theorem paint_ae {X L : Type*} [MeasurableSpace X] (π : Measure (X × X))
    (W N : Set X) (i : L) (old alt : X → L) (sep : Disjoint W N)
    (hWN : ∀ᵐ e ∂π, (e.1 ∈ W → e.2 ∈ N) ∧ (e.2 ∈ W → e.1 ∈ N))
    (old_edge : ∀ᵐ e ∂π, old e.1 ≠ old e.2)
    (hx : ∀ᵐ e ∂π, e.1 ∈ N → old e.1 = i → alt e.1 ≠ i ∧ alt e.1 ≠ old e.2)
    (hy : ∀ᵐ e ∂π, e.2 ∈ N → old e.2 = i → alt e.2 ≠ i ∧ alt e.2 ≠ old e.1) :
    ∀ᵐ e ∂π, paint W N i old alt e.1 ≠ paint W N i old alt e.2 := by
  filter_upwards [hWN, old_edge, hx, hy] with e h e0 e1 e2
  exact paint_edge i old alt e.1 e.2 sep h.1 h.2 e0 e1 e2

#print axioms zero_on_essential_support
#print axioms halo_transfer
#print axioms paint_edge
#print axioms paint_ae

end BPmin
