import Submission.Proof66.Work66.Model
import Submission.Proof66.Work66.CellKernel

/-! The independent probability model specialized to the digit library's cell layout. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace E66.Layout
noncomputable section
open MeasureTheory E66
open scoped E66

variable (L : Layout)

instance nonemptyState (i : ℕ) : Nonempty (L.State i) := ⟨L.want i 0⟩

lemma cardState (i : ℕ) : Fintype.card (L.State i) =
    L.D i * ∏ s ∈ L.active i, (L.slot s).S ^ 2 * (L.slot s).C := by
  classical
  simp only [Layout.State, Slot.Obs, Fintype.card_prod, Fintype.card_fin, Fintype.card_pi, pow_two]
  rw [Finset.prod_subtype (L.active i) (p := (· ∈ L.active i)) (by simp)]

/-- Clipping only affects the initial scales at which probabilities have not yet become small. -/
def enable (w : ℕ → ℝ) (c : ℕ × ℕ) : Set.Icc (0 : ℝ) 1 :=
  ⟨max 0 (min 1 (w (c.2 * L.M c.1) * L.P c.1 * Fintype.card (L.State c.1))),
    le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

lemma enable_mass (w : ℕ → ℝ) (c : ℕ × ℕ) (h₀ : 0 ≤ w (c.2 * L.M c.1))
    (h₁ : w (c.2 * L.M c.1) * L.P c.1 * Fintype.card (L.State c.1) ≤ 1) :
    ((L.enable w c : ℝ) / Fintype.card (L.State c.1)) = w (c.2 * L.M c.1) * L.P c.1 := by
  have hcard : 0 < (Fintype.card (L.State c.1) : ℝ) := by positivity
  have hprod : 0 ≤ w (c.2 * L.M c.1) * L.P c.1 * Fintype.card (L.State c.1) := by positivity
  simp only [enable, min_eq_right h₁, max_eq_right hprod, mul_div_cancel_right₀ _ hcard.ne']

/-- Law on all stage/cell coordinates of the sample space. -/
abbrev law (p : ℕ × ℕ → Set.Icc (0 : ℝ) 1) : Measure L.Sample :=
  E66.stateLaw (fun c : ℕ × ℕ ↦ L.State c.1) p

/-- Indicator that a particular exact demand (`want i a`) was selected in its cell. -/
abbrev hit (i a : ℕ) (ω : L.Sample) : ℝ :=
  E66.stateBit (fun c : ℕ × ℕ ↦ L.State c.1) (i, L.cell i a) (L.want i a) ω

lemma hit_expect (p : ℕ × ℕ → Set.Icc (0 : ℝ) 1) (i a : ℕ) :
    ∫ ω, L.hit i a ω ∂L.law p = (p (i, L.cell i a) : ℝ) / Fintype.card (L.State i) :=
  E66.integral_stateBit _ _ _ _

lemma hit_pair_expect (p : ℕ × ℕ → Set.Icc (0 : ℝ) 1) {i j a b : ℕ}
    (h : (i, L.cell i a) ≠ (j, L.cell j b)) :
    ∫ ω, L.hit i a ω * L.hit j b ω ∂L.law p =
      ((p (i, L.cell i a) : ℝ) / Fintype.card (L.State i)) *
      ((p (j, L.cell j b) : ℝ) / Fintype.card (L.State j)) :=
  E66.integral_stateBit_mul _ p h _ _

lemma mem_realization_iff_hit (ω : L.Sample) (a : ℕ) :
    a ∈ L.realization ω ↔ L.InStage (L.stage a) a ∧ L.eligible (L.stage a) a ∧
      L.hit (L.stage a) a ω = 1 := by
  classical
  simp [realization, hit, stateBit]

/-- Same-space probability transport to finitely many labelled cells of two distinct stages. -/
def cellsAt {I : Type*} (i : ℕ) (l : I ↪ ℕ) : I ↪ ℕ × ℕ :=
  ⟨fun a ↦ (i, l a), fun _ _ h ↦ l.injective (congrArg Prod.snd h)⟩

lemma cellsAt_disjoint {I J : Type*} {i j : ℕ} (h : i ≠ j) (l : I ↪ ℕ) (r : J ↪ ℕ) :
    Disjoint (Set.range (cellsAt i l)) (Set.range (cellsAt j r)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨a, rfl⟩ ⟨b, h'⟩
  exact h (congrArg Prod.fst h'.symm)
end
end E66.Layout
