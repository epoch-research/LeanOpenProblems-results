import Mathlib

/-!
# A positive extension of the integral on the real line

The integral on the submodule of integrable local functions extends to all local functions
by the M. Riesz extension theorem: each local function is dominated in absolute value by a
multiple of an interval indicator. No measurability of a general local function is assumed.
-/

noncomputable section

namespace AffineInt12
open MeasureTheory

def Local (f : ℝ → ℝ) : Prop := ∃ R M : ℝ, 0 ≤ R ∧ 0 ≤ M ∧ (∀ x, |f x| ≤ M) ∧ (∀ x, R < |x| → f x = 0)
structure Ext where
  toFun : (ℝ → ℝ) → ℝ
  add : ∀ {f g}, Local f → Local g → toFun (f+g) = toFun f + toFun g
  smul : ∀ (c : ℝ) {f}, Local f → toFun (c • f) = c * toFun f
  pos : ∀ {f}, Local f → (∀ x, 0 ≤ f x) → 0 ≤ toFun f
  regular : ∀ {f}, Local f → Integrable f → toFun f = ∫ x, f x

lemma Local.add {f g : ℝ → ℝ} (hf : Local f) (hg : Local g) : Local (f+g) := by
  obtain ⟨R, M, hR, hM, hf, hfS⟩ := hf
  obtain ⟨S, N, hS, hN, hg, hgS⟩ := hg
  refine ⟨max R S, M+N, hR.trans (le_max_left _ _), add_nonneg hM hN, ?_, ?_⟩
  · exact fun x => (abs_add_le _ _).trans (add_le_add (hf x) (hg x))
  · intro x hx
    change f x + g x = 0
    rw [hfS x ((le_max_left ..).trans_lt hx), hgS x ((le_max_right ..).trans_lt hx), add_zero]

lemma Local.neg {f : ℝ → ℝ} (hf : Local f) : Local (-f) := by
  obtain ⟨R, M, hR, hM, hf, hfS⟩ := hf
  refine ⟨R, M, hR, hM, fun x => ?_, fun x hx => ?_⟩
  · simpa only [Pi.neg_apply, abs_neg] using hf x
  · simp only [Pi.neg_apply, hfS x hx, neg_zero]

lemma Local.trans {f : ℝ → ℝ} (hf : Local f) (s : ℝ) : Local (fun x => f (x+s)) := by
  obtain ⟨R, M, hR, hM, hf, hfS⟩ := hf
  refine ⟨R+|s|, M, add_nonneg hR (abs_nonneg _), hM, fun x => hf _, fun x hx => hfS _ ?_⟩
  have h := abs_sub (x+s) s
  rw [add_sub_cancel_right] at h
  linarith

lemma Local.dil {f : ℝ → ℝ} (hf : Local f) (r : ℝ) (hr : r ≠ 0) : Local (fun x => f (r*x)) := by
  obtain ⟨R, M, hR, hM, hf, hfS⟩ := hf
  refine ⟨R/|r|, M, div_nonneg hR (abs_nonneg _), hM, fun x => hf _, fun x hx => hfS _ ?_⟩
  rw [abs_mul, mul_comm]
  exact (div_lt_iff₀ (abs_pos.mpr hr)).mp hx


/-- A bounded function of bounded support has an integrable majorant of the same kind. -/
theorem Local.exists_integrable_majorant {f : ℝ → ℝ} (hf : Local f) :
    ∃ g : ℝ → ℝ, Local g ∧ Integrable g ∧ ∀ x, |f x| ≤ g x := by
  obtain ⟨R, M, hR, hM, hB, hS⟩ := hf
  let I := Set.Icc (-R) R
  let g := I.indicator (fun _ => M)
  have hI {x : ℝ} : x ∈ I ↔ |x| ≤ R := abs_le.symm
  refine ⟨g, ⟨R, M, hR, hM, ?_, ?_⟩, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ I
    · simp [g, hx, abs_of_nonneg hM]
    · simp [g, hx, hM]
  · intro x hx
    exact Set.indicator_of_notMem (fun h => hx.not_ge (hI.mp h)) _
  · exact (integrableOn_const (μ := volume) (s := I) isCompact_Icc.measure_lt_top.ne).integrable_indicator
      measurableSet_Icc
  · intro x
    by_cases hx : x ∈ I
    · simpa [g, hx] using hB x
    · simp [g, hx, hS x (lt_of_not_ge (fun h => hx (hI.mpr h)))]


lemma Local.smul {f : ℝ → ℝ} (hf : Local f) (c : ℝ) : Local (c • f) := by
  obtain ⟨R, M, hR, hM, hf, hfs⟩ := hf
  refine ⟨R, |c| * M, hR, mul_nonneg (abs_nonneg _) hM, fun x => ?_, fun x hx => ?_⟩
  · change |c * f x| ≤ _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hf x) (abs_nonneg _)
  · change c * f x = 0
    rw [hfs x hx, mul_zero]

private def V : Submodule ℝ (ℝ → ℝ) where
  carrier := Local
  zero_mem' := ⟨0, 0, le_rfl, le_rfl, by simp, by simp⟩
  add_mem' := Local.add
  smul_mem' := fun c _ h => h.smul c

private def S : Submodule ℝ V where
  carrier := {f : V | Integrable f.1 volume}
  zero_mem' := integrable_zero _ _ _
  add_mem' := fun ha hb => Integrable.add ha hb
  smul_mem' := fun c _ h => Integrable.smul c h

private def P : V →ₗ.[ℝ] ℝ where
  domain := S
  toFun :=
    { toFun := fun f => ∫ x, f.1.1 x
      map_add' := fun f g => integral_add f.2 g.2
      map_smul' := fun c f => integral_smul c f.1.1 }

private def C : PointedCone ℝ V where
  carrier := {f : V | ∀ x, 0 ≤ f.1 x}
  zero_mem' := by simp
  add_mem' := fun hf hg x => add_nonneg (hf x) (hg x)
  smul_mem' := fun c _ hf x => mul_nonneg c.2 (hf x)

/-- The ordinary integral extends positively and linearly to all local functions. -/
theorem exists_ext : Nonempty Ext := by
  classical
  have hn : ∀ x : P.domain, (x : V) ∈ C → 0 ≤ P x := fun _ h => integral_nonneg h
  have hd : ∀ y : V, ∃ x : P.domain, (x : V) + y ∈ C := by
    intro y
    obtain ⟨g, hg, hi, hfg⟩ := y.2.exists_integrable_majorant
    refine ⟨⟨⟨g, hg⟩, hi⟩, fun t => ?_⟩
    change 0 ≤ g t + y.1 t
    linarith [(abs_le.mp (hfg t)).1]
  obtain ⟨L, hL, hp⟩ := riesz_extension C P hn hd
  let E (f : ℝ → ℝ) := if hf : Local f then L ⟨f, hf⟩ else 0
  have ev {f : ℝ → ℝ} (hf : Local f) : E f = L ⟨f, hf⟩ := dif_pos hf
  refine ⟨{toFun := E, add := ?_, smul := ?_, pos := ?_, regular := ?_}⟩
  · intro f g hf hg
    rw [ev (hf.add hg), ev hf, ev hg]
    exact L.map_add ⟨f, hf⟩ ⟨g, hg⟩
  · intro c f hf
    rw [ev (hf.smul c), ev hf]
    exact L.map_smul c ⟨f, hf⟩
  · intro f hf hf0
    rw [ev hf]
    exact hp ⟨f, hf⟩ hf0
  · intro f hf hi
    rw [ev hf]
    exact hL ⟨⟨f, hf⟩, hi⟩

end AffineInt12
