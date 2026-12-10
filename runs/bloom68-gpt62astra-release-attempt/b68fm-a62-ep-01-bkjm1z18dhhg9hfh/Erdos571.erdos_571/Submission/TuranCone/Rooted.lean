import Submission.TuranCone.Tower
import Submission.TuranCone.Pattern
import Submission.TuranLower

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Match the two ordinary bounds on the very same fixed graph. -/
namespace TuranCone
open SimpleGraph Filter Asymptotics TuranLower
variable {r a b : ℕ} (T : Pattern r a b) (c : BaseVert r a → Bool)

/-- Number of shared roots after `j` steps (including any unused pin). -/
def roots (r : ℕ) : ℕ → ℕ | 0 => r | j+1 => roots r j + 2
/-- Number of template edges, not the number of edges in the power. -/
def edges (a b : ℕ) : ℕ → ℕ | 0 => b | j+1 => edges a b j + a

lemma roots_eq (r j : ℕ) : roots r j = r+2*j := by induction j <;> simp_all [roots, Nat.mul_succ, Nat.add_assoc]
lemma edges_eq (a b j : ℕ) : edges a b j = b+j*a := by induction j <;> simp_all [edges, Nat.succ_mul, Nat.add_assoc]

def thickSide : (j : ℕ) → BaseVert (roots r j) a → Bool
  | 0 => c
  | j+1 => adjoinSide (thickSide j)

/-- The independent-root subtemplate after `j` pairs of pins. -/
def thick : (j : ℕ) → Pattern (roots r j) a (edges a b j)
  | 0 => T
  | j+1 => adjoin (thick j) (thickSide c j)

/-- A single color-compatible copy, for every multiplicity, not just an
inequality of vertex and edge counts. -/
theorem thick_power_copy (j h : ℕ) : ∃ f : ((thick T c j).power h).Copy
    (tower (T.power h) (paint c) j), ∀ v, towerSide (paint c) j (f v) = paint (thickSide c j) v := by
  induction j with
  | zero => exact ⟨Copy.id _, fun _ ↦ rfl⟩
  | succ j ih =>
    obtain ⟨f,hf⟩ := ih
    exact adjoin_copy (thick T c j) (thickSide c j) f hf

/-- No balancedness or upper-bound hypothesis in this lower bound. In
particular the constants work simultaneously for all sufficiently large `h`. -/
theorem thick_power_lower (ha : 0 < a) {σ : ℝ} (hσ : 1 ≤ σ) (he : (b:ℝ) = σ*a) (j : ℕ) :
    ∃ (h₀ n₀ : ℕ) (C : ℝ), 0 < C ∧ ∀ h ≥ h₀, ∀ n ≥ n₀,
      C*(n:ℝ)^(2-1/(σ+j)) ≤ extremalNumber n ((thick T c j).power h) := by
  let B := edges a b j
  have hB : (B:ℝ) = (σ+j)*a := by dsimp [B]; rw [edges_eq]; push_cast; rw [he]; ring
  have har : (0:ℝ) < a := by exact_mod_cast ha
  have hsj : 1 ≤ σ+(j:ℝ) := by linarith [j.cast_nonneg (α := ℝ)]
  have hAB : a ≤ B := by
    apply (Nat.cast_le (α := ℝ)).mp
    rw [hB]; simpa using mul_le_mul_of_nonneg_right hsj har.le
  have hr : (a:ℝ)/B = 1/(σ+j) := by rw [hB]; field_simp
  obtain ⟨h₀,n₀,C,hC,hl⟩ := ordinary_power_lower (r := roots r j) ha (show 0 < B by omega) (by omega)
  exact ⟨h₀,n₀,C,hC, fun h hh n hn ↦ hr ▸ hl (thick T c j) h hh n hn⟩

/-- A sharp **ordinary** single-graph exponent at reciprocal defect `σ`. -/
abbrev Sharp {V : Type*} (H : SimpleGraph V) (σ : ℝ) := IsTheta atTop
  (fun n : ℕ ↦ (extremalNumber n H : ℝ)) (fun n : ℕ ↦ (n:ℝ)^(2-1/σ))

/-- The hypotheses needed on an input power; constants in `Upper` may depend on `h`. -/
def PowerInput (σ : ℝ) (h : ℕ) := Proper (T.power h) (paint c) ∧ (T.power h).Preconnected ∧ Upper (T.power h) σ

/-- Sharp densification for powers. Both the thinned-root power and the
**full ordinary cone tower** are sharp, for every sufficiently large fixed
multiplicity. The only asymptotic hypothesis is the input upper bound. -/
theorem shifted_power_theta (ha : 0 < a) {σ : ℝ} (hσ : 1 ≤ σ) (he : (b:ℝ) = σ*a)
    (hbase : ∀ᶠ h in atTop, PowerInput T c σ h) (j : ℕ) :
    ∀ᶠ h in atTop, Sharp ((thick T c j).power h) (σ+j) ∧ Sharp (tower (T.power h) (paint c) j) (σ+j) := by
  obtain ⟨h₀,n₀,C,hC,hl⟩ := thick_power_lower T c ha hσ he j
  filter_upwards [hbase, eventually_ge_atTop h₀] with h hb hh
  obtain ⟨hc,hconn,hu⟩ := hb
  obtain ⟨f,_⟩ := thick_power_copy T c j h
  have incl := show (thick T c j).power h ⊑ tower (T.power h) (paint c) j from ⟨f⟩
  have upper := tower_isBigO hc hconn hσ hu j
  refine ⟨⟨upper_of_contained incl upper, isBigO_iff''.mpr ⟨C,hC,?_⟩⟩, ⟨upper, isBigO_iff''.mpr ⟨C,hC,?_⟩⟩⟩
  · filter_upwards [eventually_ge_atTop n₀] with n hn
    simpa only [Real.norm_eq_abs, Nat.abs_cast, abs_of_nonneg (Real.rpow_nonneg n.cast_nonneg _)] using hl h hh n hn
  · filter_upwards [eventually_ge_atTop n₀] with n hn
    simpa only [Real.norm_eq_abs, Nat.abs_cast, abs_of_nonneg (Real.rpow_nonneg n.cast_nonneg _)] using
      (hl h hh n hn).trans (Nat.cast_le.mpr incl.extremalNumber_le)

end TuranCone
