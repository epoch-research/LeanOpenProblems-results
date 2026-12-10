import Submission.TriCRTFrame
import Submission.TriCRTSize

/-! Deterministic signed common-frequency peaks and the original unweighted
Pythagorean frame identity. No passage to nearby frequencies. -/
namespace Erdos773.TriCRT
open Finset
open scoped BigOperators ComplexConjugate
noncomputable section

def delta (f : ℤ → ℂ) (h x : ℤ) := f (x+h)*conj (f x)

namespace Row
variable (R : Row)

def topTriangle (S : Finset ℤ) (N : ℕ) (f g h : ℤ → ℂ) (θ u v w : ℝ) :=
  R.triangle (top R.e₁ (table S N R.s₁ R.e₁ f θ) u)
    (top R.e₂ (table S N R.s₂ R.e₂ g θ) v) (top R.e₃ (table S N R.s₃ R.e₃ h θ) w)

/-- Representatives of the common frequency (in turns). -/
def freq (θ : ℝ) (j : ZMod R.Q) := (θ + (j.val:ℝ))/R.Q

theorem common_peaks (S : Finset ℤ) (N : ℕ) (f g h : ℤ → ℂ) (θ u v w : ℝ)
    (hn : R.topTriangle S N f g h θ u v w ≠ 0) : ∃ j : ZMod R.Q,
    u ≤ ‖hat S N f (R.w₁*R.freq θ j)‖ ∧ v ≤ ‖hat S N g (R.w₂*R.freq θ j)‖ ∧
    w ≤ ‖hat S N h (R.w₃*R.freq θ j)‖ := by
  obtain ⟨j,h₁,h₂,h₃⟩ := R.common_top _ _ _ u v w hn
  have H (e : ℤˣ) (s d : ℕ) [NeZero s] (sd : d*s=R.Q) (g : ℤ → ℂ) :
      coeff e (table S N s e g θ) j.val = hat S N g ((↑((e:ℤ)*d) : ℝ)*R.freq θ j) := by
    rw [← Int.cast_natCast, coeff_table]; congr 1
    simp only [freq,← sd,Nat.cast_mul,Int.cast_mul,Int.cast_natCast]
    have hd : d ≠ 0 := by rintro rfl; simp [R.ha,R.hb,R.hc] at sd
    field_simp [hd,NeZero.ne s]
  exact ⟨j, H _ _ _ R.q_eq.1 f ▸ h₁, H _ _ _ R.q_eq.2.1 g ▸ h₂, H _ _ _ R.q_eq.2.2 h ▸ h₃⟩

/-- Actual compatible indices, with their natural-number representatives in f135. -/
theorem branch_val (j : ZMod R.Q) : FlatTailCRT.Branch R.a R.b R.c
    ((j.val:ZMod R.s₁).val) ((j.val:ZMod R.s₂).val) ((j.val:ZMod R.s₃).val) j.val := by
  unfold FlatTailCRT.Branch; simp only [Nat.ModEq, ZMod.val_natCast, Nat.mod_mod, and_self]

end Row
namespace PrimitiveFrame
variable (F : PrimitiveFrame)

/-- Formula (5) on the unweighted sum over all v, with three actual integer shifts.
`N` normalizes the word, not its support cardinality. -/
theorem derivative_frame_grid (S : Finset ℤ) (W D : ℝ) (N : ℕ) [NeZero N] (a : ℤ)
    (f g h : ℤ → ℂ) (hW : 0 ≤ W) (hS : ∀ x ∈ S, (x.natAbs:ℝ) ≤ W)
    (hf : ∀ x ∉ S, f x=0) (hg : ∀ x ∉ S, g x=0) (hh : ∀ x ∉ S, h x=0) :
    (D:ℂ)/N^2 * (∑' v : ℤ × ℤ, delta f (d₁ F.m F.n*a) (P₁ F.m F.n v) *
      delta g (d₂ F.m F.n*a) (P₂ F.m F.n v) * delta h (d₃ F.m F.n*a) (P₃ F.m F.n v)) =
    ((D:ℂ)*N/(F.row.Q * (F.row.B₀ W : ℂ))) * ∑ t : ZMod (F.row.B₀ W), F.row.triTable S N
      (delta f (d₁ F.m F.n*a)) (delta g (d₂ F.m F.n*a)) (delta h (d₃ F.m F.n*a)) (grid t) := by
  rw [F.lattice_eq_plane S _ _ _ (fun x hx => by simp [delta,hf x hx])
    (fun x hx => by simp [delta,hg x hx]) (fun x hx => by simp [delta,hh x hx])]
  exact F.row.count_grid S N _ D (F.row.fits_grid S W hW hS).1 _ _ _

/-- §4 line 82: the original three ordinary derivatives at exactly compatible
frequencies, with signs `(+d₁,+d₂,−d₃)` on the *signed* determinants d₁,d₂,d₃. -/
theorem ordinary_peaks (S : Finset ℤ) (N : ℕ) (a : ℤ) (f g h : ℤ → ℂ) (θ τ : ℝ)
    (hn : F.row.topTriangle S N (delta f (d₁ F.m F.n*a)) (delta g (d₂ F.m F.n*a))
      (delta h (d₃ F.m F.n*a)) θ τ τ τ ≠ 0) : ∃ j : ZMod F.row.Q,
    τ ≤ ‖hat S N (delta f (d₁ F.m F.n*a)) (d₁ F.m F.n * F.row.freq θ j)‖ ∧
    τ ≤ ‖hat S N (delta g (d₂ F.m F.n*a)) (d₂ F.m F.n * F.row.freq θ j)‖ ∧
    τ ≤ ‖hat S N (delta h (d₃ F.m F.n*a)) (-d₃ F.m F.n * F.row.freq θ j)‖ := by
  simpa only [F.weights.1,F.weights.2.1,F.weights.2.2,Int.cast_neg] using F.row.common_peaks S N _ _ _ θ τ τ τ hn

end PrimitiveFrame
end
end Erdos773.TriCRT
