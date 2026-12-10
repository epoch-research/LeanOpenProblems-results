import Submission.FlatCrossPair773
import Submission.FlatScale773
import Submission.Terminal

/-!
# The terminal reduction for the actual split-prime law

The sampling space and its weights are exactly those of `FlatLaw`. All indices
use the one canonical sequence from `FlatScale`, including the floor in the
conditional long radius. No probability below is divided by the mass of the
genuine rows. The finite crossed bounds are reused from `FlatCross`.
-/

namespace Erdos773.ActualLaw
open FlatLaw FlatScale Filter
noncomputable section

/-- The literal four-linear form. Its *formal* slots are ordered `(0,1,3,2)`. -/
def Q : Terminal.Forms N := fun k =>
  FrameForm.form (N k) (support (P k) (S k) (V k)) (weight (P k) (S k) (V k)) z

set_option exponentiation.threshold 1000 in
/-- Unfolding the sequence parameters requires no transport between word spaces. -/
theorem Q_eq (k : ℕ) : Q k =
    let m := SplitPool.scale k; let n := m^(1000 : ℕ); let p := SplitPool.pool m
    let s := 2*m*n; let v := m^(999 : ℕ)
    FrameForm.form n (support p s v) (weight p s v) z := rfl

theorem tendsto_N : Tendsto N atTop atTop := FlatScale.tendsto_N

/-- On physical words the ordinary order is restored. -/
theorem physical_Q (k : ℕ) (w : Terminal.Words (N k)) : Terminal.physical (Q k) w =
    ∑ u ∈ support (P k) (S k) (V k), if FrameForm.genuine (z u) then
      weight (P k) (S k) (V k) u * (DenseRoots.evenExt (w 0) (z u 0) *
        DenseRoots.evenExt (w 1) (z u 1) * DenseRoots.evenExt (w 2) (z u 2) *
        DenseRoots.evenExt (w 3) (z u 3)) else 0 :=
  FrameForm.form_apply ..

/-- The same single budget for every non-diagonal cell and for both crossings. -/
theorem K_eq (k : ℕ) : K k =
    16 * (FrameMultiplicity.divisorMax (2*N k) : ℝ)^2 * ((M k : ℝ)/(P k).card)^2 := rfl

theorem slow_K : Slow N K := FlatScale.slow_K

/-- Bound on the original unmasked cell. A zero root is allowed, but the
roots must be distinct: the unmasked diagonal does not have this divisor bound. -/
theorem rawPair (k : ℕ) {i j : Fin 4} (cross : FlatCross.Crossed i j) {x y : ℕ}
    (hx : x ≤ N k) (hy : y ≤ N k) (hxy : x ≠ y) :
    (∑ u ∈ support (P k) (S k) (V k) with (z u i).natAbs = x ∧ (z u j).natAbs = y,
      weight (P k) (S k) (V k) u) ≤ K k / (N k : ℝ)^2 := by
  rw [K_eq, FlatScale.S, N_eq_mul k]
  rw [N_eq_mul k] at hx hy
  exact FlatCross.raw_le (M_pos k) (V_pos k) (P_nonempty k) (P_pos_bounds k) cross hx hy hxy

/-- In the Clip convention the second raw table is transposed. -/
theorem raw12 (k : ℕ) {x y : ℕ} (hx : x ≤ N k) (hy : y ≤ N k) (hxy : x ≠ y) :
    (∑ u ∈ support (P k) (S k) (V k) with (z u 1).natAbs = x ∧ (z u 2).natAbs = y,
      weight (P k) (S k) (V k) u) ≤ K k / (N k : ℝ)^2 := by
  simpa only [and_comm] using rawPair k (Or.inr ⟨rfl, rfl⟩ : FlatCross.Crossed 2 1) hy hx hxy.symm

/-- The genuinely masked physical table includes an identically zero diagonal;
no restrictions on either of the *other* two outputs are used. -/
theorem pairMass_le (k : ℕ) {i j : Fin 4} (cross : FlatCross.Crossed i j) {x y : ℕ}
    (hx : x ≤ N k) (hy : y ≤ N k) :
    FrameForm.pairMass (support (P k) (S k) (V k)) (weight (P k) (S k) (V k)) z i j x y ≤
      K k / (N k : ℝ)^2 := by
  by_cases hxy : x = y
  · subst y
    have hij : i ≠ j := by rcases cross with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    rw [FrameForm.pairMass_diag _ _ _ hij, K_eq]; positivity
  · exact (FrameForm.pairMass_le_unmasked (fun u _ => weight_nonneg (P k) (S k) (V k) u)
      z i j x y).trans (rawPair k cross hx hy hxy)

/-- f241 pair caps, in the order used by `Clip.oddPair` and `Clip.evenPair`.
The `(2,1)` cap from the finite bound is explicitly transposed to `(1,2)`. -/
theorem pairCaps (k : ℕ) :
    FrameForm.PairCap (N k) (support (P k) (S k) (V k)) (weight (P k) (S k) (V k)) z 0 3 (K k) ∧
    FrameForm.PairCap (N k) (support (P k) (S k) (V k)) (weight (P k) (S k) (V k)) z 1 2 (K k) := by
  rw [K_eq, FlatScale.S, N_eq_mul k]
  have hc := FlatCross.pairCaps (M_pos k) (V_pos k) (P_nonempty k) (P_pos_bounds k)
  exact ⟨hc.1, FrameForm.pairCap_swap hc.2⟩

theorem marginalsAt (k : ℕ) : Terminal.MarginalsAt (Q k) (K k) := by
  intro f hf a b
  obtain ⟨ho, he⟩ := pairCaps k
  have hw (u : Row) (_ : u ∈ support (P k) (S k) (V k)) := weight_nonneg (P k) (S k) (V k) u
  exact ⟨FrameForm.oddPair_marginal hw ho hf a b, FrameForm.evenPair_marginal hw he hf a b⟩

theorem marginals : Terminal.Marginals Q := ⟨K, slow_K, Eventually.of_forall marginalsAt⟩

/-- Vanishing on clean indicators holds for each index, not merely eventually. -/
theorem diagonal_zero {R : ℕ → Finset ℕ} (hR : DenseRoots.IsDenseRoots N R) (k : ℕ) :
    let f := DenseRoots.f N R k
    Q k f f f f = 0 := FrameForm.form_denseRoots_zero hR k _ _ _ (fun u _ => equal_norm u)

theorem cleanZero : Terminal.CleanZero Q := fun _ hR => Eventually.of_forall (diagonal_zero hR)

/-- All arithmetic and finite-law premises of the terminal reduction are discharged.
Only the bounded inverse and the structured lower bound remain analytic hypotheses. -/
theorem reduction (hi : Terminal.Inverse Q) (hp : Terminal.StructuredPositive Q) : ¬ Terminal.Target :=
  Terminal.reduction tendsto_N Q hi marginals hp cleanZero

end
end Erdos773.ActualLaw
