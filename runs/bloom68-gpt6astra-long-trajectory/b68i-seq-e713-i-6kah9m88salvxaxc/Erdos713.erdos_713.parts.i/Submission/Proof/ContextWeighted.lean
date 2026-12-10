import Submission.Proof.ContextBudget

/-! Root weights and actual finite colors. No separate bill per color class. -/

open Finset
open scoped BigOperators

namespace ActualContext

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (J H : SimpleGraph V) [DecidableRel J.Adj] [DecidableRel H.Adj]

/-- Weight of actual ordered roots of two whole contexts. -/
noncomputable def pairWeight (w : V → V → ℝ) (C D : Finset V) : ℝ :=
  ∑ u ∈ rootPool J H C, ∑ v ∈ rootPool J H D, w u v

/-- Weighted ordered, diagonal-inclusive context mass. -/
noncomputable def Qw (w : V → V → ℝ) : ℝ :=
  ∑ C ∈ contexts J H, ∑ D ∈ contexts J H,
    if 0 < overlap C D then pairWeight J H w C D else 0

/-- Weighted positive triple energy, with a truncated NATURAL defect. -/
noncomputable def Pw (w : V → V → ℝ) : ℝ :=
  ∑ C ∈ contexts J H, ∑ D ∈ contexts J H,
    (overlap C D - 3 : ℕ) * pairWeight J H w C D

theorem Qw_eq_sum_roots (w : V → V → ℝ) :
    Qw J H w = ∑ u : V, ∑ v : V, w u v * (k J H u v : ℝ) := by
  calc
    Qw J H w = ∑ C ∈ contexts J H, ∑ D ∈ contexts J H,
        ∑ u ∈ rootPool J H C, ∑ v ∈ rootPool J H D,
          if 0 < overlap C D then w u v else 0 := by
      apply Finset.sum_congr rfl
      intro C _
      apply Finset.sum_congr rfl
      intro D _
      by_cases hc : 0 < overlap C D <;> simp [hc, pairWeight]
    _ = ∑ u : V, ∑ v : V, ∑ C ∈ parts J H u, ∑ D ∈ parts J H v,
        if 0 < overlap C D then w u v else 0 := sum_context_pairs_roots J H _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_congr rfl
      intro v _
      rw [k_eq_sum]
      simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro C _
      apply Finset.sum_congr rfl
      intro D _
      split_ifs <;> simp

theorem pairWeight_const (c : ℝ) (C D : Finset V) :
    pairWeight J H (fun _ _ => c) C D = c * (t J H C : ℝ) * (t J H D : ℝ) := by
  simp [pairWeight, t, nsmul_eq_mul]
  ring

theorem Qw_one : Qw J H (fun _ _ => 1) = (Q J H : ℝ) := by
  simp only [Qw, Q, Nat.cast_sum, Nat.cast_ite, Nat.cast_mul, Nat.cast_zero, pairWeight_const, one_mul]

theorem Pw_one : Pw J H (fun _ _ => 1) = (P3 J H : ℝ) := by
  simp only [Pw, P3, Nat.cast_sum, Nat.cast_mul, pairWeight_const, one_mul, mul_assoc]

theorem Qw_nonneg (w : V → V → ℝ) (hw : ∀ u v, 0 ≤ w u v) : 0 ≤ Qw J H w := by
  rw [Qw_eq_sum_roots]
  exact Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ =>
    mul_nonneg (hw u v) (Nat.cast_nonneg _)

theorem pairWeight_lower (w : V → V → ℝ) (c : ℝ) (hw : ∀ u v, c ≤ w u v) (C D : Finset V) :
    c * (t J H C : ℝ) * (t J H D : ℝ) ≤ pairWeight J H w C D := by
  rw [← pairWeight_const]
  exact Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hw u v

/-- Every positive-defect term has the same lower weight, with diagonals retained. -/
theorem Pw_lower (w : V → V → ℝ) (Wmin : ℝ) (hw : ∀ u v, Wmin ≤ w u v) :
    Wmin * (P3 J H : ℝ) ≤ Pw J H w := by
  simp only [P3, Pw, Nat.cast_sum, Nat.cast_mul, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro C _
  apply Finset.sum_le_sum
  intro D _
  calc
    Wmin * (↑(overlap C D - 3) * ↑(t J H C) * ↑(t J H D)) =
        ↑(overlap C D - 3) * (Wmin * ↑(t J H C) * ↑(t J H D)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pairWeight_lower J H w Wmin hw C D) (Nat.cast_nonneg _)

/-- A single weighted actual-root budget. Symmetry of w is not needed, so in
particular every positive symmetric color matrix is covered. -/
theorem Qw_budget (h : LocallyClustered J H) {R : ℕ} (hr : RankBound J H R)
    (w : V → V → ℝ) (Wmax : ℝ) (hmax : 0 ≤ Wmax)
    (hw : ∀ u v, 0 ≤ w u v) (hwmax : ∀ u v, w u v ≤ Wmax) :
    Qw J H w ≤ (∑ u : V, ∑ v : V, w u v) +
      Wmax * (4 * (lightCount J H : ℝ) + 2 * R * (J.edgeFinset.card : ℝ)) := by
  let : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  have hp (u v : V) : w u v * (k J H u v : ℝ) ≤
      w u v + Wmax * (pairError J H u v : ℝ) := by
    have hk := k_pointwise_budget J H h u v
    have hk' : k J H u v ≤ 1 + pairError J H u v := by split_ifs at hk <;> omega
    have hkr : (k J H u v : ℝ) ≤ 1 + (pairError J H u v : ℝ) := by exact_mod_cast hk'
    calc
      _ ≤ w u v * (1 + (pairError J H u v : ℝ)) := mul_le_mul_of_nonneg_left hkr (hw u v)
      _ = w u v + w u v * (pairError J H u v : ℝ) := by ring
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right (hwmax u v) (Nat.cast_nonneg _))
  have he : (∑ u : V, ∑ v : V, (pairError J H u v : ℝ)) ≤
      4 * (lightCount J H : ℝ) + 2 * R * (J.edgeFinset.card : ℝ) := by
    exact_mod_cast pairError_sum_bound J H hr
  rw [Qw_eq_sum_roots]
  calc
    _ ≤ ∑ u : V, ∑ v : V, (w u v + Wmax * (pairError J H u v : ℝ)) :=
      Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hp u v
    _ = (∑ u : V, ∑ v : V, w u v) + Wmax * ∑ u : V, ∑ v : V, (pairError J H u v : ℝ) := by
      simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left he hmax)

section Colors
variable {Color : Type*} [Fintype Color] [DecidableEq Color]

/-- Roots of a whole context in an ACTUAL vertex color class. -/
def tColor (color : V → Color) (C : Finset V) (c : Color) : ℕ :=
  ((rootPool J H C).filter (fun u => color u = c)).card

theorem pairWeight_color_expansion (color : V → Color) (W : Color → Color → ℝ) (C D : Finset V) :
    pairWeight J H (fun u v => W (color u) (color v)) C D =
      ∑ c : Color, ∑ d : Color, W c d * (tColor J H color C c : ℝ) * (tColor J H color D d : ℝ) := by
  unfold pairWeight
  rw [← Finset.sum_fiberwise (rootPool J H C) color]
  apply Finset.sum_congr rfl
  intro c _
  calc
    _ = ∑ u ∈ (rootPool J H C).filter (fun u => color u = c),
        ∑ d : Color, ∑ v ∈ (rootPool J H D).filter (fun v => color v = d), W (color u) (color v) := by
      apply Finset.sum_congr rfl
      intro u _
      exact (Finset.sum_fiberwise (rootPool J H D) color (fun v => W (color u) (color v))).symm
    _ = ∑ d : Color, ∑ u ∈ (rootPool J H C).filter (fun u => color u = c),
        ∑ v ∈ (rootPool J H D).filter (fun v => color v = d), W (color u) (color v) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro d _
      calc
        _ = ∑ _u ∈ (rootPool J H C).filter (fun u => color u = c),
            ∑ _v ∈ (rootPool J H D).filter (fun v => color v = d), W c d := by
          apply Finset.sum_congr rfl
          intro u hu
          apply Finset.sum_congr rfl
          intro v hv
          rw [(Finset.mem_filter.mp hu).2, (Finset.mem_filter.mp hv).2]
        _ = _ := by simp [tColor, nsmul_eq_mul]; ring

noncomputable def Qcolor (color : V → Color) (W : Color → Color → ℝ) : ℝ :=
  Qw J H (fun u v => W (color u) (color v))

noncomputable def Pcolor (color : V → Color) (W : Color → Color → ℝ) : ℝ :=
  Pw J H (fun u v => W (color u) (color v))

theorem Qcolor_context_formula (color : V → Color) (W : Color → Color → ℝ) :
    Qcolor J H color W = ∑ C ∈ contexts J H, ∑ D ∈ contexts J H,
      if 0 < overlap C D then
        ∑ c : Color, ∑ d : Color, W c d * (tColor J H color C c : ℝ) * (tColor J H color D d : ℝ)
      else 0 := by simp only [Qcolor, Qw, pairWeight_color_expansion]

theorem Pcolor_context_formula (color : V → Color) (W : Color → Color → ℝ) :
    Pcolor J H color W = ∑ C ∈ contexts J H, ∑ D ∈ contexts J H,
      (overlap C D - 3 : ℕ) *
        ∑ c : Color, ∑ d : Color, W c d * (tColor J H color C c : ℝ) * (tColor J H color D d : ℝ) := by
  simp only [Pcolor, Pw, pairWeight_color_expansion]

omit [Fintype Color] [DecidableEq Color] in
/-- Proper colored budget: ONE Wmax-scaled total error, never one per class. -/
theorem Qcolor_budget (h : LocallyClustered J H) {R : ℕ} (hr : RankBound J H R)
    (color : V → Color) (W : Color → Color → ℝ) (Wmax : ℝ) (hmax : 0 ≤ Wmax)
    (hw : ∀ c d, 0 ≤ W c d) (hwmax : ∀ c d, W c d ≤ Wmax) :
    Qcolor J H color W ≤ (∑ u : V, ∑ v : V, W (color u) (color v)) +
      Wmax * (4 * (lightCount J H : ℝ) + 2 * R * (J.edgeFinset.card : ℝ)) :=
  Qw_budget J H h hr _ Wmax hmax (fun u v => hw (color u) (color v))
    (fun u v => hwmax (color u) (color v))

omit [Fintype Color] [DecidableEq Color] in
theorem Pcolor_lower (color : V → Color) (W : Color → Color → ℝ) (Wmin : ℝ)
    (hw : ∀ c d, Wmin ≤ W c d) :
    Wmin * (P3 J H : ℝ) ≤ Pcolor J H color W :=
  Pw_lower J H _ Wmin (fun u v => hw (color u) (color v))

end Colors
end ActualContext
