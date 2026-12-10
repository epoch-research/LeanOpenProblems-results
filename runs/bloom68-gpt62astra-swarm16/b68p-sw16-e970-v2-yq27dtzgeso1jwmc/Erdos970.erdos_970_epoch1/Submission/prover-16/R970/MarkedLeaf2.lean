import Submission.R970.MarkedProfile2
import Submission.R970.SlabDefs12

/-! Arithmetic and scale inputs at the genuine prime-list columns. A core
factor `h` can be larger than a row prime: its prime divisors, not its size,
are bounded by the roughness cut. -/
namespace MarkedBox12
open Forced12 Real Finset Erdos970.RadialFreeze4
noncomputable section

namespace Config.Certified
variable {B : Config} {S : Finset (List ℕ)} {w W : ℝ}
variable (c : B.Certified S w W) {T : Tag} (hT : T ∈ B.tags S)
    {P : ℕ} (hP : P ∈ B.terms T)
include c hT hP

/-- Literal full-column leaves, before any reindexing. -/
theorem leaf2 {g : List ℕ} (hg : g ∈ grid B.η T.axes) : B.Actual w (T.m * P * g.prod) :=
  c.actual _ (mem_biUnion.mpr ⟨T,hT,B.mem_parents.mpr ⟨P,hP,g,hg,rfl⟩⟩)

theorem leaf_squarefree2 : ∀ g ∈ grid B.η T.axes, Squarefree (T.m * P * g.prod) :=
  fun _ hg ↦ (c.leaf2 hT hP hg).squarefree

theorem m_pos2 : 0 < T.m := by
  obtain ⟨g,hg⟩ := (c.cellDeck2 hT).isListGrid.nonempty
  have hp : 0 < (T.m*P*g.prod : ℕ) := Nat.cast_pos.mp
    ((mul_pos (by norm_num) B.hX).trans_le (c.leaf2 hT hP hg).dyad.1)
  exact Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right hp)

/-- Uniformly over every free word from a bound on prime factors of `h`. -/
theorem leaf_coprime2 {h : ℕ} (hh : h ≠ 0) (small : ∀ p ∈ h.primeFactors, (p:ℝ) ≤ w) :
    ∀ g ∈ grid B.η T.axes, (T.m * P * g.prod).Coprime h := by
  intro g hg
  let z := c.leaf2 hT hP hg
  have pos : 0 < T.m*P*g.prod := Nat.cast_pos.mp ((mul_pos (by norm_num) B.hX).trans_le z.dyad.1)
  apply Nat.coprime_of_dvd
  intro p hp hpd hph
  exact (z.rough p ((Nat.mem_primeFactorsList pos.ne').mpr ⟨hp,hpd⟩)).not_ge
    (small p (Nat.mem_primeFactors.mpr ⟨hp,hph,hh⟩))

/-- The physical inverse needs the upper row budget on the same parent,
without any loss from rounding the mesh or multiplying by `h`. -/
theorem leaf_budget2 {s H : ℕ} {Cg Q : ℝ} (dim : Slab12.Dims B s H Cg Q) (hQ : 0 < Q) :
    ∀ g ∈ grid B.η T.axes, (H:ℝ) / (T.m*P*g.prod:ℕ) ≤ 2*Q := by
  intro g hg
  let d := T.m*P*g.prod
  have hd := (c.leaf2 hT hP hg).dyad.1
  have h₁ : B.X ≤ (d:ℝ) := by linarith only [hd,B.hX]
  have hd' : 0 < (d:ℝ) := B.hX.trans_le h₁
  rw [dim.axis] at h₁
  exact (div_le_iff₀ hd').mpr (by simpa only [mul_comm (2*Q)] using (div_le_iff₀ (show 0 < 2*Q by positivity)).mp h₁)

end Config.Certified

namespace CellDeck2
variable {B : Config} {T : Tag} (A : CellDeck2 B T)
variable {s H : ℕ} {Cg Q : ℝ} (dim : Slab12.Dims B s H Cg Q)
include dim

/-- Uniform scale eligibility for `EndpointInverse4.eventually_rectangle`. -/
theorem heights (hL : 1 ≤ log (H:ℝ)) :
    (log (H:ℝ)) ^ (3/100:ℝ) ≤ A.Y ∧ A.Y ≤ (log (H:ℝ)) ^ (8/100:ℝ) := by
  refine ⟨?_,?_⟩
  · refine le_trans ?_ A.lower
    rw [dim.lower]; exact rpow_le_rpow_of_exponent_le hL (by norm_num)
  · refine A.upper.trans ?_
    rw [dim.upper]; exact rpow_le_rpow_of_exponent_le hL (by norm_num)

theorem physical_cells : A.box.InCells A.F.ur A.F.u ((log (H:ℝ)) ^ (-Cg)) := by
  have eqm : B.η = (log (H:ℝ)) ^ (-Cg) := dim.mesh_eq
  rw [← eqm]; exact A.F.inCells

end CellDeck2
end
end MarkedBox12
