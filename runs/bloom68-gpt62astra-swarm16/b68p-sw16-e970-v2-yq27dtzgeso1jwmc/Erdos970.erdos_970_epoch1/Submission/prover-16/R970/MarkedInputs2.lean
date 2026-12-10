import Submission.R970.MarkedLeaf2
import Submission.R970.GridInputs11

/-! The primary producer supplies every field of the signed endpoint packet.
The only occupancy condition is that the terminal interval is populated; the
full free grid is nonempty from productivity of its literal cells. -/
namespace MarkedBox12.Config.Certified
open Finset Real Forced12 Erdos970.CellProfile4 Erdos970.SignedGrid11 Erdos970.SignedPacket10
noncomputable section

private theorem small_core {Q : ℝ} (hQ : 2 ≤ Q) {p : ℕ} (hp : p ∈ core Q) :
    (p:ℝ) ≤ Q^(0.8:ℝ) := by
  have hQ₀ : 0 ≤ Q := by linarith
  have hQ₁ : 1 ≤ Q := by linarith
  rcases mem_union.mp hp with hp | hp
  · have hp' := (Nat.mem_primesLE.mp hp).1
    calc (p:ℝ) ≤ (2*Q)^(1/3:ℝ) := (Nat.le_floor_iff (by positivity)).mp hp'
         _ ≤ (Q^2)^(1/3:ℝ) := rpow_le_rpow (by positivity) (by nlinarith) (by norm_num)
         _ = Q^((2:ℝ)*(1/3)) := by rw [rpow_mul hQ₀, rpow_two]
         _ ≤ _ := rpow_le_rpow_of_exponent_le hQ₁ (by norm_num)
  · have hp' := (Nat.mem_primesLE.mp (mem_sdiff.mp hp).1).1
    exact ((Nat.le_floor_iff (by positivity)).mp hp').trans (rpow_le_rpow_of_exponent_le hQ₁ (by norm_num))

/-- Exact signed-grid input at the original row key, before choosing any
endpoint, frequency, core, rational source, exception or phase. -/
def inputs11 {B : Config} {S : Finset (List ℕ)} {s H : ℕ} {Cg Q W : ℝ}
    (c : B.Certified S (Q^(0.8:ℝ)) W) (dim : Slab12.Dims B s H Cg Q)
    (hL : 1 ≤ log (H:ℝ)) (hQ : 2 ≤ Q) {T : Tag} (hT : T ∈ B.tags S) (occupied : (B.terms T).Nonempty) :
    Inputs s H T.m Cg Q (T.R B.η B.X) (B.terms T)
      (cell B.η (T.axes[B.s]'(by rw [(c.shape T hT).size]; omega))) (grid B.η T.axes) := by
  classical
  let d := c.cellDeck2 hT
  let Z := T.R B.η B.X
  let row := cell B.η (T.axes[B.s]'(by rw [d.width]; omega))
  let G := grid B.η T.axes
  have hη : B.η = (log H)^(-Cg) := dim.mesh_eq
  have zpos : 0 < Z := T.R_pos _ B.hX
  have hQ0 : 0 < Q := by linarith
  have term := fun P (hp : P ∈ B.terms T) ↦ (mem_interval zpos).mp hp
  have zrange := c.radius T hT
  rw [dim.level] at zrange
  have y := d.heights dim hL
  have hm := c.m_pos2 hT occupied.choose_spec
  have hprefix : (T.m:ℝ)*Z ≤ H := by
    obtain ⟨P,hp⟩ := occupied
    obtain ⟨g,hg⟩ := d.isListGrid.nonempty
    have gp := d.isListGrid.prod_pos hg
    have hd := (c.leaf2 hT hp hg).dyad.2
    have hd₁ : (T.m*P:ℕ) ≤ T.m*P*g.prod := Nat.le_mul_of_pos_right _ gp
    have hp' : Z ≤ (P:ℝ) := by linarith only [(term P hp).2.1,zpos]
    calc (T.m:ℝ)*Z ≤ (T.m:ℝ)*P := mul_le_mul_of_nonneg_left hp' (Nat.cast_nonneg _)
         _ ≤ (T.m*P*g.prod:ℕ) := by exact_mod_cast hd₁
         _ ≤ 2*B.X := hd.le
         _ ≤ H := by
           rw [dim.axis, ← mul_div_assoc, div_le_iff₀ (by positivity)]
           nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) H) (show 0 ≤ Q-1 by linarith)]
  let mk {η : ℝ} {n : ℕ} (hn : n=s) (he : η=(log H)^(-Cg)) (M : Lanes η) (F : Profile n M d.Y)
      (hg : F.toPrimeBox.IsListGrid G) (hr : F.toPrimeBox.R = row) :
      Inputs s H T.m Cg Q Z (B.terms T) row G := by
    subst n η
    exact ⟨d.Y,M,F,hg,hr,y.1,y.2,zrange.1,zrange.2,hm,hprefix,
      fun P hp ↦ (term P hp).1, fun P hp ↦ ⟨by linarith only [(term P hp).2.1,zpos],
        by linarith only [(term P hp).2.2,zpos]⟩,
      fun _ hp ↦ c.leaf_squarefree2 hT hp, fun h hh hs _ hp ↦ c.leaf_coprime2 hT hp hh.ne_zero
        (fun p hp ↦ small_core hQ (hs hp)), fun _ hp ↦ c.leaf_budget2 hT hp dim hQ0⟩
  exact mk dim.size hη (markedLanes2 B) d.F d.isListGrid d.row_eq

end
end MarkedBox12.Config.Certified
