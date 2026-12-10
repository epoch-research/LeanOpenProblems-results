import Submission.R970.MarkedBoxes12
namespace MarkedBox12.Config.Certified
open Real Forced12 Finset
variable {B : MarkedBox12.Config} {S : Finset (List ℕ)} {w W : ℝ}

theorem cofactorInputs6 (c : B.Certified S w W) {T : MarkedBox12.Tag} (hT : T ∈ B.tags S)
    {P : ℕ} (hP : P ∈ B.terms T) {u : List ℕ} (hu : u ∈ MarkedBox12.grid B.η T.axes) :
    u.length = B.s+1 ∧ (∀ q ∈ u, log (q:ℝ) ≤ B.hi) ∧
      (P:ℝ) ≤ (9/5) * (B.D:ℝ)^(43/100:ℝ) := by
  obtain ⟨Y,_,hyhi,hY,hgrid⟩ := (c.shape T hT).grid_axis B.hη
  obtain ⟨hlen,haxis⟩ := hgrid u hu
  refine ⟨hlen,?_,?_⟩
  · intro q hq
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hq
    have he := (Forced12.axis_log B.hη (haxis i hi)).2.2
    have hs := mul_le_mul_of_nonneg_right (Forced12.span (s:=B.s) (i:=i) (by omega)).2 hY.le
    change Flow6.ell u[i] ≤ B.hi
    linarith only [he, hs, hyhi, hY]
  · have hp := ((MarkedBox12.mem_interval (T.R_pos B.η B.hX)).mp hP).2.2
    linarith only [hp,(c.radius T hT).2]

theorem m_pos_of_parent6 (c : B.Certified S w W) {T : MarkedBox12.Tag} (hT : T ∈ B.tags S)
    (hne : (B.parents T).Nonempty) : 0 < T.m := by
  obtain ⟨d,hd⟩ := hne
  obtain ⟨P,_,u,_,rfl⟩ := B.mem_parents.mp hd
  have h := (c.actual _ (mem_biUnion.mpr ⟨T,hT,hd⟩)).dyad.1
  have hpos : 0 < T.parent P u := Nat.cast_pos.mp ((mul_pos (by norm_num) B.hX).trans_le h)
  exact Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right hpos)
end MarkedBox12.Config.Certified
