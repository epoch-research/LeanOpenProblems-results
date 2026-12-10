import Submission.Stage7
import Submission.RollGraph24

/-! # Probability of one actual stage test

The full graph (both orientations) has tolerance `ε * ell` for the good
non-diagonal test, and `ε * ell / countCap d` for the raw upper test.
Rates and lifetime are on actual endpoint keys, not auxiliary products. -/

namespace Erdos66.Roll.Stage7
open Real Budget7 Erdos66.Bern

namespace Coeff
variable {M : Model} {d v : ℕ} (A : Coeff M d v)
include A
variable {p : Key → ℝ} {n t s B : ℕ} {keep : ℕ → ℕ → Prop} {E : Finset (ℕ × ℕ)}

theorem good_tail (hn : n ≤ B) (hE : E ⊆ M.pairs n t s keep)
    (hloop : ∀ e ∈ E, t=s → ¬M.loop t e.1 e.2) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (hgeom : M.PackGeom24 t s E p 1 (exp (-(marginLog M v/16)))
      (exp (-(marginLog M v/16))) (8*marginLog M v))
    (hμ : M.expect24 t s E p ≤ 4*scale M v) :
    prob (fun i : M.keyUniverse B => p i) (fun z => precision d*scale M v ≤
        |(M.onCount t s E (M.liftMask B z):ℝ) - M.expect24 t s E p|) ≤
      8*exp (-(17*marginLog M v)) := by
  rw [← A.good_threshold]
  have hpos := precision_pos A.ok.width_pos
  have hle := precision_le_one A.ok.width_pos
  exact M.moderate24 hn hE hloop hp hgeom (by norm_num) (exp_pos _) (by norm_num) (by linarith [A.low])
    (by simp) A.good_cut A.near_col hμ (by positivity) (by linarith) A.good_rate

theorem raw_tail (hn : n ≤ B) (hE : E ⊆ M.pairs n t s keep)
    (hloop : ∀ e ∈ E, t=s → ¬M.loop t e.1 e.2) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (hgeom : M.PackGeom24 t s E p (edgeCap d) (exp (-(scale M v/(128*(d:ℝ)))))
      (exp (-(scale M v/(128*(d:ℝ))))) (2*scale M v))
    (hμ : M.expect24 t s E p ≤ need d * scale M v) :
    prob (fun i : M.keyUniverse B => p i) (fun z => precision d*scale M v/countCap d ≤
        (M.onCount t s E (M.liftMask B z):ℝ)) ≤ 4*exp (-(4*scale M v)) := by
  rw [← A.raw_threshold]
  obtain ⟨hm, hm', hmx, hc, hB⟩ := A.raw_inputs hμ le_rfl
  have hd : (0:ℝ) < (d:ℝ) := by exact_mod_cast A.ok.width_pos
  have hW : 0 < edgeCap d := by dsimp [edgeCap]; positivity
  have hL : 0 < rawClip d := by dsimp [rawClip]; positivity
  have he := zero_lt_one.trans_le A.ok.scale_pos
  exact M.rare24 hn hE hloop hp hgeom hW (exp_pos _) hL (by positivity) A.raw_row
    A.raw_cut hm hm' hmx hc hB

end Coeff
end Erdos66.Roll.Stage7
