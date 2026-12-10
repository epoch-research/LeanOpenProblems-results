import Submission.NormMass27
import Submission.ModelSigns15

/-! Reduce the normalized grid count to a synchronized product of the actual Jacobi signs. -/

namespace Erdos66.Roll.Raw27
open Finset
variable (M : Model)
local instance primeInst (c : ℕ) : Fact (M.p c).Prime := ⟨M.prime_p c⟩
/-- With the prescribed arithmetic progression of slopes, the sum of the slopes
on an exact layer equals sigma(0)+sigma(h), independent of the particular split. -/
noncomputable def phase {u d : ℕ} (z : WallGrid M u d) (c : Fin d) (h : ℕ) : ℝ :=
  ((quadraticChar (ZMod (M.p (u+c.val)))
    ((M.slope (u+c.val) h + M.slope (u+c.val) 0 : ZMod (M.p (u+c.val))) *
        (z.2 c).2 - (z.2 c).1^2)) : ℝ)

theorem phase_le {u d : ℕ} (z : WallGrid M u d) (c : Fin d) (h : ℕ) : |phase M z c h|≤1 := by
  unfold phase
  rcases (quadraticChar_isQuadratic (ZMod (M.p (u+c.val))))
      ((M.slope (u+c.val) h + M.slope (u+c.val) 0 : ZMod (M.p (u+c.val))) *
        (z.2 c).2 - (z.2 c).1^2) with hc|(hc|hc) <;> rw [hc] <;> norm_num

theorem singleCorr_eq_prod {u d : ℕ} (t s : ℕ) (z : WallGrid M u d) (i j : ℕ)
    (Sg : ℕ → ℕ → ℤ) (hSg : ∀ c ∈ shared M u d t s, ∀ l ∈ ({i,j}:Finset ℕ),
      Sg (u+c.val) l = quadraticChar (ZMod (M.p (u+c.val))) (M.slope (u+c.val) l))
    (hchar : ∀ c ∈ shared M u d t s, ringChar (ZMod (M.p (u+c.val))) ≠ 2)
    (hA : ∀ c ∈ shared M u d t s, (M.slope (u+c.val) i : ZMod (M.p (u+c.val))) ≠ 0)
    (hB : ∀ c ∈ shared M u d t s, (M.slope (u+c.val) j : ZMod (M.p (u+c.val))) ≠ 0)
    (hAB : ∀ c ∈ shared M u d t s,
       (M.slope (u+c.val) i + M.slope (u+c.val) j : ZMod (M.p (u+c.val))) ≠ 0)
    (hL : ∀ c ∈ shared M u d t s,
       (M.slope (u+c.val) i + M.slope (u+c.val) j : ZMod (M.p (u+c.val))) =
          (M.slope (u+c.val) (i+j) + M.slope (u+c.val) 0)) :
    (singleCorr M t s z i j : ℝ) = ∏ c ∈ shared M u d t s,
      (1 + ((Sg (u+c.val) i * Sg (u+c.val) j : ℤ) : ℝ) * phase M z c (i+j)) := by
  rw [singleCorr, Nat.cast_prod]
  refine prod_congr rfl fun c hc ↦ ?_
  rw [phase, ← hL c hc, hSg c hc i (by simp), hSg c hc j (by simp)]
  exact_mod_cast Construction.parabCount_eq (a := (z.2 c).1) (b := (z.2 c).2)
      (hchar c hc) (hA c hc) (hB c hc) (hAB c hc)

/-- Pointwise reduction of the unrestricted density to the normalized synchronized
layer sum of the sign-table theorem. Every phase depends on the sum of labels only. -/
theorem gridDensity_eq_signed {u d : ℕ} (t s : ℕ) (z : WallGrid M u d)
    (hut : u ≤ M.left t) (htu : t ≤ u + d) (hus : u ≤ M.left s) (hsu : s ≤ u + d)
    (hchar : ∀ c ∈ shared M u d t s, ringChar (ZMod (M.p (u+c.val))) ≠ 2)
    (hA : ∀ c ∈ active M u d t, ∀ i < M.k t, (M.slope (u+c.val) i : ZMod (M.p (u+c.val))) ≠ 0)
    (hB : ∀ c ∈ active M u d s, ∀ j < M.k s, (M.slope (u+c.val) j : ZMod (M.p (u+c.val))) ≠ 0)
    (hAB : ∀ c ∈ shared M u d t s, ∀ i < M.k t, ∀ j < M.k s,
       (M.slope (u+c.val) i + M.slope (u+c.val) j : ZMod (M.p (u+c.val))) ≠ 0)
    (hL : ∀ c ∈ shared M u d t s, ∀ i < M.k t, ∀ j < M.k s,
       (M.slope (u+c.val) i + M.slope (u+c.val) j : ZMod (M.p (u+c.val))) =
          (M.slope (u+c.val) (i+j) + M.slope (u+c.val) 0)) :
    M.gridDensity u d t s (fun _ _ ↦ True) z =
      (∑ r : ZMod (M.U u), ∏ c ∈ shared M u d t s,
        (1 + ((M.slopeSign (u+c.val) (M.label t r.val) *
          M.slopeSign (u+c.val) (M.label s (z.1-r).val) : ℤ) : ℝ) *
          phase M z c (M.label t r.val + M.label s (z.1-r).val))) / (M.U u : ℝ) := by
  rw [gridDensity_eq_corr M t s z hut htu hus hsu hA hB]
  apply congrArg (fun y : ℝ => y / (M.U u : ℝ))
  refine sum_congr rfl fun r _ => ?_
  have ht : M.label t r.val < M.k t := Nat.mod_lt _ (M.k_pos _)
  have hs : M.label s (z.1-r).val < M.k s := Nat.mod_lt _ (M.k_pos _)
  apply singleCorr_eq_prod M t s z _ _ M.slopeSign (fun c _ l _ => M.slopeSign_eq_char _ _) hchar
    (fun c hc => hA c (mem_inter.mp hc).1 _ ht) (fun c hc => hB c (mem_inter.mp hc).2 _ hs)
    (fun c hc => hAB c hc _ ht _ hs) (fun c hc => hL c hc _ ht _ hs)

end Erdos66.Roll.Raw27
#print axioms Erdos66.Roll.Raw27.gridDensity_eq_signed
