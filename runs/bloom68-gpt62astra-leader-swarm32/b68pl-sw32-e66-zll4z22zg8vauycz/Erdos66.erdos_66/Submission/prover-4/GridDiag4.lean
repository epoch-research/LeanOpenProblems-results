import Submission.RollDiag4
import Submission.RollGrid9

/-! # The diagonal stage estimate on the two-clock rolling grid

Only the left endpoint, layer size, buffer parameters and two nonvanishing
assertions from the signed-factor recipe are needed. In particular this
diagonal estimate applies independently of the chosen signs and hues.
-/
namespace Erdos66.Roll.Diag4
open Finset Filter

theorem grid_nearStruct {M : Model} (G : Grid9) (hl : M.left=G.left) (hk : M.k=G.k) (hb : M.b=G.buffer)
    (hp : ∀ c, (2 : ZMod (M.p c)) ≠ 0) (hu : ∀ c i, i<G.capacity c → (M.slope c i : ZMod (M.p c)) ≠ 0)
    {t r : ℕ} (ht : r≤t) : NearStruct M (G.width t) (G.round t) r := by
  refine ⟨?_,?_,?_,fun c _ ↦ hp c,?_⟩
  · have h := G.width_mono ht
    rw [hl]; unfold Grid9.left; omega
  · intro c hc
    have hct : c ≤ t := (le_of_lt (mem_Ico.mp hc).2).trans ht
    have h := G.round_mono hct
    rw [hb]; unfold Grid9.buffer bMax
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · rw [hk]; exact G.k_dvd_L_of_close M (fun c ↦ hb ▸ G.buffer_even c) hl (by omega)
  · intro c hc i hi
    have h := G.local_k_wall (t:=r) (s:=r) (Nat.le_succ _) (c:=c) (by simpa [Model.wall,hl] using hc)
    rw [hk] at hi
    exact hu c _ (lt_of_lt_of_le hi h)

/-- Full actual raw diagonal bound in every centered stage with the prescribed
clock test. Covers both neighboring layers in the target epoch.
No hypothesis on `n` itself, and mixed epochs vanish without an estimate. -/
theorem grid_eventual_diag {M : Model} (G : Grid9) (hl : M.left=G.left) (hk : M.k=G.k) (hb : M.b=G.buffer)
    (hp : ∀ c, (2 : ZMod (M.p c)) ≠ 0) (hu : ∀ c i, i<G.capacity c → (M.slope c i : ZMod (M.p c)) ≠ 0)
    (hm : M.meets G.width G.round stageGood) :
    ∀ᶠ t in atTop, ∀ n r s : ℕ, r∈Icc (t-1) t →
      (#(M.pairs n r s (M.diag r s)):ℝ) ≤ Real.log (M.N t) / (G.width t+2:ℝ)^10 :=
  eventual_diag (Eventually.of_forall fun _ _ hr ↦ grid_nearStruct G hl hk hb hp hu (mem_Icc.mp hr).2) hm

end Erdos66.Roll.Diag4
