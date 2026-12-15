import Submission.M.Plenty
import Submission.M.Move
import Submission.M.Shear

/-! Simultaneously shrink the angular and position errors without losing density. -/
noncomputable section
namespace Erdos104.M
open Erdos104 D A Cu Filter

structure Frame where
  K : ℝ
  s : ℝ
  T : Regime
  hk : 1 ≤ K
  hs : 0 < s

abbrev Scene (a : Frame) := Stage a.K a.s a.T

abbrev Stage.p {K s t} (b : Stage K s t) := pos b.q s b.d

def Staged (a : Frame) := ∃ δ : ℝ, 0 < δ ∧
  ∀ ε : ℝ, 0 < ε → ∀ n : ℕ, ∃ b : Scene a, b.ε ≤ ε ∧ n ≤ N b.E ∧ Large δ b.E

open PlentyAux in
theorem stages (h : Dense (fun _ _ => True)) : ∃ a, Staged a := by
  obtain ⟨K,T,δ,hK,hδ,hA⟩ := arc (get_raw (get_band h))
  obtain ⟨J,L,S,hL,hS,hB⟩ := pick hK
  let P (ε : ℝ) (j : Fin J) (_ : Draw) (F : System) := ∃ b : Stage L (S j) T, b.E = F ∧ b.ε ≤ ε
  have H (ε : ℝ) (hε : 0 < ε) : ∃ j, Many (keep (Fin J) δ) (P ε j) := by
    obtain ⟨η,hη,g⟩ := hB ε hε
    have H : Many δ (fun d E => ∃ q, Arc K η q d E T) := by
      intro n
      obtain ⟨d,E,q,hg,hd,hn,hq⟩ := hA η hη n
      exact ⟨d,E,hg,⟨q,hq⟩,hn,hd⟩
    apply colors hδ H
    rintro d E hg ⟨q,hq⟩
    obtain ⟨c,hc⟩ := g hg hq
    exact ⟨c, fun j F hs => hc F hs j⟩
  have H' : ∃ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), ∃ j, Many (keep (Fin J) δ) (P ε j) :=
    (eventually_mem_nhdsWithin (s := Set.Ioi (0:ℝ)) (a := 0) |>.mono fun x hx => H x hx).frequently
  obtain ⟨j,hj⟩ := frequently_exists.mp H'
  refine ⟨⟨L,S j,T,hL,hS j⟩,_,keep_pos (Fin J) hδ,fun ε hε n => ?_⟩
  obtain ⟨ε',hf,hl⟩ := (hj.and_eventually (eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds hε))).exists
  obtain ⟨_,_,_,⟨b,rfl,hb⟩,hn,hd⟩ := hf n
  exact ⟨b,hb.trans (le_of_lt hl),hn,hd⟩

end Erdos104.M
