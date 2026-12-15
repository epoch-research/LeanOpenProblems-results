import Submission.H.Cut
import Submission.H.Tiny
import Submission.H.Several
import Submission.H.Open
import Submission.H.Finance

/-! The limiting crossings have constant density along each active line. -/
noncomputable section
namespace Erdos104.H
open Erdos104 D A M W T Z Filter Topology
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System}

theorem few (h : Few a) : False := by
  obtain ⟨δ,hδ,hw⟩ := h
  obtain ⟨η,hη,g⟩ := cut_size a hδ
  apply no_hereditary
  refine ⟨η,hη,fun n => ?_⟩
  obtain ⟨M,L,hc⟩ := g n
  obtain ⟨ε,he,hs⟩ := constant_slopes a M
  have hk := zero_lt_one.trans_le a.hk
  obtain ⟨b,S,m,hE,hb,hl,hn,hm⟩ := hw L (min ε (1/(4*a.K))) (by positivity)
  have h1 : 4*b.ε*a.K ≤ 1 := by
    have h2 := (le_div_iff₀ (by positivity : 0 < 4*a.K)).mp (hb.trans (min_le_right _ _))
    linarith only [h2]
  obtain ⟨G,hG,hN,hM,hL⟩ := hc b h1 S hE hl hn
  have ht := hG.trans hE
  exact ⟨G,b.good.slim.sub ht,b.good.real.sub ht,hs b G ht (hb.trans (min_le_left _ _)) hM m
    (fun e h i => (hm e (hG h) i).trans (min_le_left _ _)),hN,hL⟩

theorem flat (h : Equipped Y C) (z : Lens Y C F) : Flat z := by
  have hg := gates h z
  have ho := opened (sight z) hg
  exact homogenize ho (align ho hg) ((alternatives z).resolve_right few) (sight z)

end Erdos104.H
