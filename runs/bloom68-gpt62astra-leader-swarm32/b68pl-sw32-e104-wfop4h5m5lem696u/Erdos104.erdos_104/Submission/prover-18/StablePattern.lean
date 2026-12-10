import Submission.CollapsePattern
import Submission.StablePocket

/-! # Original coalescent pattern to an indexed, calibrated robust pocket -/

noncomputable section
namespace Erdos104.StablePocket
open SnapshotCore CircleJacobian Filter Finset Topology
variable {N m : ℕ} (A : Collapse.Pattern N m) (hA : Collapse.Populated A)

abbrev sl := rosterIdx A.2 hA.1
abbrev ShotType := SnapshotCore.Shot (Fin m) (Fin A.1.val)

/-- Source data indexed by the very same center and site labels as the input pattern. -/
structure Frames where
  f : ℕ → ShotType A
  fixed : ∀ t, (f t).idx=sl A hA
  u : Fin A.1.val → Pt ℝ
  unit : ∀i, Collapse.circum (u i) 0
  points : Tendsto (fun t => (f t).p) atTop (𝓝 u)
  centers : Tendsto (fun t => (f t).o) atTop (𝓝 0)

lemma frames (hc : Collapse.HasLimit A) : Nonempty (Frames A hA) := by
  obtain ⟨p,q,u,hp,hq,hh,hp0,hq0,hu⟩ := hc
  exact ⟨⟨fun t => ofRosters A.2 hA.1 (p t) (q t) (hp t) (hq t) (hh t),fun _ => rfl,u,hu,hp0,hq0⟩⟩

/-- One fixed robust triple pattern equipped with an infinite ordered family of original
ordinary non-antipodal realizations. Every count is in native site or center labels. -/
structure Ready (J c N₀ : ℕ) where
  source : Frames A hA
  run : Run source.f (sl A hA) A.1.val J (tune J c)
  large : N₀ ≤ run.sel.U.card
  length_pos : 0 < run.length
  scaled : run.sel.U.card ≤ (8*(12*J))*run.length
  cap : c*(1+A.1.val/(16*J*(tune J c))) ≤ run.length
  stars : ∀ t i, 2*run.length+2 ≤ ((run.snap t).star i).card
  rank : ∀ S : CircleJacobian.Snapshot run.sel.O run.sel.U, S.idx=run.sel.localSlot →
    2*run.sel.U.card ≤ S.Jac.rank + 384*(12*J)

theorem ready (J c N₀ : ℕ) (hJ : 0<J) (hC : 0<c) (hn : start J c N₀ ≤ A.1.val)
    (hm : A.1.val^2 ≤ J*m) (h : Collapse.HasLimit A) :
    (∃ s : ShotType A, s.idx=sl A hA ∧ Fold s A.1.val J (tune J c)) ∨ Nonempty (Ready A hA J c N₀) := by
  obtain ⟨F⟩ := frames A hA h
  have hg := scheduled F.f (sl A hA) F.fixed J c N₀ A.1.val hJ hC hn (by simp) (by simpa using hm)
  rcases hg with ⟨j,hj⟩|⟨r,hl,hp,hs,hc,hm,hr⟩
  · exact Or.inl ⟨F.f j,F.fixed j,hj⟩
  · exact Or.inr ⟨⟨F,r,hl,hp,hs,hc,hm,hr⟩⟩

namespace Ready
variable {A hA} {J c N₀ : ℕ} (P : Ready A hA J c N₀)

lemma centers : Tendsto (fun t => (P.run.snap t).o) atTop (𝓝 0) := by
  apply tendsto_pi_nhds.mpr; intro e
  exact (tendsto_pi_nhds.mp P.source.centers (e:Fin m)).comp P.run.mono.tendsto_atTop

lemma points : Tendsto (fun t => pts (P.run.snap t).x) atTop (𝓝 (fun (i : P.run.sel.U) => P.source.u i)) := by
  apply tendsto_pi_nhds.mpr; intro i
  exact (tendsto_pi_nhds.mp P.source.points (i:Fin A.1.val)).comp P.run.mono.tendsto_atTop

end Ready
end Erdos104.StablePocket
