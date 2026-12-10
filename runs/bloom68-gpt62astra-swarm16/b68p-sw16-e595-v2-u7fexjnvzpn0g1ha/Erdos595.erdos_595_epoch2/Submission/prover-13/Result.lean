import Submission.Fusion3
import Submission.ConeHost
import Submission.FinishGraph
import Submission.SpareMask
import Submission.RowFinal

/-! # Assembling the masked host and row test

A putative avoiding coloring of the host yields a row array excluding a skew
monochromatic triangle. The cardinal sizes of its two ordinal axes were chosen
so that every such array has precisely that pattern. -/
namespace Erdos595
universe u

open Fusion3

theorem full_witness : ∃ (V : Type u) (_ : Infinite V) (G : SimpleGraph V),
    G.CliqueFree 4 ∧ ¬(∃ H : ℕ → SimpleGraph V, (∀ i, (H i).CliqueFree 3) ∧ G = ⨆ i, H i) := by
  classical
  obtain ⟨θ,ι,hfork⟩ := RowFinal.exists_rowFork.{u}
  let J := θ.ToType
  let I := ι.ToType
  obtain ⟨i,j,_,x,_,_,hij,_⟩ := hfork (fun _ _ _ _ => 0)
  obtain ⟨K,hK,hm⟩ := Mask.exists_alphabet I (Profile J I)
  let _ : Nonempty K := hK
  let tok0 : Tok J I K := (⟨i,j,hij⟩,fun _ => Classical.ofNonempty)
  let H := ConeConstruction.make J (Msk I K) (Tok J I K)
  apply finish_witness H.free4
  rintro ⟨d,hd⟩
  have hsp : Spawn H.G H.lvl d I K := by
    intro z S hlow htf
    obtain ⟨g,hlev,hadj,hcol⟩ := H.cones d z S hlow htf
    exact ⟨fun m b => g (m,b),g.injective,hlev,hadj,hcol⟩
  have hv : Nonempty H.V := by
    obtain ⟨f, _⟩ := H.cone d x (fun _ => Classical.ofNonempty) ∅ (by simp) (by simp)
    exact ⟨f tok0⟩
  obtain ⟨D,hD⟩ := skew H.lvl d (fun _ _ h => H.same h) hsp hm tok0
    (fun a b c hab hac hbc hc hd' => hd.2 a b c hab hac hbc hc (hc.trans hd'))
  let table (a b : I) (r s : J) := if h : a < b then D ⟨a,b,h⟩ r s else 0
  obtain ⟨a,b,c,r,s,t,hab,hbc,hrs,hst,h₁,h₂⟩ := hfork table
  exact hD ⟨a,b,hab⟩ ⟨b,c,hbc⟩ rfl r s t hrs hst
    (by simpa only [table,dif_pos hab] using h₁)
    (by simpa only [table,dif_pos hab,dif_pos hbc] using h₂)

end Erdos595
