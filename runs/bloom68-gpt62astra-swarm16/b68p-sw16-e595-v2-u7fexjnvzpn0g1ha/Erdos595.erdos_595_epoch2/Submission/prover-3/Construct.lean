import Submission.ConeHost
import Submission.Fusion3
import Submission.SpareMask
import Submission.RowFinal

/-! # The infinite edge-Folkman construction -/
namespace Erdos595
open SimpleGraph Function Fusion3
universe u

/-- Assemble the layered graph and use the skew-row Ramsey principle to obstruct every
edge coloring by natural numbers. -/
theorem witness : ∃ (V : Type u) (_ : Infinite V) (G : SimpleGraph V), G.CliqueFree 4 ∧
    ¬ (∃ F : ℕ → SimpleGraph V, (∀ i, (F i).CliqueFree 3) ∧ G = ⨆ i, F i) := by
  classical
  obtain ⟨θ,ι,h⟩ := RowFinal.exists_rowFork.{u}
  let J := θ.ToType
  let I := ι.ToType
  obtain ⟨i0,j0,_,x0,_,_,hi,_,_,_,_,_⟩ := h (fun _ _ _ _ => 0)
  have hj : Nonempty J := ⟨x0⟩
  let e0 : Fusion3.Arc I := ⟨i0,j0,hi⟩
  obtain ⟨K,hnK,hM⟩ := Mask.exists_alphabet I (Profile J I)
  let tok0 : Tok J I K := (e0,fun _ => Classical.ofNonempty)
  have hnT : Nonempty (Tok J I K) := ⟨tok0⟩
  let C := ConeConstruction.make J (Msk I K) (Tok J I K × ℕ)
  have cinf : Infinite C.V := C.infinite
  refine ⟨C.V,cinf,C.G,C.free4,?_⟩
  rintro ⟨F,hF,heq⟩
  let d (a b : C.V) := if h' : ∃ i, (F i).Adj a b then h'.choose else 0
  have hd {a b : C.V} (hab : C.G.Adj a b) : (F (d a b)).Adj a b := by
    have h' : ∃ i, (F i).Adj a b := iSup_adj.mp (heq ▸ hab)
    simpa only [d,dif_pos h'] using h'.choose_spec
  have havoid (a b c : C.V) (hab : C.G.Adj a b) (hac : C.G.Adj a c) (hbc : C.G.Adj b c)
      (h₁ : d a b = d a c) (h₂ : d a c = d b c) : False := by
    apply hF (d a b) {a,b,c} (is3Clique_triple_iff.mpr ⟨hd hab, ?_, ?_⟩)
    · rw [h₁]; exact hd hac
    · rw [h₁,h₂]; exact hd hbc
  have hs : Spawn C.G C.lvl d I K := by
    intro z S hl ht
    obtain ⟨g,hg,ha,hc⟩ := C.cones d z S hl ht
    refine ⟨fun u t => g (u,t,0),?_,fun u t => hg u (t,0),fun u t => ha u (t,0),fun u t t' => hc u (t,0) (t',0)⟩
    intro a b hh
    have hp := g.injective hh
    exact (congrArg (fun q : Msk I K × (Tok J I K × ℕ) => (q.1,q.2.1)) hp)
  obtain ⟨D,hD⟩ := skew C.lvl d (fun _ _ h' => C.same h') hs hM tok0 havoid
  let d' (i j : I) (x y : J) := if hij : i < j then D ⟨i,j,hij⟩ x y else 0
  obtain ⟨i,j,k,x,y,z,hij,hjk,hxy,hyz,h₁,h₂⟩ := h d'
  have eq₁ := h₁; have eq₂ := h₂
  simp only [d',dif_pos hij,dif_pos hjk] at eq₁ eq₂
  exact hD ⟨i,j,hij⟩ ⟨j,k,hjk⟩ rfl x y z hxy hyz eq₁ eq₂

end Erdos595
