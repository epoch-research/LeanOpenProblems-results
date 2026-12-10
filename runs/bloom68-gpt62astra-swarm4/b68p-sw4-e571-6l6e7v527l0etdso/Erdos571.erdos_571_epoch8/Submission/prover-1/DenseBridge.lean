import Submission.PathMass
import Submission.DenseCone

/-! Bridge from ample coordinate paths to the dense-relation forcing lemma. -/
namespace Erdos571
open Finset SimpleGraph PathCount DenseRoute

/-- A coordinate witness avoiding every forbidden set supplies a fresh path. -/
theorem PathCount.Clear.fresh {V : Type} [Fintype V] {G : SimpleGraph V} {j M : ℕ} {x y : V}
    (h : Clear G j M x y) (hj : 1 ≤ j) : Fresh G j M x y := by
  classical
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hj
  intro Z hz
  obtain ⟨p,hp,he,hf⟩ := h Z hz
  have he₁ := congrArg Prod.fst he
  have he₂ := congrArg Prod.snd he
  change p 0 = x at he₁
  change p (Fin.last (m+1)) = y at he₂
  rw [← he₁,← he₂]
  apply openPath_of_coords p (mem_paths.mp hp).1 (mem_paths.mp hp).2
  intro i; exact hf _ (by simp) (by simpa using i.isLt)

/-- No length up to the subdivision length can support a dense replaceable relation. -/
theorem Apex.Skel.noDense {U : Type} [Fintype U] (S : Apex.Skel U) (m K : ℕ) (hK : 1 ≤ K) :
    NoDense (S.cone m) (m+1) K := by
  classical
  intro j hj hjm C hC
  obtain ⟨M,D₀,force⟩ := force_cone S m j C K hj hjm hC hK
  refine ⟨M,D₀,?_⟩
  intro V _ G _ d hd hΔ hfree a A B ha hA hB hR
  exact hfree (force G d hd (fun z ↦ (G.degree_le_maxDegree z).trans hΔ) a A B
    (Clear G j M) ha hA hB hR (fun _ _ _ _ hc ↦ hc.fresh (by omega)))

end Erdos571
