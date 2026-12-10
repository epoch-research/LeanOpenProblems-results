import Submission.Restrict
import Submission.FiniteShell
import Submission.GlobalHit
import Submission.Cover
import Submission.Slow

/-! # A slowly increasing profile that forces four-colorability -/
open SimpleGraph Filter
namespace E74

private def testRadius (i : ℕ) : ℕ := coverBound (i+1) (clusterCap (i+1))

/-- There is a single diverging function such that meeting its edge-deletion bounds
on every finite vertex set forces even an infinite graph to be four-colorable. -/
theorem slow_forces_four : ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧ ∀ {V : Type*} (G : SimpleGraph V),
    (∀ W : Finset V, ∃ E : Finset (Sym2 V), E.card ≤ f W.card ∧ ∃ c : V → Bool,
      ∀ ⦃x y : V⦄, x ∈ W → y ∈ W → G.Adj x y → s(x,y) ∉ E → c x ≠ c y) → G.Colorable 4 := by
  classical
  obtain ⟨f,hdiv,hf⟩ := exists_slow (fun i ↦ hitBound (testRadius i) i)
  refine ⟨f,hdiv,?_⟩
  intro V G h
  apply colorableOfFinite
  intro F
  let H := G.induce (F : Set V)
  have hs (i : ℕ) := localBipartize H (testRadius i) i (by
    intro W hW
    obtain ⟨D,hD,c,good⟩ := onInduce h (F : Set V) W
    exact ⟨D,hD.trans (hf i W.card hW),c,good⟩)
  choose E hE hsmall using hs
  apply finiteShell H E hE
  intro i S hScap hSE
  let J := H.deleteEdges (E i : Set _)
  have hcov (x : F) (hx : x ∈ envelope H S (i+1)) : ∃ z ∈ S, ∃ p : J.Walk x z, p.length ≤ i+1 := by
    obtain ⟨t,ht,p,hp⟩ := hx
    obtain ⟨z,hz,q,hq⟩ := lastFault (E i) S ht p hp
    exact ⟨z,hz.elim id (fun hh ↦ hSE hh),q,hq⟩
  have hle : coverBound (i+1) S.card ≤ testRadius i := by
    unfold testRadius coverBound
    gcongr <;> norm_num
  obtain ⟨b,hb⟩ := coverColor J (envelope H S (i+1)) S (i+1) hcov (by
    intro W hW
    obtain ⟨c,hc⟩ := hsmall i W (hW.trans hle)
    exact ⟨c,fun x hx y hy hadj ↦ hc hx hy hadj⟩)
  exact ⟨b, fun x y hx hy ↦ hb x hx y hy⟩

end E74
