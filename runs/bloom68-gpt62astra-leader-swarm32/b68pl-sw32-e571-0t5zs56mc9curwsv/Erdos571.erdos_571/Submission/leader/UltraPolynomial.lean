import Submission.UltraGraph
import Submission.LowerPolynomial

/-! A specialization principle for polynomial function graphs over an uncountable binary field. -/

open Filter SimpleGraph

namespace Erdos571.Ultra
open Erdos571.Lower

variable {E R I B Z W : Type} [Fintype E] [Fintype B] [Fintype Z] [Fintype W]

omit [Fintype W] in
theorem compatible_polyFunc (K : ℕ → Type) [∀ i, Field (K i)]
    (c : W × Mon E (B ⊕ Z) → FieldProd K) :
    Compatible K (fun i ↦ polyFunc (fun j ↦ rep K (c j) i)) (polyFunc c) := by
  intro x z
  funext w
  let d j := rep K (c j)
  let x' b i := x i b
  let z' v i := z i v
  have hc : (mk K) ∘ d = c := funext fun j ↦ mk_rep K (c j)
  have hm := map_polyFunc (mk K) d x' z' w
  rw [hc] at hm
  refine hm.symm.trans <| congrArg (mk K) (funext fun i ↦ ?_)
  exact map_polyFunc (Pi.evalRingHom K i) d x' z' w

theorem eventual_free_of_generic (H : (J : Type) → SimpleGraph (R ⊕ J × I))
    (hmap : ∀ {J J' : Type} (g : J → J') {u v}, (H J).Adj u v → (H J').Adj (relabel g u) (relabel g v))
    (hchar : ∀ (K : Type) [Field K] [CharP K 2] [Uncountable K],
      ∃ c : W × Mon E (B ⊕ Z) → K, (H Cantor).Free (funcGraph (polyFunc c))) :
    ∃ t : ℕ, ∀ᶠ k : ℕ in atTop, ∃ f : Op (GaloisField 2 (k+1)) B Z W,
      (H (Fin t)).Free (funcGraph f) := by
  apply eventual_free_of_ultra H hmap
  intro K hF hP hU
  obtain ⟨c,hc⟩ := hchar (FieldProd K)
  exact ⟨_,_, compatible_polyFunc K c, hc⟩

end Erdos571.Ultra

