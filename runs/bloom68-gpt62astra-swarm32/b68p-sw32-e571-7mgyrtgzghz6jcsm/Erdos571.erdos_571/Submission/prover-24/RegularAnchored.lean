import Submission.LightCap
import Submission.CleanFromHeavy
import Submission.AnchorNumeric
import Submission.ShadowModel

/-! # Finite packed shadow bound for anchored subdivisions -/

namespace Erdos571
open SimpleGraph

/-- Completing the light side of the dichotomy: the caps on shorter heavy path families
in nearly regular free hosts imply the packed-shadow inequality for the anchored transform. -/
theorem packed_bound_of_few {R U I : Type}
    (T : SimpleGraph (R ⊕ U)) (c : R ⊕ U → Bool) (m : ℕ)
    (hI : Nonempty I) (hc : ∀ ⦃x y⦄, T.Adj x y → c x ≠ c y)
    (hr : ∀ x y : R, ¬T.Adj (.inl x) (.inl y)) (hconn : (rootedPower T I).Preconnected)
    (hfew : ∀ K : ℕ, 1 ≤ K → CleanAbund.FewExceptional (m+1) K
      (rootedPower (Anchor.graph T c m) I)) :
    PackedShadowBound (m+1) (rootedPower T I) (rootedPower (Anchor.graph T c m) I) := by
  intro K hK
  obtain ⟨C,D,A,_,_,hclean⟩ := CleanAbund.clean_of_few (hfew K hK)
  refine ⟨A * Clean6.loss (m+1) C, D, ?_⟩
  intro V _ _ G _ hbi hfree d hd hdeg
  obtain ⟨S,hw,hcap,hmass⟩ := hclean G hbi hfree d hd hdeg
  apply LightCap.regular_light_bound G (rootedPower T I) (m+1) C A K d (by omega)
    (fun v => (hdeg v).2) S _ hw hmass
  · intro a b Q hwalk hsimple hab χ hχ hpair hmid
    exact ShadowModel.packed_shadow_le (T := T) (c := c) m G hc hr hconn a b Q hwalk hsimple
      hab χ hχ hpair hmid (fun ⟨M⟩ => hfree (M.contained hI))
  · intro a t h _ ht x y
    exact hcap a t h ht x y

end Erdos571
