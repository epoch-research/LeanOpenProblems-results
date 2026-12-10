import Submission.RootedAnchoredCompatibility

/-! Interfaces for applying an explicitly bipartite graph theorem to rooted powers. -/

open SimpleGraph

namespace Erdos571.RootedAnchored

variable {A B I : Type*} {F : SimpleGraph (A ⊕ B)}

theorem splitPower_no_left_edges (R : Set (A ⊕ B)) (I : Type*)
    (hAA : ∀ a a', ¬ F.Adj (.inl a) (.inl a')) :
    ∀ u v : LeftPart R I, ¬ (splitPower F R I).Adj (.inl u) (.inl v) := by
  intro u v h
  cases u <;> cases v
  · exact hAA _ _ h
  · exact hAA _ _ h
  · exact hAA _ _ h
  · exact hAA _ _ h.2

theorem splitPower_no_right_edges (R : Set (A ⊕ B)) (I : Type*)
    (hBB : ∀ b b', ¬ F.Adj (.inr b) (.inr b')) :
    ∀ u v : RightPart R I, ¬ (splitPower F R I).Adj (.inr u) (.inr v) := by
  intro u v h
  cases u <;> cases v
  · exact hBB _ _ h
  · exact hBB _ _ h
  · exact hBB _ _ h
  · exact hBB _ _ h.2

theorem splitPower_connected (R : Set (A ⊕ B)) [Nonempty I]
    (hF : F.Preconnected) (hR : R.Nonempty) : (splitPower F R I).Connected :=
  (RootedPower.connected hF R hR).map (splitPowerIso F R I).symm.toHom
    (splitPowerIso F R I).symm.toEquiv.surjective

theorem splitPower_isBipartite (R : Set (A ⊕ B)) (I : Type*)
    (hF : F.IsBipartite) : (splitPower F R I).IsBipartite :=
  SimpleGraph.Colorable.of_hom (splitPowerIso F R I).toHom
    (RootedPower.isBipartite hF R I)

theorem extremalNumber_splitPower (R : Set (A ⊕ B)) (I : Type*) (n : ℕ) :
    extremalNumber n (splitPower F R I) = extremalNumber n (RootedPower.graph F R I) :=
  SimpleGraph.extremalNumber_congr_right (splitPowerIso F R I)

theorem extremalNumber_anchored_le (R : Set (A ⊕ B)) (hR : F.IsIndepSet R)
    (k : ℕ) [Nonempty I] (H : SimpleGraph (AnchoredPaths.Vertex F k))
    (hH : H ≤ AnchoredPaths.graph F k) (n : ℕ) :
    extremalNumber n (RootedPower.graph H (roots F R k) I) ≤
      extremalNumber n (AnchoredPaths.graph (splitPower F R I) k) :=
  (power_isContained_of_le F R hR k H hH).extremalNumber_le

end Erdos571.RootedAnchored

namespace Erdos571.RootedPower

theorem no_isolated {V I : Type*} {G : SimpleGraph V} (R : Set V) [Nonempty I]
    (hG : ∀ v, ∃ w, G.Adj v w) :
    ∀ x : Vertex R I, ∃ y, (graph G R I).Adj x y := by
  intro x
  obtain ⟨i, v, rfl⟩ := exists_inPetal R x
  obtain ⟨w, hw⟩ := hG v
  exact ⟨inPetal R i w, (petalCopy G R i).toHom.map_rel hw⟩

end Erdos571.RootedPower
