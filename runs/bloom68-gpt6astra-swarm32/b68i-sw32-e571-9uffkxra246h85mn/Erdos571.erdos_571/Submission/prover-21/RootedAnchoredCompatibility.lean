import Submission.RootedPower
import Submission.AnchoredPaths

/-! Anchored subdivisions commute with identifying roots, as subgraph copies. -/

open SimpleGraph Function

namespace Erdos571.RootedAnchored

variable {A B I : Type*}

abbrev leftRoots (R : Set (A ⊕ B)) : Set A := {a | Sum.inl a ∈ R}
abbrev rightRoots (R : Set (A ⊕ B)) : Set B := {b | Sum.inr b ∈ R}

abbrev LeftPart (R : Set (A ⊕ B)) (I : Type*) := RootedPower.Vertex (leftRoots R) I
abbrev RightPart (R : Set (A ⊕ B)) (I : Type*) := RootedPower.Vertex (rightRoots R) I

def splitToPower (R : Set (A ⊕ B)) :
    LeftPart R I ⊕ RightPart R I → RootedPower.Vertex R I
  | .inl (.inl a) => .inl ⟨.inl a.1, a.2⟩
  | .inl (.inr ia) => .inr (ia.1, ⟨.inl ia.2.1, ia.2.2⟩)
  | .inr (.inl b) => .inl ⟨.inr b.1, b.2⟩
  | .inr (.inr ib) => .inr (ib.1, ⟨.inr ib.2.1, ib.2.2⟩)

def powerToSplit (R : Set (A ⊕ B)) :
    RootedPower.Vertex R I → LeftPart R I ⊕ RightPart R I := by
  intro x
  cases x with
  | inl r =>
    rcases r with ⟨a | b, hr⟩
    · exact .inl (.inl ⟨a, hr⟩)
    · exact .inr (.inl ⟨b, hr⟩)
  | inr iv =>
    rcases iv with ⟨i, ⟨a | b, hv⟩⟩
    · exact .inl (.inr (i, ⟨a, hv⟩))
    · exact .inr (.inr (i, ⟨b, hv⟩))

def splitEquiv (R : Set (A ⊕ B)) (I : Type*) :
    LeftPart R I ⊕ RightPart R I ≃ RootedPower.Vertex R I where
  toFun := splitToPower R
  invFun := powerToSplit R
  left_inv := by
    rintro ((⟨a, ha⟩ | ⟨i, ⟨a, ha⟩⟩) | (⟨b, hb⟩ | ⟨i, ⟨b, hb⟩⟩)) <;> rfl
  right_inv := by
    rintro (⟨a | b, h⟩ | ⟨i, ⟨a | b, h⟩⟩) <;> rfl

/-- A rooted power, displayed with its inherited bipartition. -/
def splitPower (F : SimpleGraph (A ⊕ B)) (R : Set (A ⊕ B)) (I : Type*) :
    SimpleGraph (LeftPart R I ⊕ RightPart R I) :=
  (RootedPower.graph F R I).comap (splitEquiv R I)

def splitPowerIso (F : SimpleGraph (A ⊕ B)) (R : Set (A ⊕ B)) (I : Type*) :
    splitPower F R I ≃g RootedPower.graph F R I :=
  SimpleGraph.Iso.comap (splitEquiv R I) _

noncomputable def petalVertex (R : Set (A ⊕ B)) (i : I) :
    A ⊕ B → LeftPart R I ⊕ RightPart R I :=
  Sum.map (RootedPower.inPetal (leftRoots R) i) (RootedPower.inPetal (rightRoots R) i)

@[simp] theorem split_petalVertex (R : Set (A ⊕ B)) (i : I) (v : A ⊕ B) :
    splitEquiv R I (petalVertex R i v) = RootedPower.inPetal R i v := by
  classical
  cases v with
  | inl a =>
    by_cases h : Sum.inl a ∈ R <;>
      simp [splitEquiv, splitToPower, petalVertex, RootedPower.inPetal, leftRoots, h]
  | inr b =>
    by_cases h : Sum.inr b ∈ R <;>
      simp [splitEquiv, splitToPower, petalVertex, RootedPower.inPetal, rightRoots, h]

theorem petalVertex_injective (R : Set (A ⊕ B)) (i : I) :
    Injective (petalVertex R i) := by
  intro u v h
  have heq := congrArg (splitEquiv R I) h
  simp only [split_petalVertex] at heq
  exact RootedPower.inPetal_injective R i heq

noncomputable def petalCopy (F : SimpleGraph (A ⊕ B)) (R : Set (A ⊕ B)) (i : I) :
    SimpleGraph.Copy F (splitPower F R I) where
  toHom := {
    toFun := petalVertex R i
    map_rel' := by
      intro u v h
      change (RootedPower.graph F R I).Adj
        (splitEquiv R I (petalVertex R i u)) (splitEquiv R I (petalVertex R i v))
      simp only [split_petalVertex]
      exact (RootedPower.petalCopy F R i).toHom.map_rel h
  }
  injective' := petalVertex_injective R i

/-- Each original cross-edge occurs in every petal. -/
noncomputable def petalEdge (F : SimpleGraph (A ⊕ B)) (R : Set (A ⊕ B)) (i : I)
    (e : AnchoredPaths.Edge F) : AnchoredPaths.Edge (splitPower F R I) :=
  ⟨(RootedPower.inPetal (leftRoots R) i e.1.1,
      RootedPower.inPetal (rightRoots R) i e.1.2),
    (petalCopy F R i).toHom.map_rel e.2⟩

theorem petalEdge_injective_one (F : SimpleGraph (A ⊕ B)) (R : Set (A ⊕ B)) (i : I) :
    Injective (petalEdge F R i) := by
  intro e f h
  apply Subtype.ext
  have hp := congrArg Subtype.val h
  apply Prod.ext
  · exact RootedPower.inPetal_injective (leftRoots R) i (congrArg Prod.fst hp)
  · exact RootedPower.inPetal_injective (rightRoots R) i (congrArg Prod.snd hp)

theorem petalEdge_injective (F : SimpleGraph (A ⊕ B)) (R : Set (A ⊕ B))
    (hR : F.IsIndepSet R) :
    Injective (fun ie : I × AnchoredPaths.Edge F => petalEdge F R ie.1 ie.2) := by
  rintro ⟨i, e⟩ ⟨j, f⟩ h
  have hp := congrArg Subtype.val h
  have hl := (RootedPower.inPetal_eq_iff (leftRoots R) i j e.1.1 f.1.1).mp
    (congrArg Prod.fst hp)
  have hr := (RootedPower.inPetal_eq_iff (rightRoots R) i j e.1.2 f.1.2).mp
    (congrArg Prod.snd hp)
  have hij : i = j := by
    rcases hl.2 with ha | hij
    · rcases hr.2 with hb | hij
      · exact (hR ha hb (by simp) e.2).elim
      · exact hij
    · exact hij
  exact Prod.ext hij (Subtype.ext (Prod.ext hl.1 hr.1))

/-- Roots of the anchored operation: old roots and both anchors. -/
def roots (F : SimpleGraph (A ⊕ B)) (R : Set (A ⊕ B)) (k : ℕ) :
    Set (AnchoredPaths.Vertex F k)
  | .inl v => v ∈ R
  | .inr (.inl _) => True
  | .inr (.inr _) => False

/-- Embed an anchored copy of the base graph into one petal of the anchored power. -/
noncomputable def petalEmbedding (F : SimpleGraph (A ⊕ B)) (R : Set (A ⊕ B))
    (k : ℕ) (i : I) :
    AnchoredPaths.Vertex F k ↪ AnchoredPaths.Vertex (splitPower F R I) k :=
  Function.Embedding.sumMap ⟨petalVertex R i, petalVertex_injective R i⟩
    (Function.Embedding.sumMap (Function.Embedding.refl Bool)
      (Function.Embedding.prodMap ⟨petalEdge F R i, petalEdge_injective_one F R i⟩
        (Function.Embedding.refl (Fin k))))

theorem petalEmbedding_step (F : SimpleGraph (A ⊕ B)) (R : Set (A ⊕ B))
    (k : ℕ) (i : I) {u v : AnchoredPaths.Vertex F k} (h : AnchoredPaths.step F k u v) :
    AnchoredPaths.step (splitPower F R I) k
      (petalEmbedding F R k i u) (petalEmbedding F R k i v) := by
  rcases u with (a | b) | (r | ⟨e, l⟩) <;>
    rcases v with (c | d) | (s | ⟨f, m⟩)
  all_goals try { exact False.elim h }
  · exact ⟨h.1, (petalCopy F R i).toHom.map_rel h.2⟩
  · cases s
    · trivial
    · exact False.elim h
  · obtain ⟨rfl, hm⟩ := h
    exact ⟨rfl, hm⟩
  · cases s
    · exact False.elim h
    · trivial
  · obtain ⟨rfl, hl⟩ := h
    exact ⟨rfl, hl⟩
  · obtain ⟨rfl, hlm⟩ := h
    exact ⟨rfl, hlm⟩

noncomputable def anchoredPetalCopy (F : SimpleGraph (A ⊕ B)) (R : Set (A ⊕ B))
    (k : ℕ) (i : I) :
    SimpleGraph.Copy (AnchoredPaths.graph F k) (AnchoredPaths.graph (splitPower F R I) k) where
  toHom := {
    toFun := petalEmbedding F R k i
    map_rel' := by
      intro u v h
      refine ⟨fun heq => h.1 ((petalEmbedding F R k i).injective heq), ?_⟩
      rcases h.2 with h | h
      · exact Or.inl (petalEmbedding_step F R k i h)
      · exact Or.inr (petalEmbedding_step F R k i h)
  }
  injective' := (petalEmbedding F R k i).injective

theorem agree_roots (F : SimpleGraph (A ⊕ B)) (R : Set (A ⊕ B))
    (k : ℕ) (i j : I) (v : AnchoredPaths.Vertex F k) (hv : v ∈ roots F R k) :
    anchoredPetalCopy F R k i v = anchoredPetalCopy F R k j v := by
  cases v with
  | inl v =>
    change Sum.inl (petalVertex R i v) = Sum.inl (petalVertex R j v)
    apply congrArg Sum.inl
    apply (splitEquiv R I).injective
    simp only [split_petalVertex]
    exact (RootedPower.inPetal_eq_iff R i j v v).mpr ⟨rfl, Or.inl hv⟩
  | inr v =>
    cases v with
    | inl b => rfl
    | inr e => exact False.elim hv

theorem disjoint_nonroots (F : SimpleGraph (A ⊕ B)) (R : Set (A ⊕ B))
    (hR : F.IsIndepSet R) (k : ℕ) (i j : I) (hij : i ≠ j)
    (u v : AnchoredPaths.Vertex F k) (hu : u ∉ roots F R k) (hv : v ∉ roots F R k) :
    anchoredPetalCopy F R k i u ≠ anchoredPetalCopy F R k j v := by
  intro h
  cases u with
  | inl u =>
    cases v with
    | inl v =>
      change Sum.inl (petalVertex R i u) = Sum.inl (petalVertex R j v) at h
      have h' := congrArg (splitEquiv R I) (Sum.inl.inj h)
      simp only [split_petalVertex] at h'
      rcases (RootedPower.inPetal_eq_iff R i j u v).mp h' with ⟨_, hr | hi⟩
      · exact hu hr
      · exact hij hi
    | inr v =>
      cases v <;> cases h
  | inr u =>
    cases u with
    | inl b => exact hu trivial
    | inr ei =>
      cases v with
      | inl v => cases h
      | inr v =>
        cases v with
        | inl b => exact hv trivial
        | inr fj =>
          have he : petalEdge F R i ei.1 = petalEdge F R j fj.1 :=
            congrArg Prod.fst (Sum.inr.inj (Sum.inr.inj h))
          have hi : (i, ei.1) = (j, fj.1) := petalEdge_injective F R hR he
          exact hij (congrArg Prod.fst hi)

/-- Rooting the anchored operation and then taking powers embeds in anchoring the original power. -/
noncomputable def powerCopy (F : SimpleGraph (A ⊕ B)) (R : Set (A ⊕ B))
    (hR : F.IsIndepSet R) (k : ℕ) [Nonempty I] :
    SimpleGraph.Copy
      (RootedPower.graph (AnchoredPaths.graph F k) (roots F R k) I)
      (AnchoredPaths.graph (splitPower F R I) k) :=
  RootedPower.combinedCopy (AnchoredPaths.graph F k)
    (AnchoredPaths.graph (splitPower F R I) k) (roots F R k)
    (anchoredPetalCopy F R k) (Classical.choice inferInstance)
    (fun i r hr => agree_roots F R k i _ r hr)
    (fun i j hij u v hu hv => disjoint_nonroots F R hR k i j hij u v hu hv)

theorem power_isContained (F : SimpleGraph (A ⊕ B)) (R : Set (A ⊕ B))
    (hR : F.IsIndepSet R) (k : ℕ) [Nonempty I] :
    RootedPower.graph (AnchoredPaths.graph F k) (roots F R k) I ⊑
      AnchoredPaths.graph (splitPower F R I) k :=
  ⟨powerCopy F R hR k⟩

/-- In particular one may remove all cone-to-old-root edges before taking rooted powers. -/
theorem power_isContained_of_le (F : SimpleGraph (A ⊕ B)) (R : Set (A ⊕ B))
    (hR : F.IsIndepSet R) (k : ℕ) [Nonempty I]
    (H : SimpleGraph (AnchoredPaths.Vertex F k)) (hH : H ≤ AnchoredPaths.graph F k) :
    RootedPower.graph H (roots F R k) I ⊑ AnchoredPaths.graph (splitPower F R I) k :=
  ⟨(powerCopy F R hR k).comp
    (SimpleGraph.Copy.ofLE _ _ (RootedPower.mono hH (roots F R k) I))⟩

end Erdos571.RootedAnchored
