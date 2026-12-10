import Submission.Upper.InteropUniversal
import Submission.Rooted

/-!
# Ordinary-graph interoperability for rooted Ψ powers

The edge-labelled rooted augmentation embeds into the independently defined
ordinary apex subdivision. Arbitrary incidence orientations are handled by
reversing the corresponding canonical path, including its internal indices.
-/
set_option backward.isDefEq.respectTransparency false

namespace Erdos571.Upper.InteropRooted
open Function SimpleGraph ApexSubdivision
open Rooted

variable {W E V : Type*}

/-- Orient each labelled edge according to its proper Boolean colouring. -/
noncomputable def orientedEdge (I : Incidence W E) (side : W → Bool)
    (hc : ∀ ⦃x y⦄, I.graph.Adj x y → side x ≠ side y) (e : E) :
    ApexSubdivision.Edge I.graph side :=
  (ApexSubdivision.Edge.covers hc (I.left_adj_right e)).choose

theorem orientedEdge_spec (I : Incidence W E) (side : W → Bool)
    (hc : ∀ ⦃x y⦄, I.graph.Adj x y → side x ≠ side y) (e : E) :
    ((orientedEdge I side hc e).left = I.left e ∧ (orientedEdge I side hc e).right = I.right e) ∨
    ((orientedEdge I side hc e).left = I.right e ∧ (orientedEdge I side hc e).right = I.left e) :=
  (ApexSubdivision.Edge.covers hc (I.left_adj_right e)).choose_spec

theorem orientedEdge_injective (I : Incidence W E) (side : W → Bool)
    (hc : ∀ ⦃x y⦄, I.graph.Adj x y → side x ≠ side y) :
    Injective (orientedEdge I side hc) := by
  intro e f hef
  have hl := congrArg ApexSubdivision.Edge.left hef
  have hr := congrArg ApexSubdivision.Edge.right hef
  apply I.unique e f
  rcases orientedEdge_spec I side hc e with he | he <;>
    rcases orientedEdge_spec I side hc f with hf | hf
  · exact Or.inl ⟨he.1.symm.trans (hl.trans hf.1), he.2.symm.trans (hr.trans hf.2)⟩
  · exact Or.inr ⟨he.1.symm.trans (hl.trans hf.1), he.2.symm.trans (hr.trans hf.2)⟩
  · exact Or.inr ⟨he.2.symm.trans (hr.trans hf.2), he.1.symm.trans (hl.trans hf.1)⟩
  · exact Or.inl ⟨he.2.symm.trans (hr.trans hf.2), he.1.symm.trans (hl.trans hf.1)⟩

/-- A fully separated ordinary path system realizes the rooted library's
edge-labelled augmentation as an actual injective graph copy. -/
noncomputable def incidenceAugmentedCopy (I : Incidence W E) (side : W → Bool) (k : ℕ)
    {G : SimpleGraph V} (P : ApexSubdivision.PathSystem I.graph side k G) :
    (I.augmented k side).graph.Copy G := by
  classical
  let edge := orientedEdge I side P.proper_side
  let path : E → FPath G (k + 1) := fun e =>
    if (edge e).left = I.left e then P.path (edge e) else (P.path (edge e)).reverse
  have hstart (e : E) : (path e).val.start = P.core (I.left e) := by
    rcases orientedEdge_spec I side P.proper_side e with he | he
    · simp only [path, edge, if_pos he.1, P.start, he.1]
    · have hn : (edge e).left ≠ I.left e := by
        rw [show (edge e).left = I.right e from he.1]
        exact (I.ne e).symm
      simp only [path, if_neg hn, FPath.reverse_start, P.finish, show (edge e).right = I.left e from he.2]
  have hfinish (e : E) : (path e).val.finish = P.core (I.right e) := by
    rcases orientedEdge_spec I side P.proper_side e with he | he
    · simp only [path, edge, if_pos he.1, P.finish, he.2]
    · have hn : (edge e).left ≠ I.left e := by
        rw [show (edge e).left = I.right e from he.1]
        exact (I.ne e).symm
      simp only [path, if_neg hn, FPath.reverse_finish, P.start, show (edge e).left = I.right e from he.1]
  have hinner (e : E) (i : Fin k) : ∃ j : Fin k,
      (path e).vertex (FPath.innerIndex k i) = (P.path (edge e)).vertex (FPath.innerIndex k j) := by
    by_cases he : (edge e).left = I.left e
    · exact ⟨i, by simp only [path, if_pos he]⟩
    · exact ⟨i.rev, by simp only [path, if_neg he, FPath.reverse_inner]⟩
  let place : Incidence.AugVertex (V := W) (E := E) k → V
    | .inl (.inl w) => P.core w
    | .inl (.inr (e, i)) => (path e).vertex (FPath.innerIndex k i)
    | .inr s => P.apex s
  have hinnerCore (e : E) (i : Fin k) (w : W) :
      (path e).vertex (FPath.innerIndex k i) ≠ P.core w := by
    obtain ⟨j, hj⟩ := hinner e i
    rw [hj]
    exact P.inner_core (edge e) j w
  have hinnerApex (e : E) (i : Fin k) (s : Bool) :
      (path e).vertex (FPath.innerIndex k i) ≠ P.apex s := by
    obtain ⟨j, hj⟩ := hinner e i
    rw [hj]
    exact P.inner_apex (edge e) j s
  have hdisjoint (e f : E) (hef : e ≠ f) (i j : Fin k) :
      (path e).vertex (FPath.innerIndex k i) ≠ (path f).vertex (FPath.innerIndex k j) := by
    obtain ⟨i', hi⟩ := hinner e i
    obtain ⟨j', hj⟩ := hinner f j
    rw [hi, hj]
    exact P.inner_disjoint (edge e) (edge f)
      (fun he => hef (orientedEdge_injective I side P.proper_side he)) i' j'
  have hinj : Injective place := by
    intro a b hab
    rcases a with (w | ⟨e, i⟩) | s <;> rcases b with (w' | ⟨f, j⟩) | t <;>
      simp only [place] at hab
    · cases P.core.injective hab; rfl
    · exact (hinnerCore f j w hab.symm).elim
    · exact (P.core_apex w t hab).elim
    · exact (hinnerCore e i w' hab).elim
    · by_cases hef : e = f
      · subst f
        have hi := (path e).vertex_injective hab
        have hij : i = j := by
          apply Fin.ext
          have hv := congrArg Fin.val hi
          dsimp [FPath.innerIndex] at hv
          omega
        subst j
        rfl
      · exact (hdisjoint e f hef i j hab).elim
    · exact (hinnerApex e i t hab).elim
    · exact (P.core_apex w' s hab.symm).elim
    · exact (hinnerApex f j s hab.symm).elim
    · cases P.apex.injective hab; rfl
  have hchain (e : E) (i : Fin (k + 2)) :
      place (.inl (I.chainVertex k e i)) = (path e).vertex i := by
    refine Fin.cases ?_ (fun j => Fin.lastCases ?_ (fun t => ?_) j) i
    · simpa [place, FPath.vertex, FWalk.start] using (hstart e).symm
    · simpa [place, FPath.vertex, FWalk.finish] using (hfinish e).symm
    · change place (.inl (I.chainVertex k e (FPath.innerIndex k t))) = _
      dsimp only [FPath.innerIndex]
      rw [Incidence.chainVertex_internal]
      rfl
  have hlabel (q : Incidence.AugEdge (V := W) (E := E) k) :
      G.Adj (place ((I.augmented k side).left q)) (place ((I.augmented k side).right q)) := by
    rcases q with ⟨e, i⟩ | w
    · change G.Adj (place (.inl (I.chainLeft k e i))) (place (.inl (I.chainRight k e i)))
      rw [← I.chainVertex_castSucc k e i, ← I.chainVertex_succ k e i, hchain, hchain]
      exact (path e).val.property i
    · exact P.apex_adj w
  exact {
    toHom := {
      toFun := place
      map_rel' := by
        rintro a b ⟨q, h | h⟩ <;> rcases h with ⟨rfl, rfl⟩
        · exact hlabel q
        · exact (hlabel q).symm }
    injective' := hinj }

/-- The rooted Boolean colouring is proper on ordinary adjacency, not merely
on its labelled edge presentation. -/
theorem proper_side (F : Rooted.Graph) (c : F.Bicoloring) :
    ∀ ⦃x y⦄, F.toSimpleGraph.Adj x y → c.side x ≠ c.side y := by
  rintro x y ⟨e, h | h⟩ <;> rcases h with ⟨rfl, rfl⟩
  · exact c.proper e
  · exact (c.proper e).symm

/-- The one-way actual copy needed for the upper transfer. -/
noncomputable def augmentedCopy (F : Rooted.Graph) (c : F.Bicoloring) (k : ℕ) :
    (F.augmentedGraph c k).Copy (ApexSubdivision.graph F.toSimpleGraph c.side k) :=
  incidenceAugmentedCopy F.ends c.side k (ApexSubdivision.canonical _ _ k (proper_side F c))

theorem augmented_isContained (F : Rooted.Graph) (c : F.Bicoloring) (k : ℕ) :
    F.augmentedGraph c k ⊑ ApexSubdivision.graph F.toSimpleGraph c.side k :=
  ⟨augmentedCopy F c k⟩

/-- Every Ψ power is contained in the independently defined augmentation of
the old power. This is valid for all powers, even the degenerate zero power. -/
theorem psiPower_isContained (F : Rooted.Graph) (c : F.Bicoloring) (k t : ℕ) :
    ((F.psi c k).power t).toSimpleGraph ⊑
      ApexSubdivision.graph (F.power t).toSimpleGraph (F.powerColoring t c).side k :=
  (F.psi_power_isContained_augmented c k t).trans
    (augmented_isContained (F.power t) (F.powerColoring t c) k)

/-- The exact copy property used by `conditional_upper_transfer`. -/
theorem psiPower_copyProperty (F : Rooted.Graph) (c : F.Bicoloring) (k t : ℕ) :
    ApexSubdivision.CopyProperty ((F.psi c k).power t).toSimpleGraph
      (F.power t).toSimpleGraph (F.powerColoring t c).side k :=
  ApexSubdivision.copyProperty_of_contained _ _ _ _ (psiPower_isContained F c k t)

/-- An explicit finite universal host for every new rooted power. -/
theorem psiPower_isContained_universal (F : Rooted.Graph) (c : F.Bicoloring) (k t : ℕ) :
    ((F.psi c k).power t).toSimpleGraph ⊑
      universalGraph (k + 1) (Fintype.card (F.power t).Vertex + 1) := by
  apply (psiPower_isContained F c k t).trans
  apply (show ApexSubdivision.graph (F.power t).toSimpleGraph (F.powerColoring t c).side k ⊑
    ApexSubdivision.graph (F.power t).toSimpleGraph (F.powerColoring t c).side (k + 1 - 1) from
      ⟨ApexSubdivision.copy_of_length_eq _ _ (by omega)⟩).trans
  exact apexSubdivision_isContained_universal
    (F.power t).toSimpleGraph (F.powerColoring t c).side (k + 1) _
      (proper_side _ _) (Nat.le_succ _)

/-- No negligibility assumption remains on any new rooted power. -/
theorem psiPower_pathNegligible (F : Rooted.Graph) (c : F.Bicoloring) (k t : ℕ) :
    PathNegligible ((F.psi c k).power t).toSimpleGraph (k + 1) :=
  pathNegligible_of_universal _ _ _ (Nat.succ_le_succ (Nat.zero_le _))
    (psiPower_isContained_universal F c k t)

end Erdos571.Upper.InteropRooted
