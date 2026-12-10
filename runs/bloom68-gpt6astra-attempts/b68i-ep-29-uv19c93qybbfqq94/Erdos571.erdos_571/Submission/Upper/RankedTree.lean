import Submission.Upper.GreedyTree

/-!
# Order-independent finite rooted trees

A depth function gives a canonical parent-before-child enumeration after an
arbitrary finite tie-breaker. This connects the greedy theorem to trees whose
natural vertex type is not `Fin n`.
-/

namespace Erdos571.Upper

open Finset Function SimpleGraph

/-- A rooted finite tree with a depth bounded by `h`. All nonroot vertices
have a parent at the preceding depth. Vertices at depth `h` are terminal. -/
structure RankedTree (A : Type*) (h : ℕ) where
  root : A
  parent : A → A
  depth : A → ℕ
  depth_zero : ∀ a, depth a = 0 ↔ a = root
  depth_parent : ∀ a, a ≠ root → depth (parent a) + 1 = depth a
  depth_le : ∀ a, depth a ≤ h

namespace RankedTree

variable {A : Type*} {h : ℕ} (T : RankedTree A h)

/-- The genuine simple graph with edges from a vertex to its parent. -/
def graph : SimpleGraph A where
  Adj a b := (b ≠ T.root ∧ T.parent b = a) ∨ (a ≠ T.root ∧ T.parent a = b)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by
    intro a
    rintro (⟨ha, heq⟩ | ⟨ha, heq⟩) <;>
      have hd := T.depth_parent a ha <;> rw [heq] at hd <;> omega⟩

@[simp] theorem depth_root : T.depth T.root = 0 := (T.depth_zero _).mpr rfl

variable [Fintype A]

/-- Sort by depth, breaking ties by any finite enumeration. Only existence is
needed; the arbitrary tie-breaker never enters the numerical bounds. -/
theorem exists_ordering :
    ∃ (N : ℕ) (e : Fin (N + 1) ≃ A), e 0 = T.root ∧
      (∀ a, a ≠ T.root → (e.symm (T.parent a)).val < (e.symm a).val) := by
  classical
  let code (a : A) : ℕ ×ₗ ℕ := toLex (T.depth a, (Fintype.equivFin A a).val)
  have hc : Injective code := by
    intro a b hab
    apply (Fintype.equivFin A).injective
    apply Fin.ext
    exact congrArg (fun x : ℕ ×ₗ ℕ => (ofLex x).2) hab
  let : LinearOrder A := LinearOrder.lift' code hc
  have hparent (a : A) (ha : a ≠ T.root) : T.parent a < a := by
    change code (T.parent a) < code a
    apply Prod.Lex.left
    have hd := T.depth_parent a ha
    omega
  have hroot (a : A) : T.root ≤ a := by
    by_cases ha : a = T.root
    · subst a; exact le_rfl
    · apply le_of_lt
      change code T.root < code a
      apply Prod.Lex.left
      rw [T.depth_root]
      exact Nat.pos_of_ne_zero (fun he => ha ((T.depth_zero a).mp he))
  have : Nonempty A := ⟨T.root⟩
  let N := Fintype.card A - 1
  have hn : Fintype.card A = N + 1 := by
    have := Fintype.card_pos (α := A)
    dsimp [N]
    omega
  let e : Fin (N + 1) ≃o A := monoEquivOfFin A hn
  have he0 : e 0 = T.root := by
    have he : e.symm T.root ≤ (0 : Fin (N + 1)) := by
      simpa using e.symm.monotone (hroot (e 0))
    have hz : e.symm T.root = 0 := le_antisymm he (Fin.zero_le _)
    have := congrArg e hz
    simpa using this.symm
  refine ⟨N, e.toEquiv, he0, ?_⟩
  intro a ha
  exact e.symm.strictMono (hparent a ha)

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Greedy extraction for an arbitrary finite ranked tree. The forbidden-set
budget is uniform and the graph containment is an ordinary, not induced, copy. -/
theorem embed_of_rich (Y Z : Finset V) (M : ℕ) (v : V)
    (hv : v ∉ Z) (hroot : v ∈ rich G Y M h)
    (hM : Z.card + Fintype.card A ≤ M) :
    ∃ f : T.graph.Copy G, f T.root = v ∧ (∀ a, f a ∉ Z) ∧
      (∀ a, f a ∈ rich G Y M (h - T.depth a)) := by
  classical
  obtain ⟨N, e, he0, hparent⟩ := T.exists_ordering
  have hn : Fintype.card A = N + 1 := by
    simpa using (Fintype.card_congr e).symm
  let S : OrderedTree N := {
    parent := fun i => e.symm (T.parent (e i))
    parent_lt := by
      intro i hi
      have hne : e i ≠ T.root := by
        intro he
        apply hi
        apply e.injective
        exact he.trans he0.symm
      simpa using hparent (e i) hne
    height := fun i => h - T.depth (e i)
    height_parent := by
      intro i hi
      have hne : e i ≠ T.root := by
        intro he
        exact hi (e.injective (he.trans he0.symm))
      simp only [e.apply_symm_apply]
      have hp := T.depth_parent (e i) hne
      have hd := T.depth_le (e i)
      omega }
  have hS : v ∈ rich G Y M (S.height 0) := by
    simpa [S, he0] using hroot
  obtain ⟨f, hf, hZ, hr⟩ := S.embed_of_rich G Y Z M v hS hv (by simpa [hn] using hM)
  let c : T.graph.Copy S.graph := {
    toHom := {
      toFun := e.symm
      map_rel' := by
        intro a b hab
        rcases hab with ⟨hb, rfl⟩ | ⟨ha, rfl⟩
        · apply Or.inl
          refine ⟨?_, ?_⟩
          · intro hz
            apply hb
            have := congrArg e hz
            simpa [he0] using this
          · simp [S]
        · apply Or.inr
          refine ⟨?_, ?_⟩
          · intro hz
            apply ha
            have := congrArg e hz
            simpa [he0] using this
          · simp [S] }
    injective' := e.symm.injective }
  refine ⟨f.comp c, ?_, fun a => hZ (e.symm a), ?_⟩
  · change f (e.symm T.root) = v
    rw [← he0, e.symm_apply_apply]
    exact hf
  · intro a
    simpa [S, c] using hr (e.symm a)

/-- All depth-`h` vertices land in the terminal set. -/
theorem embed_terminals_of_rich (Y Z : Finset V) (M : ℕ) (v : V)
    (hv : v ∉ Z) (hroot : v ∈ rich G Y M h)
    (hM : Z.card + Fintype.card A ≤ M) :
    ∃ f : T.graph.Copy G, f T.root = v ∧ (∀ a, f a ∉ Z) ∧
      (∀ a, T.depth a = h → f a ∈ Y) := by
  obtain ⟨f, hf, hZ, hr⟩ := T.embed_of_rich G Y Z M v hv hroot hM
  refine ⟨f, hf, hZ, fun a ha => ?_⟩
  simpa [ha] using hr a

end RankedTree
end Erdos571.Upper
