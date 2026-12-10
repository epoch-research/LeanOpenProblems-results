import Submission.Upper.Length.Uniform
import Submission.Upper.Length.Paths

/-! Uniform extraction of any prescribed finite list of complete trees. -/
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Erdos571.Upper.Length
open Finset Function SimpleGraph CompleteTree

/-- The full image of a finite graph copy, with its exact cardinality. -/
noncomputable def copyVertices {T V : Type*} [Fintype T]
    {H : SimpleGraph T} {G : SimpleGraph V} (f : H.Copy G) : Finset V := by
  classical
  exact univ.image f

@[simp] theorem mem_copyVertices {T V : Type*} [Fintype T]
    {H : SimpleGraph T} {G : SimpleGraph V} (f : H.Copy G) (v : V) :
    v ∈ copyVertices f ↔ ∃ t, f t = v := by
  classical
  simp [copyVertices]

@[simp] theorem card_copyVertices {T V : Type*} [Fintype T]
    {H : SimpleGraph T} {G : SimpleGraph V} (f : H.Copy G) :
    (copyVertices f).card = Fintype.card T := by
  classical
  have hf : Function.Injective (fun t => f t) := f.injective
  rw [copyVertices, card_image_of_injective _ hf, card_univ]

theorem mem_copyVertices_self {T V : Type*} [Fintype T]
    {H : SimpleGraph T} {G : SimpleGraph V} (f : H.Copy G) (t : T) :
    f t ∈ copyVertices f := (mem_copyVertices _ _).mpr ⟨t, rfl⟩

/-- The one-tree uniform property, with the original path length explicit. -/
def TreeExtraction (K A j b h z Q d₀ N₀ C : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (X Y Z : Finset V) (R : V → V → Prop) [DecidableRel R],
    d₀ ≤ d → N₀ ≤ X.card → Z.card ≤ z →
    (∀ v, G.degree v ≤ K * d) → (∀ x ∈ X, x ∉ Z) →
    Y.card ≤ (K * d) ^ (j - 1) →
    (∀ x ∈ X, d ^ (j - 1) ≤ A * (Y.filter (R x)).card) →
    (∀ x ∈ X, ∀ y ∈ Y, R x y → Q ≤ FPath.countBetween G j x y) →
    ∃ (f : (CompleteTree.graph b h).Copy G) (X' : Finset V),
      X' ⊆ X ∧ (∀ s, f s ∉ Z) ∧ (∀ x ∈ X', ∀ s, x ≠ f s) ∧
      (∀ x ∈ X', ∀ w, R x (f (leaf b h w))) ∧
      (∀ w, f (leaf b h w) ∈ Y) ∧ X.card ≤ C * X'.card

/-- Height-indexed form of `uniform_rich_tree`. -/
theorem uniform_tree (K A j b h z : ℕ) (hK : 1 ≤ K) (hA : 1 ≤ A)
    (hj : 2 ≤ j) (hb : 1 ≤ b) (hh : 1 ≤ h) (hhj : h ≤ j) :
    ∃ Q d₀ N₀ C : ℕ, 0 < C ∧ TreeExtraction K A j b h z Q d₀ N₀ C := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
  let p := j - (a + 1)
  have he : 1 ≤ p + a := by dsimp [p]; omega
  have hj' : j = p + a + 1 := by dsimp [p]; omega
  simpa only [hj', Nat.add_sub_cancel, TreeExtraction] using
    uniform_rich_tree K A b p a z hK hA hb he

/-- A concrete disjoint forest, all of whose leaves are common to the same
surviving rows. The original terminal set is unchanged. -/
structure Forest {V : Type*} (G : SimpleGraph V) (X Y Z : Finset V)
    (R : V → V → Prop) {n : ℕ} (b h : Fin n → ℕ) where
  tree : ∀ i, (CompleteTree.graph (b i) (h i)).Copy G
  avoid : ∀ i t, tree i t ∉ Z
  rows : ∀ x ∈ X, ∀ i t, x ≠ tree i t
  leaves : ∀ i w, tree i (leaf (b i) (h i) w) ∈ Y
  common : ∀ x ∈ X, ∀ i w, R x (tree i (leaf (b i) (h i) w))
  disjoint : ∀ i i', i ≠ i' → ∀ t t', tree i t ≠ tree i' t'

/-- Uniform finite iteration. Constants are chosen before the host graph;
all losses and avoidance budgets are fixed by the finite list of tree types.
No surviving row loses any of its original terminal neighbours. -/
theorem uniform_forest (K A j n z : ℕ) (b h : Fin n → ℕ)
    (hK : 1 ≤ K) (hA : 1 ≤ A) (hj : 2 ≤ j)
    (hb : ∀ i, 1 ≤ b i) (hh : ∀ i, 1 ≤ h i) (hhj : ∀ i, h i ≤ j) :
    ∃ Q d₀ N₀ C : ℕ, 0 < C ∧
      ∀ {V : Type} [Fintype V] [DecidableEq V]
        (G : SimpleGraph V) [DecidableRel G.Adj]
        (d : ℕ) (X Y Z : Finset V) (R : V → V → Prop) [DecidableRel R],
        d₀ ≤ d → N₀ ≤ X.card → Z.card ≤ z →
        (∀ v, G.degree v ≤ K * d) → (∀ x ∈ X, x ∉ Z) →
        Y.card ≤ (K * d) ^ (j - 1) →
        (∀ x ∈ X, d ^ (j - 1) ≤ A * (Y.filter (R x)).card) →
        (∀ x ∈ X, ∀ y ∈ Y, R x y → Q ≤ FPath.countBetween G j x y) →
        ∃ X' : Finset V, X' ⊆ X ∧ Nonempty (Forest G X' Y Z R b h) ∧
          X.card ≤ C * X'.card := by
  classical
  induction n generalizing z with
  | zero =>
    refine ⟨0, 0, 0, 1, by omega, ?_⟩
    intro V _ _ G _ d X Y Z R _ hd hN hZ hΔ hXZ hY hrow hpaths
    have F : Forest G X Y Z R b h := {
      tree := fun i => Fin.elim0 i
      avoid := fun i => Fin.elim0 i
      rows := fun _ _ i => Fin.elim0 i
      leaves := fun i => Fin.elim0 i
      common := fun _ _ i => Fin.elim0 i
      disjoint := fun i => Fin.elim0 i }
    exact ⟨X, Subset.rfl, ⟨F⟩, by omega⟩
  | succ n ih =>
    obtain ⟨Q₁, d₁, N₁, C₁, hC₁, extract⟩ :=
      uniform_tree K A j (b 0) (h 0) z hK hA hj (hb 0) (hh 0) (hhj 0)
    obtain ⟨Q₂, d₂, N₂, C₂, hC₂, extract_tail⟩ :=
      ih (z + size (b 0) (h 0)) (fun i => b i.succ) (fun i => h i.succ)
        (fun i => hb i.succ) (fun i => hh i.succ) (fun i => hhj i.succ)
    refine ⟨max Q₁ Q₂, max d₁ d₂, N₁ + C₁ * N₂, C₁ * C₂, Nat.mul_pos hC₁ hC₂, ?_⟩
    intro V _ _ G _ d X Y Z R _ hd hN hZ hΔ hXZ hY hrow hpaths
    obtain ⟨f, X₁, hX₁, hfZ, hfX, hfR, hfY, hfrac₁⟩ := extract G d X Y Z R
      ((le_max_left _ _).trans hd) (by omega) hZ hΔ hXZ hY hrow
      (fun x hx y hy hr => (le_max_left _ _).trans (hpaths x hx y hy hr))
    let Z₁ := Z ∪ copyVertices f
    have hZ₁ : Z₁.card ≤ z + size (b 0) (h 0) := by
      exact (card_union_le _ _).trans (by simpa using Nat.add_le_add_right hZ (size (b 0) (h 0)))
    have hX₁Z : ∀ x ∈ X₁, x ∉ Z₁ := by
      intro x hx hmem
      rcases mem_union.mp hmem with h | h
      · exact hXZ x (hX₁ hx) h
      · obtain ⟨t, ht⟩ := (mem_copyVertices _ _).mp h
        exact hfX x hx t ht.symm
    have hN₂ : N₂ ≤ X₁.card := by nlinarith
    obtain ⟨X₂, hX₂, ⟨F⟩, hfrac₂⟩ := extract_tail G d X₁ Y Z₁ R
      ((le_max_right _ _).trans hd) hN₂ hZ₁ hΔ hX₁Z hY
      (fun x hx => hrow x (hX₁ hx))
      (fun x hx y hy hr => (le_max_right _ _).trans (hpaths x (hX₁ hx) y hy hr))
    let trees : ∀ i, (CompleteTree.graph (b i) (h i)).Copy G := Fin.cases f F.tree
    have hfirst (i : Fin n) (t : Node (b 0) (h 0))
        (u : Node (b i.succ) (h i.succ)) : f t ≠ F.tree i u := by
      intro heq
      exact F.avoid i u (mem_union_right _ (heq ▸ mem_copyVertices_self f t))
    have forest : Forest G X₂ Y Z R b h := {
      tree := trees
      avoid := by
        intro i
        refine Fin.cases ?_ (fun i => ?_) i
        · exact hfZ
        · intro t ht
          exact F.avoid i t (mem_union_left _ ht)
      rows := by
        intro x hx i
        refine Fin.cases ?_ (fun i => ?_) i
        · exact hfX x (hX₂ hx)
        · exact F.rows x hx i
      leaves := by
        intro i
        refine Fin.cases ?_ (fun i => ?_) i
        · exact hfY
        · exact F.leaves i
      common := by
        intro x hx i
        refine Fin.cases ?_ (fun i => ?_) i
        · exact hfR x (hX₂ hx)
        · exact F.common x hx i
      disjoint := by
        intro i i'
        refine Fin.cases ?_ (fun i => ?_) i
        · refine Fin.cases ?_ (fun i' => ?_) i'
          · intro he; exact (he rfl).elim
          · intro _ t u; exact hfirst i' t u
        · refine Fin.cases ?_ (fun i' => ?_) i'
          · intro _ t u; exact Ne.symm (hfirst i u t)
          · intro he t u
            exact F.disjoint i i' (fun h => he (congrArg Fin.succ h)) t u }
    refine ⟨X₂, hX₂.trans hX₁, ⟨forest⟩, ?_⟩
    exact hfrac₁.trans (by simpa [Nat.mul_assoc] using Nat.mul_le_mul_left C₁ hfrac₂)

/-- The audit's arbitrary bounded-forbidden-set form. Rows meeting `Z` are
removed before recomputing column degrees. The fixed loss is absorbed into
the initial threshold and a factor of two in the reciprocal row fraction. -/
theorem uniform_forest_avoiding (K A j n z : ℕ) (b h : Fin n → ℕ)
    (hK : 1 ≤ K) (hA : 1 ≤ A) (hj : 2 ≤ j)
    (hb : ∀ i, 1 ≤ b i) (hh : ∀ i, 1 ≤ h i) (hhj : ∀ i, h i ≤ j) :
    ∃ Q d₀ N₀ C : ℕ, 0 < C ∧
      ∀ {V : Type} [Fintype V] [DecidableEq V]
        (G : SimpleGraph V) [DecidableRel G.Adj]
        (d : ℕ) (X Y Z : Finset V) (R : V → V → Prop) [DecidableRel R],
        d₀ ≤ d → N₀ ≤ X.card → Z.card ≤ z →
        (∀ v, G.degree v ≤ K * d) →
        Y.card ≤ (K * d) ^ (j - 1) →
        (∀ x ∈ X, d ^ (j - 1) ≤ A * (Y.filter (R x)).card) →
        (∀ x ∈ X, ∀ y ∈ Y, R x y → Q ≤ FPath.countBetween G j x y) →
        ∃ X' : Finset V, X' ⊆ X ∧ (∀ x ∈ X', x ∉ Z) ∧
          Nonempty (Forest G X' Y Z R b h) ∧ X.card ≤ C * X'.card := by
  classical
  obtain ⟨Q, d₀, N₀, C, hC, extract⟩ :=
    uniform_forest K A j n z b h hK hA hj hb hh hhj
  refine ⟨Q, d₀, N₀ + 2 * z, 2 * C, by positivity, ?_⟩
  intro V _ _ G _ d X Y Z R _ hd hN hZ hΔ hY hrow hpaths
  have hdel : X.card ≤ (X \ Z).card + z := by
    have h₁ := card_sdiff_add_card_inter X Z
    have h₂ : (X ∩ Z).card ≤ z := (card_le_card inter_subset_right).trans hZ
    omega
  have hN' : N₀ ≤ (X \ Z).card := by omega
  have hhalf : X.card ≤ 2 * (X \ Z).card := by omega
  obtain ⟨X', hX', hF, hfrac⟩ := extract G d (X \ Z) Y Z R hd hN' hZ hΔ
    (fun _ hx => (mem_sdiff.mp hx).2) hY
    (fun x hx => hrow x (mem_sdiff.mp hx).1)
    (fun x hx y hy hr => hpaths x (mem_sdiff.mp hx).1 y hy hr)
  refine ⟨X', hX'.trans sdiff_subset, fun x hx => (mem_sdiff.mp (hX' hx)).2, hF, ?_⟩
  exact hhalf.trans (by simpa [Nat.mul_assoc] using Nat.mul_le_mul_left 2 hfrac)

end Erdos571.Upper.Length
