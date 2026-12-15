import Submission.Diagonal
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
For a coloring `c` of a graph `G`, a pattern prescribes a set of neighbors and
the colors of the edges to them. We need to be able to make copies of a pattern
while avoiding additional small sets. The guard lemma ensures availability of
patterns obtained by looking at a later vertex, provided the construction keeps
all later rows outside the guard.
-/

open Set Cardinal SimpleGraph

namespace Erdos595

variable {κ μ : Cardinal.{0}} {V I : Type}

lemma boundUnion {A B : Set V} (hκ : ℵ₀ ≤ κ) (ha : #A ≤ κ) (hb : #B ≤ κ) :
    #(A ∪ B : Set V) ≤ κ :=
  (mk_union_le A B).trans ((add_le_add ha hb).trans_eq (add_eq_self hκ))

lemma boundFamily (hκ : ℵ₀ ≤ κ) (hi : #I ≤ κ) (A : I → Set V) (ha : ∀ i, #(A i) ≤ κ) :
    #(⋃ i, A i) ≤ κ :=
  (mk_iUnion_le A).trans ((mul_le_mul' hi (ciSup_le' ha)).trans_eq (mul_eq_self hκ))

/-- The size of the graph extension property we use, given that all the rows
together have cardinality at most `μ`. -/
noncomputable def capacity (μ : Cardinal.{0}) := μ ⊔ #(Option ℕ) ^ μ

lemma le_capacity : μ ≤ capacity μ := le_sup_left

lemma patterns_bound {U : Set V} (hU : #U ≤ μ) : #(U → Option ℕ) ≤ capacity μ := by
  rw [mk_arrow, lift_id, lift_id]
  exact (power_le_power_left (by simp [aleph0_ne_zero]) hU).trans le_sup_right

/-- Any small triangle-free set can be the neighborhood of a new vertex,
with nonadjacency prescribed on the rest of the given set. -/
def ExtensionProperty (G : SimpleGraph V) (κ : Cardinal.{0}) : Prop :=
  ∀ U P : Set V, #U ≤ κ → P ⊆ U →
    (∀ a ∈ P, ∀ b ∈ P, ∀ d ∈ P, G.Adj a b → G.Adj a d → G.Adj b d → False) →
    ∃ x, x ∉ U ∧ ∀ y ∈ U, G.Adj x y ↔ y ∈ P

variable (G : SimpleGraph V) (c : V → V → ℕ)

/-- `none` for a nonedge and the color for an edge. -/
noncomputable def seen (x y : V) : Option ℕ := by
  classical
  exact if G.Adj x y then some (c x y) else none

variable {G c}

lemma seen_of_adj {x y : V} (h : G.Adj x y) : seen G c x y = some (c x y) := by
  simp [seen, h]

lemma seen_ne_none {x y : V} : seen G c x y ≠ none ↔ G.Adj x y := by
  by_cases h : G.Adj x y <;> simp [seen, h]

lemma seen_eq_some {x y : V} {n : ℕ} :
    seen G c x y = some n ↔ G.Adj x y ∧ c x y = n := by
  by_cases h : G.Adj x y <;> simp [seen, h]

variable (G c)

/-- A pattern can be realized on demand, even if additional vertices to be avoided
are specified. We always apply it with a set `A` containing the support. -/
def Available (κ : Cardinal.{0}) (p : V → Option ℕ) : Prop :=
  ∀ A : Set V, #A ≤ κ → ∃ x, x ∉ A ∧ ∀ y ∈ A, seen G c x y = p y

/-- A guard contains obstructions to every unavailable pattern supported in `U`. -/
def Guards (κ : Cardinal.{0}) (U B : Set V) : Prop :=
  U ⊆ B ∧ ∀ z ∉ B, ∀ p : V → Option ℕ, (∀ y, p y ≠ none → y ∈ U) →
    (∀ y ∈ B, seen G c z y = p y) → Available G c κ p

lemma available_empty (ext : ExtensionProperty G κ) : Available G c κ (fun _ => none) := by
  intro A hA
  obtain ⟨x, hx, ha⟩ := ext A ∅ hA (empty_subset A) (by simp)
  refine ⟨x, hx, fun y hy => ?_⟩
  have : ¬G.Adj x y := fun h => (ha y hy).mp h
  simp [seen, this]

lemma makeGuard (hμ : ℵ₀ ≤ μ) (U : Set V) (hu : #U ≤ μ) :
    ∃ B : Set V, #B ≤ capacity μ ∧ Guards G c (capacity μ) U B := by
  classical
  let pat (f : U → Option ℕ) (y : V) := if h : y ∈ U then f ⟨y, h⟩ else none
  have pick (f : U → Option ℕ) : ∃ A : Set V, #A ≤ capacity μ ∧
      ((∃ x, x ∉ A ∧ ∀ y ∈ A, seen G c x y = pat f y) →
        Available G c (capacity μ) (pat f)) := by
    by_cases h : Available G c (capacity μ) (pat f)
    · exact ⟨U, hu.trans le_capacity, fun _ => h⟩
    · unfold Available at h
      obtain ⟨A, hA⟩ := not_forall.mp h
      exact ⟨A, (Classical.not_imp.mp hA).1, fun hx => False.elim ((Classical.not_imp.mp hA).2 hx)⟩
  choose A hA h using pick
  let B := U ∪ ⋃ f, A f
  have hc := hμ.trans le_capacity
  refine ⟨B, boundUnion hc (hu.trans le_capacity) (boundFamily hc (patterns_bound hu) A hA),
    subset_union_left, ?_⟩
  intro z hz p hp hz'
  let f := fun u : U => p u.val
  have pat_eq : pat f = p := by
    funext y
    by_cases hy : y ∈ U
    · simp [pat, f, hy]
    · have ep : p y = none := Classical.byContradiction fun hn => hy (hp y hn)
      simp [pat, hy, ep]
  have sub : A f ⊆ B := (subset_iUnion A f).trans subset_union_right
  rw [← pat_eq]
  exact h f ⟨z, fun hzA => hz (sub hzA), fun y hy => (hz' y (sub hy)).trans (congrFun pat_eq y).symm⟩

/-- Realize a small family of available patterns simultaneously on `A`, making
the new vertices distinct and pairwise nonadjacent. -/
lemma independentCopies (hκ : ℵ₀ ≤ κ) (hi : #I ≤ κ) (A : Set V) (ha : #A ≤ κ)
    (p : I → V → Option ℕ) (hp : ∀ i, Available G c κ (p i))
    (hs : ∀ i y, p i y ≠ none → y ∈ A) :
    ∃ v : I → V, Function.Injective v ∧ (∀ i, v i ∉ A) ∧
      (∀ i j, ¬G.Adj (v i) (v j)) ∧ ∀ i y, y ∈ A → seen G c (v i) y = p i y := by
  obtain ⟨ord, wf⟩ := exists_wellFoundedLT I
  let S (i : I) (g : ∀ j, j < i → V) := A ∪ range (fun j : {j // j < i} => g j.val j.property)
  have step (i : I) (g : ∀ j, j < i → V) : ∃ x,
      x ∉ S i g ∧ ∀ y ∈ S i g, seen G c x y = p i y :=
    hp i _ (boundUnion hκ ha (mk_range_le.trans ((mk_subtype_le _).trans hi)))
  obtain ⟨v, hv⟩ := earlierChoice (T := fun _ : I => V) _ step
  have fresh (i : I) : v i ∉ A := fun h => (hv i).1 (.inl h)
  have prior {j i : I} (hji : j < i) : v i ≠ v j ∧ ¬G.Adj (v i) (v j) := by
    have mem : v j ∈ S i (fun k _ => v k) := .inr ⟨⟨j, hji⟩, rfl⟩
    refine ⟨fun h => (hv i).1 (h.symm ▸ mem), fun hadj => fresh j (hs i _ ?_)⟩
    rw [← (hv i).2 _ mem]
    exact seen_ne_none.mpr hadj
  refine ⟨v, ?_, fresh, ?_, fun i y hy => (hv i).2 y (.inl hy)⟩
  · intro i j heq
    rcases lt_trichotomy i j with h | h | h
    · exact ((prior h).1 heq.symm).elim
    · exact h
    · exact ((prior h).1 heq).elim
  · intro i j hadj
    rcases lt_trichotomy i j with h | rfl | h
    · exact (prior h).2 hadj.symm
    · exact G.irrefl hadj
    · exact (prior h).2 hadj

end Erdos595
