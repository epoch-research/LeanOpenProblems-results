import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.SetTheory.Ordinal.Family

open SimpleGraph Set Cardinal

namespace Erdos595
namespace ExtensionGraph

-- All children count towards the rank, but only marked children give edges.
private inductive Node (I : Type) where
  | mk (s : Set I) (mark : Set s) (child : s → Node I)

variable {I : Type}

private def Node.chosen : Node I → Set (Node I)
  | .mk _ mark child => child '' mark

private noncomputable def Node.rank : Node I → Ordinal.{0}
  | .mk _ _ child => ⨆ i, Order.succ (child i).rank

private lemma child_lt {s : Set I} (mark : Set s) (child : s → Node I) (i : s) :
    (child i).rank < (Node.mk s mark child).rank := by
  rw [Node.rank]
  exact (Order.lt_succ _).trans_le (Ordinal.le_iSup _ i)

private lemma chosen_lt {x y : Node I} (h : y ∈ x.chosen) : y.rank < x.rank := by
  cases x with
  | mk s mark child =>
    obtain ⟨i, _, rfl⟩ := h
    exact child_lt mark child i

private def Node.Edge (x y : Node I) : Prop := y ∈ x.chosen ∨ x ∈ y.chosen

private def Node.Good (x : Node I) : Prop :=
  ∀ a ∈ x.chosen, ∀ b ∈ x.chosen, ∀ d ∈ x.chosen,
    a.Edge b → a.Edge d → b.Edge d → False

private abbrev Vertex (I : Type) := {x : Node I // x.Good}

private def graph (I : Type) : SimpleGraph (Vertex I) where
  Adj x y := x.val.Edge y.val
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun x h => lt_irrefl x.val.rank (chosen_lt (or_self_iff.mp h))⟩

-- A vertex of maximal rank in a 4-clique would have a triangle of marked children.
private lemma cliqueFree (I : Type) : (graph I).CliqueFree 4 := by
  classical
  intro s hs
  have hne : s.Nonempty := Finset.card_pos.mp (by rw [hs.card_eq]; decide)
  obtain ⟨x, hx, hmax⟩ := s.exists_max_image (fun v => v.val.rank) hne
  have hchosen : ∀ y ∈ s.erase x, y.val ∈ x.val.chosen := by
    intro y hy
    obtain ⟨hne, hy⟩ := Finset.mem_erase.mp hy
    exact Or.resolve_right (hs.isClique hx hy hne.symm) fun h =>
      (hmax y hy).not_gt (chosen_lt h)
  obtain ⟨a, b, d, hab, had, hbd, heq⟩ := is3Clique_iff.mp (hs.erase_of_mem hx)
  rw [heq] at hchosen
  exact x.property _ (hchosen a (by simp)) _ (hchosen b (by simp)) _ (hchosen d (by simp))
    hab had hbd

private lemma extend (U P : Set (Vertex I)) (hU : #U ≤ #I) (hP : P ⊆ U)
    (htri : ∀ a ∈ P, ∀ b ∈ P, ∀ d ∈ P, (graph I).Adj a b → (graph I).Adj a d →
      (graph I).Adj b d → False) :
    ∃ x, x ∉ U ∧ ∀ y ∈ U, (graph I).Adj x y ↔ y ∈ P := by
  obtain ⟨e⟩ := (Cardinal.le_def U I).mp hU
  let f := (Equiv.ofInjective e e.injective).symm
  -- List all of U as children, marking exactly P.
  let mark : Set (range e) := {i | (f i).val ∈ P}
  let child : range e → Node I := fun i => (f i).val.val
  let z := Node.mk (range e) mark child
  have hz : z.chosen = Subtype.val '' P := by
    ext w
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨(f i).val, hi, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨i, hi⟩ := f.surjective ⟨y, hP hy⟩
      exact ⟨i, by simpa [mark, hi] using hy, by simp [child, hi]⟩
  have good : z.Good := by
    unfold Node.Good
    rw [hz]
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ _ ⟨d, hd, rfl⟩
    exact htri a ha b hb d hd
  -- Strictly greater rank ensures both freshness and absence of reverse edges.
  have earlier (y : Vertex I) (hy : y ∈ U) : y.val.rank < z.rank := by
    obtain ⟨i, hi⟩ := f.surjective ⟨y, hy⟩
    simpa only [child, hi] using child_lt mark child i
  let x : Vertex I := ⟨z, good⟩
  refine ⟨x, fun hx => lt_irrefl _ (earlier x hx), ?_⟩
  intro y hy
  change y.val ∈ z.chosen ∨ z ∈ y.val.chosen ↔ y ∈ P
  have hrev : z ∉ y.val.chosen := fun h => lt_asymm (earlier y hy) (chosen_lt h)
  rw [or_iff_left hrev, hz, Subtype.val_injective.mem_set_image]

end ExtensionGraph

open ExtensionGraph

theorem exists_extension_graph (κ : Cardinal.{0}) (hκ : ℵ₀ ≤ κ) :
    ∃ (V : Type) (_ : Infinite V) (G : SimpleGraph V), G.CliqueFree 4 ∧
      ∀ (U P : Set V), #U ≤ κ → P ⊆ U →
        (∀ a ∈ P, ∀ b ∈ P, ∀ d ∈ P, G.Adj a b → G.Adj a d → G.Adj b d → False) →
        ∃ x, x ∉ U ∧ ∀ y ∈ U, G.Adj x y ↔ y ∈ P := by
  have large : κ < #(Vertex κ.out) := by
    apply lt_of_not_ge
    intro h
    obtain ⟨x, hx, -⟩ := extend (I := κ.out) univ ∅
      (by rwa [Cardinal.mk_univ, Cardinal.mk_out]) (empty_subset _) (by simp)
    exact hx (mem_univ x)
  refine ⟨Vertex κ.out, Cardinal.infinite_iff.mpr (hκ.trans large.le), graph κ.out,
    cliqueFree κ.out, ?_⟩
  intro U P hU
  exact extend U P (by rwa [Cardinal.mk_out])

end Erdos595
