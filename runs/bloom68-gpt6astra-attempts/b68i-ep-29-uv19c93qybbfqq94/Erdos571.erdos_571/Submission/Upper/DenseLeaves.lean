import Submission.Upper.CompleteTree

/-!
# Dense leaves force a complete branching subtree

If a set of leaves in the complete `D`-ary tree of height `h` contains no
complete rooted `b`-ary subtree of height `h`, it has at most
`h (b-1) D^(h-1)` elements. The support predicate is not an abstract oracle:
we construct an actual injective, root- and parent-preserving tree embedding
from it, and hence an ordinary `SimpleGraph.Copy`.
-/

set_option backward.isDefEq.respectTransparency false

namespace Erdos571.Upper.CompleteTree

open Finset Function SimpleGraph

/-- A copy preserving the root, parents, and depths. -/
structure RootedEmbedding (b D h : ℕ) where
  vertex : Node b h ↪ Node D h
  root_eq : vertex (root b h) = root D h
  parent_eq : ∀ t, vertex (parent b h t) = parent D h (vertex t)
  depth_eq : ∀ t, depth D h (vertex t) = depth b h t

namespace RootedEmbedding

variable {b D h : ℕ} (f : RootedEmbedding b D h)

theorem ne_root {t : Node b h} (ht : t ≠ root b h) : f.vertex t ≠ root D h := by
  intro he
  exact ht (f.vertex.injective (he.trans f.root_eq.symm))

/-- Forgetting rooted structure gives an ordinary graph copy. -/
def toCopy : (graph b h).Copy (graph D h) where
  toHom := {
    toFun := f.vertex
    map_rel' := by
      intro a c hac
      rcases hac with ⟨hc, rfl⟩ | ⟨ha, rfl⟩
      · exact Or.inl ⟨f.ne_root hc, (f.parent_eq c).symm⟩
      · exact Or.inr ⟨f.ne_root ha, (f.parent_eq a).symm⟩ }
  injective' := f.vertex.injective

/-- The height-zero rooted copy. -/
def zero (b D : ℕ) : RootedEmbedding b D 0 where
  vertex := ⟨fun _ => (), by intro a c _; cases a; cases c; rfl⟩
  root_eq := rfl
  parent_eq := fun _ => rfl
  depth_eq := fun _ => rfl

/-- Assemble disjoint child copies under a new common root. -/
noncomputable def branch (c : Fin b ↪ Fin D) (f : Fin b → RootedEmbedding b D h) :
    RootedEmbedding b D (h + 1) := by
  classical
  let g : Node b (h + 1) → Node D (h + 1)
    | none => none
    | some (i, t) => some (c i, (f i).vertex t)
  have hg : Injective g := by
    intro a a' heq
    cases a with
    | none =>
      cases a' with
      | none => rfl
      | some q => simp [g] at heq
    | some p =>
      cases a' with
      | none => simp [g] at heq
      | some q =>
        rcases p with ⟨i, t⟩
        rcases q with ⟨j, u⟩
        have he := Option.some.inj heq
        have hij := c.injective (congrArg Prod.fst he)
        subst j
        have htu := (f i).vertex.injective (congrArg Prod.snd he)
        subst u
        rfl
  refine { vertex := ⟨g, hg⟩, root_eq := rfl, parent_eq := ?_, depth_eq := ?_ }
  · intro t
    cases t with
    | none => rfl
    | some p =>
      rcases p with ⟨i, t⟩
      by_cases ht : t = root b h
      · subst t
        simp [g, parent, (f i).root_eq]
      · simp [g, parent, ht, (f i).ne_root ht, (f i).parent_eq]
  · intro t
    cases t with
    | none => rfl
    | some p => simp [g, depth, (f p.1).depth_eq]

@[simp] theorem branch_some (c : Fin b ↪ Fin D) (f : Fin b → RootedEmbedding b D h)
    (i : Fin b) (t : Node b h) :
    (branch c f).vertex (some (i, t)) = some (c i, (f i).vertex t) := rfl

end RootedEmbedding

/-- The leaves of `S` below child `d`, with that first letter removed. -/
def leafSection {D h : ℕ} (S : Finset (Fin (h + 1) → Fin D)) (d : Fin D) :
    Finset (Fin h → Fin D) := univ.filter (fun w => Fin.cons d w ∈ S)

@[simp] theorem mem_leafSection {D h : ℕ} (S : Finset (Fin (h + 1) → Fin D))
    (d : Fin D) (w : Fin h → Fin D) :
    w ∈ leafSection S d ↔ Fin.cons d w ∈ S := by simp [leafSection]

/-- Recursive support for a complete rooted `b`-ary subtree. -/
noncomputable def Supports (b D : ℕ) : (h : ℕ) → Finset (Fin h → Fin D) → Prop
  | 0, S => S.Nonempty
  | h + 1, S => by
    classical
    exact b ≤ (univ.filter (fun d => Supports b D h (leafSection S d))).card

/-- Split the finite leaf set by its first letter. -/
def sectionEquiv {D h : ℕ} (S : Finset (Fin (h + 1) → Fin D)) :
    S ≃ Σ d : Fin D, leafSection S d where
  toFun w := ⟨w.val 0, ⟨Fin.tail w.val, by
    rw [mem_leafSection, Fin.cons_self_tail]
    exact w.property⟩⟩
  invFun p := ⟨Fin.cons p.1 p.2.val, (mem_leafSection _ _ _).mp p.2.property⟩
  left_inv w := by
    apply Subtype.ext
    exact Fin.cons_self_tail w.val
  right_inv p := by
    rcases p with ⟨d, w, hw⟩
    rfl

theorem card_eq_sum_sections {D h : ℕ} (S : Finset (Fin (h + 1) → Fin D)) :
    S.card = ∑ d : Fin D, (leafSection S d).card := by
  simpa only [Fintype.card_coe, Fintype.card_sigma] using
    Fintype.card_congr (sectionEquiv S)

/-- The leaf-set estimate in audit §1.4. This slightly weaker form of the exact
extremal formula is precisely the one used to choose `D`. -/
theorem card_le_of_not_supports (b D h : ℕ) (hb : 1 ≤ b)
    (S : Finset (Fin h → Fin D)) (hS : ¬ Supports b D h S) :
    S.card ≤ h * (b - 1) * D ^ (h - 1) := by
  classical
  induction h with
  | zero =>
    have : S = ∅ := not_nonempty_iff_eq_empty.mp hS
    simp [this]
  | succ h ih =>
    let A := (univ : Finset (Fin D)).filter (fun d => Supports b D h (leafSection S d))
    let B := (univ : Finset (Fin D)).filter (fun d => ¬ Supports b D h (leafSection S d))
    have hA : A.card ≤ b - 1 := by
      change ¬ b ≤ A.card at hS
      omega
    have hB : B.card ≤ D := by
      simpa [B] using card_filter_le (univ : Finset (Fin D))
        (fun d => ¬ Supports b D h (leafSection S d))
    have hsmall (d : Fin D) : (leafSection S d).card ≤ D ^ h := by
      simpa using card_le_univ (leafSection S d)
    have hAsum : (∑ d ∈ A, (leafSection S d).card) ≤ A.card * D ^ h := by
      calc
        _ ≤ ∑ _d ∈ A, D ^ h := sum_le_sum fun d _ => hsmall d
        _ = _ := by simp
    have hBsum : (∑ d ∈ B, (leafSection S d).card) ≤
        B.card * (h * (b - 1) * D ^ (h - 1)) := by
      calc
        _ ≤ ∑ _d ∈ B, h * (b - 1) * D ^ (h - 1) := by
          apply sum_le_sum
          intro d hd
          exact ih (leafSection S d) (mem_filter.mp hd).2
        _ = _ := by simp
    calc
      S.card = (∑ d ∈ A, (leafSection S d).card) +
          ∑ d ∈ B, (leafSection S d).card := by
        rw [card_eq_sum_sections]
        exact (sum_filter_add_sum_filter_not _ _ _).symm
      _ ≤ A.card * D ^ h + B.card * (h * (b - 1) * D ^ (h - 1)) :=
        add_le_add hAsum hBsum
      _ ≤ (b - 1) * D ^ h + D * (h * (b - 1) * D ^ (h - 1)) :=
        add_le_add (Nat.mul_le_mul_right _ hA) (Nat.mul_le_mul_right _ hB)
      _ = (h + 1) * (b - 1) * D ^ (h + 1 - 1) := by
        cases h with
        | zero => simp
        | succ h => simp only [Nat.add_sub_cancel]; rw [pow_succ]; ring

/-- Support supplies a real rooted tree embedding, with every selected leaf
in `S`. Different branches cannot collide because the child labels are injective. -/
theorem exists_embedding_of_supports (b D h : ℕ) (S : Finset (Fin h → Fin D))
    (hS : Supports b D h S) :
    ∃ f : RootedEmbedding b D h,
      ∀ w : Fin h → Fin b, ∃ z ∈ S, f.vertex (leaf b h w) = leaf D h z := by
  classical
  induction h with
  | zero =>
    obtain ⟨z, hz⟩ := hS
    exact ⟨RootedEmbedding.zero b D, fun _ => ⟨z, hz, rfl⟩⟩
  | succ h ih =>
    let Good := {d : Fin D // Supports b D h (leafSection S d)}
    have hc : Fintype.card (Fin b) ≤ Fintype.card Good := by
      rw [Fintype.card_fin]
      change b ≤ Fintype.card {d : Fin D // Supports b D h (leafSection S d)}
      rw [Fintype.card_subtype]
      exact hS
    obtain ⟨c⟩ := Function.Embedding.nonempty_of_card_le hc
    have hf (i : Fin b) : ∃ f : RootedEmbedding b D h,
        ∀ w : Fin h → Fin b, ∃ z ∈ leafSection S (c i).val,
          f.vertex (leaf b h w) = leaf D h z :=
      ih (leafSection S (c i).val) (c i).property
    choose f hf using hf
    let c' : Fin b ↪ Fin D := ⟨fun i => (c i).val, fun i j hij =>
      c.injective (Subtype.ext hij)⟩
    refine ⟨RootedEmbedding.branch c' f, ?_⟩
    intro w
    obtain ⟨z, hz, he⟩ := hf (w 0) (Fin.tail w)
    refine ⟨Fin.cons (c' (w 0)) z, (mem_leafSection _ _ _).mp hz, ?_⟩
    simp only [leaf, RootedEmbedding.branch_some, Fin.cons_zero, Fin.cons_succ]
    change (some (c' (w 0), (f (w 0)).vertex (leaf b h (Fin.tail w))) :
      Option (Fin D × Node D h)) = some (c' (w 0), leaf D h z)
    rw [he]

/-- Dense leaves force an actual complete branching subtree. -/
theorem exists_embedding_of_dense (b D h : ℕ) (hb : 1 ≤ b)
    (S : Finset (Fin h → Fin D))
    (hS : h * (b - 1) * D ^ (h - 1) < S.card) :
    ∃ f : RootedEmbedding b D h,
      ∀ w : Fin h → Fin b, ∃ z ∈ S, f.vertex (leaf b h w) = leaf D h z := by
  apply exists_embedding_of_supports
  by_contra hn
  exact (not_lt_of_ge (card_le_of_not_supports b D h hb S hn)) hS

end Erdos571.Upper.CompleteTree
