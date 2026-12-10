import Submission.Context

/-!
# A well-ordered index set for monochromatic triangles

A color prefix on a well-order `J` requests a vertex above its earlier
representatives, with prescribed colors from them. Select the least such
vertex whenever one exists. On a vertex set larger than the set of prefixes,
some `y` is not a representative. Following the colors toward `y` then gives
an increasing path of representatives below `y`. If `J` is uncountable, two
steps have the same color, giving the desired ordered triangle with `y`.
-/

namespace Erdos595.Construction

universe u

open Function Set

variable {J V : Type u} [LinearOrder J] [LinearOrder V]

private abbrev ColorPrefix (j : J) := Iio j → ℕ

/-- Vertices realizing a prefix, using representatives for its restrictions. -/
private def cell (c : V → V → ℕ) {j : J}
    (prev : (i : J) → i < j → ColorPrefix i → V) (p : ColorPrefix j) : Set V :=
  {v | ∀ t : Iio j,
    let x := prev t.val t.prop (fun s => p ⟨s.val, lt_trans s.prop t.prop⟩)
    x < v ∧ c x v = p t}

variable [WellFoundedLT J] [WellFoundedLT V] [Nonempty V]

/-- One representative for each prefix, least in its cell if the cell is nonempty. -/
private theorem representatives (c : V → V → ℕ) :
    ∃ r : (j : J) → ColorPrefix j → V, ∀ j p (y : V),
      let S := cell c (fun i _ => r i) (j := j) p
      y ∈ S → r j p ∈ S ∧ r j p ≤ y := by
  classical
  let F (j : J) (prev : (i : J) → i < j → ColorPrefix i → V) (p : ColorPrefix j) : V :=
    let S := cell c prev p
    if h : S.Nonempty then wellFounded_lt.min S h else Classical.arbitrary V
  let r := WellFoundedLT.fix (motive := fun j : J => ColorPrefix j → V) F
  refine ⟨r, ?_⟩
  intro j p y S hy
  have hr : r j p = wellFounded_lt.min S ⟨y, hy⟩ := calc
    _ = F j (fun i _ => r i) p := congrFun (WellFoundedLT.fix_eq F j) p
    _ = _ := dif_pos ⟨y, hy⟩
  rw [hr]
  exact ⟨wellFounded_lt.min_mem S _, wellFounded_lt.min_le hy⟩

private theorem ordered_triangle [Uncountable J]
    (large : ∀ f : ((j : J) × ColorPrefix j) → V, ¬Surjective f) (c : V → V → ℕ) :
    ∃ i j k, i < j ∧ j < k ∧ c i j = c i k ∧ c i j = c j k := by
  classical
  obtain ⟨r, hr⟩ := representatives (J := J) c
  let f (q : (j : J) × ColorPrefix j) := r q.1 q.2
  obtain ⟨y, hy⟩ : ∃ y : V, ¬∃ q, f q = y := not_forall.mp (large f)
  -- Trace the color sequence to `y`. Only earlier colors enter each new step.
  let step (j : J) (prev : (i : J) → i < j → ℕ) :=
    c (r j (fun t => prev t.val t.prop)) y
  let d := WellFoundedLT.fix (motive := fun _ : J => ℕ) step
  let x (j : J) := r j (fun t => d t.val)
  have hd (j : J) : d j = c (x j) y := WellFoundedLT.fix_eq step j
  have path (j : J) : x j < y ∧ ∀ i, i < j → x i < x j ∧ c (x i) (x j) = d i := by
    induction j using WellFoundedLT.induction with
    | ind j ih =>
      let p : ColorPrefix j := fun t => d t.val
      have hyS : y ∈ cell c (fun i _ => r i) p :=
        fun t => ⟨(ih t.val t.prop).1, (hd t.val).symm⟩
      obtain ⟨hm, hle⟩ := hr j p y hyS
      exact ⟨lt_of_le_of_ne hle (fun e => hy ⟨⟨j, p⟩, e⟩), fun i hij => hm ⟨i, hij⟩⟩
  obtain ⟨i, j, hij, he⟩ : ∃ i j, i < j ∧ d i = d j := by
    obtain ⟨a, b, he, hne⟩ := not_injective_iff.mp (not_injective_uncountable_countable d)
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨a, b, h, he⟩
    · exact ⟨b, a, h, he.symm⟩
  obtain ⟨hij', hc⟩ := (path j).2 i hij
  exact ⟨x i, x j, y, hij', (path j).1, hc.trans (hd i), hc.trans (he.trans (hd j))⟩

/-- A well-ordered infinite type on which every natural-valued ordered-pair
coloring has a monochromatic increasing triangle. -/
theorem ramsey_index : ∃ (I : Type u) (lo : LinearOrder I),
    @WellFoundedLT I lo.toLT ∧ Infinite I ∧
    ∀ c : I → I → ℕ, ∃ i j k, i < j ∧ j < k ∧ c i j = c i k ∧ c i j = c j k := by
  have : Uncountable (Set ℕ) := uncountable_iff_forall_not_surjective.mpr cantor_surjective
  let J := ULift.{u} (Set ℕ)
  obtain ⟨ordJ, wfJ⟩ := exists_wellFoundedLT J
  let I := Set ((j : J) × ColorPrefix j)
  obtain ⟨ordI, wfI⟩ := exists_wellFoundedLT I
  exact ⟨I, ordI, wfI, inferInstanceAs (Infinite (Set ((j : J) × ColorPrefix j))),
    ordered_triangle (J := J) (V := I) cantor_surjective⟩

end Erdos595.Construction
