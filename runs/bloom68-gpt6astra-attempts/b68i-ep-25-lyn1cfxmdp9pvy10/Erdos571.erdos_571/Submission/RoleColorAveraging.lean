import FormalConjecturesUtil

/-!
# Finite averaging for prescribed role colors

For a finite family of injective functions `ι → V`, some coloring `V → ι`
preserves at least a `1 / (Fintype.card ι) ^ (Fintype.card ι)` fraction of the
family, with the color of the vertex in role `i` required to be exactly `i`.
The ambient vertex type need not be finite. The indexed version counts indices,
so repeated functions in an indexed family are counted separately.
-/

namespace Erdos571Proof

open scoped BigOperators

/-- Split a coloring into its original colors on the path and a coloring whose
colors on the path are exactly the prescribed roles. -/
private noncomputable def roleColoringEquiv {ι V : Type*}
    (p : ι → V) (hp : Function.Injective p) :
    (V → ι) ≃ (ι → ι) × {c : V → ι // ∀ i, c (p i) = i} where
  toFun c := ⟨c ∘ p, ⟨Function.extend p id c, fun i => hp.extend_apply id c i⟩⟩
  invFun fg := Function.extend p fg.1 fg.2.1
  left_inv c := by
    funext v
    by_cases hv : ∃ i, p i = v
    · obtain ⟨i, rfl⟩ := hv
      exact hp.extend_apply (c ∘ p) (Function.extend p id c) i
    · change Function.extend p (c ∘ p) (Function.extend p id c) v = c v
      rw [Function.extend_apply' _ _ _ hv, Function.extend_apply' _ _ _ hv]
  right_inv fg := by
    rcases fg with ⟨f, g, hg⟩
    apply Prod.ext
    · funext i
      exact hp.extend_apply f g i
    · apply Subtype.ext
      funext v
      by_cases hv : ∃ i, p i = v
      · obtain ⟨i, rfl⟩ := hv
        exact (hp.extend_apply id (Function.extend p f g) i).trans (hg i).symm
      · change Function.extend p id (Function.extend p f g) v = g v
        rw [Function.extend_apply' _ _ _ hv, Function.extend_apply' _ _ _ hv]

/-- Among all colorings of a finite vertex type, prescribing the colors on an
injective path removes exactly a factor of `card ι ^ card ι`. -/
theorem card_colorings_eq_mul_card_role_colorings {ι V : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    (p : ι → V) (hp : Function.Injective p) :
    Fintype.card (V → ι) = Fintype.card ι ^ Fintype.card ι *
      ((Finset.univ : Finset (V → ι)).filter (fun c => ∀ i, c (p i) = i)).card := by
  classical
  simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_subtype] using
    Fintype.card_congr (roleColoringEquiv p hp)

/-- Role-color averaging when the ambient vertex type is finite. -/
theorem role_color_averaging_fintype {κ ι V : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype V]
    (A : Finset κ) (p : κ → ι → V)
    (hp : ∀ a ∈ A, Function.Injective (p a)) :
    ∃ color : V → ι, A.card ≤ Fintype.card ι ^ Fintype.card ι *
      (A.filter (fun a => ∀ i, color (p a i) = i)).card := by
  classical
  let good : (V → ι) → ℕ := fun c => (A.filter (fun a => ∀ i, c (p a i) = i)).card
  obtain ⟨c, _hc, hmax⟩ := Finset.exists_max_image Finset.univ good Finset.univ_nonempty
  refine ⟨c, ?_⟩
  have hsum : (∑ color : V → ι, good color) ≤ Fintype.card (V → ι) * good c := by
    simpa only [Finset.card_univ, nsmul_eq_mul, Nat.cast_id] using
      Finset.sum_le_card_nsmul Finset.univ good (good c) hmax
  have hdouble : Fintype.card (V → ι) * A.card =
      Fintype.card ι ^ Fintype.card ι * ∑ color : V → ι, good color := by
    calc
      Fintype.card (V → ι) * A.card = ∑ _a ∈ A, Fintype.card (V → ι) := by
        simp [Nat.mul_comm]
      _ = ∑ a ∈ A, Fintype.card ι ^ Fintype.card ι *
          ((Finset.univ : Finset (V → ι)).filter (fun color => ∀ i, color (p a i) = i)).card := by
        exact Finset.sum_congr rfl fun a ha =>
          card_colorings_eq_mul_card_role_colorings (p a) (hp a ha)
      _ = Fintype.card ι ^ Fintype.card ι *
          ∑ a ∈ A, ((Finset.univ : Finset (V → ι)).filter
            (fun color => ∀ i, color (p a i) = i)).card := by rw [Finset.mul_sum]
      _ = Fintype.card ι ^ Fintype.card ι * ∑ color : V → ι, good color := by
        congr 1
        exact Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
          (fun a (color : V → ι) => ∀ i, color (p a i) = i)
  have hbound : Fintype.card (V → ι) * A.card ≤ Fintype.card (V → ι) *
      (Fintype.card ι ^ Fintype.card ι * good c) := by
    calc
      _ = Fintype.card ι ^ Fintype.card ι * ∑ color : V → ι, good color := hdouble
      _ ≤ Fintype.card ι ^ Fintype.card ι * (Fintype.card (V → ι) * good c) :=
        Nat.mul_le_mul_left _ hsum
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left hbound Fintype.card_pos

/-- Role-color averaging for a finite indexed family in an arbitrary vertex
type. Different indices are counted separately even if their functions agree.
Only injectivity of each function on the finite role type is required. -/
theorem role_color_averaging_indexed {κ ι V : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A : Finset κ) (p : κ → ι → V)
    (hp : ∀ a ∈ A, Function.Injective (p a)) :
    ∃ color : V → ι, A.card ≤ Fintype.card ι ^ Fintype.card ι *
      (A.filter (fun a => ∀ i, color (p a i) = i)).card := by
  classical
  let U : Finset V := A.biUnion (fun a => Finset.univ.image (p a))
  have hmem (a : A) (i : ι) : p a.1 i ∈ U :=
    Finset.mem_biUnion.mpr ⟨a.1, a.2, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
  let q : A → ι → U := fun a i => ⟨p a.1 i, hmem a i⟩
  have hq : ∀ a ∈ (Finset.univ : Finset A), Function.Injective (q a) := by
    intro a _ha i j hij
    exact hp a.1 a.2 (congrArg Subtype.val hij)
  obtain ⟨c, hc⟩ := role_color_averaging_fintype (Finset.univ : Finset A) q hq
  let color : V → ι := Function.extend (fun v : U => v.1) c
    (fun _ => Classical.choice (inferInstance : Nonempty ι))
  have hcolor (a : A) (i : ι) : color (p a.1 i) = c (q a i) :=
    (Subtype.val_injective : Function.Injective (fun v : U => v.1)).extend_apply c _ (q a i)
  refine ⟨color, ?_⟩
  have hcount : ((Finset.univ : Finset A).filter (fun a => ∀ i, c (q a i) = i)).card =
      (A.filter (fun a => ∀ i, color (p a i) = i)).card := by
    apply Finset.card_bij (fun a _ha => a.1)
    · intro a ha
      refine Finset.mem_filter.mpr ⟨a.2, ?_⟩
      intro i
      rw [hcolor]
      exact (Finset.mem_filter.mp ha).2 i
    · intro a _ha b _hb hab
      exact Subtype.ext hab
    · intro a ha
      refine ⟨⟨a, (Finset.mem_filter.mp ha).1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      intro i
      rw [← hcolor]
      exact (Finset.mem_filter.mp ha).2 i
  simpa only [Finset.card_univ, Fintype.card_coe, hcount] using hc

/-- Some role coloring preserves at least a `1 / (card ι ^ card ι)` fraction of
a finite set of injective paths. The conclusion is stated without division:
`#paths ≤ card ι ^ card ι * #colored_paths`. The colors are the exact roles,
not merely pairwise distinct colors. -/
theorem role_color_averaging {ι V : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (P : Finset (ι → V)) (hP : ∀ p ∈ P, Function.Injective p) :
    ∃ color : V → ι, P.card ≤ Fintype.card ι ^ Fintype.card ι *
      (P.filter (fun p => ∀ i, color (p i) = i)).card :=
  role_color_averaging_indexed P (fun p => p) hP

end Erdos571Proof
