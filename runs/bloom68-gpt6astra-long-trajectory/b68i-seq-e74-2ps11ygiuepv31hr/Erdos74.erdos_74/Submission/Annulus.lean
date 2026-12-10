import Submission.Basic
import Submission.BasicLemmas

/-!
# Annular separators for edge-bipartization

An edge-Lipschitz natural-valued level function and a deletion witness with no
endpoints in an annulus give an independent, two-level separator. Restricting
that witness to the inside retains both its cardinality bound and its support.
No finiteness or connectivity assumption on the vertex type is needed.

The gluing lemmas use an actual gap of two levels. The formulation using
`d v ≤ r - 2` consequently assumes `2 ≤ r`, since subtraction in `ℕ` truncates.
-/

namespace E74

open SimpleGraph

universe u
variable {V : Type u}

/-- The inside consists of the lower levels and the false-colored part of level `r`. -/
def annulusInside (d : V → ℕ) (r : ℕ) (c : V → Bool) : Set V :=
  {v | d v < r ∨ (d v = r ∧ c v = false)}

/-- The wall is the true-colored part of levels `r` and `r + 1`. -/
def annulusWall (d : V → ℕ) (r : ℕ) (c : V → Bool) : Set V :=
  {v | (d v = r ∨ d v = r + 1) ∧ c v = true}

/--
An endpoint-free annulus yields an independent separator and a smaller supported
edge-deletion witness. The construction takes a Boolean bipartition of the
radius-`R` graph after deleting `D`, uses `annulusInside` and `annulusWall`, and
sets `D_A = restrictEdges D A`.

The witness includes both endpoint containments needed when this lemma is used
in an induction; in particular, no deleted edge with an endpoint outside `A`
is retained.
-/
theorem annular_separator
    (G : SimpleGraph V) (d : V → ℕ) (R t r : ℕ)
    (hd : ∀ ⦃x y⦄, G.Adj x y → d x ≤ d y + 1)
    (ht : 1 ≤ t) (htr : t ≤ r) (hrR : r + 1 ≤ R)
    (D : Finset (Sym2 V))
    (hD : BipOff (on G {v | d v ≤ R}) D)
    (hgap : ∀ v ∈ ends D, d v < t ∨ r + 1 < d v) :
    ∃ (A Z : Set V) (D_A : Finset (Sym2 V)),
      {v | d v = 0} ⊆ A ∧
      A ⊆ {v | d v ≤ r} ∧
      Z ⊆ {v | d v = r ∨ d v = r + 1} ∧
      Indep G Z ∧
      (∀ ⦃x y⦄, x ∈ A → y ∈ (A ∪ Z)ᶜ → ¬G.Adj x y) ∧
      D_A.card ≤ D.card ∧
      BipOff (on G A) D_A ∧
      (∀ v ∈ ends D_A, d v < t) ∧
      (ends D_A : Set V) ⊆ A ∧
      ends D_A ⊆ ends D ∧
      D_A = restrictEdges D A := by
  classical
  obtain ⟨c, hc⟩ := bipOff_iff.mp hD
  let A := annulusInside d r c
  let Z := annulusWall d r c
  let D_A := restrictEdges D A
  have hA : A ⊆ {v | d v ≤ r} := by
    intro v hv
    rcases hv with hv | ⟨hv, _⟩ <;> change d v ≤ r <;> omega
  have hnotD {x y : V} (hx : d x = r ∨ d x = r + 1) : s(x, y) ∉ D := by
    intro he
    have hh := hgap x (left_mem_ends_of_mem he)
    rcases hx with hx | hx <;> omega
  have hcolor {x y : V} (hx : d x = r ∨ d x = r + 1)
      (hy : d y ≤ R) (hxy : G.Adj x y) : c x ≠ c y := by
    apply hc ⟨hxy, ?_, hy⟩ (hnotD hx)
    change d x ≤ R
    rcases hx with hx | hx <;> omega
  have hZ : Indep G Z := by
    intro x y hx hy hxy
    apply hcolor hx.1 (by rcases hy.1 with hh | hh <;> omega) hxy
    exact hx.2.trans hy.2.symm
  have hsep : ∀ ⦃x y⦄, x ∈ A → y ∈ (A ∪ Z)ᶜ → ¬G.Adj x y := by
    intro x y hx hy hxy
    have hdx : d x ≤ r := hA hx
    have hdy : d y ≤ r + 1 := (hd hxy.symm).trans (Nat.add_le_add_right hdx 1)
    by_cases hlt : d y < r
    · exact hy (Or.inl (Or.inl hlt))
    have hlevel : d y = r ∨ d y = r + 1 := by omega
    have hcy : c y = false := by
      cases heq : c y with
      | false => rfl
      | true => exact False.elim (hy (Or.inr ⟨hlevel, heq⟩))
    rcases hlevel with hlevel | hlevel
    · exact hy (Or.inl (Or.inr ⟨hlevel, hcy⟩))
    · have hxeq : d x = r := by
        have hh := hd hxy.symm
        omega
      have hcx : c x = false := by
        rcases hx with hx | ⟨_, hx⟩
        · omega
        · exact hx
      exact hcolor (Or.inl hxeq) (by omega) hxy (hcx.trans hcy.symm)
  have hcut : BipOff (on G A) D_A := by
    apply BipOff.restrictEdges
    apply hD.mono (on_mono_set G ?_)
    intro v hv
    have hh := hA hv
    change d v ≤ R
    change d v ≤ r at hh
    omega
  have hendA : (ends D_A : Set V) ⊆ A := ends_restrictEdges_subset D A
  have hendD : ends D_A ⊆ ends D := ends_restrictEdges_subset_ends D A
  have hendlevel : ∀ v ∈ ends D_A, d v < t := by
    intro v hv
    have hh : d v ≤ r := hA (hendA hv)
    rcases hgap v (hendD hv) with h | h
    · exact h
    · omega
  refine ⟨A, Z, D_A, ?_, hA, ?_, hZ, hsep, restrictEdges_card_le D A,
    hcut, hendlevel, hendA, hendD, rfl⟩
  · intro v hv
    change d v = 0 at hv
    exact Or.inl (by omega)
  · intro v hv
    exact hv.1

/-- A gap of two levels rules out edges to either level of the annular wall. -/
theorem no_edges_to_annulus_of_add_two_le
    {G : SimpleGraph V} {d : V → ℕ} {r : ℕ} {J Z : Set V}
    (hd : ∀ ⦃x y⦄, G.Adj x y → d x ≤ d y + 1)
    (hJlevel : ∀ v ∈ J, d v + 2 ≤ r)
    (hZlevel : Z ⊆ {v | d v = r ∨ d v = r + 1}) :
    ∀ ⦃x y⦄, x ∈ J → y ∈ Z → ¬G.Adj x y := by
  intro x y hx hy hxy
  have hxlevel := hJlevel x hx
  have hylevel := hZlevel hy
  have hh := hd hxy.symm
  rcases hylevel with h | h <;> omega

/-- The subtraction version requires `2 ≤ r` because the levels are natural numbers. -/
theorem no_edges_to_annulus_of_le_sub
    {G : SimpleGraph V} {d : V → ℕ} {r : ℕ} {J Z : Set V}
    (hd : ∀ ⦃x y⦄, G.Adj x y → d x ≤ d y + 1)
    (hr : 2 ≤ r)
    (hJlevel : ∀ v ∈ J, d v ≤ r - 2)
    (hZlevel : Z ⊆ {v | d v = r ∨ d v = r + 1}) :
    ∀ ⦃x y⦄, x ∈ J → y ∈ Z → ¬G.Adj x y := by
  apply no_edges_to_annulus_of_add_two_le hd ?_ hZlevel
  intro v hv
  have hh := hJlevel v hv
  omega

/-- Glue an inside transversal to the annular wall, with the level gap written additively. -/
theorem annular_glue_of_level_gap
    {G : SimpleGraph V} {d : V → ℕ} {r : ℕ} {A J Z : Set V}
    (hd : ∀ ⦃x y⦄, G.Adj x y → d x ≤ d y + 1)
    (hJA : J ⊆ A) (hJ : Indep (on G A) J) (hZ : Indep G Z)
    (hJlevel : ∀ v ∈ J, d v + 2 ≤ r)
    (hZlevel : Z ⊆ {v | d v = r ∨ d v = r + 1})
    (hAout : ∀ ⦃x y⦄, x ∈ A → y ∈ (A ∪ Z)ᶜ → ¬G.Adj x y)
    (hin : Bip (on (on G A) Jᶜ)) (hout : Bip (on G (A ∪ Z)ᶜ)) :
    Indep G (J ∪ Z) ∧ Bip (on G (J ∪ Z)ᶜ) :=
  glue_independent_bipartite hJA hJ hZ
    (no_edges_to_annulus_of_add_two_le hd hJlevel hZlevel) hAout hin hout

/-- Glue an inside transversal supported at levels at most `r - 2` to the wall. -/
theorem annular_glue
    {G : SimpleGraph V} {d : V → ℕ} {r : ℕ} {A J Z : Set V}
    (hd : ∀ ⦃x y⦄, G.Adj x y → d x ≤ d y + 1)
    (hr : 2 ≤ r)
    (hJA : J ⊆ A) (hJ : Indep (on G A) J) (hZ : Indep G Z)
    (hJlevel : ∀ v ∈ J, d v ≤ r - 2)
    (hZlevel : Z ⊆ {v | d v = r ∨ d v = r + 1})
    (hAout : ∀ ⦃x y⦄, x ∈ A → y ∈ (A ∪ Z)ᶜ → ¬G.Adj x y)
    (hin : Bip (on (on G A) Jᶜ)) (hout : Bip (on G (A ∪ Z)ᶜ)) :
    Indep G (J ∪ Z) ∧ Bip (on G (J ∪ Z)ᶜ) :=
  glue_independent_bipartite hJA hJ hZ
    (no_edges_to_annulus_of_le_sub hd hr hJlevel hZlevel) hAout hin hout

end E74
