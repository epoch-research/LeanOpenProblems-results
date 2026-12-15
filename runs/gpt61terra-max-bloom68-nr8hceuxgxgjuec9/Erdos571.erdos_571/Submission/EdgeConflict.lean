import Mathlib

/-!
# Locally bounded edge conflicts and finite selection

The relation is on physical (unordered) edges, not on colors.  Local
boundedness only limits conflicts in a *single* vertex neighborhood; it
places no global bound on a conflict class.  Copies are injective graph
homomorphisms and therefore need not be induced.
-/

open Finset SimpleGraph

namespace E571EdgeConflict

/-- A non-induced graph copy whose distinct used edges do not conflict.
The relation need not arise from a coloring and may be reflexive; the
condition concerns only pairs of distinct physical edges. -/
def CleanCopy {U V : Type*} (F : SimpleGraph U) (G : SimpleGraph V)
    (R : Sym2 V → Sym2 V → Prop) : Prop :=
  ∃ f : SimpleGraph.Copy F G,
    ∀ a b c d, F.Adj a b → F.Adj c d →
      s(f a, f b) ≠ s(f c, f d) → ¬ R s(f a, f b) s(f c, f d)

open Classical in
/-- The physical edge relation is locally `q`-bounded: for each host edge
`e` and each vertex `v`, at most `q` edges incident with `v` conflict with
`e`.  No global bound is imposed. -/
noncomputable def LocallyBounded {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : Sym2 V → Sym2 V → Prop) (q : ℕ) : Prop :=
  ∀ e ∈ G.edgeSet, ∀ v,
    ((G.neighborFinset v).filter fun w => R e s(v, w)).card ≤ q

/-- Restricting an edge-clean copy along any copy of a smaller graph keeps
it edge-clean. -/
theorem cleanCopy_of_copy {U W V : Type*} {F : SimpleGraph U}
    {H : SimpleGraph W} {G : SimpleGraph V} {R : Sym2 V → Sym2 V → Prop}
    (i : SimpleGraph.Copy F H) (h : CleanCopy H G R) : CleanCopy F G R := by
  obtain ⟨f, hf⟩ := h
  refine ⟨f.comp i, ?_⟩
  intro a b c d hab hcd hne
  exact hf (i a) (i b) (i c) (i d) (i.toHom.map_adj hab) (i.toHom.map_adj hcd) hne

open Classical in
/-- A bounded-conflict finite set admits a large independent subset.  The
bound is local on the given finite set, and the relation need only be
symmetric, not irreflexive. -/
theorem exists_independent_subset {A : Type*} [DecidableEq A]
    (F : Finset A) (R : A → A → Prop) (D p : ℕ)
    (hsymm : Std.Symm R)
    (hlocal : ∀ a ∈ F, (F.filter (R a)).card ≤ D)
    (hp : 0 < p) (hlarge : (p-1)*(D+1) < F.card) :
    ∃ S : Finset A, S ⊆ F ∧ p ≤ S.card ∧
      ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬ R a b := by
  classical
  let Good (S : Finset A) : Prop :=
    ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬ R a b
  let pool : Finset (Finset A) := F.powerset.filter Good
  have hzero : (∅ : Finset A) ∈ pool := by simp [pool, Good]
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image pool Finset.card ⟨∅, hzero⟩
  have hsub : S ⊆ F := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
  have hgood : Good S := (Finset.mem_filter.mp hS).2
  by_cases hpS : p ≤ S.card
  · exact ⟨S, hsub, hpS, hgood⟩
  · have hsmall : S.card ≤ p-1 := by omega
    let closed (a : A) : Finset A := insert a (F.filter (R a))
    have hcover : F ⊆ S.biUnion closed := by
      intro x hx
      by_cases hxS : x ∈ S
      · exact Finset.mem_biUnion.mpr ⟨x, hxS, Finset.mem_insert_self _ _⟩
      · have hex : ∃ a ∈ S, R a x := by
          by_contra hn
          have hnot : ∀ a ∈ S, ¬ R a x := by
            intro a ha hax
            exact hn ⟨a, ha, hax⟩
          have hins : insert x S ∈ pool := by
            apply Finset.mem_filter.mpr
            refine ⟨Finset.mem_powerset.mpr (Finset.insert_subset hx hsub), ?_⟩
            intro a ha b hb hab
            have ha' := Finset.mem_insert.mp ha
            have hb' := Finset.mem_insert.mp hb
            rcases ha' with hax | haS
            · subst a
              rcases hb' with hbx | hbS
              · exact (hab hbx.symm).elim
              · intro hxb
                exact hnot b hbS (hsymm.symm _ _ hxb)
            · rcases hb' with hbx | hbS
              · subst b
                exact hnot a haS
              · exact hgood a haS b hbS hab
          have hle := hmax (insert x S) hins
          rw [Finset.card_insert_of_notMem hxS] at hle
          omega
        obtain ⟨a, ha, hax⟩ := hex
        exact Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_insert_of_mem
          (Finset.mem_filter.mpr ⟨hx, hax⟩)⟩
    have hcard : F.card ≤ S.card * (D+1) := by
      calc
        F.card ≤ (S.biUnion closed).card := Finset.card_le_card hcover
        _ ≤ S.card * (D+1) := by
          apply Finset.card_biUnion_le_card_mul
          intro a ha
          calc
            (closed a).card ≤ (F.filter (R a)).card + 1 := Finset.card_insert_le _ _
            _ ≤ D+1 := Nat.add_le_add_right (hlocal a (hsub ha)) 1
    have := Nat.mul_le_mul_right (D+1) hsmall
    omega

open Classical in
/-- A finite symmetric bounded-degree conflict graph has a conflict-free
set covering at least a `1/(D+1)` fraction of its vertices. -/
theorem exists_large_independent_subset {A : Type*} [DecidableEq A]
    (F : Finset A) (R : A → A → Prop) (D : ℕ)
    (hsymm : Std.Symm R)
    (hlocal : ∀ a ∈ F, (F.filter (R a)).card ≤ D) :
    ∃ S : Finset A, S ⊆ F ∧
      (∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬ R a b) ∧ F.card ≤ S.card * (D+1) := by
  classical
  let Good (S : Finset A) : Prop :=
    ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬ R a b
  let pool : Finset (Finset A) := F.powerset.filter Good
  have hzero : (∅ : Finset A) ∈ pool := by simp [pool, Good]
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image pool Finset.card ⟨∅, hzero⟩
  have hsub : S ⊆ F := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
  have hgood : Good S := (Finset.mem_filter.mp hS).2
  refine ⟨S, hsub, hgood, ?_⟩
  by_contra h
  have hlarge : ((S.card+1)-1)*(D+1) < F.card := by
    simpa using Nat.lt_of_not_ge h
  obtain ⟨T, hTsub, hTcard, hTgood⟩ := exists_independent_subset F R D (S.card+1)
    hsymm hlocal (by omega) hlarge
  have hTin : T ∈ pool := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hTsub, hTgood⟩
  have hle := hmax T hTin
  omega

end E571EdgeConflict
