import Submission.ApexSubdivision

/-!
# Finite weighted last-edge pruning

The counting statements here count path labels, not merely edges of the
last-edge graph.  The two charges are kept separate: a deleted penultimate
vertex is charged to prefixes, whereas a deleted final vertex is charged to
its bounded prefix fibres.  Prefixes may use vertices outside the core.
-/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Turan.PathCounting

open Finset

attribute [local instance] Classical.propDecidable

/-- Finite-fibre counting, with no division and no nonemptiness assumptions. -/
theorem card_le_mul_of_fibres {A B : Type*} [DecidableEq A] [DecidableEq B]
    (s : Finset A) (t : Finset B) (f : A → B) (M : ℕ)
    (hmap : ∀ a ∈ s, f a ∈ t)
    (hfib : ∀ b ∈ t, (s.filter (fun a => f a = b)).card ≤ M) :
    s.card ≤ t.card * M := by
  by_contra h
  obtain ⟨b, hb, hh⟩ :=
    Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmap (Nat.lt_of_not_ge h)
  exact (not_lt_of_ge (hfib b hb)) hh

/-- Every induced nonempty subgraph on the specified vertex set has a vertex
of degree at most `d`.  This formulation does not need local-finiteness instances. -/
def DegenerateOn {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (S : Finset V) : Prop :=
  ∀ T ⊆ S, T.Nonempty → ∃ v ∈ T, (T.filter (G.Adj v)).card ≤ d

/-- A finite degeneracy certificate can be oriented with outdegree at most `d`.
The relation is supported on actual edges with endpoints in `S`. -/
theorem exists_bounded_orientation {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (S : Finset V)
    (h : DegenerateOn G d S) :
    ∃ R : V → V → Prop,
      (∀ x y, R x y → x ∈ S ∧ y ∈ S ∧ G.Adj x y) ∧
      (∀ x ∈ S, ∀ y ∈ S, G.Adj x y →
        (R x y ∨ R y x) ∧ ¬(R x y ∧ R y x)) ∧
      (∀ x, (S.filter (R x)).card ≤ d) := by
  classical
  induction S using Finset.strongInductionOn
  rename_i S ih
  by_cases hS : S.Nonempty
  · obtain ⟨v, hv, hd⟩ := h S (Subset.refl _) hS
    have hsub : S.erase v ⊂ S := erase_ssubset hv
    have hdeg : DegenerateOn G d (S.erase v) := by
      intro T hT hne
      exact h T (hT.trans (erase_subset _ _)) hne
    obtain ⟨R, hR, hor, hout⟩ := ih (S.erase v) hsub hdeg
    let R' : V → V → Prop := fun x y =>
      (x = v ∧ y ∈ S.erase v ∧ G.Adj v y) ∨ R x y
    letI : DecidableRel R' := fun _ _ => Classical.propDecidable _
    have hRv : ∀ x, ¬ R v x ∧ ¬ R x v := by
      intro x
      exact ⟨fun hh => (notMem_erase _ _) (hR _ _ hh).1,
        fun hh => (notMem_erase _ _) (hR _ _ hh).2.1⟩
    refine ⟨R', ?_, ?_, ?_⟩
    · intro x y hh
      rcases hh with ⟨rfl, hy, hxy⟩ | hh
      · exact ⟨hv, mem_of_mem_erase hy, hxy⟩
      · exact ⟨mem_of_mem_erase (hR _ _ hh).1,
          mem_of_mem_erase (hR _ _ hh).2.1, (hR _ _ hh).2.2⟩
    · intro x hx y hy hxy
      by_cases hxv : x = v
      · subst x
        have hyv : y ≠ v := (G.ne_of_adj hxy).symm
        simp only [R', hRv y, or_false, false_or]
        simp [hyv, mem_erase, hy, hxy]
      · by_cases hyv : y = v
        · subst y
          have hxy' := hxy.symm
          simp only [R', hRv x, or_false, false_or]
          simp [hxv, mem_erase, hx, hxy']
        · simpa [R', hxv, hyv] using
            hor x (mem_erase.mpr ⟨hxv, hx⟩) y (mem_erase.mpr ⟨hyv, hy⟩) hxy
    · intro x
      by_cases hxv : x = v
      · subst x
        apply le_trans (Finset.card_le_card ?_) hd
        intro y hy
        rcases mem_filter.mp hy with ⟨hy, hh⟩
        rcases hh with ⟨_, _, hadj⟩ | hh
        · exact mem_filter.mpr ⟨hy, hadj⟩
        · exact False.elim ((hRv y).1 hh)
      · have heq : S.filter (R' x) = (S.erase v).filter (R x) := by
          ext y
          simp only [mem_filter, mem_erase, R', hxv, false_and, false_or]
          constructor
          · rintro ⟨hy, hxy⟩
            exact ⟨⟨ne_of_mem_erase (hR _ _ hxy).2.1, hy⟩, hxy⟩
          · rintro ⟨⟨_, hy⟩, hxy⟩
            exact ⟨hy, hxy⟩
        rw [heq]
        exact hout x
  · refine ⟨fun _ _ => False, by simp, ?_, ?_⟩
    · simp [not_nonempty_iff_eq_empty.mp hS]
    · simp

/-- The exact two-sided weighted pruning certificate.  `P` consists of distinct
path labels; `(prefix,last)` determines a label.  Every prefix has a specified
penultimate vertex, and at most `M` prefixes end at any one vertex.

There is deliberately **no** bound on the number of penultimate vertices and
no condition on the vertices used inside a prefix. -/
theorem weighted_last_edge_bound
    {V A Q : Type*} [DecidableEq V] [DecidableEq A] [DecidableEq Q]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (P : Finset A) (T : Finset Q) (Y : Finset V)
    (pre : A → Q) (last : A → V) (tip : Q → V) (d M : ℕ)
    (hdeg : DegenerateOn G d S)
    (hpre : ∀ p ∈ P, pre p ∈ T)
    (hlast : ∀ p ∈ P, last p ∈ Y)
    (hend : ∀ p ∈ P, tip (pre p) ∈ S ∧ last p ∈ S ∧ G.Adj (tip (pre p)) (last p))
    (hinj : Set.InjOn (fun p => (pre p, last p)) (P : Set A))
    (hfib : ∀ z, (T.filter (fun q => tip q = z)).card ≤ M) :
    P.card ≤ d * (T.card + Y.card * M) := by
  classical
  obtain ⟨R, hR, hor, hout⟩ := exists_bounded_orientation G d S hdeg
  let L := P.filter (fun p => R (tip (pre p)) (last p))
  let F := P.filter (fun p => ¬ R (tip (pre p)) (last p))
  have hL : L.card ≤ T.card * d := by
    apply card_le_mul_of_fibres L T pre d
    · intro p hp
      exact hpre p (mem_filter.mp hp).1
    · intro q hq
      apply le_trans (Finset.card_le_card_of_injOn last ?_ ?_) (hout (tip q))
      · intro p hp
        rcases mem_filter.mp hp with ⟨hp, hpq⟩
        rcases mem_filter.mp hp with ⟨hp, hdir⟩
        exact mem_filter.mpr ⟨(hend p hp).2.1, hpq ▸ hdir⟩
      · intro p hp p' hp' heq
        exact hinj (mem_filter.mp (mem_filter.mp hp).1).1
          (mem_filter.mp (mem_filter.mp hp').1).1
          (Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hp').2.symm) heq)
  have hF : F.card ≤ Y.card * (d * M) := by
    apply card_le_mul_of_fibres F Y last (d * M)
    · intro p hp
      exact hlast p (mem_filter.mp hp).1
    · intro y hy
      let Fy := F.filter (fun p => last p = y)
      have hmap : ∀ p ∈ Fy, tip (pre p) ∈ S.filter (R y) := by
        intro p hp
        rcases mem_filter.mp hp with ⟨hp, hpy⟩
        rcases mem_filter.mp hp with ⟨hp, hnot⟩
        have he := hend p hp
        have hh := (hor _ he.1 _ he.2.1 he.2.2).1.resolve_left hnot
        exact mem_filter.mpr ⟨he.1, hpy ▸ hh⟩
      have hb : Fy.card ≤ (S.filter (R y)).card * M := by
        apply card_le_mul_of_fibres Fy (S.filter (R y)) (fun p => tip (pre p)) M hmap
        intro z hz
        apply le_trans (Finset.card_le_card_of_injOn pre ?_ ?_) (hfib z)
        · intro p hp
          rcases mem_filter.mp hp with ⟨hp, hpz⟩
          exact mem_filter.mpr ⟨hpre p (mem_filter.mp (mem_filter.mp hp).1).1, hpz⟩
        · intro p hp p' hp' heq
          have hp₀ := (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
          have hp'₀ := (mem_filter.mp (mem_filter.mp (mem_filter.mp hp').1).1).1
          have hp₁ := (mem_filter.mp (mem_filter.mp hp).1).2
          have hp'₁ := (mem_filter.mp (mem_filter.mp hp').1).2
          exact hinj hp₀ hp'₀ (Prod.ext heq (hp₁.trans hp'₁.symm))
      exact hb.trans (Nat.mul_le_mul_right M (hout y))
  have hsum : L.card + F.card = P.card :=
    Finset.card_filter_add_card_filter_not _
  calc
    P.card = L.card + F.card := hsum.symm
    _ ≤ T.card * d + Y.card * (d * M) := Nat.add_le_add hL hF
    _ = d * (T.card + Y.card * M) := by ring

/-- The contrapositive of weighted pruning produces a genuine nonempty induced
minimum-degree core, not a core in an auxiliary endpoint graph. -/
theorem exists_min_degree_core_of_weighted_mass
    {V A Q : Type*} [DecidableEq V] [DecidableEq A] [DecidableEq Q]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (P : Finset A) (T : Finset Q) (Y : Finset V)
    (pre : A → Q) (last : A → V) (tip : Q → V) (d M : ℕ)
    (hpre : ∀ p ∈ P, pre p ∈ T)
    (hlast : ∀ p ∈ P, last p ∈ Y)
    (hend : ∀ p ∈ P, tip (pre p) ∈ S ∧ last p ∈ S ∧ G.Adj (tip (pre p)) (last p))
    (hinj : Set.InjOn (fun p => (pre p, last p)) (P : Set A))
    (hfib : ∀ z, (T.filter (fun q => tip q = z)).card ≤ M)
    (hmass : d * (T.card + Y.card * M) < P.card) :
    ∃ C ⊆ S, C.Nonempty ∧ ∀ v ∈ C, d < (C.filter (G.Adj v)).card := by
  classical
  by_contra h
  have hd : DegenerateOn G d S := by
    intro C hCS hC
    by_contra hh
    push_neg at hh
    exact h ⟨C, hCS, hC, hh⟩
  exact (not_lt_of_ge (weighted_last_edge_bound G S P T Y pre last tip d M hd
    hpre hlast hend hinj hfib)) hmass

end Turan.PathCounting
