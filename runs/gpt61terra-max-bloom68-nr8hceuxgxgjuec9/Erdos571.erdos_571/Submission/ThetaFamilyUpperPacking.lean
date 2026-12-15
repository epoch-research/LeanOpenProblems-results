import Submission.ThetaFamilyPacking

/-!
# A reusable path-packing upper lemma for every length

For a theta-free host, a family of injective paths with fixed endpoints
cannot have `p` disjoint interiors.  The generic transversal lemma bounds
the number of paths whenever the number using any one vertex is bounded.
This isolates a combinatorial component of theta upper-bound arguments; it
does **not** prove the required multiplicity bound or the general
Faudree–Simonovits theorem.
-/

open Finset SimpleGraph
open scoped Classical

namespace E571ThetaFamily

/-- Position `i+1` is one of the `k-1` internal positions of a `k`-edge path. -/
def innerPosition (k : ℕ) (hk : 2 ≤ k) (i : Fin (k-1)) : Fin (k+1) :=
  ⟨i.val+1, by have := i.isLt; omega⟩

/-- Every non-endpoint position has exactly this form. -/
theorem exists_innerPosition (k : ℕ) (hk : 2 ≤ k) (u : Fin (k+1))
    (h0 : u.val ≠ 0) (hk' : u.val ≠ k) :
    ∃ i : Fin (k-1), innerPosition k hk i = u := by
  let i : Fin (k-1) := ⟨u.val-1, by have := u.isLt; omega⟩
  refine ⟨i, Fin.ext ?_⟩
  change u.val-1+1 = u.val
  omega

/-- The set of internal vertices of a labelled path. -/
noncomputable def internalImage {V : Type*} [DecidableEq V] (k : ℕ) (hk : 2 ≤ k)
    (f : Fin (k+1) → V) : Finset V :=
  Finset.univ.image fun i : Fin (k-1) => f (innerPosition k hk i)

theorem internalImage_card_le {V : Type*} [DecidableEq V] (k : ℕ) (hk : 2 ≤ k)
    (f : Fin (k+1) → V) : (internalImage k hk f).card ≤ k-1 := by
  exact Finset.card_image_le.trans (by simp)

theorem internalImage_nonempty {V : Type*} [DecidableEq V] (k : ℕ) (hk : 2 ≤ k)
    (f : Fin (k+1) → V) : (internalImage k hk f).Nonempty := by
  refine ⟨f (innerPosition k hk ⟨0, by omega⟩), ?_⟩
  exact Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩

theorem mem_internalImage_of_nonendpoint {V : Type*} [DecidableEq V]
    (k : ℕ) (hk : 2 ≤ k) (f : Fin (k+1) → V) (u : Fin (k+1))
    (h0 : u.val ≠ 0) (hk' : u.val ≠ k) : f u ∈ internalImage k hk f := by
  obtain ⟨i, hi⟩ := exists_innerPosition k hk u h0 hk'
  exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, congrArg f hi⟩

/-- A non-induced path embedding with the two prescribed ordered endpoints. -/
def RootedPathData {V : Type*} (G : SimpleGraph V) (k : ℕ) (hk : 2 ≤ k)
    (x y : V) (f : Fin (k+1) → V) : Prop :=
  Function.Injective f ∧ f ⟨0, by omega⟩ = x ∧ f ⟨k, by omega⟩ = y ∧
    ∀ u v, (SimpleGraph.pathGraph (k+1)).Adj u v → G.Adj (f u) (f v)

/-- A `p`-packing of rooted paths yields an actual copy of `θ_{k,p}`. -/
theorem theta_contained_of_path_packing {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) (hk : 2 ≤ k) (p : ℕ) (hp : 0 < p)
    (x y : V) (M : Finset (Fin (k+1) → V))
    (hdata : ∀ f ∈ M, RootedPathData G k hk x y f)
    (hdisj : ∀ f ∈ M, ∀ g ∈ M, f ≠ g →
      Disjoint (internalImage k hk f) (internalImage k hk g))
    (hcard : p ≤ M.card) : (theta k hk p).IsContained G := by
  classical
  obtain ⟨T, hTM, hTcard⟩ := Finset.exists_subset_card_eq hcard
  let e : Fin p ≃ ↥T := (Finset.equivFinOfCardEq hTcard).symm
  let pick : Fin p → (Fin (k+1) → V) := fun i => (e i).val
  have hinj : Function.Injective pick := by
    intro i j hij
    apply e.injective
    exact Subtype.ext hij
  have hm (i : Fin p) : pick i ∈ M := hTM (e i).property
  have hd (i : Fin p) : RootedPathData G k hk x y (pick i) := hdata _ (hm i)
  have hends (i j : Fin p) (u : Fin (k+1)) (hu : u.val = 0 ∨ u.val = k) :
      pick i u = pick j u := by
    rcases hu with hu | hu
    · have hu' : u = ⟨0, by omega⟩ := Fin.ext hu
      rw [hu', (hd i).2.1, (hd j).2.1]
    · have hu' : u = ⟨k, by omega⟩ := Fin.ext hu
      rw [hu', (hd i).2.2.1, (hd j).2.2.1]
  apply theta_contained_of_disjointPaths G k hk p hp
  refine ⟨pick, ?_, hends, ?_⟩
  · intro i u v huv
    exact (hd i).2.2.2 u v huv
  · intro i j u v huv
    by_cases hij : i = j
    · subst j
      exact ⟨(hd i).1 huv, Or.inr rfl⟩
    · by_cases hu : u.val = 0 ∨ u.val = k
      · have heq : u = v := (hd j).1 ((hends i j u hu).symm.trans huv)
        exact ⟨heq, Or.inl hu⟩
      · by_cases hv : v.val = 0 ∨ v.val = k
        · have heq : u = v := (hd i).1 (huv.trans (hends j i v hv))
          exact ⟨heq, Or.inl (by simpa only [heq] using hv)⟩
        · have hu0 : u.val ≠ 0 := fun h => hu (Or.inl h)
          have huk : u.val ≠ k := fun h => hu (Or.inr h)
          have hv0 : v.val ≠ 0 := fun h => hv (Or.inl h)
          have hvk : v.val ≠ k := fun h => hv (Or.inr h)
          have hpair := hdisj (pick i) (hm i) (pick j) (hm j) (fun h => hij (hinj h))
          have hi : pick i u ∈ internalImage k hk (pick i) :=
            mem_internalImage_of_nonendpoint k hk (pick i) u hu0 huk
          have hj : pick i u ∈ internalImage k hk (pick j) := by
            rw [huv]
            exact mem_internalImage_of_nonendpoint k hk (pick j) v hv0 hvk
          exact False.elim ((Finset.disjoint_left.mp hpair) hi hj)

/-- The reusable upper lemma: with a uniform bound `B` on the number of
rooted paths using any specified internal vertex, a theta-free graph has
at most `(p-1)(k-1)B` paths in the family. -/
theorem theta_free_rooted_paths_le_of_fiber_bound {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) (hk : 2 ≤ k) (p : ℕ) (hp : 0 < p)
    (hfree : (theta k hk p).Free G) (x y : V) (F : Finset (Fin (k+1) → V))
    (hdata : ∀ f ∈ F, RootedPathData G k hk x y f) (B : ℕ)
    (hfiber : ∀ v, (F.filter fun f => v ∈ internalImage k hk f).card ≤ B) :
    F.card ≤ (p-1)*(k-1)*B := by
  classical
  apply E571ThetaFamilyPacking.card_le_of_no_large_packing
    F (internalImage k hk) p (k-1) B hp
  · intro f _; exact internalImage_card_le k hk f
  · intro f _; exact internalImage_nonempty k hk f
  · exact hfiber
  · intro M hM hdisj
    by_contra h
    have hc : p ≤ M.card := by omega
    exact hfree (theta_contained_of_path_packing G k hk p hp x y M
      (fun f hf => hdata f (hM hf)) hdisj hc)

/-- A per-position version, often more convenient for counting subpaths. -/
theorem theta_free_rooted_paths_le_of_position_bound {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) (hk : 2 ≤ k) (p : ℕ) (hp : 0 < p)
    (hfree : (theta k hk p).Free G) (x y : V) (F : Finset (Fin (k+1) → V))
    (hdata : ∀ f ∈ F, RootedPathData G k hk x y f) (B : ℕ)
    (hposition : ∀ (v : V) (i : Fin (k-1)),
      (F.filter fun f => f (innerPosition k hk i) = v).card ≤ B) :
    F.card ≤ (p-1)*(k-1)*((k-1)*B) := by
  apply theta_free_rooted_paths_le_of_fiber_bound G k hk p hp hfree x y F hdata ((k-1)*B)
  intro v
  let choices (i : Fin (k-1)) : Finset (Fin (k+1) → V) :=
    F.filter fun f => f (innerPosition k hk i) = v
  have hsub : (F.filter fun f => v ∈ internalImage k hk f) ⊆ univ.biUnion choices := by
    intro f hf
    obtain ⟨hfF, hmem⟩ := Finset.mem_filter.mp hf
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hfF, hi⟩⟩
  calc
    _ ≤ (univ.biUnion choices).card := Finset.card_le_card hsub
    _ ≤ (univ : Finset (Fin (k-1))).card * B :=
      Finset.card_biUnion_le_card_mul univ choices B (fun i _ => hposition v i)
    _ = (k-1)*B := by simp

end E571ThetaFamily
