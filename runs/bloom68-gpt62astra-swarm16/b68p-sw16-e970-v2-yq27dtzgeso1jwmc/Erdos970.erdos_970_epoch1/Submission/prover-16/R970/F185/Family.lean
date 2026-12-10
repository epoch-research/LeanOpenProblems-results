import Submission.R970.F185.Local

/-! # Disjoint finite box unions; clean/dirty extraction -/

namespace Erdos970.F185.Family

open Finset
open scoped BigOperators

variable {ι : Type*} {P G : ι → Type*} (b : (i : ι) → Box (P i) (G i))

/-- Actual natural parents, no repetitions. -/
def parents (I : Finset ι) : Finset ℕ := I.biUnion fun i => (b i).parents

theorem mem_parents {I : Finset ι} {d : ℕ} : d ∈ parents b I ↔
    ∃ i ∈ I, ∃ p ∈ (b i).ps, ∃ g ∈ (b i).gs, (b i).parent p g = d := by
  simp only [parents, mem_biUnion, Box.mem_parents]

/-- Across boxes, disjointness is required of the *product images*, not just
of labels, coordinate tuples or tags. -/
abbrev Apart (I : Finset ι) : Prop := (I : Set ι).PairwiseDisjoint (fun i => (b i).parents)

/-- A unique parent-to-box decoder suffices for cross-box disjointness. -/
theorem apart_of_owner {I : Finset ι} (owner : ℕ → ι)
    (recover : ∀ i ∈ I, ∀ p ∈ (b i).ps, ∀ g ∈ (b i).gs, owner ((b i).parent p g) = i) :
    Apart b I := by
  intro i hi j hj hij
  apply disjoint_left.mpr
  intro d hdi hdj
  obtain ⟨p,hp,g,hg,ei⟩ := (b i).mem_parents.mp hdi
  obtain ⟨q,hq,h,hh,ej⟩ := (b j).mem_parents.mp hdj
  exact hij ((recover i hi p hp g hg).symm.trans ((congrArg owner (ei.trans ej.symm)).trans
    (recover j hj q hq h hh)))

def taggedLeaves (I : Finset ι) : Finset (Σ i, P i × G i) := I.sigma fun i => (b i).leaves

def productOf (z : Σ i, P i × G i) : ℕ := (b z.1).value z.2

/-- Exact overlap criterion, including distinct leaves *within* one box
and distinct boxes that might otherwise describe the same natural parent. -/
theorem tagged_injOn_iff (I : Finset ι) :
    Set.InjOn (productOf b) ↑(taggedLeaves b I) ↔
      Apart b I ∧ ∀ i ∈ I, (b i).LeafInjective := by
  constructor
  · intro H
    constructor
    · intro i hi j hj hij
      apply disjoint_left.mpr
      intro d hdi hdj
      obtain ⟨x,hx,ex⟩ := mem_image.mp hdi
      obtain ⟨y,hy,ey⟩ := mem_image.mp hdj
      have eqTag : (⟨i,x⟩ : Σ i, P i × G i) = ⟨j,y⟩ := H
        (mem_sigma.mpr ⟨hi,hx⟩) (mem_sigma.mpr ⟨hj,hy⟩) (ex.trans ey.symm)
      exact hij (congrArg Sigma.fst eqTag)
    · intro i hi x hx y hy hxy
      exact sigma_mk_injective (i := i) (β := fun j => P j × G j) (H
        (mem_sigma.mpr ⟨hi,hx⟩) (mem_sigma.mpr ⟨hi,hy⟩) hxy)
  · rintro ⟨apart,within⟩ ⟨i,x⟩ hi ⟨j,y⟩ hj eqProd
    obtain ⟨hi,hx⟩ := mem_sigma.mp hi
    obtain ⟨hj,hy⟩ := mem_sigma.mp hj
    change (b i).value x = (b j).value y at eqProd
    have hi' : (b i).value x ∈ (b i).parents := mem_image.mpr ⟨x,hx,rfl⟩
    have hj' : (b i).value x ∈ (b j).parents := mem_image.mpr ⟨y,hy,eqProd.symm⟩
    have eij : i = j := by
      by_contra ne
      exact disjoint_left.mp (apart hi hj ne) hi' hj'
    subst j
    exact congrArg (Sigma.mk i) (within i hi hx hy eqProd)

theorem sum_parents {M : Type*} [AddCommMonoid M] {I : Finset ι} (h : Apart b I) (f : ℕ → M) :
    ∑ d ∈ parents b I, f d = ∑ i ∈ I, ∑ d ∈ (b i).parents, f d := sum_biUnion h

theorem mass_parents {I : Finset ι} (h : Apart b I) :
    mass (parents b I) = ∑ i ∈ I, mass (b i).parents := sum_parents b h _

theorem mass_marked_parents {I : Finset ι} (h : Apart b I) (N : ℕ → ℝ) (v : ℝ) :
    mass (marked (parents b I) N v) = ∑ i ∈ I, mass (marked (b i).parents N v) := by
  have eqSet : marked (parents b I) N v = I.biUnion (fun i => marked (b i).parents N v) := by
    ext d
    simp only [parents, mem_marked, mem_biUnion]
    constructor
    · rintro ⟨⟨i,hi,hd⟩,hv⟩
      exact ⟨i,hi,hd,hv⟩
    · rintro ⟨i,hi,hd,hv⟩
      exact ⟨⟨i,hi,hd⟩,hv⟩
  rw [eqSet]
  exact sum_biUnion (h.mono_on fun i _ => marked_sub (b i).parents N v)

/-- The exact reciprocal cost of deleting whole dirty boxes. -/
theorem dirty_add_clean [DecidableEq ι] {I J : Finset ι} (h : Apart b I) (hJ : J ⊆ I) :
    mass (parents b (I \ J)) + mass (parents b J) = mass (parents b I) := by
  rw [mass_parents b (h.subset (show ↑(I \ J) ⊆ (I : Set ι) from sdiff_subset)),
      mass_parents b (h.subset (show (J : Set ι) ⊆ I from hJ)), mass_parents b h]
  exact sum_sdiff hJ

/-- Inputs only on the retained indices. The dyadic scale can vary by box. -/
structure Clean (J : Finset ι) (K : Rates) (U : ℝ) (N : ℕ → ℝ) where
  X : ι → ℝ
  win : ∀ i ∈ J, (b i).Dyadic (X i)
  inj : ∀ i ∈ J, (b i).LeafInjective
  cols : ∀ i ∈ J, (b i).Cert K U N

variable {b} {I J : Finset ι} {K : Rates} {U δ : ℝ} {N : ℕ → ℝ}

theorem Clean.marked_mass (D : Clean b J K U N) (hU : 0 < U) (apart : Apart b J)
    (cap : ∀ i ∈ J, (b i).Capped K U N) :
    K.share * mass (parents b J) ≤ mass (marked (parents b J) N (K.level * U)) := by
  rw [mass_parents b apart, mul_sum, mass_marked_parents b apart]
  exact sum_le_sum fun i hi => (b i).local_mass (D.inj i hi) (D.cols i hi) (cap i hi) hU (D.win i hi)

/-- Without real pointwise caps, the sum counts physical marks WITH multiplicity. -/
theorem Clean.weighted_mass (D : Clean b J K U N) (hU : 0 ≤ U) (apart : Apart b J) :
    ((K.gain * U) / 2) * mass (parents b J) ≤ ∑ d ∈ parents b J, N d / d := by
  rw [mass_parents b apart, mul_sum, sum_parents b apart]
  exact sum_le_sum fun i hi => (b i).local_weighted (D.inj i hi) (D.cols i hi) hU (D.win i hi)

/-- Clean/dirty comparison on the *one concrete filter* of the clean natural parents. -/
theorem Clean.mass_after_dirty [DecidableEq ι] (D : Clean b J K U N) (hU : 0 < U)
    (apart : Apart b I) (hJ : J ⊆ I) (cap : ∀ i ∈ J, (b i).Capped K U N)
    (dirty : mass (parents b (I \ J)) ≤ δ * mass (parents b I)) :
    K.share * ((1 - δ) * mass (parents b I)) ≤ mass (marked (parents b J) N (K.level * U)) := by
  apply le_trans _ (D.marked_mass hU (apart.subset (show (J : Set ι) ⊆ I from hJ)) cap)
  apply mul_le_mul_of_nonneg_left _ K.share_pos.le
  linarith only [dirty, dirty_add_clean b apart hJ]

/-- Finset for downstream first-stop consumers. `Pass` can package arbitrary
pointwise information (passing prefix, roughness, range, etc.) on the clean
leaves. No analytic/first-stop assertions about `Pass` are assumed globally. -/
theorem Clean.extract [DecidableEq ι] (D : Clean b J K U N) (hU : 0 < U)
    (apart : Apart b I) (hJ : J ⊆ I) (cap : ∀ i ∈ J, (b i).Capped K U N)
    (dirty : mass (parents b (I \ J)) ≤ δ * mass (parents b I))
    (Pass : ℕ → Prop) (pass : ∀ i ∈ J, ∀ p ∈ (b i).ps, ∀ g ∈ (b i).gs, Pass ((b i).parent p g)) :
    ∃ good : Finset ℕ, good ⊆ parents b J ∧
      (∀ d ∈ good, Pass d ∧ K.level * U ≤ N d) ∧
      K.share * ((1-δ) * mass (parents b I)) ≤ mass good := by
  refine ⟨marked (parents b J) N (K.level * U), marked_sub .., ?_,
    D.mass_after_dirty hU apart hJ cap dirty⟩
  intro d hd
  obtain ⟨hd,hv⟩ := mem_marked.mp hd
  obtain ⟨i,hi,p,hp,g,hg,rfl⟩ := (mem_parents b).mp hd
  exact ⟨pass i hi p hp g hg, hv⟩

end Erdos970.F185.Family
