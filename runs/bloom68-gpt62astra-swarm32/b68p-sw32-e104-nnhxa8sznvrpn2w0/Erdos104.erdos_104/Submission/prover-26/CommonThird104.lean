import Submission.ESRealization104
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-! # The common third coordinate of a generic actual collision

Slot `(i,t)` names endpoint `i` of record `t`, so the two genuine triples are
`(u (0,t), u (1,t), z)`.  The four-input `Generic` does not mention `z`.
A transcendental `z` algebraic over both record pairs yields independence from
*each* endpoint, and in each record any two of the three determine the third
algebraically. Alternatively, the two asymmetric algebraicities used for the
first collision relation suffice, without a further transcendence hypothesis.
All field assertions hold in arbitrary characteristic. The last section
obtains transcendence of an actual wire on the same cubic-density sampler.
-/

noncomputable section
namespace Erdos104.ESCapture

open IntermediateField

/-- The two genuine triples are algebraic circuits of size three over the stage field. -/
structure CommonThird (k : Type*) {K : Type*} [Field k] [Field K] [Algebra k K]
    (u : Slot → K) (z : K) : Prop where
  inputPair : ∀ t, AlgebraicIndependent k ![u (0,t), u (1,t)]
  pair : ∀ s, AlgebraicIndependent k ![u s, z]
  third : ∀ t, IsAlgebraic (adjoin k {u (0,t), u (1,t)}) z
  left : ∀ t, IsAlgebraic (adjoin k {u (1,t), z}) (u (0,t))
  right : ∀ t, IsAlgebraic (adjoin k {u (0,t), z}) (u (1,t))

namespace CommonThird
variable {k K : Type*} [Field k] [Field K] [Algebra k K]

private theorem cons_iff {n : ℕ} {a : K} {v : Fin n → K} :
    AlgebraicIndependent k (Matrix.vecCons a v) ↔
      AlgebraicIndependent k v ∧ Transcendental (adjoin k (Set.range v)) a := by
  let f (o : Option (Fin n)) := o.elim a v
  have h : f ∘ (finSuccEquiv n) = Matrix.vecCons a v := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [f]
  rw [← h, algebraicIndependent_equiv, AlgebraicIndependent.option_iff]
  exact and_congr_right fun _ => transcendental_adjoin_iff.symm

private theorem pair_iff {a b : K} :
    AlgebraicIndependent k ![a,b] ↔ Transcendental k b ∧ Transcendental k⟮b⟯ a := by
  rw [cons_iff, Matrix.range_cons_empty, algebraicIndependent_iff_transcendental]

private theorem triple_iff {a b c : K} : AlgebraicIndependent k ![a,b,c] ↔
    AlgebraicIndependent k ![b,c] ∧ Transcendental (adjoin k {b,c}) a := by
  rw [cons_iff, Matrix.range_cons_cons_empty]

private theorem mem_cl_iff {s : Set K} {a : K} :
    a ∈ (AlgebraicIndependent.matroid k K).closure s ↔ IsAlgebraic (adjoin k s) a := by
  rw [AlgebraicIndependent.matroid_closure_eq]
  change IsAlgebraic (Algebra.adjoin k s) a ↔ _
  exact isAlgebraic_adjoin_iff.symm

/-- Algebraic exchange with `IntermediateField.adjoin` on both sides, including the
nondegeneracy of the exchanged element over the original set. -/
theorem exchange {s : Set K} {a b : K} (h : IsAlgebraic (adjoin k (insert b s)) a)
    (ht : Transcendental (adjoin k s) a) :
    IsAlgebraic (adjoin k (insert a s)) b ∧ Transcendental (adjoin k s) b := by
  have hh := Matroid.closure_exchange (X := s) (e := a) (f := b) (M := AlgebraicIndependent.matroid k K)
    ⟨mem_cl_iff.mpr h, fun hx => ht (mem_cl_iff.mp hx)⟩
  exact ⟨mem_cl_iff.mp hh.1, fun hx => hh.2 (mem_cl_iff.mpr hx)⟩

private theorem trans_over_singleton {a z : K} {s : Set K} (hta : Transcendental (adjoin k s) a)
    (hz : IsAlgebraic (adjoin k s) z) : Transcendental k⟮z⟯ a := by
  intro ha
  apply hta <| mem_cl_iff.mp <| Matroid.closure_subset_closure_of_subset_closure ?_ (mem_cl_iff.mpr ha)
  exact Set.singleton_subset_iff.mpr (mem_cl_iff.mpr hz)

variable {u : Slot → K} {z : K}

/-- Independence of any three original input slots; available even before class extraction. -/
abbrev InputTriples (k : Type*) {K : Type*} [Field k] [Field K] [Algebra k K] (u : Slot → K) :=
  ∀ e : Fin 3 ↪ Slot, AlgebraicIndependent k (u ∘ e)

private theorem opposite (h3 : InputTriples k u) (s : Slot) :
    AlgebraicIndependent k ![u s, u (0,s.2.rev), u (1,s.2.rev)] := by
  let e : Fin 3 ↪ Slot := ⟨![s,(0,s.2.rev),(1,s.2.rev)], by
    rcases s with ⟨i,t⟩
    fin_cases i <;> fin_cases t <;> decide⟩
  have he : u ∘ e = ![u s, u (0,s.2.rev), u (1,s.2.rev)] := by
    funext j; fin_cases j <;> rfl
  exact he ▸ h3 e

private theorem inputPair_of_triples (h3 : InputTriples k u) (t : Fin 2) :
    AlgebraicIndependent k ![u (0,t),u (1,t)] := by
  simpa only [Fin.rev_rev] using (triple_iff.mp (opposite h3 (0,t.rev))).1

/-- The two forward algebraicities alone permit a constant third. Transcendence is sufficient:
if an endpoint belonged to `acl(k(z))`, it would belong to the closure of the *opposite*
record pair, contradicting independence of three original inputs. -/
theorem of_transcendental (h3 : InputTriples k u) (tz : Transcendental k z)
    (hz : ∀ t : Fin 2, IsAlgebraic (adjoin k {u (0,t), u (1,t)}) z) : CommonThird k u z := by
  have hp (s : Slot) : AlgebraicIndependent k ![u s,z] :=
    pair_iff.mpr ⟨tz, trans_over_singleton (triple_iff.mp (opposite h3 s)).2 (hz s.2.rev)⟩
  have ts (s : Slot) : Transcendental k⟮u s⟯ z := by
    have h := (hp s).transcendental_adjoin (s := {(0 : Fin 2)}) (i := 1) (by decide)
    have he : ![u s,z] '' {(0 : Fin 2)} = {u s} := Set.image_singleton
    rw [he] at h
    exact transcendental_adjoin_iff.mpr h
  refine ⟨inputPair_of_triples h3, hp, hz, fun t => ?_, fun t => ?_⟩
  · rw [Set.pair_comm]
    exact (exchange (hz t) (ts (1,t))).1
  · have h : IsAlgebraic (adjoin k {u (1,t),u (0,t)}) z := by
      rw [Set.pair_comm]; exact hz t
    rw [Set.pair_comm]
    exact (exchange h (ts (0,t))).1

/-- Exactly the first-pass asymmetric field wires (as in `CollisionRelation104`): no finite
sampling or extra pair-independence/transcendence of `z` is needed in this direction. -/
theorem of_asymmetric (h3 : InputTriples k u)
    (hz : IsAlgebraic (adjoin k {u (0,0),u (1,0)}) z)
    (hx' : IsAlgebraic (adjoin k {u (1,1),z}) (u (0,1))) : CommonThird k u z := by
  have h' : IsAlgebraic (adjoin k {z,u (1,1)}) (u (0,1)) := by rw [Set.pair_comm]; exact hx'
  obtain ⟨hz',tz'⟩ := exchange h' (pair_iff.mp (inputPair_of_triples h3 1)).2
  apply of_transcendental h3 (tz'.restrictScalars (algebraMap k k⟮u (1,1)⟯).injective)
  intro t; fin_cases t
  · exact hz
  · exact hz'

/-- In the presence of all original input-triple independences these two algebraicity
wires characterize the two complete circuits, not just four-variable dependence. -/
theorem iff_asymmetric (h3 : InputTriples k u) : CommonThird k u z ↔
    IsAlgebraic (adjoin k {u (0,0),u (1,0)}) z ∧
      IsAlgebraic (adjoin k {u (1,1),z}) (u (0,1)) :=
  ⟨fun h => ⟨h.third 0, h.left 1⟩, fun h => of_asymmetric h3 h.1 h.2⟩

/-- Which of the two forward-branch hypotheses is missing if `z` is not one of the four
sampled input slots? Precisely `Transcendental k z`; e.g. `z = 0` satisfies both
algebraicity hypotheses for every tuple. -/
theorem iff_transcendental (h3 : InputTriples k u)
    (hz : ∀ t : Fin 2, IsAlgebraic (adjoin k {u (0,t),u (1,t)}) z) :
    CommonThird k u z ↔ Transcendental k z :=
  ⟨fun h => (h.pair (0,0)).transcendental 1, fun h => of_transcendental h3 h hz⟩

/-- Over the common third the two inputs taken from *different* records remain independent.
Within the same record the reverse algebraicities of `CommonThird` give the opposite answer. -/
theorem mixed_over_third (h3 : InputTriples k u) (h : CommonThird k u z) (i j : Fin 2) :
    AlgebraicIndependent k⟮z⟯ ![u (i,0),u (j,1)] := by
  let e : Fin 3 ↪ Slot := ⟨![(i.rev,0),(i,0),(j,1)], by fin_cases i <;> fin_cases j <;> decide⟩
  have h3' : AlgebraicIndependent k ![u (i.rev,0),u (i,0),u (j,1)] := by
    have he : u ∘ e = ![u (i.rev,0),u (i,0),u (j,1)] := by funext a; fin_cases a <;> rfl
    exact he ▸ h3 e
  obtain ⟨hm,ht⟩ := triple_iff.mp h3'
  have hr : IsAlgebraic (adjoin k {u (i,0),z}) (u (i.rev,0)) := by
    fin_cases i
    · exact h.right 0
    · exact h.left 0
  have hn : Transcendental (adjoin k {u (i,0),u (j,1)}) z := by
    intro halg
    apply ht <| mem_cl_iff.mp <| Matroid.closure_subset_closure_of_subset_closure ?_ (mem_cl_iff.mpr hr)
    exact Set.insert_subset (Matroid.subset_closure _ _ (Set.subset_univ _ ) (Set.mem_insert ..))
      (Set.singleton_subset_iff.mpr (mem_cl_iff.mpr halg))
  have hv := triple_iff.mpr ⟨hm,hn⟩
  have hdis : Disjoint ({0} : Set (Fin 3)) {1,2} := Set.disjoint_singleton_left.mpr (by decide)
  have hi := hv.adjoin_of_disjoint hdis
  let g : Fin 2 → ({1,2} : Set (Fin 3)) := ![⟨1,by decide⟩,⟨2,by decide⟩]
  have he : (fun t : ({1,2} : Set (Fin 3)) => ![z,u (i,0),u (j,1)] t.val) ∘ g =
      ![u (i,0),u (j,1)] := by funext a; fin_cases a <;> rfl
  have hh := he ▸ hi.comp g (show Function.Injective g by decide)
  have hs : ![z,u (i,0),u (j,1)] '' {(0 : Fin 3)} = {z} := Set.image_singleton
  rw [hs] at hh
  exact algebraicIndependent_adjoin_iff.mpr hh

end CommonThird

namespace Sampler
open Filter Finset MvPolynomial

variable {I α : Type*} [Field α] {R : I → Type*} [∀ i, Fintype (R i)] {U : Ultrafilter I}
  {N : I → ℕ} (S : Sampler U N R)

open scoped Classical in
/-- A genuine wire with `O(N²)` multiplicity per value on the cubic sampler is transcendental
**over the stage germ field**, even for nonconstant stage coefficients, and even if the wire
has no a priori alphabet bound. No class or coordinate bounds, algebraic closedness, or
choice of a new ultrafilter is used. -/
theorem transcendental_wire (hg : Tendsto N U atTop) (f : Sigma R → α) {C : ℕ}
    (hf : ∀ᶠ i in U, ∀ a, (univ.filter fun r : R i => f ⟨i,r⟩ = a).card ≤ C * N i ^ 2) :
    letI := S.baseTop α; Transcendental (FieldAt U α) (S.wire f) := by
  classical
  let := S.baseTop α
  let v (w : Sigma R) (_ : Fin 1) := f w
  apply (independent_of_avoid Sigma.fst S.toStage v ?_).transcendental 0
  intro D p hd
  apply S.dense
  apply mem_coLarge_of_quadratic hg (D*C)
  filter_upwards [hf] with i hi
  let t := univ.image (fun r : R i => f ⟨i,r⟩)
  have hm (r : R i) (_ : r ∈ univ) (j : Fin 1) : v ⟨i,r⟩ j ∈ t := mem_image_of_mem _ (mem_univ _)
  have hcap (u : Fin 1 → α) : (univ.filter fun r : R i => v ⟨i,r⟩ = u).card ≤ C*N i^2 := by
    apply (card_le_card ?_).trans (hi (u 0))
    exact fun r hr => mem_filter.mpr ⟨mem_univ _, congrFun (mem_filter.mp hr).2 0⟩
  have hz := fiberZeros_le (d := 0) univ t (fun r : R i => v ⟨i,r⟩) hm hcap (p i)
  have hd' := Nat.mul_le_mul_right (C*N i^2) (hd i)
  rw [pow_zero, mul_one] at hz
  simpa [mass, mul_assoc] using hz.trans hd'

end Sampler

/-- Literal `Generic` interface for the same additional wire at both records. -/
theorem Generic.commonThird {k E K : Type*} [Field k] [Field E] [Field K] [Algebra k K] [Algebra E K]
    {u : Slot → K} {q : Fin 2 → MvPolynomial (Fin 2) E} {D : ℕ} (h : Generic k E K u q D)
    {z : K} (tz : Transcendental k z) (hz : ∀ t : Fin 2, IsAlgebraic (adjoin k {u (0,t),u (1,t)}) z) :
    CommonThird k u z := CommonThird.of_transcendental h.triple tz hz

end Erdos104.ESCapture
