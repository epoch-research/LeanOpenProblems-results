import Submission.PacketGerm104
import Submission.DenseSampling104

/-!
# A dense polynomial relation on true collisions

The point slots are `(x,x')`, the query slots are `(y,y')`, and they are appended in
that order. The left and right bivariate sections are substitutions into **the same**
four-variable polynomial; in particular their evaluations agree even at crossed pairs
which are not hits. The variables are not labels of witnesses: the finite sets keep the
original witness type and its multiplicities under both projections.
-/

namespace Erdos104.CollisionRelation

open Filter MvPolynomial PacketGerm

noncomputable section

abbrev Plane (A : Type*) := Fin 2 → A
abbrev Poly (A : Type*) [CommSemiring A] := MvPolynomial (Fin 2) A
abbrev Quad (A : Type*) [CommSemiring A] := MvPolynomial (Fin 4) A

section Sections

variable {k L : Type*} [CommSemiring k] [CommSemiring L] [Algebra k L]

/-- Fix the query and leave the two point slots free. -/
def left (R : Quad k) (q : Plane k) : Poly k :=
  bind₁ (Fin.append X (C ∘ q)) R

/-- Fix the point and leave the two query slots free. -/
def right (R : Quad k) (p : Plane k) : Poly k :=
  bind₁ (Fin.append (C ∘ p) X) R

theorem aeval_left (R : Quad k) (p : Plane L) (q : Plane k) :
    aeval p (left R q) = aeval (Fin.append p (algebraMap k L ∘ q)) R := by
  rw [left, aeval_bind₁]
  apply congrArg (fun v : Fin 4 → L => aeval v R)
  funext i
  refine Fin.addCases (m := 2) (n := 2) ?_ ?_ i <;> intro j <;>
    simp only [Fin.append_left, Fin.append_right, Function.comp_apply, aeval_X, aeval_C]

theorem aeval_right (R : Quad k) (p : Plane k) (q : Plane L) :
    aeval q (right R p) = aeval (Fin.append (algebraMap k L ∘ p) q) R := by
  rw [right, aeval_bind₁]
  apply congrArg (fun v : Fin 4 → L => aeval v R)
  funext i
  refine Fin.addCases (m := 2) (n := 2) ?_ ?_ i <;> intro j <;>
    simp only [Fin.append_left, Fin.append_right, Function.comp_apply, aeval_X, aeval_C]

theorem eval_left (R : Quad k) (p q : Plane k) :
    eval p (left R q) = eval (Fin.append p q) R := by
  simpa only [Algebra.algebraMap_self, RingHom.id_apply, Function.comp_def,
    aeval_eq_eval] using aeval_left R p q

theorem eval_right (R : Quad k) (p q : Plane k) :
    eval q (right R p) = eval (Fin.append p q) R := by
  simpa only [Algebra.algebraMap_self, RingHom.id_apply, Function.comp_def,
    aeval_eq_eval] using aeval_right R p q

/-- Global cross-evaluation: no hit-membership hypothesis on either argument. -/
theorem cross_eval (R : Quad k) (p q : Plane k) :
    eval p (left R q) = eval q (right R p) := (eval_left R p q).trans (eval_right R p q).symm

/-- Substitution of constants or degree-one variables cannot increase total degree. -/
theorem totalDegree_bind₁_le {σ τ : Type*} (P : MvPolynomial σ k)
    (f : σ → MvPolynomial τ k) (hf : ∀ i, (f i).totalDegree ≤ 1) :
    (bind₁ f P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum, map_sum]
  apply totalDegree_finsetSum_le
  intro d hd
  rw [bind₁_monomial]
  apply (totalDegree_mul ..).trans
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd ..).trans <| le_trans ?_ (le_totalDegree hd)
  apply Finset.sum_le_sum
  intro i _
  exact (totalDegree_pow ..).trans (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (d i) (hf i))

theorem totalDegree_left_le [Nontrivial k] (R : Quad k) (q : Plane k) :
    (left R q).totalDegree ≤ R.totalDegree := by
  apply totalDegree_bind₁_le
  intro i
  refine Fin.addCases (m := 2) (n := 2) ?_ ?_ i <;> intro j <;>
    simp only [Fin.append_left, Fin.append_right, Function.comp_apply, totalDegree_X, totalDegree_C] <;> decide

theorem totalDegree_right_le [Nontrivial k] (R : Quad k) (p : Plane k) :
    (right R p).totalDegree ≤ R.totalDegree := by
  apply totalDegree_bind₁_le
  intro i
  refine Fin.addCases (m := 2) (n := 2) ?_ ?_ i <;> intro j <;>
    simp only [Fin.append_left, Fin.append_right, Function.comp_apply, totalDegree_X, totalDegree_C] <;> decide

end Sections

/-- Germ tuple of actual coordinates. Coordinates can depend on the entire witness. -/
abbrev coords {J ι A : Type*} (V : Ultrafilter J) (a : J → ι → A) : ι → K V A :=
  fun t => ((fun j => a j t) : K V A)

theorem coords_append {J A : Type*} {m n : ℕ} (V : Ultrafilter J)
    (a : J → Fin m → A) (b : J → Fin n → A) :
    coords V (fun j => Fin.append (a j) (b j)) = Fin.append (coords V a) (coords V b) := by
  funext i
  refine Fin.addCases (m := m) (n := n) ?_ ?_ i <;> intro j <;> simp [coords]

section Germs

variable {I J A : Type*} [Field A] {U : Ultrafilter I} {V : Ultrafilter J}

/-- For a test in the coefficient field we can represent its coordinates on `I` alone. -/
private theorem exists_coords {ι B : Type*} (v : ι → K U B) :
    ∃ f : I → ι → B, coords U f = v :=
  ⟨fun i t => Quotient.out (v t) i, funext fun t => Quotient.out_eq (v t)⟩

theorem coords_comp {ι : Type*} (π : J → I) (hπ : Tendsto π (V : Filter J) (U : Filter I))
    (b : I → ι → A) :
    letI := pullAlgebra (C := A) π hπ
    coords V (b ∘ π) = algebraMap (K U A) (K V A) ∘ coords U b := rfl

/-- One point of the coefficient field at which the nonzero joint polynomial is nonzero.
This is only a test point: no claim that it belongs to the data or the queries. -/
private theorem exists_test {k : Type*} [Field k] [Infinite k] {R : Quad k} (hR : R ≠ 0) :
    ∃ p q : Plane k, eval (Fin.append p q) R ≠ 0 := by
  by_contra! h
  apply hR
  apply MvPolynomial.funext
  intro v
  let p : Plane k := fun t => v (t.castAdd 2)
  let q : Plane k := fun t => v (Fin.natAdd 2 t)
  have hv : Fin.append p q = v := by
    funext i
    refine Fin.addCases (m := 2) (n := 2) ?_ ?_ i <;> intro j <;>
      simp only [Fin.append_left, Fin.append_right, p, q]
  simpa only [hv, map_zero] using h p q

/-- Transfer nonvanishing of a four-slot test to the actual representatives, permitting
independent choices of the two argument packets. -/
private theorem eventually_eval_ne {π : J → I} (hπ : Tendsto π (V : Filter J) (U : Filter I))
    (R : Quad (K U A)) (p q : J → Plane A) :
    letI := pullAlgebra (C := A) π hπ
    aeval (Fin.append (coords V p) (coords V q)) R ≠ 0 →
      ∀ᶠ j in V, eval (Fin.append (p j) (q j)) (polyRep R (π j)) ≠ 0 := by
  let := pullAlgebra (C := A) π hπ
  intro h
  rw [← coords_append] at h
  exact Ultrafilter.eventually_not.mpr ((aeval_eq_zero_iff π hπ R _).not.mp h)

/-- Pairwise independence here means independence of the *whole point pair* and,
separately, of the *whole query pair*. For a nonzero `R` it gives simultaneous actual
nonzero bivariate sections on a single `V`-event. No ring section of germs is needed. -/
theorem eventually_sections_ne [Infinite A] {π : J → I}
    (hπ : Tendsto π (V : Filter J) (U : Filter I)) {R : Quad (K U A)} (hR : R ≠ 0)
    (p q : J → Plane A) :
    letI := pullAlgebra (C := A) π hπ
    AlgebraicIndependent (K U A) (coords V p) → AlgebraicIndependent (K U A) (coords V q) →
      ∀ᶠ j in V, left (polyRep R (π j)) (q j) ≠ 0 ∧ right (polyRep R (π j)) (p j) ≠ 0 := by
  let := pullAlgebra (C := A) π hπ
  intro hp hq
  let : Infinite (K U A) := Infinite.of_injective (Germ.const (l := (U : Filter I)))
    (fun _ _ h => Germ.const_inj.mp h)
  obtain ⟨a, b, h⟩ := exists_test hR
  obtain ⟨a, rfl⟩ := exists_coords a
  obtain ⟨b, rfl⟩ := exists_coords b
  have hL : left R (coords U b) ≠ 0 := fun hz => h (by rw [← eval_left, hz, map_zero])
  have hR' : right R (coords U a) ≠ 0 := fun hz => h (by rw [← eval_right, hz, map_zero])
  have hx : aeval (coords V p) (left R (coords U b)) ≠ 0 := fun hz =>
    hL (hp.eq_zero_of_aeval_eq_zero _ hz)
  have hy : aeval (coords V q) (right R (coords U a)) ≠ 0 := fun hz =>
    hR' (hq.eq_zero_of_aeval_eq_zero _ hz)
  rw [aeval_left, ← coords_comp π hπ b] at hx
  rw [aeval_right, ← coords_comp π hπ a] at hy
  filter_upwards [eventually_eval_ne hπ R p (b ∘ π) hx, eventually_eval_ne hπ R (a ∘ π) q hy]
    with j hj hk
  exact ⟨fun hz => hk (by rw [← eval_left, hz, map_zero]),
    fun hz => hj (by rw [← eval_right, hz, map_zero])⟩

end Germs

/-- Explicit identification of the two copies of `Fin 2` in the four-slot tuple. -/
theorem append_comp_split {A : Type*} (p q : Plane A) :
    Fin.append p q ∘ (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4) = Sum.elim p q :=
  Fin.append_comp_sumElim

theorem append_vec2 {A : Type*} (x x' y y' : A) :
    Fin.append ![x, x'] ![y, y'] = ![x, x', y, y'] := by
  funext i
  fin_cases i <;> rfl

theorem coords_vec2 {J A : Type*} (V : Ultrafilter J) (x x' : J → A) :
    coords V (fun j => ![x j, x' j]) = ![(x : K V A), (x' : K V A)] := by
  funext i
  fin_cases i <;> rfl

/-- If `z` is algebraic over `k(x,y)` and `x'` is algebraic over `k(y',z)`, the four
slots cannot be independent. Neither an algebraic closure nor independence of any
triple is needed for this direction. -/
theorem not_independent_of_collision_algebraic {k L : Type*} [Field k] [Field L] [Algebra k L]
    {x x' y y' z : L} (hz : IsAlgebraic (IntermediateField.adjoin k {x, y}) z)
    (hx' : IsAlgebraic (IntermediateField.adjoin k {y', z}) x') :
    ¬ AlgebraicIndependent k ![x, x', y, y'] := by
  intro h
  have htr := h.transcendental_adjoin (s := ({0, 2, 3} : Set (Fin 4))) (i := (1 : Fin 4)) (by decide)
  have hh : IsAlgebraic (Algebra.adjoin k ({x, y, y'} : Set L)) x' := by
    apply (IntermediateField.isAlgebraic_adjoin_iff.mp hx').adjoin_of_forall_isAlgebraic
    intro t ht
    rcases Set.mem_insert_iff.mp ht.1 with rfl | ht'
    · exact (ht.2 (by simp)).elim
    obtain rfl := Set.mem_singleton_iff.mp ht'
    apply (IntermediateField.isAlgebraic_adjoin_iff.mp hz).tower_top_of_subalgebra_le
    apply Algebra.adjoin_mono
    intro a ha
    rcases Set.mem_insert_iff.mp ha with rfl | hy <;> simp_all
  have hset : (![x, x', y, y'] : Fin 4 → L) '' ({0, 2, 3} : Set (Fin 4)) = {x, y, y'} := by
    rw [Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton]
    rfl
  apply htr
  rw [hset]
  exact hh

section Actual

variable {I W A : Type*} [Field A]

/-- The local conditions on one actual collision, not on every element of a product grid. -/
structure GoodAt (T : Quad A) (p q : Plane A) : Prop where
  eval_zero : eval (Fin.append p q) T = 0
  left_ne_zero : left T q ≠ 0
  right_ne_zero : right T p ≠ 0

/-- Filter an original finite witness set; do not pass to an image by the coordinates. -/
def goodHits {U : Ultrafilter I} (w : I → Finset W) (p q : I × W → Plane A)
    (R : Quad (K U A)) (i : I) : Finset W :=
  DenseSampling.fiber w {j | GoodAt (polyRep R j.1) (p j) (q j)} i

theorem mem_goodHits {U : Ultrafilter I} {w : I → Finset W} {p q : I × W → Plane A}
    {R : Quad (K U A)} {i : I} {a : W} : a ∈ goodHits w p q R i ↔
      a ∈ w i ∧ GoodAt (polyRep R i) (p (i,a)) (q (i,a)) := by
  classical exact Finset.mem_filter

/-- Realization obtained *before* factor selection. Besides the original polynomial the
only choice stored is the one fixed multiplier for density; the polynomials and hits at
every index are determined from these data. -/
structure DenseSections (U : Ultrafilter I) (N : I → ℕ) (w : I → Finset W)
    (p q : I × W → Plane A) where
  R : Quad (K U A)
  ne_zero : R ≠ 0
  multiplier : ℕ
  large : ∀ᶠ i in U, N i ≤ multiplier * (goodHits w p q R i).card

namespace DenseSections

variable {U : Ultrafilter I} {N : I → ℕ} {w : I → Finset W} {p q : I × W → Plane A}
    (S : DenseSections U N w p q)

/-- The actual four-variable polynomial: the unmodified `PacketGerm.polyRep`. -/
abbrev Rn (i : I) : Quad A := polyRep S.R i

/-- Uniform bound, valid for all indices and all sections (including off the hits). -/
abbrev D : ℕ := S.R.totalDegree

abbrev hits (i : I) : Finset W := goodHits w p q S.R i

theorem hits_subset (i : I) : S.hits i ⊆ w i := fun _ h => (mem_goodHits.mp h).1

theorem good_of_mem {i : I} {a : W} (h : a ∈ S.hits i) :
    GoodAt (S.Rn i) (p (i,a)) (q (i,a)) := (mem_goodHits.mp h).2

theorem hit_zero {i : I} {a : W} (h : a ∈ S.hits i) :
    eval (p (i,a)) (left (S.Rn i) (q (i,a))) = 0 :=
  (eval_left ..).trans (S.good_of_mem h).eval_zero

theorem eventually_Rn_ne_zero : ∀ᶠ i in U, S.Rn i ≠ 0 := eventually_polyRep_ne_zero S.ne_zero

theorem Rn_degree_le (i : I) : (S.Rn i).totalDegree ≤ S.D := totalDegree_polyRep_le S.R i

theorem left_degree_le (i : I) (t : Plane A) : (left (S.Rn i) t).totalDegree ≤ S.D :=
  (totalDegree_left_le ..).trans (S.Rn_degree_le i)

theorem right_degree_le (i : I) (s : Plane A) : (right (S.Rn i) s).totalDegree ≤ S.D :=
  (totalDegree_right_le ..).trans (S.Rn_degree_le i)

/-- Cross-evaluation on the entire plane product, even at an index with no good hits. -/
theorem cross_eval (i : I) (s t : Plane A) : eval s (left (S.Rn i) t) = eval t (right (S.Rn i) s) :=
  CollisionRelation.cross_eval ..

end DenseSections

variable {U : Ultrafilter I} {V : Ultrafilter (I × W)} {N : I → ℕ} {w : I → Finset W}

/-- General sampler interface. `large` need only certify density of a `V`-event after
filtering the true witnesses. Finitely many tests on `V` are intersected *before* invoking
`large`; no intersection of merely positive-density subsets is used. -/
theorem exists_dense_sections_of_sampler [Infinite A]
    (project : Tendsto Prod.fst (V : Filter (I × W)) (U : Filter I))
    (large : ∀ {s : Set (I × W)}, s ∈ V → DenseSampling.Dense U N w s)
    (p q : I × W → Plane A) :
    letI := pullAlgebra (C := A) Prod.fst project
    ¬ AlgebraicIndependent (K U A) (Fin.append (coords V p) (coords V q)) →
    AlgebraicIndependent (K U A) (coords V p) → AlgebraicIndependent (K U A) (coords V q) →
      ∃ S : DenseSections U N w p q, aeval (Fin.append (coords V p) (coords V q)) S.R = 0 ∧
        ∀ᶠ j in V, GoodAt (S.Rn j.1) (p j) (q j) := by
  let := pullAlgebra (C := A) Prod.fst project
  intro hdep hp hq
  obtain ⟨R, hvan, hR⟩ : ∃ R : Quad (K U A),
      aeval (Fin.append (coords V p) (coords V q)) R = 0 ∧ R ≠ 0 := by
    simpa only [algebraicIndependent_iff, not_forall, Classical.not_imp, exists_prop] using hdep
  have hz : ∀ᶠ j in V, eval (Fin.append (p j) (q j)) (polyRep R j.1) = 0 := by
    apply (aeval_eq_zero_iff Prod.fst project R _).mp
    change aeval (coords V (fun j => Fin.append (p j) (q j))) R = 0
    rwa [coords_append]
  have he := eventually_sections_ne project hR p q hp hq
  have hg : ∀ᶠ j in V, GoodAt (polyRep R j.1) (p j) (q j) :=
    (hz.and he).mono fun _ h => ⟨h.1, h.2.1, h.2.2⟩
  obtain ⟨c, hc⟩ := large hg
  exact ⟨⟨R, hR, c, hc⟩, hvan, hg⟩

/-- Entry point for `DenseSampling.coDense`. Here the retained *true witnesses themselves*
are a `V`-event, and `S.large` is a single `U`-eventual lower bound on their number. -/
theorem exists_dense_sections [Infinite A] {hN : ∀ᶠ i in U, 0 < N i}
    (hV : ↑V ≤ DenseSampling.coDense U N w hN) (p q : I × W → Plane A) :
    letI := pullAlgebra (C := A) Prod.fst (DenseSampling.tendsto_fst hV)
    ¬ AlgebraicIndependent (K U A) (Fin.append (coords V p) (coords V q)) →
    AlgebraicIndependent (K U A) (coords V p) → AlgebraicIndependent (K U A) (coords V q) →
      ∃ S : DenseSections U N w p q, aeval (Fin.append (coords V p) (coords V q)) S.R = 0 ∧
        ∀ᶠ j : I × W in V, j.2 ∈ S.hits j.1 := by
  let := pullAlgebra (C := A) Prod.fst (DenseSampling.tendsto_fst hV)
  intro hdep hp hq
  obtain ⟨S, hv, hg⟩ := exists_dense_sections_of_sampler (DenseSampling.tendsto_fst hV)
    (DenseSampling.dense_of_mem hV) p q hdep hp hq
  refine ⟨S, hv, ((DenseSampling.mem_witnesses hV).and hg).mono fun j hj => ?_⟩
  exact mem_goodHits.mpr hj

/-- The same theorem with four scalar functions and literal `Fin 2` and `Fin 4` tuples.
The functions need not be different as functions of `(i,w)`; the assumptions say exactly
which tuples of their germs are independent. -/
theorem exists_dense_sections_four [Infinite A] {hN : ∀ᶠ i in U, 0 < N i}
    (hV : ↑V ≤ DenseSampling.coDense U N w hN) (x x' y y' : I × W → A) :
    letI := pullAlgebra (C := A) Prod.fst (DenseSampling.tendsto_fst hV)
    ¬ AlgebraicIndependent (K U A) (![(x : K V A), x', y, y'] : Fin 4 → K V A) →
    AlgebraicIndependent (K U A) (![(x : K V A), x'] : Fin 2 → K V A) →
    AlgebraicIndependent (K U A) (![(y : K V A), y'] : Fin 2 → K V A) →
      ∃ S : DenseSections U N w (fun j => ![x j, x' j]) (fun j => ![y j, y' j]),
        aeval (![(x : K V A), x', y, y'] : Fin 4 → K V A) S.R = 0 ∧
        ∀ᶠ j : I × W in V, j.2 ∈ S.hits j.1 := by
  simpa only [coords_vec2, append_vec2] using
    exists_dense_sections hV (fun j => ![x j, x' j]) (fun j => ![y j, y' j])

end Actual

end

end Erdos104.CollisionRelation
