import Submission.LowerGrid

/-! A field-valued edge map that excludes any large collection of clean rooted graph copies. -/

open Finset Fintype Matrix MvPolynomial
open scoped Matrix

namespace Erdos571.AlgebraicLower

private lemma separate_coordinates {k K D : Type} [Field k] [Fintype k] [Field K] [Algebra k K]
    [Fintype D] {e : ℕ} (hk : e * e < Fintype.card k)
    (v : Fin e → D → K) (hv : Function.Injective v) :
    ∃ t : D → k, Function.Injective (fun i => ∑ j, algebraMap k K (t j) * v i j) := by
  classical
  let g := Fintype.equivFin D
  let v' (i : Fin e) := v i ∘ g.symm
  have hi : Function.Injective v' := by
    intro i j h
    apply hv
    ext l
    simpa [v'] using congrFun h (g l)
  obtain ⟨t', ht'⟩ := separate_points hk v' hi
  refine ⟨t' ∘ g, ?_⟩
  convert ht' using 1
  ext1 i
  simpa [v'] using g.sum_comp (fun l => algebraMap k K (t' l) * v' i l)

/-- `b` coordinates of a host vertex, split into `b-a` free coordinates and `a` output coordinates. -/
abbrev Coord (a b : ℕ) := Fin (b-a) ⊕ Fin a

/-- The input data for the edge equations: all of the left vertex and the free part of the right. -/
abbrev Inputs (a b : ℕ) := Coord a b ⊕ Fin (b-a)

/-- Number of petals used when finding a relation; one inverse determinant is counted as a parameter. -/
abbrev sampleSize (b r : ℕ) := r*b + 2

/-- Number of interpolation conditions. -/
abbrev sampleEdges (b r : ℕ) := sampleSize b r * b

abbrev Coeffs (k : Type) (a b r : ℕ) := Fin a × (Inputs a b → k) × Fin (sampleEdges b r)

/-- An output map, indexed by coefficients over the field `K`. -/
def graphValue {k K : Type} [Field k] [Fintype k] [Field K] [Algebra k K] {a b r : ℕ}
    (c : Coeffs k a b r → K) (z : Inputs a b → K) (i : Fin a) : K :=
  ∑ t, ∑ j : Fin (sampleEdges b r), (∑ d, algebraMap k K (t d) * z d)^j.val * c (i,t,j)

/-- Vertex labels in an injective copy of the graph pattern. -/
abbrev Vertices (a r s : ℕ) := Fin r ⊕ Fin s × Fin a

private abbrev Labels (a b r : ℕ) := Vertices a r (sampleSize b r)

/-- Extract the input on an oriented edge from the vertex variables. -/
def patternInput {J R : Type} {a b : ℕ} (x : J × Coord a b → R) (l v : J) : Inputs a b → R :=
  Sum.elim (fun i => x (l,i)) (fun i => x (v,.inl i))

private lemma polynomial_obstruction {k : Type} [Field k] [Fintype k] {a b r : ℕ}
    (hab : a ≤ b) (hk : (sampleEdges b r)^2 < Fintype.card k)
    (zv : Fin (sampleSize b r) → Labels a b r) (co : Coord a b) :
    ∃ P : MvPolynomial (Fin (sampleSize b r) ⊕ Coeffs k a b r) k, P ≠ 0 ∧
      ∀ (K : Type) [Field K] [Algebra k K] (c : Coeffs k a b r → K)
        (x : Labels a b r × Coord a b → K) (l v : Fin (sampleEdges b r) → Labels a b r),
        Function.Injective (fun e => patternInput x (l e) (v e)) →
        (∀ (e : Fin (sampleEdges b r)) (i : Fin a),
          x (v e, .inr i) = graphValue c (patternInput x (l e) (v e)) i) →
        aeval (Sum.elim (fun j => x (zv j, co)) c) P = 0 := by
  classical
  let U := Labels a b r × Coord a b
  let T := Inputs a b → k
  let E := Fin (sampleEdges b r)
  let Z (j : Fin (sampleSize b r)) := (X (zv j, co) : MvPolynomial U k)
  have ex (p : (E → Labels a b r) × (E → Labels a b r)) :
      ∃ P : MvPolynomial (Fin (sampleSize b r) ⊕ Coeffs k a b r) k, P ≠ 0 ∧
        ∀ (K : Type) [Field K] [Algebra k K] (c : Coeffs k a b r → K)
          (x : U → K), Function.Injective (fun e => patternInput x (p.1 e) (p.2 e)) →
          (∀ (e : E) (i : Fin a),
            x (p.2 e, .inr i) = graphValue c (patternInput x (p.1 e) (p.2 e)) i) →
          aeval (Sum.elim (fun j => x (zv j, co)) c) P = 0 := by
    let z (e : E) : Inputs a b → MvPolynomial U k := patternInput X (p.1 e) (p.2 e)
    let h (t : T) (e : E) : MvPolynomial U k := ∑ d, C (t d) * z e d
    let A (t : T) := vandermonde (h t)
    let B (i : Fin a) (e : E) : MvPolynomial U k := X (p.2 e, (.inr i : Coord a b))
    have hc : Fintype.card U + 1 < Fintype.card (Fin (sampleSize b r)) +
        Fintype.card (Fin a) * Fintype.card E := by
      have hba := Nat.sub_add_cancel hab
      simp only [U, E, Labels, Vertices, Coord, Fintype.card_prod, Fintype.card_sum,
        Fintype.card_fin, hba, sampleEdges, sampleSize]
      nlinarith
    obtain ⟨P, hP, hObs⟩ := block_relations A B Z hc
    refine ⟨P,hP,?_⟩
    intro K _ _ c x hI hB
    let ze (e : E) : Inputs a b → K := patternInput x (p.1 e) (p.2 e)
    have hz (e : E) (d : Inputs a b) : aeval x (z e d) = ze e d := by
      cases d <;> simp [ze, z, patternInput]
    have hh (t : T) (e : E) : aeval x (h t e) = ∑ d, algebraMap k K (t d) * ze e d := by
      simp only [h, map_sum, map_mul, aeval_C, hz]
    have hA (t : T) (e j : E) : (aeval x) (A t e j) =
        (∑ d, algebraMap k K (t d) * ze e d)^j.val := by
      simp only [A, vandermonde_apply, map_pow, hh]
    obtain ⟨t, ht⟩ := separate_coordinates (show sampleEdges b r * sampleEdges b r < _ by
      simpa [pow_two] using hk) ze hI
    specialize hObs K x c (fun i e => by simpa [B, graphValue, hA] using hB e i) ⟨t, ?_⟩
    · have hm : (aeval x).toRingHom.mapMatrix (A t) = vandermonde (fun i => ∑ j, algebraMap k K (t j) * ze i j) := by
        ext e j
        exact hA t e j
      rw [hm]; exact det_vandermonde_ne_zero_iff.mpr ht
    · simpa only [Z, aeval_X] using hObs
  choose P hP hPz using ex
  refine ⟨∏ p, P p, prod_ne_zero_iff.mpr (fun t _ => hP t), ?_⟩
  intro K _ _ c x l v hi hz
  rw [map_prod]
  exact prod_eq_zero (mem_univ (l,v)) (hPz (l,v) K c x hi hz)

/-- A finite genericity condition guaranteeing that each coordinate of a distinguished
vertex in a family of disjoint copies takes only boundedly many values. The hypothesis
involves products over the images of *arbitrary* distinct tuples, not a bound on their count. -/
lemma pattern_bound {k : Type} [Field k] [Fintype k] {a b r : ℕ}
    (hab : a ≤ b) (hk : (sampleEdges b r)^2 < Fintype.card k) (u : Fin a) :
    ∃ Q : MvPolynomial (Coeffs k a b r) k, Q ≠ 0 ∧ ∃ n, ∀ (K : Type) [Field K] [Algebra k K]
      (c : Coeffs k a b r → K) (co : Coord a b) (S : Finset K), aeval c Q ≠ 0 →
      (∀ z : Fin (sampleSize b r) → K, (∀ i, z i ∈ S) → Function.Injective z →
        ∃ (x : Labels a b r × Coord a b → K) (l v : Fin (sampleEdges b r) → Labels a b r),
          (∀ i, z i = x (.inr (i,u), co)) ∧
          Function.Injective (fun e => patternInput x (l e) (v e)) ∧
          (∀ (e : Fin (sampleEdges b r)) (i : Fin a),
              x (v e, .inr i) = graphValue c (patternInput x (l e) (v e)) i)) →
      S.card ≤ n := by
  classical
  choose P hP hPz using polynomial_obstruction hab hk (fun j => .inr (j,u))
  choose Q hQ n hn using fun co : Coord a b => bounded_distinct_tuples (P co) (hP co)
  refine ⟨∏ i, Q i, prod_ne_zero_iff.mpr (fun t _ => hQ t), univ.sup n, ?_⟩
  intro K _ _ c co S hc hz
  apply le_trans _ (le_sup (mem_univ co))
  apply hn co K c S
  · rw [map_prod, prod_ne_zero_iff] at hc
    exact hc co (mem_univ co)
  · intro z hzS hzI
    obtain ⟨x,l,v,hz,hi,hx⟩ := hz z hzS hzI
    rw [funext hz]
    exact hPz co K c x l v hi hx

end Erdos571.AlgebraicLower
