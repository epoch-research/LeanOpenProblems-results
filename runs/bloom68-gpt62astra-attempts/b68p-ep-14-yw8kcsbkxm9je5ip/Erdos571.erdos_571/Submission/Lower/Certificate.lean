import Submission.Lower.Defs

/-! # A uniform polynomial certificate for ordered edge records

For each choice of endpoints, markers, coordinate and direction, a polynomial chart
recovers the coefficients in that direction by adjugate interpolation. The chart uses
one scalar for the common inverse determinant, but does not itself perform division.
A relation on each chart, followed by a finite product, gives the certificate.
-/

namespace Erdos571.Alg

noncomputable section

namespace Certificate

open Matrix MvPolynomial

/-- Discrete choices that must be made before writing a polynomial chart over `k`. -/
private structure Chart (k V : Type) (u v m s : ℕ) where
  left : Fin m → V
  right : Fin m → V
  mark : Fin s → V
  coord : Coord u v
  dir : k
  deriving Fintype

variable {k V : Type} {u v m s : ℕ}

private abbrev Params (T : Chart k V u v m s) :=
  (V × Coord u v) ⊕ (Fin u × {a : k // a ≠ T.dir} × Fin m) ⊕ Unit

/-- Polynomial interpolation column, with the reciprocal treated as an input. -/
private def column {A : Type} [CommRing A] (w : A) (t y : Fin m → A) : Fin m → A :=
  w • ((vandermonde t).adjugate *ᵥ y)

private theorem recover_column {K : Type} [Field K] {t : Fin m → K} (ht : Function.Injective t)
    (b : Fin m → K) : column (vandermonde t).det⁻¹ t (vandermonde t *ᵥ b) = b := by
  rw [column, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, smul_smul,
    inv_mul_cancel₀ (det_vandermonde_ne_zero_iff.mpr ht), one_smul]

variable [Field k] {A B : Type} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]

private theorem map_column (f : A →ₐ[k] B) (w : A) (t y : Fin m → A) (j : Fin m) :
    f (column w t y j) = column (f w) (fun e => f (t e)) (fun e => f (y e)) j := by
  have hV : f.toRingHom.mapMatrix (vandermonde t) = vandermonde (fun e => f (t e)) := by
    ext e h
    simp [RingHom.mapMatrix_apply, vandermonde_apply]
  have hAdj : (vandermonde t).adjugate.map f.toRingHom = (vandermonde fun e => f (t e)).adjugate :=
    (f.toRingHom.map_adjugate _).trans (congrArg adjugate hV)
  change f.toRingHom (w * (((vandermonde t).adjugate *ᵥ y) j)) = f w * _
  rw [map_mul, f.toRingHom.map_mulVec, hAdj]
  rfl

private def node (T : Chart k V u v m s) (p : Params T → A) (a : k) (e : Fin m) : A :=
  lin a (input (fun j => p (.inl (T.left e, j))) (fun j => p (.inl (T.right e, j))))

private theorem map_node (T : Chart k V u v m s) (p : Params T → A) (f : A →ₐ[k] B)
    (a : k) (e : Fin m) : f (node T p a e) = node T (f ∘ p) a e := by
  unfold node lin
  rw [map_sum]
  apply Finset.sum_congr rfl
  rintro (j | j) _ <;> simp [input]

variable [Fintype k]

private def residual (T : Chart k V u v m s) (p : Params T → A) (i : Fin u) (e : Fin m) : A := by
  classical
  exact p (.inl (T.right e, .inr i)) -
    ∑ a : {z : k // z ≠ T.dir}, ∑ h : Fin m, p (.inr (.inl (i, a, h))) * node T p a.val e ^ h.val

private theorem map_residual (T : Chart k V u v m s) (p : Params T → A) (f : A →ₐ[k] B)
    (i : Fin u) (e : Fin m) : f (residual T p i e) = residual T (f ∘ p) i e := by
  classical
  simp [residual, map_sum, map_node]

/-- The chart over any `k`-algebra, in particular over its formal parameter ring. -/
private def output (T : Chart k V u v m s) (p : Params T → A) : CIx k u m ⊕ Fin s → A := by
  classical
  refine Sum.elim (fun ⟨i, a, h⟩ => ?_) (fun z => p (.inl (T.mark z, T.coord)))
  exact if ha : a = T.dir then
    column (p (.inr (.inr ()))) (node T p T.dir) (residual T p i) h
  else p (.inr (.inl (i, ⟨a, ha⟩, h)))

private theorem map_output (T : Chart k V u v m s) (p : Params T → A) (f : A →ₐ[k] B)
    (q : CIx k u m ⊕ Fin s) : f (output T p q) = output T (f ∘ p) q := by
  classical
  rcases q with ⟨i, a, h⟩ | z
  · by_cases ha : a = T.dir
    · simp [output, ha, map_column, map_node, map_residual]
    · simp [output, ha]
  · rfl

private theorem chart_covers (T : Chart k V u v m s) {K : Type} [Field K] [Algebra k K]
    (c : CIx k u m → K) (X : V → Coord u v → K)
    (hsep : Function.Injective (fun e => lin T.dir (input (X (T.left e)) (X (T.right e)))))
    (hedge : ∀ e i, X (T.right e) (.inr i) = value c (input (X (T.left e)) (X (T.right e))) i) :
    ∃ p : Params T → K, output T p = Sum.elim c (fun z => X (T.mark z) T.coord) := by
  classical
  let t (a : k) (e : Fin m) := lin a (input (X (T.left e)) (X (T.right e)))
  let p : Params T → K := Sum.elim (fun z => X z.1 z.2)
    (Sum.elim (fun ⟨i, a, h⟩ => c (i, a.val, h)) (fun _ => (vandermonde (t T.dir)).det⁻¹))
  have hn (a : k) : node T p a = t a := rfl
  have hy (i : Fin u) : residual T p i = vandermonde (t T.dir) *ᵥ (fun h => c (i, T.dir, h)) := by
    funext e
    let b (a : k) := ∑ h : Fin m, c (i, a, h) * t a e ^ h.val
    have he : X (T.right e) (.inr i) = ∑ a, b a := hedge e i
    change X (T.right e) (.inr i) - ∑ a : {z : k // z ≠ T.dir}, b a.val =
      ∑ h : Fin m, t T.dir e ^ h.val * c (i, T.dir, h)
    rw [he, Fintype.sum_eq_add_sum_subtype_ne b T.dir, add_sub_cancel_right]
    exact Finset.sum_congr rfl fun h _ => mul_comm _ _
  refine ⟨p, funext ?_⟩
  rintro (⟨i, a, h⟩ | z)
  · by_cases ha : a = T.dir
    · subst a
      simp only [output, Sum.elim_inl, hn, hy]
      exact congrFun (recover_column hsep (fun j => c (i, T.dir, j))) h
    · simp [output, ha, p]
  · rfl

/-- The coordinate functions of the chart as formal polynomials. -/
private def polys (T : Chart k V u v m s) : CIx k u m ⊕ Fin s → MvPolynomial (Params T) k :=
  output T MvPolynomial.X

omit [Fintype k] in
/-- Too many coordinates in a polynomial ring give a relation in the formal kernel. -/
private theorem exists_relation {I O : Type} [Fintype I] [Fintype O] (f : O → MvPolynomial I k)
    (h : Fintype.card I < Fintype.card O) :
    ∃ P : MvPolynomial O k, P ≠ 0 ∧ aeval f P = 0 := by
  by_contra! hn
  have hi : AlgebraicIndependent k f := algebraicIndependent_iff.mpr fun P hP => by
    by_contra hne
    exact hn P hne hP
  exact (Nat.not_le.mpr h) (by simpa using hi.cardinalMk_le_trdeg)

private theorem chart_relation [Fintype V] (T : Chart k V u v m s)
    (hdim : Fintype.card V * (v + u) + 1 < u * m + s) :
    ∃ P : MvPolynomial (CIx k u m ⊕ Fin s) k, P ≠ 0 ∧ aeval (polys T) P = 0 := by
  classical
  apply exists_relation
  -- The output has exactly `u * m` more coefficient entries than the parameter space.
  have hcard := Fintype.card_congr (Equiv.optionSubtypeNe T.dir)
  rw [Fintype.card_option] at hcard
  have hcoeff : u * (Fintype.card k * m) = u * (Fintype.card {a : k // a ≠ T.dir} * m) + u * m := by
    rw [← hcard, Nat.add_mul, one_mul, Nat.mul_add]
  simp only [Params, CIx, Coord, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_unit, hcoeff]
  omega

private theorem zero_of_chart_relation (T : Chart k V u v m s)
    (P : MvPolynomial (CIx k u m ⊕ Fin s) k) (hrel : aeval (polys T) P = 0)
    {K : Type} [Field K] [Algebra k K] (c : CIx k u m → K) (X : V → Coord u v → K)
    (hsep : Function.Injective (fun e => lin T.dir (input (X (T.left e)) (X (T.right e)))))
    (hedge : ∀ e i, X (T.right e) (.inr i) = value c (input (X (T.left e)) (X (T.right e))) i) :
    aeval (Sum.elim c (fun z => X (T.mark z) T.coord)) P = 0 := by
  obtain ⟨p, hp⟩ := chart_covers T c X hsep hedge
  have hev : (fun q => aeval p (polys T q)) = Sum.elim c (fun z => X (T.mark z) T.coord) := by
    rw [← hp]
    funext q
    simp [polys, map_output, Function.comp_def]
  rw [← hev, ← comp_aeval_apply, hrel, map_zero]

end Certificate

open Certificate in
/-- A single nonzero formal polynomial vanishes on all coefficient-and-marker records
with a separating direction and the prescribed edge equations, over every extension. -/
theorem record_certificate (k : Type) [Field k] [Fintype k] (u v m s : ℕ) (V : Type) [Fintype V]
    (hdim : Fintype.card V * (v + u) + 1 < u * m + s) :
    ∃ P : MvPolynomial (CIx k u m ⊕ Fin s) k, P ≠ 0 ∧
      ∀ (K : Type) [Field K] [Algebra k K] (c : CIx k u m → K) (X : V → Coord u v → K)
        (l r : Fin m → V) (mark : Fin s → V) (j : Coord u v),
        (∃ d : k, Function.Injective (fun e => lin d (input (X (l e)) (X (r e))))) →
        (∀ e i, X (r e) (.inr i) = value c (input (X (l e)) (X (r e))) i) →
        MvPolynomial.eval₂ (algebraMap k K) (Sum.elim c (fun i => X (mark i) j)) P = 0 := by
  classical
  choose Q hQ hrel using fun T : Chart k V u v m s => chart_relation T hdim
  refine ⟨∏ T, Q T, Finset.prod_ne_zero_iff.mpr (fun T _ => hQ T), ?_⟩
  intro K _ _ c X l r mark j ⟨d, hd⟩ hedge
  let T : Chart k V u v m s := ⟨l, r, mark, j, d⟩
  change MvPolynomial.aeval (Sum.elim c (fun i => X (mark i) j)) (∏ T, Q T) = 0
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ T)
    (zero_of_chart_relation T (Q T) (hrel T) c X hd hedge)

end

end Erdos571.Alg
