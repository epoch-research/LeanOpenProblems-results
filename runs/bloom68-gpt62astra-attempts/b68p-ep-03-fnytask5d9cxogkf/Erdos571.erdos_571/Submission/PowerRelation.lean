import Submission.PolyHost
import Submission.Eliminant

/-! # A uniform polynomial relation for placements of a seed power

For each orientation of the edges, the vertex coordinates give a polynomial
family of linear systems for the host coefficients. We observe one coordinate
of the chosen nonroot in every copy. -/

namespace E571.Lower

open MvPolynomial
open scoped BigOperators

noncomputable section

private abbrev smallPower (P : Seed) := P.power (small P)
private abbrev Orientation (P : Seed) := (smallPower P).E → Bool
private abbrev Vars (P : Seed) := (smallPower P).V × Dim P
private abbrev Row (P : Seed) := Out P × (smallPower P).E
private abbrev CoordPoly (P : Seed) := MvPolynomial (Vars P) (ZMod 2)

variable (P : Seed) (h : SizeOK P)

-- `true` reverses the reference direction on that edge of the power.
private def src (rev : Orientation P) (e : (smallPower P).E) : (smallPower P).V :=
  if rev e then (smallPower P).r e else (smallPower P).l e

private def dst (rev : Orientation P) (e : (smallPower P).E) : (smallPower P).V :=
  if rev e then (smallPower P).l e else (smallPower P).r e

private def edgeInput (rev : Orientation P) {K : Type} (pt : (smallPower P).V → Pt P K)
    (e : (smallPower P).E) : Inp P → K :=
  input P h (pt (src P rev e)) (pt (dst P rev e))

private def symbol (v : (smallPower P).V) : Pt P (CoordPoly P) := fun d => X (v, d)

private def systemMatrix (rev : Orientation P) : Matrix (Row P) (Coeff P (degBox P)) (CoordPoly P) :=
  blockMonVal (Out P) (edgeInput P h rev (symbol P))

private def rhs (rev : Orientation P) (u : Row P) : CoordPoly P :=
  symbol P (dst P rev u.2) (split P h (.inl u.1))

private def observation (i₀ : P.I) (i : Dim P) (j : Fin (small P)) : CoordPoly P :=
  symbol P (.inr (j, i₀)) i

private theorem dimension_count :
    Fintype.card (Vars P) + 1 < Fintype.card (Row P) + Fintype.card (Fin (small P)) := by
  simp only [Vars, Row, smallPower, Dim, Out, Fintype.card_prod, power_card_V, power_card_E,
    Fintype.card_fin]
  unfold small
  ring_nf
  omega

private abbrev Directed (rev : Orientation P) {K : Type} [Field K]
    (c : Coeff P (degBox P) → K) (f : (smallPower P).V ↪ Node P K) : Prop :=
  ∀ e, dir P h (degBox P) c (f (src P rev e)) (f (dst P rev e))

private theorem orientation_of_fits {K : Type} [Field K] (c : Coeff P (degBox P) → K)
    (f : (smallPower P).V ↪ Node P K) (hf : Fits P h (degBox P) (small P) c f) :
    ∃ rev, Directed P h rev c f := by
  let rev : Orientation P := fun e => (f ((smallPower P).l e)).1
  refine ⟨rev, fun e => ?_⟩
  rcases (hf e).2 with hd | hd
  · simpa [src, dst, rev, hd.1] using hd
  · simpa [src, dst, rev, hd.2.1] using hd

/-- The input gives the whole left point and the auxiliary coordinates of the
right point; the directed equations recover its remaining coordinates. -/
private theorem nodes_eq_of_input_eq {K : Type} [Field K] {m : ℕ} {c : Coeff P m → K}
    {v w v' w' : Node P K} (hd : dir P h m c v w) (hd' : dir P h m c v' w')
    (heq : input P h v.2 w.2 = input P h v'.2 w'.2) : v = v' ∧ w = w' := by
  constructor
  · apply Prod.ext (hd.1.trans hd'.1.symm)
    funext d
    exact congrFun heq (.inl d)
  · apply Prod.ext (hd.2.1.trans hd'.2.1.symm)
    funext d
    obtain ⟨o | a, rfl⟩ := (split P h).surjective d
    · rw [← hd.2.2 o, ← hd'.2.2 o, heq]
    · exact congrFun heq (.inr a)

private theorem edge_eq_of_ends_eq (rev : Orientation P) {e e' : (smallPower P).E}
    (hs : src P rev e = src P rev e') (ht : dst P rev e = dst P rev e') : e = e' := by
  have hlr (a b : (smallPower P).E) : (smallPower P).l a ≠ (smallPower P).r b := by
    intro hab
    have := congrArg (smallPower P).side hab
    simp only [(smallPower P).side_l, (smallPower P).side_r, Bool.false_eq_true] at this
  apply power_simple P (small P)
  cases ha : rev e <;> cases hb : rev e' <;> simp [src, dst, ha, hb] at hs ht
  · exact Prod.ext hs ht
  · exact (hlr e e' hs).elim
  · exact (hlr e e' ht).elim
  · exact Prod.ext ht hs

private def sample (rev : Orientation P) {K : Type} (f : (smallPower P).V ↪ Node P K) :
    (smallPower P).E → Inp P → K :=
  edgeInput P h rev (fun v => (f v).2)

private def assignment {K : Type} (f : (smallPower P).V ↪ Node P K) (k : Vars P) : K :=
  (f k.1).2 k.2

section Specialization

variable {K : Type} [Field K] (rev : Orientation P)
    (c : Coeff P (degBox P) → K) (f : (smallPower P).V ↪ Node P K)

private theorem sample_injective (hd : Directed P h rev c f) :
    Function.Injective (sample P h rev f) := by
  intro e e' heq
  obtain ⟨hs, ht⟩ := nodes_eq_of_input_eq P h (hd e) (hd e') heq
  exact edge_eq_of_ends_eq P rev (f.injective hs) (f.injective ht)

variable [Algebra (ZMod 2) K]

private theorem eval_input (e : (smallPower P).E) (d : Inp P) :
    aeval (assignment P f) (edgeInput P h rev (symbol P) e d) = sample P h rev f e d := by
  cases d <;> exact aeval_X (assignment P f) _

private theorem eval_matrix (u : Row P) (a : Coeff P (degBox P)) :
    aeval (assignment P f) (systemMatrix P h rev u a) =
      blockMonVal (Out P) (sample P h rev f) u a := by
  by_cases hu : u.1 = a.1
  · simp only [systemMatrix, blockMonVal, Matrix.of_apply, if_pos hu, monVal, map_prod, map_pow,
      eval_input]
  · simp only [systemMatrix, blockMonVal, Matrix.of_apply, if_neg hu, map_zero]

omit [Algebra (ZMod 2) K] in
private theorem sum_block (p : (smallPower P).E → Inp P → K) (u : Row P) :
    ∑ a : Coeff P (degBox P), blockMonVal (Out P) p u a * c a =
      formula P (degBox P) c (p u.2) u.1 := by
  rw [Fintype.sum_prod_type_right]
  simp [blockMonVal, ite_mul, formula]

end Specialization

/-- One factor, valid for placements using this orientation and observation dimension. -/
private theorem oriented_relation (i₀ : P.I) (rev : Orientation P) (i : Dim P) :
    ∃ R : MvPolynomial (Coeff P (degBox P) ⊕ Fin (small P)) (ZMod 2), R ≠ 0 ∧
      ∀ (K : Type) [Field K] [Algebra (ZMod 2) K] (c : Coeff P (degBox P) → K)
        (f : (smallPower P).V ↪ Node P K), Directed P h rev c f →
          aeval (Sum.elim c (fun j : Fin (small P) => (f (.inr (j, i₀))).2 i)) R = 0 := by
  classical
  obtain ⟨R, hn, hR⟩ := exists_eliminant_decidableEq (systemMatrix P h rev) (rhs P h rev)
    (observation P i₀ i) (dimension_count P)
  refine ⟨R, hn, ?_⟩
  intro K _ _ c f hd
  obtain ⟨pv, hpv⟩ := exists_blockMonVal_pivot (Out P) (sample P h rev f)
    (sample_injective P h rev c f hd) (m := degBox P) (power_card_E P (small P)).le
  have hy (u : Row P) : ∑ a, aeval (assignment P f) (systemMatrix P h rev u a) * c a =
      aeval (assignment P f) (rhs P h rev u) := by
    simp_rw [eval_matrix]
    rw [sum_block, rhs, symbol, aeval_X]
    exact (hd u.2).2.2 u.1
  simpa only [observation, symbol, aeval_X, assignment] using
    hR K (assignment P f) c ⟨pv, by simpa only [eval_matrix] using hpv⟩ hy

end

/-- A single nonzero relation holds for the coefficients and the observed
coordinates in every fitting placement, regardless of the observed dimension. -/
theorem exists_power_relation (P : Seed) (h : SizeOK P) (i₀ : P.I) :
    ∃ R : MvPolynomial (Coeff P (degBox P) ⊕ Fin (small P)) (ZMod 2),
      R ≠ 0 ∧ RelationFor P h i₀ R := by
  classical
  choose R hn hR using fun q : Orientation P × Dim P => oriented_relation P h i₀ q.1 q.2
  refine ⟨∏ q, R q, Finset.prod_ne_zero_iff.mpr (fun q _ => hn q), ?_⟩
  intro K _ _ c f hf i
  obtain ⟨rev, hd⟩ := orientation_of_fits P h c f hf
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ (rev, i)) (hR (rev, i) K c f hd)

end E571.Lower
