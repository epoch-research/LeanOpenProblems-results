import Submission.Pattern
import Submission.PolyGrid
import Submission.Constraint

/-!
# Algebraic colorings with uniformly bounded wings

For each pair of endpoint labellings and each marked scalar coordinate we construct a
polynomial test on the color coefficients and `t` marked values. Distinct edge points give
a full-rank monomial evaluation matrix, so the test vanishes on any `t` selected wings of
a monochromatic configuration. We multiply all the tests before choosing the coefficients.
-/

namespace Erdos571

open MvPolynomial Function
open scoped BigOperators

private abbrev Labels (r a b : ℕ) := Fin b → Fin r ⊕ Fin a
private abbrev Coord (b : ℕ) := Fin b ⊕ Fin b
private abbrev Col (b t : ℕ) := Coord b → Fin (t * b)
private abbrev Coeff (a b t : ℕ) := Fin a × Col b t

/-- Evaluate the `a` polynomials specified by the coefficient vector `g` at an ordered
pair of endpoints. Each exponent is strictly less than the number `t * b` of rows. -/
private noncomputable def wingColor {a b t : ℕ} {K : Type} [Field K]
    (g : Coeff a b t → K) (x y : Fin b → K) (s : Fin a) : K :=
  ∑ ν : Col b t, (∏ k, (Sum.elim x y k) ^ (ν k).val) * g (s, ν)

/-- A test for one pair of endpoint labellings and one scalar position of the designated
nonroot. The embedding `w` selects the `t` wings used to specialize the constraint. -/
private theorem exists_wing_test {r a b t : ℕ} (ha : 0 < a) (ht : r * b + a + 1 < t)
    (l h : Labels r a b) (j : Fin b) :
    ∃ P : MvPolynomial (Coeff a b t ⊕ Fin t) (ZMod 2), P ≠ 0 ∧
      ∀ (K : Type) [Field K] [Algebra (ZMod 2) K] (g : Coeff a b t → K)
        (I : Type) (w : Fin t ↪ I) (z : Fin r ⊕ I × Fin a → Fin b → K) (c : Fin a → K),
        Injective (fun p : I × Fin b => (z (wing p.1 (l p.2)), z (wing p.1 (h p.2)))) →
        (∀ i e, wingColor g (z (wing i (l e))) (z (wing i (h e))) = c) →
        aeval (Sum.elim g (fun i => z (.inr (w i, ⟨0, ha⟩)) j)) P = 0 := by
  classical
  let Row := Fin t × Fin b
  let Pars := (Fin r ⊕ Fin t × Fin a) × Fin b
  let lookup (p : Row) : Coord b → Pars := Sum.elim
    (fun k => (wing p.1 (l p.2), k)) (fun k => (wing p.1 (h p.2), k))
  let A : Matrix Row (Col b t) (MvPolynomial Pars (ZMod 2)) :=
    fun p ν => ∏ k, X (lookup p k) ^ (ν k).val
  let marker (i : Fin t) : Pars := (.inr (i, ⟨0, ha⟩), j)
  obtain ⟨P, hne, hrel⟩ := Poly.constraint_relation (S := Fin a) A marker (by
    simp only [Pars, Row, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
    calc
      (r + t * a) * b + a + 1 = a * (t * b) + (r * b + a + 1) := by ring
      _ < _ := Nat.add_lt_add_left ht _)
  refine ⟨P, hne, ?_⟩
  intro K _ _ g I w z c he hc
  let incl : Fin r ⊕ Fin t × Fin a → Fin r ⊕ I × Fin a := Sum.map id (Prod.map w id)
  have hi (i : Fin t) (u : Fin r ⊕ Fin a) : incl (wing i u) = wing (w i) u := by
    cases u <;> rfl
  let v (u : Pars) := z (incl u.1) u.2
  let x (p : Row) : Coord b → K :=
    Sum.elim (z (wing (w p.1) (l p.2))) (z (wing (w p.1) (h p.2)))
  have hx (p : Row) (k : Coord b) : v (lookup p k) = x p k := by
    cases k <;> simp only [v, lookup, x, Sum.elim_inl, Sum.elim_inr, hi]
  have hinj : Injective x := by
    intro p q hpq
    have heq : (w p.1, p.2) = (w q.1, q.2) := he <| Prod.ext
      (funext fun k => congrFun hpq (.inl k)) (funext fun k => congrFun hpq (.inr k))
    exact Prod.ext (w.injective (congrArg Prod.fst heq)) (congrArg (@Prod.snd I (Fin b)) heq)
  obtain ⟨f, hf⟩ := Poly.mono_exists_pivot x hinj (t * b) (by simp [Row])
  have hA (p : Row) (ν : Col b t) : aeval v (A p ν) = ∏ k, x p k ^ (ν k).val := by
    simp only [A, map_prod, map_pow, aeval_X, hx]
  apply hrel K v g c ⟨f, by simpa only [hA] using hf⟩
  intro s p
  simp only [hA]
  exact congrFun (hc (w p.1) p.2) s

/-- Fix the color coefficients, leaving just the marked-value variables. -/
private noncomputable def freezeCoeffs {G T K : Type} [Field K] [Algebra (ZMod 2) K]
    (g : G → K) : MvPolynomial (G ⊕ T) (ZMod 2) →+* MvPolynomial T K :=
  eval₂Hom (C.comp (algebraMap (ZMod 2) K)) (Sum.elim (fun u => C (g u)) X)

private theorem eval_freezeCoeffs {G T K : Type} [Field K] [Algebra (ZMod 2) K]
    (g : G → K) (y : T → K) (P : MvPolynomial (G ⊕ T) (ZMod 2)) :
    eval y (freezeCoeffs g P) = aeval (Sum.elim g y) P := by
  rw [freezeCoeffs, map_eval₂Hom, aeval_eq_eval₂Hom]
  refine eval₂Hom_congr ?_ ?_ rfl
  · ext x
    simp
  · funext u
    cases u <;> simp

private theorem degree_freezeCoeffs_le {G T K : Type} [Field K] [Algebra (ZMod 2) K]
    (g : G → K) (P : MvPolynomial (G ⊕ T) (ZMod 2)) :
    (freezeCoeffs g P).totalDegree ≤ P.totalDegree := by
  classical
  rw [freezeCoeffs, coe_eval₂Hom, eval₂_eq]
  apply totalDegree_finsetSum_le
  intro d hd
  apply (totalDegree_mul _ _).trans
  simp only [RingHom.coe_comp, comp_apply, totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans (le_trans ?_ (le_totalDegree hd))
  apply Finset.sum_le_sum
  intro k _
  cases k with
  | inl u => simp only [Sum.elim_inl, ← C_pow, totalDegree_C, Nat.zero_le]
  | inr u => simp

/-- If every selection of `t` distinct wings makes a single nonzero polynomial vanish
in each scalar position, the distinct vectors of the designated nonroots pack into a
product of `b` bounded sets. -/
private theorem marked_grid_bound {b t : ℕ} {K I : Type} [Field K] [Fintype I]
    (P : MvPolynomial (Fin t) K) (hP : P ≠ 0) (v : I → Fin b → K) (hv : Injective v)
    (h : ∀ (w : Fin t ↪ I) (j : Fin b), eval (fun i => v (w i) j) P = 0) :
    Fintype.card I ≤ (P.totalDegree + t * t) ^ b := by
  classical
  let S (j : Fin b) := Finset.univ.image (fun i => v i j)
  have hS (j : Fin b) : (S j).card ≤ P.totalDegree + t * t := by
    apply Poly.bound_grid_inj P hP
    intro y hy hyS
    have realizes (i : Fin t) : ∃ k, v k j = y i := by
      obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (hyS i)
      exact ⟨k, hk⟩
    choose w hw using realizes
    have hinj : Injective w := fun i k he => hy (by rw [← hw i, ← hw k, he])
    rw [← funext hw]
    exact h ⟨w, hinj⟩ j
  let pack (i : I) (j : Fin b) : S j := ⟨v i j, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  have hpack : Injective pack := fun _ _ e => hv (funext fun j =>
    congrArg Subtype.val (congrFun e j))
  calc
    Fintype.card I ≤ Fintype.card ((j : Fin b) → S j) := Fintype.card_le_of_injective _ hpack
    _ = ∏ j, (S j).card := by simp
    _ ≤ ∏ _j : Fin b, (P.totalDegree + t * t) := Finset.prod_le_prod' fun j _ => hS j
    _ = _ := by simp

/-- All sufficiently large finite extensions admit a coloring with a uniform bound on
monochromatic wings, simultaneously for every pair of endpoint labellings. -/
theorem hasWingColorings (r a b : ℕ) (ha : 0 < a) : HasWingColorings r a b ha := by
  classical
  let t := r * b + a + 2
  have ht : r * b + a + 1 < t := Nat.lt_succ_self _
  let J := Labels r a b × Labels r a b × Fin b
  choose P hne hrel using fun u : J => exists_wing_test ha ht u.1 u.2.1 u.2.2
  let Q := ∏ u : J, P u
  have hQ : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun u _ => hne u)
  refine ⟨(Q.totalDegree + t * t) ^ b, Q.totalDegree, ?_⟩
  intro K _ _ _ hK
  obtain ⟨y, hy⟩ := Poly.exists_eval_ne_zero Q hQ K hK
  let g : Coeff a b t → K := fun u => y (.inl u)
  let F := freezeCoeffs g Q
  have hF : F ≠ 0 := by
    have hsplit : Sum.elim g (fun i => y (.inr i)) = y := by
      funext u; cases u <;> rfl
    intro hzero
    apply hy
    rw [← hsplit, ← eval_freezeCoeffs]
    change eval (fun i => y (.inr i)) F = 0
    rw [hzero, map_zero]
  refine ⟨wingColor g, ?_⟩
  intro I _ l h z c he hv hc
  refine (marked_grid_bound F hF (fun i => z (.inr (i, ⟨0, ha⟩))) hv ?_).trans ?_
  · intro w j
    change eval (fun i => z (.inr (w i, ⟨0, ha⟩)) j) (freezeCoeffs g Q) = 0
    simp only [eval_freezeCoeffs, Q, map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ ((l, h, j) : J)) (hrel (l, h, j) K g I w z c he hc)
  · exact Nat.pow_le_pow_left (Nat.add_le_add_right (degree_freezeCoeffs_le g Q) _) _

end Erdos571
