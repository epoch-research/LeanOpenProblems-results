import Submission.DenseHost
import Submission.ScaleLower
import Submission.Incidence
import Submission.PolynomialPacking

/-! # Lower bounds for the extremal numbers of disjoint rooted powers -/

open Filter SimpleGraph Function

noncomputable section

namespace Erdos571.Lower

open PowerGraph MvPolynomial

abbrev Coeff (r a s : ℕ) := Fin a × Feature (s+(a+s)) (((a+s)*r + a + 1)*(a+s))
abbrev Roots (r a s : ℕ) := Fin r × Fin (a+s)
abbrev FreeVars (a s : ℕ) := Fin a × Fin (a+s)
abbrev Params (r a s : ℕ) := Coeff r a s ⊕ (Roots r a s ⊕ FreeVars a s)

variable {r a s : ℕ}

/-- Variable for one coordinate of a vertex. -/
def coordVar (p : Vertex r a) (j : Fin (a+s)) : Params r a s :=
  .inr (p.map (fun i ↦ (i,j)) (fun i ↦ (i,j)))

abbrev wordPolys (k : Type) [Field k] {d h : ℕ} (c : Feature d h → MvPolynomial (Params r a s) k)
    (x : Fin d → MvPolynomial (Params r a s) k) := ∑ m, (∏ j, (m j).elim 1 x) * c m

lemma aeval_wordPolys {k T : Type} [Field k] [Field T] [Algebra k T] (v : Params r a s → T)
    {d h : ℕ} (c : Feature d h → MvPolynomial (Params r a s) k)
    (x : Fin d → MvPolynomial (Params r a s) k) :
    aeval v (wordPolys k c x) = eval (fun m ↦ aeval v (c m)) (fun j ↦ aeval v (x j)) := by
  classical
  rw [wordPolys, eval, map_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [map_mul, map_prod]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  cases m j <;> simp

abbrev vpoly {k : Type} [Field k] (p : Vertex r a) (j : Fin (a+s)) : MvPolynomial (Params r a s) k :=
  X (coordVar p j)

/-- The graph edge equations, over a common coefficient ring. -/
def edgePoly {k : Type} [Field k] (l t : Vertex r a) (o : Fin a) : MvPolynomial (Params r a s) k :=
  wordPolys k (fun m ↦ X (.inl (o,m))) (edgeInput (a := a) (vpoly l) (vpoly t)) - vpoly l (Fin.castAdd s o)

/-- Polynomial template for a fixed orientation of the base edges. -/
def pattern (k : Type) [Field k] (l t : Fin (a+s) → Vertex r a) :
    PolynomialPattern k (Coeff r a s) (Roots r a s) (FreeVars a s) (Fin (a+s)) (Fin (a+s) ⊕ Fin (a+s)) where
  eqns := Set.range (fun eo : Fin (a+s) × Fin a ↦ edgePoly (l eo.1) (t eo.1) eo.2)
  tag e := Sum.elim (vpoly (l e)) (vpoly (t e))

variable {k T : Type} [Field k] [Field T] [Algebra k T]

abbrev ass (c : Coeff r a s → T) (z : Fin r → Fin (a+s) → T) (w : Fin a → Fin (a+s) → T) :=
  PolynomialPattern.assignment c (Function.uncurry z) (Function.uncurry w)

lemma aeval_vpoly (k : Type) [Field k] [Algebra k T]
    (c : Coeff r a s → T) (z : Fin r → Fin (a+s) → T) (w : Fin a → Fin (a+s) → T)
    (p : Vertex r a) (j : Fin (a+s)) :
    aeval (ass c z w) (vpoly (k := k) p j) = p.elim z w j := by
  cases p <;> simp [vpoly, ass, PolynomialPattern.assignment, coordVar]

lemma aeval_edgePoly (k : Type) [Field k] [Algebra k T]
    (c : Coeff r a s → T) (z : Fin r → Fin (a+s) → T) (w : Fin a → Fin (a+s) → T)
    (l t : Vertex r a) (o : Fin a) : aeval (ass c z w) (edgePoly (k := k) l t o) =
    eval (fun m ↦ c (o,m)) (edgeInput (a := a) (l.elim z w) (t.elim z w)) - l.elim z w (Fin.castAdd s o) := by
  unfold edgePoly
  rw [map_sub, aeval_wordPolys, aeval_vpoly]
  simp only [aeval_X]
  congr 2
  ext j
  refine Fin.addCases ?_ ?_ j
  · intro j; simp only [edgeInput, Fin.append_left, Function.comp_apply, aeval_vpoly]
  · intro j; simp only [edgeInput, Fin.append_right, aeval_vpoly]

lemma aeval_tag (k : Type) [Field k] [Algebra k T]
    (c : Coeff r a s → T) (z : Fin r → Fin (a+s) → T) (w : Fin a → Fin (a+s) → T)
    (l t : Fin (a+s) → Vertex r a) (e : Fin (a+s)) (j : Fin (a+s) ⊕ Fin (a+s)) :
    aeval (ass c z w) ((pattern k l t).tag e j) =
      j.elim ((l e).elim z w) ((t e).elim z w) := by
  cases j <;> apply aeval_vpoly

abbrev polys (c : Coeff r a s → T) (o : Fin a) : (Fin (s+(a+s)) → T) → T :=
  eval (fun m ↦ c (o,m))

/-- Convert between packings into the graph and packed polynomial configurations. -/
theorem packing_iff (k : Type) [Field k] [Algebra k T]
    (l t : Fin (a+s) → Vertex r a) (I : Type) (c : Coeff r a s → T) :
    Nonempty ((pattern k l t).Packing I c) ↔
      ∃ (z : Fin r → Fin (a+s) → T) (w : I → Fin a → Fin (a+s) → T),
      PowerGraph.IsPacking (DenseHost.rel (polys c)) l t z w := by
  constructor
  · rintro ⟨p⟩
    let z := Function.curry p.root
    let w := fun i ↦ Function.curry (p.placement i)
    refine ⟨z,w, ⟨?_, ?_⟩⟩
    · intro i e o
      apply sub_eq_zero.mp
      rw [← aeval_edgePoly k c z (w i)]
      apply p.equations i
      exact ⟨(e,o),rfl⟩
    · intro x y hxy
      apply p.separate
      change (fun j ↦ aeval (ass c z (w x.1)) _) = fun j ↦ aeval (ass c z (w y.1)) _
      ext j
      rw [aeval_tag,aeval_tag]
      cases j with
      | inl j => exact congrFun (congrArg Prod.fst hxy) j
      | inr j => exact congrFun (congrArg Prod.snd hxy) j
  · rintro ⟨z,w,h⟩
    refine ⟨⟨Function.uncurry z, fun i ↦ Function.uncurry (w i), ?_, ?_⟩⟩
    · rintro i p ⟨⟨e,o⟩,rfl⟩
      rw [show aeval _ _ = _ from aeval_edgePoly k c z (w i) (l e) (t e) o]
      exact sub_eq_zero.mpr (h.valid i e o)
    · intro x y eq
      apply h.separate
      change (fun j ↦ aeval (ass c z (w x.1)) _) = fun j ↦ aeval (ass c z (w y.1)) _ at eq
      simp only [aeval_tag] at eq
      exact Prod.ext (funext fun j ↦ congrFun eq (.inl j)) (funext fun j ↦ congrFun eq (.inr j))

/-- Given the size parameters of a rooted template, there are suitable coefficients over
all large binary fields such that the host graph avoids every sufficiently large power. -/
theorem field_witnesses (F : Template r a (a+s)) (hb : 0 < a+s) : ∃ j, ∀ᶠ m : ℕ in atTop,
    ∃ c : Coeff r a s → GaloisField 2 (m+1), ∀ t, 2^(a+s)*2^j ≤ t →
    (F.G t).Free (host (DenseHost.rel (polys c))) := by
  let P (o : Fin (a+s) → Bool) := pattern (ZMod 2) (F.left o) (F.right o)
  have noInf {T : Type} [Field T] [Algebra (ZMod 2) T] (c : Coeff r a s → T)
      (hc : AlgebraicIndependent (ZMod 2) c) (o : Fin (a+s) → Bool) : IsEmpty ((P o).Packing Branch c) := by
    apply isEmpty_iff.mpr
    intro p
    obtain ⟨z,w,h⟩ := (packing_iff (ZMod 2) (F.left o) (F.right o) Branch c).mp ⟨p⟩
    exact not_uncountable_placement (F.left o) (F.right o) c hc z w (h.placement_injective hb) h.separate h.valid
  obtain ⟨j,hj⟩ := PolynomialPattern.exists_packing_free_binary_fields P (fun _ _ _ c hc o ↦ noInf c hc o)
  refine ⟨j, hj.mono ?_⟩
  rintro m ⟨c,hc⟩
  refine ⟨c, fun t ht ↦ F.free_of_no_packing ht ?_⟩
  intro o z w h
  exact (hc o).false ((packing_iff (ZMod 2) (F.left o) (F.right o) (Prefix j) c).mpr ⟨z,w,h⟩).some

/-- All sufficiently large disjoint powers of a rooted template have extremal number at
least a positive constant times `n^((b+s)/b)`, `b = a+s`. No balancedness assumption is needed. -/
theorem disjoint_power_lower (F : Template r a (a+s)) (hb : 0 < a+s)
    (cover : ∀ x, ∃ e, x = F.u e ∨ x = F.v e) :
    ∀ᶠ t : ℕ in atTop, (fun n : ℕ ↦ (n : ℝ)^(((a+s : ℕ) + s : ℝ)/(a+s : ℕ))) =O[atTop]
      (fun n : ℕ ↦ (extremalNumber n (F.G t) : ℝ)) := by
  classical
  obtain ⟨j,hj⟩ := field_witnesses F hb
  filter_upwards [eventually_ge_atTop (2^(a+s)*2^j)] with t ht
  apply isBigO_extremalNumber_of_dyadic_graphs hb (F.not_isIsolated_G cover (lt_of_lt_of_le (by positivity) ht))
  filter_upwards [hj] with m hm
  obtain ⟨c,hc⟩ := hm
  let K := GaloisField 2 (m+1)
  letI : Fintype K := Fintype.ofFinite _
  have hQ : Fintype.card K = epochQ m := Fintype.card_eq_nat_card.trans (GaloisField.card _ _ (by omega))
  let g := @polys r a s K _ c
  refine ⟨_, le_of_eq ?_, DenseHost.finGraph g, ?_, ?_⟩
  · rw [hQ]
  · exact (free_congr_right (DenseHost.finGraphIso g)).mp (hc t ht)
  · rw [DenseHost.card_finGraph_edgeFinset, hQ, Nat.add_comm s]

end Erdos571.Lower
