import Submission.ShellFaces
import Submission.GermPolynomial

/-!
# Rectangular coefficients of a polynomial lifted to germs

The table uses the coefficients of the *ordinary* double polynomial lift. In
particular, positions outside a generic coefficient's support are really zero,
not the possibly exceptional ordinary values of a representative of zero.
-/

noncomputable section
namespace Erdos104.PacketPolynomial

open Filter Polynomial SlopeCertificate
open scoped Polynomial Topology

variable {K : Type*} [Field K] (F : GermPolynomial.Lift (𝓝[≠] (0 : ℂ)) K ℂ)

/-- Inner (`W`) index first, outer index second, as in `ShellFaces.box`. -/
def coeffTable (P : K[X][X]) (i : Fin (wdeg P + 1)) (j : Fin (P.natDegree + 1))
    (t : ℂ) : ℂ :=
  ((F.polynomial.polynomial.rep P t).coeff j).coeff i

/-- Each table entry represents the corresponding generic scalar coefficient;
this is an equality of germs, not a pointwise specialization rule. -/
theorem coeffTable_eventuallyEq (P : K[X][X]) (i : Fin (wdeg P + 1))
    (j : Fin (P.natDegree + 1)) :
    coeffTable F P i j =ᶠ[𝓝[≠] (0 : ℂ)] F.rep ((P.coeff j).coeff i) :=
  ((F.polynomial.coeff_eventually P j).fun_comp (fun p => p.coeff i)).trans
    (F.coeff_eventually (P.coeff j) i)

theorem coeffTable_meromorphicAt (mer : ∀ k, MeromorphicAt (F.rep k) 0)
    (P : K[X][X]) (i : Fin (wdeg P + 1)) (j : Fin (P.natDegree + 1)) :
    MeromorphicAt (coeffTable F P i j) 0 :=
  (mer _).congr (coeffTable_eventuallyEq F P i j).symm

/-- Neither degree can increase, even at exceptional times. -/
theorem rep_inBox (P : K[X][X]) (t : ℂ) :
    ShellResidual.InBox (F.polynomial.polynomial.rep P t) (wdeg P + 1) (P.natDegree + 1) := by
  refine ⟨Nat.lt_succ_of_le (F.polynomial.natDegree_le P t), fun j => ?_⟩
  rw [F.polynomial.coeff P j t]
  split_ifs
  · exact Nat.lt_succ_of_le ((F.natDegree_le (P.coeff j) t).trans (coeff_deg P j))
  · simp

/-- The table reconstructs the actual ordinary representative at every time. -/
theorem box_coeffTable (P : K[X][X]) (t : ℂ) :
    ShellFaces.box (fun i j => coeffTable F P i j t) = F.polynomial.polynomial.rep P t := by
  let p := F.polynomial.polynomial.rep P t
  have h := rep_inBox F P t
  change ofFn _ (fun j => ofFn _ (fun i => (p.coeff j).coeff i)) = p
  calc
    _ = ofFn _ (toFn (P.natDegree + 1) p) := by
      apply congrArg (ofFn _)
      funext j
      exact ofFn_comp_toFn_eq_id_of_natDegree_lt (h.2 j)
    _ = p := ofFn_comp_toFn_eq_id_of_natDegree_lt h.1

theorem box_eventually_ne_zero (P : K[X][X]) (hp : P ≠ 0) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), ShellFaces.box (fun i j => coeffTable F P i j t) ≠ 0 := by
  have reg : F.polynomial.polynomial.Regular := F.field_regular.polys.polys
  simpa only [box_coeffTable] using reg P hp

/-- The three hypotheses about the ordinary table used by the packet lemmas. -/
theorem coeffTable_spec (mer : ∀ k, MeromorphicAt (F.rep k) 0) (P : K[X][X]) (hp : P ≠ 0) :
    (∀ i j, MeromorphicAt (coeffTable F P i j) 0) ∧
    (∀ᶠ t in 𝓝[≠] (0 : ℂ),
      ShellFaces.box (fun i j => coeffTable F P i j t) = F.polynomial.polynomial.rep P t) ∧
    (∃ᶠ t in 𝓝[≠] (0 : ℂ), ShellFaces.box (fun i j => coeffTable F P i j t) ≠ 0) :=
  ⟨coeffTable_meromorphicAt F mer P, Eventually.of_forall (box_coeffTable F P),
    (box_eventually_ne_zero F P hp).frequently⟩

/-- Label the generic roots with multiplicity, before choosing any ordinary
parameter. One punctured neighborhood works for all evaluation points. -/
theorem split_factors_fin (E : K[X]) (hE : E ≠ 0) (hs : E.Splits) :
    ∃ u : Fin E.natDegree → K, (∀ i, E.IsRoot (u i)) ∧
      ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ w : ℂ,
        (F.polynomial.rep E t).eval w = F.rep E.leadingCoeff t * ∏ i, (w - F.rep (u i) t) := by
  have hlen : E.natDegree = E.roots.toList.length :=
    hs.natDegree_eq_card_roots.trans (Multiset.length_toList _).symm
  rw [hlen]
  refine ⟨fun i => E.roots.toList[i.val], fun i => (mem_roots hE).mp
    (Multiset.mem_toList.mp (List.getElem_mem i.isLt)), ?_⟩
  filter_upwards [F.split E hs] with t ht w
  rw [Fin.prod_univ_fun_getElem E.roots.toList (fun a => w - F.rep a t), Multiset.prod_map_toList]
  exact ht w

/-- A finite, degree-bounded index type for the specialized scalar factors. -/
theorem exists_split_factors (E : K[X]) (hE : E ≠ 0) (hs : E.Splits) :
    ∃ (I : Type) (_ : Fintype I) (u : I → K), Fintype.card I ≤ E.natDegree ∧
      ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ w : ℂ,
        (F.polynomial.rep E t).eval w = F.rep E.leadingCoeff t * ∏ i, (w - F.rep (u i) t) := by
  obtain ⟨u, -, h⟩ := split_factors_fin F E hE hs
  exact ⟨Fin E.natDegree, inferInstance, u, by simp, h⟩

end Erdos104.PacketPolynomial
