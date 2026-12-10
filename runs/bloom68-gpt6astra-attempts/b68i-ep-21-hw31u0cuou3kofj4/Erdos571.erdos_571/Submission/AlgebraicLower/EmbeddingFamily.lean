import Submission.AlgebraicLower.IncidenceCodimension
import Submission.RootedGraph

/-! # The fixed integer family of color-preserving rooted embeddings

Parameters are polynomial coefficients and root coordinates; fiber coordinates
are the nonroots. Injectivity is imposed only within a color class, by a finite
disjunction of basic opens. In particular opposite colors can have equal vectors.
-/

noncomputable section
open MvPolynomial PrimeSpectrum

namespace Erdos571Lower
namespace EmbeddingFamily

variable {V E : Type} [Fintype V] [Fintype E]
variable (F : RootedGraph.Frame V E) (a b d : ℕ)

abbrev Coeff := Fin a × BoundedMonomial (Fin b ⊕ Fin b) d
abbrev Param := Coeff a b d ⊕ (F.Root × Fin b)
abbrev Fiber := F.Nonroot × Fin b
abbrev ParamFin := Fin (Fintype.card (Param F a b d))
def paramEquiv : Param F a b d ≃ ParamFin F a b d := Fintype.equivFin _
abbrev Ring := MvPolynomial (Fiber F b) (MvPolynomial (ParamFin F a b d) ℤ)

/-- Pairs on different sides are deliberately excluded. -/
abbrev Pair := {p : V × V // p.1 ≠ p.2 ∧ F.color p.1 = F.color p.2}
noncomputable instance : Fintype (Pair F) := Fintype.ofFinite _
abbrev Choice := Pair F → Fin b

/-- The coordinate polynomial of a vertex, from the parameter or fiber block. -/
def coordinate (v : V) (j : Fin b) : Ring F a b d := by
  classical
  exact if h : F.root v then C (X (paramEquiv F a b d (.inr (⟨v, h⟩, j))))
    else X (⟨v, h⟩, j)

def node {K : Type*} (x : ParamFin F a b d → K) (y : Fiber F b → K)
    (v : V) : Fin b → K := by
  classical
  exact fun j ↦ if h : F.root v then x (paramEquiv F a b d (.inr (⟨v, h⟩, j)))
    else y (⟨v, h⟩, j)

def tagged {K : Type*} (x : ParamFin F a b d → K) (y : Fiber F b → K)
    (v : V) : TaggedPoint b K := (F.color v, node F a b d x y v)

def coefficients {K : Type*} (x : ParamFin F a b d → K) : Coeff a b d → K :=
  fun c ↦ x (paramEquiv F a b d (.inl c))

def edgeEquation (c : Fin a) (e : E) : Ring F a b d :=
  ∑ m : BoundedMonomial (Fin b ⊕ Fin b) d,
    C (X (paramEquiv F a b d (.inl (c, m)))) *
      ∏ j : Fin b ⊕ Fin b,
        (Sum.elim (coordinate F a b d (F.net.src e))
          (coordinate F a b d (F.net.dst e)) j) ^ m.val j

def piece (h : Choice F b) : BasicConstructibleSetData (Ring F a b d) where
  n := Fintype.card (Fin a × E)
  g i := let ce := (Fintype.equivFin (Fin a × E)).symm i
         edgeEquation F a b d ce.1 ce.2
  f := ∏ p : Pair F,
    (coordinate F a b d p.val.1 (h p) - coordinate F a b d p.val.2 (h p))

/-- This finite disjunction is defined over ℤ, before choosing any field. -/
def data : ConstructibleSetData (Ring F a b d) := by
  classical
  exact Finset.univ.image (piece F a b d)

variable {K : Type*} [Field K]

omit [Fintype E] in
@[simp] theorem eval_coordinate (x : ParamFin F a b d → K) (y : Fiber F b → K)
    (v : V) (j : Fin b) :
    eval₂Hom (eval₂Hom (Int.castRingHom K) x) y (coordinate F a b d v j) =
      node F a b d x y v j := by
  classical
  simp only [coordinate, node]
  split_ifs <;> simp

omit [Fintype E] in
@[simp] theorem eval_edgeEquation (x : ParamFin F a b d → K) (y : Fiber F b → K)
    (c : Fin a) (e : E) :
    eval₂Hom (eval₂Hom (Int.castRingHom K) x) y (edgeEquation F a b d c e) =
      eval (Sum.elim (node F a b d x y (F.net.src e))
        (node F a b d x y (F.net.dst e)))
        (polynomialFromCoefficients d (fun m ↦ coefficients F a b d x (c, m))) := by
  classical
  simp only [edgeEquation, map_sum, map_mul, eval₂Hom_C,
    map_prod, map_pow, polynomialFromCoefficients, eval_monomial]
  apply Finset.sum_congr rfl
  intro m _
  rw [Finsupp.prod_fintype _ _ (by simp)]
  congr 1
  · simp [coefficients]
  · apply Finset.prod_congr rfl
    intro j _
    cases j <;> simp

/-- Exact semantics: edge equations and genuine injectivity into the tagged host. -/
theorem mem_data_iff (x : ParamFin F a b d → K) (y : Fiber F b → K) :
    y ∈ GeometricPoints (data F a b d) (eval₂Hom (Int.castRingHom K) x) ↔
      Function.Injective (tagged F a b d x y) ∧
      ∀ c e, eval (Sum.elim (node F a b d x y (F.net.src e))
        (node F a b d x y (F.net.dst e)))
        (polynomialFromCoefficients d (fun m ↦ coefficients F a b d x (c, m))) = 0 := by
  classical
  change (∃ B ∈ _, BasicHolds B _) ↔ _
  simp only [data, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨h, rfl⟩, hg, hf⟩
    have hn (p : Pair F) : node F a b d x y p.val.1 (h p) ≠
        node F a b d x y p.val.2 (h p) := by
      have : ∏ p : Pair F, (node F a b d x y p.val.1 (h p) -
          node F a b d x y p.val.2 (h p)) ≠ 0 := by
        simpa only [piece, map_prod, map_sub, eval_coordinate] using hf
      exact sub_ne_zero.mp ((Finset.prod_ne_zero_iff.mp this) p (Finset.mem_univ _))
    refine ⟨?_, ?_⟩
    · intro v w hvw
      by_contra hne
      let p : Pair F := ⟨(v, w), hne, congrArg Prod.fst hvw⟩
      exact hn p (congrFun (congrArg Prod.snd hvw) (h p))
    · intro c e
      simpa only [piece, Equiv.symm_apply_apply, eval_edgeEquation] using
        hg (Fintype.equivFin (Fin a × E) (c, e))
  · rintro ⟨hi, he⟩
    have hd (p : Pair F) : ∃ j, node F a b d x y p.val.1 j ≠
        node F a b d x y p.val.2 j := by
      by_contra hh
      push Not at hh
      exact p.property.1 (hi (Prod.ext p.property.2 (funext hh)))
    choose h hh using hd
    refine ⟨piece F a b d h, ⟨h, rfl⟩, ?_, ?_⟩
    · intro i
      simpa only [piece, eval_edgeEquation] using
        he ((Fintype.equivFin (Fin a × E)).symm i).1
          ((Fintype.equivFin (Fin a × E)).symm i).2
    · simpa only [piece, map_prod, map_sub, eval_coordinate] using
        Finset.prod_ne_zero_iff.mpr (fun p _ ↦ sub_ne_zero.mpr (hh p))


def rootSet : Finset V := by
  classical
  exact Finset.univ.filter F.root

omit [Fintype E] in
@[simp] theorem mem_rootSet (v : V) : v ∈ rootSet F ↔ F.root v := by
  classical
  simp [rootSet]

omit [Fintype E] in
@[simp] theorem card_rootSet : (rootSet F).card = Fintype.card F.Root := by
  classical
  simp [rootSet, Fintype.card_subtype]

/-- A point of any fiber power supplies an actual incidence chart. No rank
hypothesis is part of this construction. -/
def chart {s : ℕ} (x : ParamFin F a b d → K) (ys : Fin s → Fiber F b → K)
    (hy : ∀ i, ys i ∈ GeometricPoints (data F a b d) (eval₂Hom (Int.castRingHom K) x)) :
    RootedEmbeddingIncidenceChart (FiberPowerPoint x ys)
      F.net.src F.net.dst (rootSet F) a b d s where
  roots r := (F.color r.val, fun j ↦
    x (paramEquiv F a b d (.inr (⟨r.val, (mem_rootSet F r.val).mp r.property⟩, j))))
  copies i := tagged F a b d x (ys i)
  injective i := ((mem_data_iff F a b d x (ys i)).mp (hy i)).1
  rootAgreement i v hv := by
    have hr := (mem_rootSet F v).mp hv
    refine Prod.ext (by rfl) ?_
    funext j
    exact dif_pos hr
  leftSide i e := F.src_color e
  rightSide i e := F.dst_color e
  coefficients := coefficients F a b d x
  equations c i e := ((mem_data_iff F a b d x (ys i)).mp (hy i)).2 c e
  coordinates := by
    classical
    rintro _ ⟨p, rfl⟩
    cases p with
    | inl p =>
        obtain ⟨q, rfl⟩ := (paramEquiv F a b d).surjective p
        cases q with
        | inl c => exact ⟨.inl c, rfl⟩
        | inr r =>
            refine ⟨.inr (.inl (⟨r.1.val, (mem_rootSet F _).mpr r.1.property⟩, r.2)), rfl⟩
    | inr p =>
        refine ⟨.inr (.inr (p.1, p.2.1.val, p.2.2)), ?_⟩
        simp [embeddingIncidencePoint, tagged, node, p.2.1.property, FiberPowerPoint]

/-- Balance is transferred from the ordinary edge-indexed frame to the
incident-edge sets used by the geometric theorem. -/
theorem balance (hB : F.Balanced) (S : Finset V) (hS : Disjoint S (rootSet F)) :
    F.b * S.card ≤ F.a * (incidentEdgeSet F.net.src F.net.dst S).card := by
  have h := hB S (by
    intro v hv hr
    exact Finset.disjoint_left.mp hS hv ((mem_rootSet F v).mpr hr))
  exact_mod_cast h

/-- G2 for the concrete, fixed integer embedding family. -/
theorem rankLE (k : Type*) [Field k] (hB : F.Balanced) (s : ℕ)
    (hd : s * Fintype.card E - 1 ≤ d) :
    FiberPowerRankLE k (data F F.a F.b d) s
      (F.a * Fintype.card (BoundedMonomial (Fin F.b ⊕ Fin F.b) d) +
        F.b * Fintype.card F.Root) := by
  rw [← card_rootSet F]
  apply FiberPowerRankLE.of_rooted_embedding_charts F.net.src F.net.dst
    (fun e e' h ↦ F.net.unique e e' (Or.inl ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩))
    (rootSet F) (balance F hB) hd
  intro L _ _ _ x ys hy
  exact ⟨chart F F.a F.b d x ys hy⟩

/-- The moment order is one more than the number of root coordinates. -/
def order : ℕ := F.b * Fintype.card F.Root + 1
def degree : ℕ := order F * F.b
def coefficientCount : ℕ := F.a *
  Fintype.card (BoundedMonomial (Fin F.b ⊕ Fin F.b) (degree F))
def family := data F F.a F.b (degree F)
def badConstant : ℕ := constructiblePointBound (infiniteFiberData (family F))
def cutoff : ℕ := finiteFiberBound (family F)

/-- The bad parameter locus has codimension at least one in coefficient
space after all root coordinates have been counted. The constant is fixed
over ℤ and is independent of the characteristic and field size. -/
theorem bad_count (hB : F.Balanced) (K : Type*) [Field K] [Fintype K] :
    (GeometricPoints (infiniteFiberData (family F)) (Int.castRingHom K)).ncard ≤
      badConstant F * Nat.card K ^ (coefficientCount F - 1) := by
  let k := (⊥ : Subfield K)
  have h := infiniteFiberData_count_le
    (rankLE F (degree F) k hB (order F) (by
      unfold degree RootedGraph.Frame.b
      omega)) K
  have he : F.a * Fintype.card (BoundedMonomial (Fin F.b ⊕ Fin F.b) (degree F)) +
      F.b * Fintype.card F.Root - order F = coefficientCount F - 1 := by
    unfold order coefficientCount
    omega
  simpa only [family, badConstant, he] using h

end EmbeddingFamily
end Erdos571Lower
