import Submission.Graph.GenericFibersCounting
import Submission.Graph.GenericFibersExclusion

/-!
# The algebraic lower-bound certificate for balanced rooted graphs

For a balanced rooted graph with positive nonroot and edge counts, some positive
power has a polynomial avoidance certificate.  The degree is
`edges * (edges * roots + 1)` and is chosen before the power.  The coefficient
field is explicitly the algebraic closure of the fraction field of the polynomial
ring on all coefficient variables over `ZMod 2`.

We take a finite union over all proper two-colorings instead of using a separate
connectedness/orientation lemma.  Consequently the result is stronger than the
connected, both-colors case: no connectedness, root-positivity, or both-colors
hypothesis is needed for the certificate itself.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Erdos571Proof.GenericFibers

open PolynomialSampling Constructible
attribute [local instance] Classical.propDecidable

/-- The generic coefficient field, an explicit Type-0 algebraically closed field. -/
abbrev CoefficientField (a b d : ℕ) :=
  AlgebraicClosure (FractionRing (MvPolynomial (CoefficientIndex a (2 * b) d) (ZMod 2)))

/-- Each box coefficient is a different rational-function variable. -/
def genericCoefficients (a b d : ℕ) : Coefficients (CoefficientField a b d) a (2 * b) d :=
  fun j => algebraMap (MvPolynomial (CoefficientIndex a (2 * b) d) (ZMod 2))
    (CoefficientField a b d) (MvPolynomial.X j)

theorem genericCoefficients_independent (a b d : ℕ) :
    AlgebraicIndependent (ZMod 2) (genericCoefficients a b d) := by
  let P := MvPolynomial (CoefficientIndex a (2 * b) d) (ZMod 2)
  let Q := FractionRing P
  have hinj : Function.Injective (algebraMap P (CoefficientField a b d)) := by
    rw [IsScalarTower.algebraMap_eq P Q (CoefficientField a b d)]
    exact (algebraMap Q (CoefficientField a b d)).injective.comp (IsFractionRing.injective P Q)
  exact (MvPolynomial.algebraicIndependent_X (CoefficientIndex a (2 * b) d) (ZMod 2)).map'
    (f := IsScalarTower.toAlgHom (ZMod 2) P (CoefficientField a b d)) hinj

section UniformBound

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [IsAlgClosed K]

/-- The sum is finite and keeps every coloring and every root parameter.
The addition of one makes the avoided power positive. -/
def powerThreshold (F : RootedGraph)
    (c : Coefficients K F.nonroots (2 * F.edges) (degree F)) : ℕ :=
  (∑ χ : F.graph.Coloring (Fin 2), finiteFiberBound (rootedData F χ c)) + 1

/-- Uniform finite bounds exclude an actual ordinary copy of a rooted power.
Different labelled copies may induce different proper colorings; all are counted. -/
theorem generic_power_free (F : RootedGraph) (hF : F.Balanced) (ha : 0 < F.nonroots)
    (c : Coefficients K F.nonroots (2 * F.edges) (degree F))
    (hc : AlgebraicIndependent k c) :
    (F.power (powerThreshold F c)).Free (PolynomialGraph.graph c) := by
  classical
  rintro ⟨f⟩
  let t := powerThreshold F c
  let w : Fin F.roots × Fin F.edges → K :=
    fun p => PolynomialGraph.coordinates (f (.inl p.1)) p.2
  let g (i : Fin t) : F.graph.Copy (PolynomialGraph.graph c) := f.comp (F.powerLift i)
  let χ (i : Fin t) : F.graph.Coloring (Fin 2) := (PolynomialGraph.coloring c).comp (g i).toHom
  let x (i : Fin t) : Fin F.nonroots × Fin F.edges → K :=
    fun p => PolynomialGraph.coordinates (g i (.inr p.1)) p.2
  have he (i : Fin t) (v : F.Vertex) :
      tag (χ i v) (rootedCoordinates F w (x i) v) = g i v := by
    cases v with
    | inl r => exact tag_side_coordinates (f (.inl r))
    | inr u => exact tag_side_coordinates (g i (.inr u))
  have hmem (i : Fin t) : x i ∈ fiber (rootedData F (χ i) c) w := by
    apply (mem_rootedFiber_iff F (χ i) c w (x i)).mpr
    change IsPlacement F.graph (χ i) c (rootedCoordinates F w (x i))
    constructor
    · intro u v h
      apply (g i).injective
      change g i u = g i v
      rw [← he i u, ← he i v]
      exact h
    · intro u v h
      rw [he, he]
      exact (g i).toHom.map_rel h
  have hfin (ψ : F.graph.Coloring (Fin 2)) : (fiber (rootedData F ψ c) w).Finite :=
    rooted_fiber_finite F hF c hc ψ w
  let (ψ : F.graph.Coloring (Fin 2)) : Fintype (fiber (rootedData F ψ c) w) := (hfin ψ).fintype
  let T := Σ ψ : F.graph.Coloring (Fin 2), fiber (rootedData F ψ c) w
  let q : Fin t → T := fun i => ⟨χ i, ⟨x i, hmem i⟩⟩
  have hq : Function.Injective q := by
    intro i j hij
    have hχ : χ i = χ j := congrArg Sigma.fst hij
    have hx : x i = x j := congrArg (fun p : T => p.2.val) hij
    let u : Fin F.nonroots := ⟨0, ha⟩
    have hs : PolynomialGraph.side (g i (.inr u)) = PolynomialGraph.side (g j (.inr u)) :=
      congrArg (fun ψ : F.graph.Coloring (Fin 2) => ψ (.inr u)) hχ
    have hv : PolynomialGraph.coordinates (g i (.inr u)) =
        PolynomialGraph.coordinates (g j (.inr u)) := by
      funext l
      exact congrFun hx (u, l)
    have hvertices : (Sum.inr (i, u) : F.PowerVertex t) = Sum.inr (j, u) :=
      f.injective (vertex_eq_of_side_coordinates hs hv)
    exact congrArg Prod.fst (Sum.inr_injective hvertices)
  have hcard (ψ : F.graph.Coloring (Fin 2)) :
      Fintype.card (fiber (rootedData F ψ c) w) ≤ finiteFiberBound (rootedData F ψ c) := by
    have h := fiber_ncard_le (rootedData F ψ c) w (hfin ψ)
    rwa [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card] at h
  have ht : t ≤ ∑ ψ : F.graph.Coloring (Fin 2), finiteFiberBound (rootedData F ψ c) := by
    calc
      t = Fintype.card (Fin t) := by simp
      _ ≤ Fintype.card T := Fintype.card_le_of_injective q hq
      _ = ∑ ψ : F.graph.Coloring (Fin 2), Fintype.card (fiber (rootedData F ψ c) w) :=
        Fintype.card_sigma
      _ ≤ _ := Finset.sum_le_sum (fun ψ _ => hcard ψ)
  have ht' : t = (∑ ψ : F.graph.Coloring (Fin 2), finiteFiberBound (rootedData F ψ c)) + 1 := rfl
  omega

end UniformBound

/-- Central algebraic lower-route theorem, in a stronger form than needed by
connected balanced constructions.  Every hypothesis concerns only the finite
rooted graph; the certificate has no residual genericity assumption. -/
theorem exists_power_certificate (F : RootedGraph) (hF : F.Balanced)
    (ha : 0 < F.nonroots) (hb : 0 < F.edges) :
    ∃ t : ℕ, 1 ≤ t ∧ HasPolynomialCertificate (F.power t) F.nonroots F.edges := by
  let c := genericCoefficients F.nonroots F.edges (degree F)
  have hc : AlgebraicIndependent (ZMod 2) c := genericCoefficients_independent _ _ _
  have hd : 1 ≤ degree F := by
    exact Nat.succ_le_of_lt (Nat.mul_pos hb (Nat.succ_pos _))
  refine ⟨powerThreshold F c, Nat.succ_le_succ (Nat.zero_le _), ?_⟩
  exact certificate_of_generic_free (F.power (powerThreshold F c)) hd c hc
    (generic_power_free F hF ha c hc)

end GenericFibers

namespace RootedGraph

/-- The requested certificate for balanced connected independently rooted
bipartite graphs.  The proof in fact needs only positivity of nonroots and edges. -/
theorem balanced_hasPolynomialCertificate (F : RootedGraph) (hF : F.Balanced)
    (_hr : 0 < F.roots) (ha : 0 < F.nonroots) (hab : F.nonroots ≤ F.edges)
    (_hconn : F.graph.Connected) (_hcolors : F.BothColors) :
    ∃ t : ℕ, 1 ≤ t ∧ HasPolynomialCertificate (F.power t) F.nonroots F.edges :=
  GenericFibers.exists_power_certificate F hF ha (lt_of_lt_of_le ha hab)

/-- The same coefficient hypersurface excludes all larger powers. -/
theorem polynomialCertificate_power_mono (F : RootedGraph) {s t a b : ℕ}
    (hst : s ≤ t) (h : HasPolynomialCertificate (F.power s) a b) :
    HasPolynomialCertificate (F.power t) a b := by
  obtain ⟨d, hd, Δ, hΔ, hfree⟩ := h
  refine ⟨d, hd, Δ, hΔ, ?_⟩
  intro K _ _ c hΔ' hcopy
  obtain ⟨f⟩ := hcopy
  exact hfree K c hΔ' ⟨f.comp (F.powerCopy (Fin.castLEEmb hst))⟩

/-- All sufficiently large powers admit the actual universal certificate. -/
theorem balanced_hasPolynomialCertificate_eventually (F : RootedGraph) (hF : F.Balanced)
    (hr : 0 < F.roots) (ha : 0 < F.nonroots) (hab : F.nonroots ≤ F.edges)
    (hconn : F.graph.Connected) (hcolors : F.BothColors) :
    ∃ t₀ : ℕ, 1 ≤ t₀ ∧ ∀ t : ℕ, t₀ ≤ t →
      HasPolynomialCertificate (F.power t) F.nonroots F.edges := by
  obtain ⟨t₀, ht₀, hc⟩ := F.balanced_hasPolynomialCertificate hF hr ha hab hconn hcolors
  exact ⟨t₀, ht₀, fun _ ht => F.polynomialCertificate_power_mono ht hc⟩

end RootedGraph
end Erdos571Proof
