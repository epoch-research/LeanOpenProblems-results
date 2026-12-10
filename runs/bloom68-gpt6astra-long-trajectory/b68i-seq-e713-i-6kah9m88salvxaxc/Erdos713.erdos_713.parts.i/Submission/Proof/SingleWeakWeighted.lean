import Submission.Proof.SingleWeakEndpoint
import Submission.Proof.SingleWeakBernoulli

/-! Unconditional fixed-width SINGLE-weak mass law on arbitrary coherent
physical-edge factors, with the original frozen B and full-root Z unchanged. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Finset WeakSector
open scoped Classical
namespace SingleWeak
attribute [local instance 2000] WeakSector.graphDecidable WeakSector.samplingFintype
universe u

/-- Uniform fixed-R law. No quantitative relation between u and a growing R
is asserted. The original carrier, including isolates, is used in every sample. -/
theorem weighted_product_single_weak (D k R ε : ℝ)
    (hD : 0 < D) (hk : 0 < k) (hε : 0 < ε) :
    ∃ u : ℝ, 0 < u ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ (V : Type u) [Fintype V] (G : SimpleGraph V),
      N ≤ Fintype.card V → (∀ v, (G.degree v : ℝ) ≤ D*Real.sqrt (Fintype.card V)) → F160.graph.Free G →
      ∀ (B : Set (Sym2 V)) (t : Sym2 V → ℝ), (∀ e, 0 ≤ t e) → (∀ e, t e ≤ 1) →
      OffBMesocap G B (u*Real.sqrt (Fintype.card V)) →
      singleMass G t B R (k/Real.sqrt (Fintype.card V)) ≤ ε*(Fintype.card V : ℝ)*Real.sqrt (Fintype.card V) := by
  let ζ := ε/(2*k)
  have hζ : 0 < ζ := by dsimp [ζ]; positivity
  obtain ⟨u₀,hu,N,hN0,hN⟩ := selective_physical_single_square_forcing.{u} D (singleSamplingCap R) ζ hD hζ
  refine ⟨u₀,hu,N,hN0,?_⟩
  intro V _ G hn hdeg hfree B t h0 h1 hcap
  let n : ℝ := Fintype.card V
  let s := Real.sqrt n
  have hnR : 0 < n := by
    have hn0 : 0 < Fintype.card V := lt_of_lt_of_le (by omega : 0 < N) hn
    change (0 : ℝ) < Fintype.card V
    exact_mod_cast hn0
  have hs : 0 < s := Real.sqrt_pos.2 hnR
  have hss : s^2 = n := Real.sq_sqrt hnR.le
  let μ := edgeLaw t h0 h1
  let L (ω : Sym2 V → Bool) : ℝ :=
    (physicalSquares (sampledGraph G ω) (sampledGraph G ω) (singleSamplingCap R) (u₀*s)).card
  have hLC (ω : Sym2 V → Bool) : L ω < ζ*n^2 := by
    apply lt_of_not_ge
    intro hcount
    have hHdeg (v : V) : ((sampledGraph G ω).degree v : ℝ) ≤ D*s :=
      (show ((sampledGraph G ω).degree v : ℝ) ≤ G.degree v by
        exact_mod_cast (sampledGraph G ω).degree_le_of_le (sampledGraph_le G ω)).trans (hdeg v)
    obtain ⟨f⟩ := hN V (sampledGraph G ω) hn hHdeg hcount
    exact hfree ⟨(SimpleGraph.Copy.ofLE (sampledGraph G ω) G (sampledGraph_le G ω)).comp f⟩
  have hmean : μ.expect L ≤ ζ*n^2 := by
    rw [← μ.expect_const (ζ*n^2)]
    exact μ.expect_mono (fun ω => (hLC ω).le)
  have hmass := singleMass_le_two_mul_expected G t h0 h1 B R (u₀*s) (k/s) hcap (by positivity)
  calc
    _ ≤ 2*(k/s)*μ.expect L := hmass
    _ ≤ 2*(k/s)*(ζ*n^2) := mul_le_mul_of_nonneg_left hmean (by positivity)
    _ = ε*n*s := by
      dsimp [ζ]
      rw [← hss]
      field_simp

variable {V : Type*} [Fintype V]

lemma pairZ_congr_on_edges (G : SimpleGraph V) (t t' : Sym2 V → ℝ)
    (ht : ∀ e ∈ G.edgeFinset, t e = t' e) (x y : V) : pairZ G t x y = pairZ G t' x y := by
  apply sum_congr rfl
  intro z hz
  have hx : s(x,z) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.2 ((G.mem_neighborFinset x z).1 (mem_inter.1 hz).1)
  have hy : s(y,z) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.2 ((G.mem_neighborFinset y z).1 (mem_inter.1 hz).2)
  rw [ht _ hx,ht _ hy]

lemma diagonalZ_congr_on_edges (G : SimpleGraph V) (t t' : Sym2 V → ℝ)
    (ht : ∀ e ∈ G.edgeFinset, t e = t' e) (p : Sym2 V) : diagonalZ G t p = diagonalZ G t' p := by
  induction p using Sym2.ind with
  | _ x y => exact pairZ_congr_on_edges G t t' ht x y

lemma singleKey_congr_on_edges (G : SimpleGraph V) (t t' : Sym2 V → ℝ)
    (ht : ∀ e ∈ G.edgeFinset, t e = t' e) (R : ℝ) (q : SquareKey V) : singleKey G t R q = singleKey G t' R q := by
  induction q using Sym2.ind with
  | _ p q =>
    change (diagonalZ G t p ≤ R ∨ diagonalZ G t q ≤ R) = (diagonalZ G t' p ≤ R ∨ diagonalZ G t' q ≤ R)
    rw [diagonalZ_congr_on_edges G t t' ht p,diagonalZ_congr_on_edges G t t' ht q]

lemma squareProduct_congr_on_edges (G : SimpleGraph V) (t t' : Sym2 V → ℝ)
    (ht : ∀ e ∈ G.edgeFinset, t e = t' e) {q : SquareKey V} (hq : q ∈ squares G) :
    squareProduct t q = squareProduct t' q := prod_congr rfl (fun e he => ht e (square_edges_subset G hq he))

lemma singleSquares_congr_on_edges (G : SimpleGraph V) (t t' : Sym2 V → ℝ)
    (ht : ∀ e ∈ G.edgeFinset, t e = t' e) (B : Set (Sym2 V)) (R : ℝ) :
    singleSquares G t B R = singleSquares G t' B R := by
  ext q
  simp only [singleSquares,mem_filter,singleKey_congr_on_edges G t t' ht]

lemma singleMass_congr_on_edges (G : SimpleGraph V) (t t' : Sym2 V → ℝ)
    (ht : ∀ e ∈ G.edgeFinset, t e = t' e) (B : Set (Sym2 V)) (R b : ℝ) :
    singleMass G t B R b = singleMass G t' B R b := by
  unfold singleMass
  rw [singleSquares_congr_on_edges G t t' ht B R]
  apply sum_congr rfl
  intro q hq
  rw [squareProduct_congr_on_edges G t t' ht (mem_filter.1 hq).1]

noncomputable def restrictFactors (G : SimpleGraph V) (t : Sym2 V → ℝ) (e : Sym2 V) : ℝ :=
  if e ∈ G.edgeFinset then t e else 0

/-- TARGET 2. Factor bounds are required ONLY on actual physical edges.
B may be any frozen relation; there is no heredity, activity, or optimality
premise. Every original common root contributes to the full Z normalizer. -/
theorem weighted_product_single_weak_on_edges (D k R ε : ℝ)
    (hD : 0 < D) (hk : 0 < k) (hε : 0 < ε) :
    ∃ u : ℝ, 0 < u ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ (V : Type u) [Fintype V] (G : SimpleGraph V),
      N ≤ Fintype.card V → (∀ v, (G.degree v : ℝ) ≤ D*Real.sqrt (Fintype.card V)) → F160.graph.Free G →
      ∀ (B : Set (Sym2 V)) (t : Sym2 V → ℝ),
        (∀ e ∈ G.edgeFinset, 0 ≤ t e) → (∀ e ∈ G.edgeFinset, t e ≤ 1) →
        OffBMesocap G B (u*Real.sqrt (Fintype.card V)) →
        singleMass G t B R (k/Real.sqrt (Fintype.card V)) ≤ ε*(Fintype.card V : ℝ)*Real.sqrt (Fintype.card V) := by
  obtain ⟨u₀,hu,N,hN0,hN⟩ := weighted_product_single_weak.{u} D k R ε hD hk hε
  refine ⟨u₀,hu,N,hN0,?_⟩
  intro V _ G hn hdeg hfree B t h0 h1 hcap
  let t' := restrictFactors G t
  have ht : ∀ e ∈ G.edgeFinset, t e = t' e := by intro e he; simp [t',restrictFactors,he]
  have ht0 : ∀ e, 0 ≤ t' e := by intro e; dsimp [t',restrictFactors]; split_ifs with h <;> first | exact h0 e h | norm_num
  have ht1 : ∀ e, t' e ≤ 1 := by intro e; dsimp [t',restrictFactors]; split_ifs with h <;> first | exact h1 e h | norm_num
  rw [singleMass_congr_on_edges G t t' ht B R]
  exact hN V G hn hdeg hfree B t' ht0 ht1 hcap

theorem weighted_product_single_weak_maxDegree (D k R ε : ℝ)
    (hD : 0 < D) (hk : 0 < k) (hε : 0 < ε) :
    ∃ u : ℝ, 0 < u ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ (V : Type u) [Fintype V] (G : SimpleGraph V),
      N ≤ Fintype.card V → (G.maxDegree : ℝ) ≤ D*Real.sqrt (Fintype.card V) → F160.graph.Free G →
      ∀ (B : Set (Sym2 V)) (t : Sym2 V → ℝ),
        (∀ e ∈ G.edgeFinset, 0 ≤ t e) → (∀ e ∈ G.edgeFinset, t e ≤ 1) →
        OffBMesocap G B (u*Real.sqrt (Fintype.card V)) →
        singleMass G t B R (k/Real.sqrt (Fintype.card V)) ≤ ε*(Fintype.card V : ℝ)*Real.sqrt (Fintype.card V) := by
  obtain ⟨u₀,hu,N,hN0,hN⟩ := weighted_product_single_weak_on_edges.{u} D k R ε hD hk hε
  refine ⟨u₀,hu,N,hN0,?_⟩
  intro V _ G hn hdeg
  exact hN V G hn (fun v => (show (G.degree v : ℝ) ≤ G.maxDegree by exact_mod_cast G.degree_le_maxDegree v).trans hdeg)

/-- Exact logical target aliases, not hypotheses or conditional frameworks. -/
theorem physical_law (D : ℝ) (C : ℕ) (ζ : ℝ) (hD : 0 < D) (hζ : 0 < ζ) : PhysicalLaw.{u} D C ζ :=
  selective_physical_single_square_forcing D C ζ hD hζ

theorem weighted_law (D k R ε : ℝ) (hD : 0 < D) (hk : 0 < k) (hε : 0 < ε) : WeightedLaw.{u} D k R ε := by
  obtain ⟨u₀,hu,N,hN0,hN⟩ := weighted_product_single_weak_on_edges.{u} D k R ε hD hk hε
  refine ⟨u₀,hu,N,hN0,?_⟩
  intro V _ G B t hn hfree hdeg ht hcap
  exact hN V G hn hdeg hfree B t (fun e he => (ht e he).1) (fun e he => (ht e he).2) hcap

end SingleWeak
