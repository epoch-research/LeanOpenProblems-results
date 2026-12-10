import Submission.PolynomialGraph
import Mathlib.Algebra.MvPolynomial.SchwartzZippel

/-!
# Density of polynomial graphs away from a coefficient hypersurface

The coefficient distribution is finite and uniform. Interpolation at one and
at two distinct points gives the exact first and second moments; Schwartz--Zippel
then leaves a dense graph outside any fixed nonzero coefficient hypersurface.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

open scoped BigOperators Classical

namespace TuranLower.PolynomialGraph

variable (F : Turan.RootedGraph)

/-- Simultaneous evaluation of all independent polynomial blocks. -/
def allEvaluation {K ι : Type*} [Field K] [Fintype ι]
    (x : ι → Coord F → K) : (CoeffIndex F → K) →ₗ[K] (Fin F.a × ι → K) where
  toFun C ij := evaluate F C ij.1 (x ij.2)
  map_add' C C' := by
    funext ij
    simp [evaluate, add_mul, Finset.sum_add_distrib]
  map_smul' k C := by
    funext ij
    simp [evaluate, mul_assoc, Finset.mul_sum]

theorem allEvaluation_surjective {K ι : Type*} [Field K] [Fintype ι]
    (x : ι → Coord F → K) (hx : Function.Injective x)
    (hD : Fintype.card ι - 1 ≤ degree F) :
    Function.Surjective (allEvaluation F x) := by
  classical
  intro values
  have hs := evaluationMatrix_surjective F x hx hD
  choose c hc using fun i : Fin F.a => hs (fun j => values (i, j))
  refine ⟨fun im => c im.1 im.2, ?_⟩
  funext ij
  have h := congrFun (hc ij.1) ij.2
  simpa [allEvaluation, evaluate, evaluationMatrix, Matrix.mulVec, dotProduct,
    mul_comm] using h

/-- Exact uniformity of the evaluations, with the count expressed in the reals. -/
theorem evaluation_zero_count {K ι : Type*} [Field K] [Fintype K] [Fintype ι]
    (x : ι → Coord F → K) (hx : Function.Injective x)
    (hD : Fintype.card ι - 1 ≤ degree F) :
    (Fintype.card {C : CoeffIndex F → K // ∀ i j, evaluate F C i (x j) = 0} : ℝ) =
      Fintype.card (CoeffIndex F → K) / (Fintype.card K : ℝ) ^ (F.a * Fintype.card ι) := by
  classical
  have h := TuranLower.surjective_linear_fiber_count (allEvaluation F x)
    (allEvaluation_surjective F x hx hD) 0
  have heq : {C : CoeffIndex F → K // allEvaluation F x C = 0} ≃
      {C : CoeffIndex F → K // ∀ i j, evaluate F C i (x j) = 0} :=
    Equiv.subtypeEquivRight fun C => by
      simp [funext_iff, allEvaluation, Prod.forall]
  rw [Nat.card_congr heq] at h
  simp only [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_prod,
    Fintype.card_fin] at h
  have hq : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  apply (eq_div_iff (pow_pos hq _).ne').mpr
  exact_mod_cast (by simpa [Fintype.card_fun, mul_comm] using h.symm :
    Fintype.card {C : CoeffIndex F → K // ∀ i j, evaluate F C i (x j) = 0} *
      Fintype.card K ^ (F.a * Fintype.card ι) = Fintype.card (CoeffIndex F → K))

/-- A potential edge is a point in the product of the two affine spaces. -/
abbrev PotentialEdge (K : Type*) := (Fin F.b → K) × (Fin F.b → K)

/-- The edge indicator, regarded as a real-valued random variable. -/
def edgeIndicator {K : Type*} [Field K] (C : CoeffIndex F → K)
    (e : PotentialEdge F K) : ℝ :=
  if EdgeCondition F C e.1 e.2 then 1 else 0

@[simp] theorem edgeIndicator_sq {K : Type*} [Field K]
    (C : CoeffIndex F → K) (e : PotentialEdge F K) :
    edgeIndicator F C e ^ 2 = edgeIndicator F C e := by
  classical
  unfold edgeIndicator
  split_ifs <;> norm_num

theorem sum_edgeIndicator {K : Type*} [Field K] [Fintype K]
    (e : PotentialEdge F K) :
    ∑ C : CoeffIndex F → K, edgeIndicator F C e =
      (Fintype.card K : ℝ)⁻¹ ^ F.a * Fintype.card (CoeffIndex F → K) := by
  classical
  have h := evaluation_zero_count F (fun _ : Unit => pairPoint F e.1 e.2)
    (fun _ _ _ => Subsingleton.elim _ _) (by simp)
  have heq : {C : CoeffIndex F → K // ∀ (i : Fin F.a) (j : Unit),
      evaluate F C i (pairPoint F e.1 e.2) = 0} ≃
      {C : CoeffIndex F → K // EdgeCondition F C e.1 e.2} := by
    exact Equiv.subtypeEquivRight fun C => by simp [EdgeCondition]
  simp only [← Nat.card_eq_fintype_card] at h
  rw [Nat.card_congr heq] at h
  simp only [Nat.card_eq_fintype_card] at h
  simpa [edgeIndicator, Fintype.card_subtype, inv_pow, div_eq_mul_inv, mul_comm] using h


/-- Distinct potential edges have independent zero-evaluation events. -/
theorem sum_edgeIndicator_mul {K : Type*} [Field K] [Fintype K]
    (hD : 1 ≤ degree F) {e f : PotentialEdge F K} (hef : e ≠ f) :
    ∑ C : CoeffIndex F → K, edgeIndicator F C e * edgeIndicator F C f =
      ((Fintype.card K : ℝ)⁻¹ ^ F.a) ^ 2 * Fintype.card (CoeffIndex F → K) := by
  classical
  have hpoints : pairPoint F e.1 e.2 ≠ pairPoint F f.1 f.2 :=
    fun h => hef (pairPoint_injective F h)
  let x : Bool → Coord F → K := fun b =>
    if b then pairPoint F f.1 f.2 else pairPoint F e.1 e.2
  have hx : Function.Injective x := by
    intro b c h
    cases b <;> cases c <;> simp_all [x, Ne.symm hpoints]
  have h := evaluation_zero_count F x hx (by simpa using hD)
  have heq : {C : CoeffIndex F → K // ∀ i j, evaluate F C i (x j) = 0} ≃
      {C : CoeffIndex F → K // EdgeCondition F C e.1 e.2 ∧ EdgeCondition F C f.1 f.2} :=
    Equiv.subtypeEquivRight fun C => by
      simp [x, EdgeCondition, Bool.forall_bool, forall_and]
  simp only [← Nat.card_eq_fintype_card] at h
  rw [Nat.card_congr heq] at h
  simp only [Nat.card_eq_fintype_card] at h
  have hprod (C : CoeffIndex F → K) :
      edgeIndicator F C e * edgeIndicator F C f =
        if EdgeCondition F C e.1 e.2 ∧ EdgeCondition F C f.1 f.2 then (1 : ℝ) else 0 := by
    by_cases he : EdgeCondition F C e.1 e.2 <;>
      by_cases hf : EdgeCondition F C f.1 f.2 <;> simp [edgeIndicator, he, hf]
  simp_rw [hprod]
  simpa [Fintype.card_subtype, inv_pow, div_eq_mul_inv, mul_comm, ← pow_mul] using h

/-- The elementary finite second-moment computation for pairwise independent
indicators. No measure-theoretic probability convention is needed. -/
theorem finite_indicator_second_moment {Ω I : Type*} [Fintype Ω] [Fintype I]
    (Y : Ω → I → ℝ) (p : ℝ)
    (hY : ∀ ω i, Y ω i ^ 2 = Y ω i)
    (hfirst : ∀ i, ∑ ω, Y ω i = p * Fintype.card Ω)
    (hpair : ∀ i j, i ≠ j → ∑ ω, Y ω i * Y ω j = p ^ 2 * Fintype.card Ω) :
    ∑ ω, ((∑ i, Y ω i) - Fintype.card I * p) ^ 2 ≤
      (Fintype.card I * p) * Fintype.card Ω := by
  classical
  let Z : Ω → I → ℝ := fun ω i => Y ω i - p
  have hcross (i j : I) (hij : i ≠ j) : ∑ ω, Z ω i * Z ω j = 0 := by
    simp only [Z]
    simp_rw [sub_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, hfirst, hpair i j hij, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    ring
  have hdiag (i : I) : ∑ ω, Z ω i * Z ω i ≤ p * Fintype.card Ω := by
    have hid (ω : Ω) : Z ω i * Z ω i = (1 - 2 * p) * Y ω i + p ^ 2 := by
      dsimp [Z]
      nlinarith [hY ω i]
    simp_rw [hid, Finset.sum_add_distrib, ← Finset.mul_sum, hfirst,
      Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    have hn : (0 : ℝ) ≤ Fintype.card Ω := Nat.cast_nonneg _
    nlinarith [sq_nonneg p, mul_nonneg (sq_nonneg p) hn]
  have hsquare (ω : Ω) : ((∑ i, Y ω i) - Fintype.card I * p) ^ 2 =
      ∑ i, ∑ j, Z ω i * Z ω j := by
    have hz : (∑ i, Y ω i) - Fintype.card I * p = ∑ i, Z ω i := by
      simp [Z, Finset.sum_sub_distrib]
    rw [hz, pow_two, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  simp_rw [hsquare]
  calc
    _ = ∑ i, ∑ j, ∑ ω, Z ω i * Z ω j := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = ∑ i, ∑ ω, Z ω i * Z ω i := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_eq_single i
      · intro j _ hji
        exact hcross i j hji.symm
      · simp
    _ ≤ ∑ _i : I, p * Fintype.card Ω := Finset.sum_le_sum fun i _ => hdiag i
    _ = _ := by simp [mul_assoc]

/-- The sum of indicators counts actual unordered graph edges, once each. -/
theorem card_edges_eq_sum {K : Type*} [Field K] [Fintype K]
    (C : CoeffIndex F → K) :
    ((graph F C).edgeFinset.card : ℝ) = ∑ e : PotentialEdge F K, edgeIndicator F C e := by
  classical
  let f : {e : PotentialEdge F K // EdgeCondition F C e.1 e.2} →
      Turan.OrientedEdge (graph F C) Prod.fst := fun e =>
    ⟨((false, e.val.1), (true, e.val.2)),
      (graph_adj_left_right F C _ _).mpr e.property, rfl, rfl⟩
  have hf : Function.Bijective f := by
    constructor
    · intro e e' h
      apply Subtype.ext
      exact congrArg (fun z : Turan.OrientedEdge (graph F C) Prod.fst =>
        (z.val.1.2, z.val.2.2)) h
    · rintro ⟨⟨⟨cx, x⟩, ⟨cy, y⟩⟩, he, hx, hy⟩
      change cx = false at hx
      change cy = true at hy
      subst cx
      subst cy
      exact ⟨⟨(x, y), (graph_adj_left_right F C x y).mp he⟩, rfl⟩
  rw [← Turan.card_orientedEdge (graph F C) Prod.fst (proper F C),
    ← Fintype.card_of_bijective hf]
  simp [edgeIndicator, Fintype.card_subtype]

/-- The mean edge count is `q^(2b-a)`. -/
theorem mean_identity {K : Type*} [Field K] [Fintype K] (hab : F.a ≤ F.b) :
    (Fintype.card (PotentialEdge F K) : ℝ) * (Fintype.card K : ℝ)⁻¹ ^ F.a =
      (Fintype.card K : ℝ) ^ (2 * F.b - F.a) := by
  have hq : (Fintype.card K : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [pow_sub₀ _ hq (by omega), inv_pow]
  congr 1
  simp [PotentialEdge, pow_mul, sq, mul_pow]

/-- Variance is at most the mean, in unnormalized finite-sum form. -/
theorem edge_second_moment {K : Type*} [Field K] [Fintype K]
    (hF : F.Admissible) :
    ∑ C : CoeffIndex F → K,
      (((graph F C).edgeFinset.card : ℝ) - (Fintype.card K : ℝ) ^ (2 * F.b - F.a)) ^ 2 ≤
        (Fintype.card K : ℝ) ^ (2 * F.b - F.a) * Fintype.card (CoeffIndex F → K) := by
  simpa only [← mean_identity F (K := K) hF.a_le_b, card_edges_eq_sum] using
    finite_indicator_second_moment (edgeIndicator F (K := K))
      ((Fintype.card K : ℝ)⁻¹ ^ F.a) (edgeIndicator_sq F)
      (sum_edgeIndicator F) (fun _ _ h => sum_edgeIndicator_mul F (degree_pos F hF) h)

/-- Schwartz--Zippel with arbitrary finite variable indices, in a division-free
cardinality form. -/
theorem zero_count_mul_card_le {σ K : Type*} [Fintype σ] [Field K] [Fintype K]
    (d : MvPolynomial σ K) (hd : d ≠ 0) :
    Fintype.card {C : σ → K // MvPolynomial.eval C d = 0} * Fintype.card K ≤
      d.totalDegree * Fintype.card (σ → K) := by
  classical
  let e : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
  let p := MvPolynomial.rename e d
  have hp : p ≠ 0 := by
    intro hz
    apply hd
    exact MvPolynomial.rename_injective e e.injective (by simpa [p] using hz)
  have hs := MvPolynomial.schwartz_zippel_totalDegree hp (Finset.univ : Finset K)
  simp only [Fintype.piFinset_univ, Finset.card_univ] at hs
  have hq : (0 : ℚ≥0) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  have hmul := (div_le_div_iff₀ (pow_pos hq _) hq).mp hs
  have hn : (Finset.univ.filter fun x : Fin (Fintype.card σ) → K =>
      MvPolynomial.eval x p = 0).card * Fintype.card K ≤
      p.totalDegree * Fintype.card K ^ Fintype.card σ := by exact_mod_cast hmul
  let ec : {x : Fin (Fintype.card σ) → K // MvPolynomial.eval x p = 0} ≃
      {C : σ → K // MvPolynomial.eval C d = 0} :=
    { toFun := fun x => ⟨x.val ∘ e, by simpa [p, MvPolynomial.eval_rename] using x.property⟩
      invFun := fun C => ⟨C.val ∘ e.symm, by simpa [p, MvPolynomial.eval_rename,
        Function.comp_def] using C.property⟩
      left_inv := fun x => by apply Subtype.ext; funext j; simp
      right_inv := fun C => by apply Subtype.ext; funext j; simp }
  have hc := Fintype.card_congr ec
  simp only [Fintype.card_subtype] at hc
  rw [hc] at hn
  have hle := hn.trans (Nat.mul_le_mul_right (Fintype.card K ^ Fintype.card σ)
    (MvPolynomial.totalDegree_rename_le e d))
  simpa only [Fintype.card_subtype, Fintype.card_fun] using hle

/-- Every sufficiently large finite field admits a dense coefficient choice
outside any prescribed nonzero coefficient hypersurface. -/
theorem exists_good_dense {K : Type*} [Field K] [Fintype K]
    (hF : F.Admissible) (d : MvPolynomial (CoeffIndex F) K) (hd : d ≠ 0)
    (hq : d.totalDegree + 4 < Fintype.card K) :
    ∃ C : CoeffIndex F → K, MvPolynomial.eval C d ≠ 0 ∧
      (Fintype.card K : ℝ) ^ (2 * F.b - F.a) / 2 ≤ (graph F C).edgeFinset.card := by
  classical
  let bad : Finset (CoeffIndex F → K) := Finset.univ.filter fun C => MvPolynomial.eval C d = 0
  let μ : ℝ := (Fintype.card K : ℝ) ^ (2 * F.b - F.a)
  have hqpos : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  have hμpos : 0 < μ := pow_pos hqpos _
  have hμq : (Fintype.card K : ℝ) ≤ μ := by
    apply le_self_pow₀ (by exact_mod_cast Fintype.card_pos)
    have := hF.a_le_b
    have := hF.b_pos
    omega
  have hbad : (bad.card : ℝ) * Fintype.card K ≤
      d.totalDegree * (Fintype.card (CoeffIndex F → K) : ℝ) := by
    have h := zero_count_mul_card_le d hd
    have hb : bad.card = Nat.card {C : CoeffIndex F → K // MvPolynomial.eval C d = 0} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [hb]
    simp only [← Nat.card_eq_fintype_card] at h ⊢
    exact_mod_cast h
  have hpartition : (bad.card : ℝ) + Fintype.card {C : CoeffIndex F → K // C ∉ bad} =
      Fintype.card (CoeffIndex F → K) := by
    have h := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun C : CoeffIndex F → K => C ∈ bad)
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.card_univ,
      ← Fintype.card_subtype] at h
    exact_mod_cast h
  have hNpos : (0 : ℝ) < Fintype.card (CoeffIndex F → K) := by
    exact_mod_cast Fintype.card_pos
  have hq' : (d.totalDegree : ℝ) + 4 < Fintype.card K := by exact_mod_cast hq
  have hsize : 4 * (Fintype.card (CoeffIndex F → K) : ℝ) <
      μ * Fintype.card {C : CoeffIndex F → K // C ∉ bad} := by
    have hstrict := mul_lt_mul_of_pos_right hq' hNpos
    have hmono := mul_le_mul_of_nonneg_right hμq
      (show (0 : ℝ) ≤ Fintype.card {C : CoeffIndex F → K // C ∉ bad} by positivity)
    nlinarith
  obtain ⟨C, hC, hlarge⟩ := TuranLower.exists_good_large_of_second_moment bad
    (fun C => ((graph F C).edgeFinset.card : ℝ)) μ hμpos (edge_second_moment F hF) hsize
  exact ⟨C, by simpa [bad] using hC, hlarge⟩

attribute [local instance] ZMod.algebra

/-- Prime-field specialization preserves nonzeroness and the degree bound.
This is the interface used with the characteristic-two escape polynomial. -/
theorem exists_good_dense_char_two {K : Type*} [Field K] [Fintype K] [CharP K 2]
    (hF : F.Admissible) (d : MvPolynomial (CoeffIndex F) (ZMod 2)) (hd : d ≠ 0)
    (hq : d.totalDegree + 4 < Fintype.card K) :
    ∃ C : CoeffIndex F → K, MvPolynomial.aeval C d ≠ 0 ∧
      (Fintype.card K : ℝ) ^ (2 * F.b - F.a) / 2 ≤ (graph F C).edgeFinset.card := by
  let dK := MvPolynomial.map (algebraMap (ZMod 2) K) d
  have hinj := (algebraMap (ZMod 2) K).injective
  have hdK : dK ≠ 0 := by
    intro hz
    apply hd
    exact MvPolynomial.map_injective _ hinj (by simpa [dK] using hz)
  have hdeg : dK.totalDegree = d.totalDegree := by
    simp only [dK, MvPolynomial.totalDegree, MvPolynomial.support_map_of_injective d hinj]
  obtain ⟨C, hC, hlarge⟩ := exists_good_dense F hF dK hdK (by rwa [hdeg])
  refine ⟨C, ?_, hlarge⟩
  simpa only [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq_eval_map] using hC

end TuranLower.PolynomialGraph
