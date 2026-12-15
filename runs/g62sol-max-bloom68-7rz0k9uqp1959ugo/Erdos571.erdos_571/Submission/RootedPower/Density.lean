import Submission.RootedPower.GraphHost
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Coefficient counts for the algebraic host

Uniform sampling is expressed by exact cardinal identities for evaluation fibres. We
use the first two moments as finite sums, so the same density argument works even
when the expected edge count is one. A nonzero guard of total degree `δ` can be
imposed as soon as `q > 8 * δ`.
-/

namespace Erdos571Rooted

noncomputable section

open Function MvPolynomial

abbrev CoefficientVector (K : Type*) (a b d : ℕ) := CoeffIndex a b d → K

private theorem card_subtype_eq_card_filter {Ω : Type*} [Fintype Ω]
    (P : Ω → Prop) [DecidablePred P] :
    Nat.card {x // P x} = (Finset.univ.filter P).card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

private theorem sum_indicator_eq_card {Ω : Type*} [Fintype Ω]
    (P : Ω → Prop) [DecidablePred P] :
    (∑ x, if P x then 1 else 0) = Nat.card {x // P x} := by
  rw [card_subtype_eq_card_filter P, Finset.card_eq_sum_ones, Finset.sum_filter]

/-- The fibres of a surjective linear map have equal cardinality: translation by
an element above the difference of the target values bijects the fibres. -/
private theorem card_mul_card_fiber {K V W : Type*} [Field K]
    [AddCommGroup V] [AddCommGroup W] [Module K V] [Module K W] [Finite V] [Finite W]
    (f : V →ₗ[K] W) (hf : Surjective f) (y : W) :
    Nat.card W * Nat.card {x : V // f x = y} = Nat.card V := by
  let : Fintype W := Fintype.ofFinite W
  have hfibre (z : W) : Nat.card {x : V // f x = z} = Nat.card {x : V // f x = y} := by
    obtain ⟨u, hu⟩ := hf (y - z)
    apply Nat.card_congr
    refine
      { toFun := fun x ↦ ⟨x.val + u, by rw [map_add, x.property, hu]; abel⟩
        invFun := fun x ↦ ⟨x.val - u, by rw [map_sub, x.property, hu]; abel⟩
        left_inv := fun x ↦ Subtype.ext (add_sub_cancel_right x.val u)
        right_inv := fun x ↦ Subtype.ext (sub_add_cancel x.val u) }
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma,
    Nat.card_eq_fintype_card (α := W)]
  simp_rw [hfibre, Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul]

section UniformEvaluation

variable {K : Type*} [Field K] [Finite K] {a b d : ℕ}

/-- Under uniform coefficients, the simultaneous evaluation at distinct points
is uniform on all prescribed output vectors. Surjectivity is supplied by the
bounded-degree interpolation in `edgeEvaluation_surjective`. -/
theorem card_edgeEvaluation_fibre {ι : Type*} [Fintype ι]
    (x : ι → EdgeCoord b → K) (hx : Injective x) (hd : Fintype.card ι - 1 ≤ d)
    (y : ι → Fin a → K) :
    Nat.card K ^ (a * Fintype.card ι) *
      Nat.card {c : CoefficientVector K a b d // edgeEvaluation x c = y} =
      Nat.card (CoefficientVector K a b d) := by
  have h := card_mul_card_fiber (edgeEvaluation (a := a) (d := d) x)
    (edgeEvaluation_surjective x hx hd) y
  rw [Nat.card_fun, Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card (α := ι), ← pow_mul] at h
  exact h

/-- One ordered pair is an edge for exactly a fraction `q⁻ᵃ` of all coefficients. -/
theorem card_edgeVanishing_fibre (p : (Fin b → K) × (Fin b → K)) :
    Nat.card K ^ a * Nat.card {c : CoefficientVector K a b d // EdgeVanishing c p.1 p.2} =
      Nat.card (CoefficientVector K a b d) := by
  let x (_ : Unit) : EdgeCoord b → K := Sum.elim p.1 p.2
  have hx : Injective x := fun _ _ _ ↦ Subsingleton.elim _ _
  have hzero (c : CoefficientVector K a b d) :
      edgeEvaluation x c = 0 ↔ EdgeVanishing c p.1 p.2 := by
    constructor
    · intro h l
      exact congrFun (congrFun h ()) l
    · intro h
      exact funext fun _ ↦ funext h
  rw [← Nat.card_congr (Equiv.subtypeEquivRight hzero)]
  simpa using card_edgeEvaluation_fibre (d := d) x hx (by simp) (0 : Unit → Fin a → K)

/-- Two distinct ordered pairs are both edges for exactly a fraction `q⁻²ᵃ`
of all coefficients. The two points require degree at least one. -/
theorem card_edgeVanishing_two_fibre (p p' : (Fin b → K) × (Fin b → K))
    (hne : p ≠ p') (hd : 1 ≤ d) :
    (Nat.card K ^ a) ^ 2 * Nat.card {c : CoefficientVector K a b d //
      EdgeVanishing c p.1 p.2 ∧ EdgeVanishing c p'.1 p'.2} =
      Nat.card (CoefficientVector K a b d) := by
  let pair : Bool → (Fin b → K) × (Fin b → K) := fun i ↦ if i then p' else p
  let x (i : Bool) : EdgeCoord b → K := Sum.elim (pair i).1 (pair i).2
  have hp : Injective pair := by
    intro i j he
    cases i <;> cases j <;> simp_all [pair, Ne.symm hne]
  have hx : Injective x := edgePoint_injective.comp hp
  have hzero (c : CoefficientVector K a b d) :
      edgeEvaluation x c = 0 ↔ EdgeVanishing c p.1 p.2 ∧ EdgeVanishing c p'.1 p'.2 := by
    constructor
    · intro h
      exact ⟨fun l ↦ congrFun (congrFun h false) l, fun l ↦ congrFun (congrFun h true) l⟩
    · rintro ⟨hp, hp'⟩
      funext i l
      cases i
      · exact hp l
      · exact hp' l
  rw [← Nat.card_congr (Equiv.subtypeEquivRight hzero)]
  simpa only [Fintype.card_bool, pow_mul] using
    card_edgeEvaluation_fibre (d := d) x hx (by simpa using hd) (0 : Bool → Fin a → K)

end UniformEvaluation

/-- Schwartz–Zippel for the full coefficient space of a finite extension field.
The identity is cross-multiplied, so it states a bound entirely in naturals. -/
theorem card_guard_vanishing_mul_le {𝕜 K ι : Type*} [Field 𝕜] [Field K] [Algebra 𝕜 K]
    [Finite ι] [Finite K] (H : MvPolynomial ι 𝕜) (hH : H ≠ 0) :
    Nat.card K * Nat.card {c : ι → K // aeval c H = 0} ≤
      H.totalDegree * Nat.card (ι → K) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let : Fintype K := Fintype.ofFinite K
  let e := Fintype.equivFin ι
  let P₀ := MvPolynomial.map (algebraMap 𝕜 K) H
  let P := rename e P₀
  have hP₀ : P₀ ≠ 0 := by
    simpa [P₀] using (MvPolynomial.map_injective (σ := ι) _ (algebraMap 𝕜 K).injective).ne hH
  have hP : P ≠ 0 := by
    simpa [P] using (rename_injective e e.injective).ne hP₀
  have hdeg : P.totalDegree ≤ H.totalDegree :=
    (totalDegree_rename_le e P₀).trans
      (Finset.sup_le fun s hs ↦ le_totalDegree (support_map_subset _ _ hs))
  let E := Equiv.arrowCongr e.symm (Equiv.refl K)
  have heval (x : Fin (Fintype.card ι) → K) : eval x P = aeval (E x) H := by
    change eval x (rename e (MvPolynomial.map (algebraMap 𝕜 K) H)) = _
    rw [eval_rename, ← eval₂_eq_eval_map, aeval_def]
    rfl
  have hgrid := schwartz_zippel_totalDegree hP (Finset.univ : Finset K)
  simp only [Fintype.piFinset_univ, Finset.card_univ] at hgrid
  have hq : (0 : ℚ≥0) < Fintype.card K := by positivity
  have hgrid' := (div_le_div_iff₀ (pow_pos hq _) hq).1 hgrid
  let eZero : {x : Fin (Fintype.card ι) → K // eval x P = 0} ≃ {c : ι → K // aeval c H = 0} :=
    Equiv.subtypeEquiv E (fun x ↦ by rw [heval])
  rw [← Nat.card_congr eZero, card_subtype_eq_card_filter (fun x ↦ eval x P = 0),
    Nat.card_fun, Nat.card_eq_fintype_card (α := K),
    Nat.card_eq_fintype_card (α := ι)]
  calc
    _ ≤ P.totalDegree * Fintype.card K ^ Fintype.card ι := by
      rw [mul_comm]
      exact_mod_cast hgrid'
    _ ≤ _ := Nat.mul_le_mul_right _ hdeg

/-- Exact first moment and a second-moment upper bound for the number of edges
under uniform coefficients. Here `μ = q^(2*b-a)` and `N` counts coefficients. -/
theorem algebraicGraph_edge_card_moments {K : Type*} [Field K] [Fintype K] {a b d : ℕ}
    (hab : a ≤ 2 * b) (hd : 1 ≤ d) :
    let μ := Nat.card K ^ (2 * b - a)
    let N := Fintype.card (CoefficientVector K a b d)
    (∑ c : CoefficientVector K a b d, Nat.card (algebraicGraph c).edgeSet) = N * μ ∧
    (∑ c : CoefficientVector K a b d, Nat.card (algebraicGraph c).edgeSet ^ 2) ≤ N * (μ ^ 2 + μ) := by
  classical
  intro μ N
  let C := CoefficientVector K a b d
  let A := (Fin b → K) × (Fin b → K)
  let r := Nat.card K ^ a
  let I (c : C) (p : A) : ℕ := if EdgeVanishing c p.1 p.2 then 1 else 0
  have hr : 0 < r := pow_pos Nat.card_pos _
  have hM : Fintype.card A = r * μ := by
    simp only [A, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
      ← Nat.card_eq_fintype_card (α := K), r, μ, ← pow_add]
    rw [show b + b = a + (2 * b - a) by omega]
  have hweight (c : C) : Nat.card (algebraicGraph c).edgeSet = ∑ p : A, I c p := by
    rw [← Nat.card_congr (algebraicEdgeEquiv c)]
    exact (sum_indicator_eq_card (fun p : A ↦ EdgeVanishing c p.1 p.2)).symm
  have hfirst (p : A) : r * (∑ c : C, I c p) = N := by
    change r * (∑ c : C, if EdgeVanishing c p.1 p.2 then 1 else 0) = _
    rw [sum_indicator_eq_card]
    exact (card_edgeVanishing_fibre (a := a) (d := d) p).trans Nat.card_eq_fintype_card
  have hprod (p p' : A) (hne : p ≠ p') : r ^ 2 * (∑ c : C, I c p * I c p') = N := by
    have hI (c : C) : I c p * I c p' =
        if EdgeVanishing c p.1 p.2 ∧ EdgeVanishing c p'.1 p'.2 then 1 else 0 := by
      simp only [I]
      split_ifs <;> simp_all
    simp_rw [hI, sum_indicator_eq_card]
    exact (card_edgeVanishing_two_fibre (a := a) p p' hne hd).trans Nat.card_eq_fintype_card
  simp_rw [hweight]
  constructor
  · apply Nat.eq_of_mul_eq_mul_left hr
    calc
      _ = ∑ p : A, r * (∑ c : C, I c p) := by rw [Finset.sum_comm, Finset.mul_sum]
      _ = _ := by simp [hfirst, hM]; ring
  · apply Nat.le_of_mul_le_mul_left _ (pow_pos hr 2)
    have hswap (c : C) : (∑ p : A, I c p) ^ 2 = ∑ p : A, ∑ p' : A, I c p * I c p' := by
      rw [pow_two, Finset.sum_mul_sum]
    have hdiag (p p' : A) : r ^ 2 * (∑ c : C, I c p * I c p') ≤
        N + if p = p' then r * N else 0 := by
      by_cases heq : p = p'
      · subst p'
        have hi (c : C) : I c p * I c p = I c p := by
          by_cases h : EdgeVanishing c p.1 p.2 <;> simp [I, h]
        simp only [hi, pow_two, mul_assoc, hfirst]
        exact Nat.le_add_left _ _
      · rw [hprod p p' heq, if_neg heq, add_zero]
    calc
      _ = ∑ p : A, ∑ p' : A, r ^ 2 * (∑ c : C, I c p * I c p') := by
        simp_rw [hswap, Finset.mul_sum]
        rw [Finset.sum_comm (s := Finset.univ (α := C)) (t := Finset.univ (α := A))]
        exact Finset.sum_congr rfl (fun _ _ ↦ Finset.sum_comm)
      _ ≤ ∑ p : A, ∑ p' : A, (N + if p = p' then r * N else 0) :=
        Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun p' _ ↦ hdiag p p'
      _ = _ := by
        have hdelta (p : A) : (∑ p' : A, if p = p' then r * N else 0) = r * N := by
          simpa only [Finset.mem_univ, if_true] using
            (Finset.sum_ite_eq (Finset.univ : Finset A) p (fun _ ↦ r * N))
        simp only [Finset.sum_add_distrib, hdelta, Finset.sum_const, Finset.card_univ,
          Nat.nsmul_eq_mul, hM]
        ring

/-- A cardinal form of the second-moment method. If a nonnegative integer weight
has mean `μ > 0` and second moment at most `2 μ²`, discarding fewer than one eighth
of the elements cannot eliminate all weights at least `μ/2`. -/
private theorem exists_good_large_of_secondMoment {Ω : Type*} [Fintype Ω]
    (bad : Ω → Prop) [DecidablePred bad] (w : Ω → ℕ) {μ : ℕ} (hμ : 0 < μ)
    (hfirst : ∑ x, w x = Fintype.card Ω * μ)
    (hsecond : ∑ x, w x ^ 2 ≤ 2 * Fintype.card Ω * μ ^ 2)
    (hbad : 8 * (Finset.univ.filter bad).card < Fintype.card Ω) :
    ∃ x, ¬bad x ∧ μ ≤ 2 * w x := by
  let s := Finset.univ.filter bad
  let t := Finset.univ.filter (fun x ↦ ¬bad x)
  let N := Fintype.card Ω
  change 8 * s.card < N at hbad
  by_contra! hn
  have ht : 2 * (∑ x ∈ t, w x) ≤ N * μ := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ _x ∈ t, μ := Finset.sum_le_sum fun x hx ↦
        (hn x (Finset.mem_filter.mp hx).2).le
      _ = t.card * μ := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
  have hsplit : (∑ x ∈ s, w x) + (∑ x ∈ t, w x) = N * μ :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ bad w).trans hfirst
  have hhalf : N * μ ≤ 2 * (∑ x ∈ s, w x) := by omega
  have hcs : (∑ x ∈ s, w x) ^ 2 ≤ s.card * (∑ x ∈ s, w x ^ 2) :=
    sq_sum_le_card_mul_sum_sq
  have hs : (∑ x ∈ s, w x ^ 2) ≤ 2 * N * μ ^ 2 :=
    (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans hsecond
  have hpos : 0 < N * μ ^ 2 := Nat.mul_pos (by omega) (pow_pos hμ _)
  have hlt : N * (N * μ ^ 2) < N * (N * μ ^ 2) := by
    calc
      _ = (N * μ) ^ 2 := by ring
      _ ≤ (2 * ∑ x ∈ s, w x) ^ 2 := Nat.pow_le_pow_left hhalf _
      _ = 4 * (∑ x ∈ s, w x) ^ 2 := by ring
      _ ≤ 4 * (s.card * (2 * N * μ ^ 2)) :=
        Nat.mul_le_mul_left _ (hcs.trans (Nat.mul_le_mul_left _ hs))
      _ = (8 * s.card) * (N * μ ^ 2) := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_right hbad hpos
  exact (Nat.lt_irrefl _ hlt)

/-- In any sufficiently large finite extension, some assignment avoids the
nonzero guard and yields at least half the expected number of algebraic edges. -/
theorem exists_guarded_dense_algebraicGraph {𝕜 K : Type*} [Field 𝕜] [Field K]
    [Algebra 𝕜 K] [Finite K] {a b d : ℕ}
    (H : MvPolynomial (CoeffIndex a b d) 𝕜) (hH : H ≠ 0) (hab : a ≤ 2 * b) (hd : 1 ≤ d)
    (hsize : 8 * H.totalDegree < Nat.card K) :
    ∃ c : CoefficientVector K a b d, aeval c H ≠ 0 ∧
      Nat.card K ^ (2 * b - a) ≤ 2 * Nat.card (algebraicGraph c).edgeSet := by
  classical
  let : Fintype K := Fintype.ofFinite K
  let C := CoefficientVector K a b d
  let μ := Nat.card K ^ (2 * b - a)
  have hμ : 0 < μ := pow_pos Nat.card_pos _
  have hμ' : μ ≤ μ ^ 2 := by
    have hone : 1 ≤ μ := hμ
    simpa only [pow_two, mul_one] using (Nat.mul_le_mul_left μ hone)
  obtain ⟨hfirst, hsecond⟩ := algebraicGraph_edge_card_moments (K := K) (d := d) hab hd
  have hsecond' : (∑ c : C, Nat.card (algebraicGraph c).edgeSet ^ 2) ≤
      2 * Fintype.card C * μ ^ 2 := by
    refine hsecond.trans ?_
    calc
      _ ≤ Fintype.card C * (μ ^ 2 + μ ^ 2) := by gcongr
      _ = _ := by ring
  have hbad : 8 * (Finset.univ.filter (fun c : C ↦ aeval c H = 0)).card < Fintype.card C := by
    rw [← card_subtype_eq_card_filter, ← Nat.card_eq_fintype_card]
    apply Nat.lt_of_mul_lt_mul_left (a := Nat.card K)
    calc
      _ = 8 * (Nat.card K * Nat.card {c : C // aeval c H = 0}) := by ring
      _ ≤ 8 * (H.totalDegree * Nat.card C) :=
        Nat.mul_le_mul_left _ (card_guard_vanishing_mul_le H hH)
      _ = (8 * H.totalDegree) * Nat.card C := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_right hsize Nat.card_pos
  exact exists_good_large_of_secondMoment (fun c : C ↦ aeval c H = 0)
    (fun c ↦ Nat.card (algebraicGraph c).edgeSet) hμ hfirst hsecond' hbad

/-- Over `𝔽_(2^t)` for every sufficiently large `t`, the guarded dense host has
exactly `2 * (2^t)^b` vertices. -/
theorem exists_guarded_dense_dyadic_algebraicGraph {a b d : ℕ}
    (H : MvPolynomial (CoeffIndex a b d) (ZMod 2)) (hH : H ≠ 0)
    (hab : a ≤ 2 * b) (hd : 1 ≤ d) :
    ∃ t₀ : ℕ, ∀ t ≥ t₀, ∃ c : CoefficientVector (GaloisField 2 t) a b d,
      aeval c H ≠ 0 ∧ Nat.card (HostVertex (GaloisField 2 t) b) = 2 * (2 ^ t) ^ b ∧
      (2 ^ t) ^ (2 * b - a) ≤ 2 * Nat.card (algebraicGraph c).edgeSet := by
  refine ⟨max 1 (8 * H.totalDegree), fun t ht ↦ ?_⟩
  have ht0 : t ≠ 0 := Nat.ne_of_gt ((le_max_left 1 _).trans ht)
  have hcard := GaloisField.card 2 t ht0
  have hsize : 8 * H.totalDegree < Nat.card (GaloisField 2 t) := by
    rw [hcard]
    exact ((le_max_right 1 _).trans ht).trans_lt Nat.lt_two_pow_self
  obtain ⟨c, hc, hcount⟩ := exists_guarded_dense_algebraicGraph H hH hab hd hsize
  rw [hcard] at hcount
  exact ⟨c, hc, by rw [card_hostVertex, hcard], hcount⟩

end

end Erdos571Rooted
