import FormalConjecturesUtil
import Submission.UpperBound

/-!
# Cayley Skew-Symmetric `(d - 1)`-Flat Reduction in `ℝ^(2d - 1)`

This file formalizes the reduction of Erdős Problem 1083 from distinct distances of a finite
point set `P ⊆ ℝ^d` (`d = m + 1`) to incidences of a family of `m`-dimensional affine flats
`Flat a p ⊆ ℝ^m × ℝ^(m + 1) ≅ ℝ^(2d - 1)`:

1. **Cauchy-Schwarz Fiber Inequality**: Lower-bounds the number of equidistant quadruples
   `((a, p), (b, q)) ∈ (P ×ˢ P) ×ˢ (P ×ˢ P)` satisfying `dist p q = dist a b` in terms of
   `(#P * (#P - 1)) ^ 2 / distinctDistances P`.
2. **Generic Orthonormal Basis Rotation**: Uses the moment curve and
   `Orthonormal.exists_orthonormalBasis_extension_of_card_eq` to rotate `P` by a linear isometry
   so that for all `a, p, b, q ∈ P`, `p - a ≠ q - b` implies `(p - a)_d ≠ (q - b)_d`.
3. **Cayley Skew-Symmetric Action and Flats**: Defines `skewAct x u = A(x) u` and the `m`-flat
   `Flat a p = {(x, y) | y = (p + a) - A(x)(p - a)}`.
4. **Exact Pairwise Intersection**: Proves that any two distinct flats `Flat a p` and `Flat b q`
   intersect in at most one point, and intersect if and only if `dist p q = dist a b` and
   `p - a ≠ q - b`.
5. **Global Foliation Bijection**: Proves that for each `a ∈ ℝ^d`, the parametrization
   `(x, p) ↦ (x, (p + a) - A(x)(p - a))` is a global bijection on `ℝ^m × ℝ^d` with an explicit
   rational inverse.
-/

open scoped EuclideanGeometry Finset InnerProductSpace

namespace Erdos1083

/- ### 1. Cauchy-Schwarz Fiber Inequality -/

theorem card_sq_le_card_image_mul_card_fiber_eq {α β : Type*} [DecidableEq α] [DecidableEq β]
    (X : Finset α) (f : α → β) :
    (#X) ^ 2 ≤ #(X.image f) * #{p ∈ X ×ˢ X | f p.1 = f p.2} := by
  have hsum : (#X : ℝ) = ∑ y ∈ X.image f, (1 : ℝ) * (#{x ∈ X | f x = y} : ℝ) := by
    simp only [one_mul]
    exact_mod_cast Finset.card_eq_sum_card_image f X
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (X.image f) (fun _ ↦ (1 : ℝ))
    (fun y ↦ (#{x ∈ X | f x = y} : ℝ))
  have hfiber : ∑ y ∈ X.image f, (#{x ∈ X | f x = y}) ^ 2 = #{p ∈ X ×ˢ X | f p.1 = f p.2} := by
    have h1 : ∀ y ∈ X.image f,
        (#{x ∈ X | f x = y}) ^ 2 = #{p ∈ X ×ˢ X | f p.1 = y ∧ f p.2 = y} := by
      intro y _
      rw [sq, ← Finset.card_product]
      congr 1
      ext ⟨x₁, x₂⟩
      simp only [Finset.mem_product, Finset.mem_filter]
      tauto
    rw [Finset.sum_congr rfl h1, ← Finset.card_biUnion]
    · congr 1
      ext ⟨x₁, x₂⟩
      simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨y, _, ⟨hx₁, hx₂⟩, hy₁, hy₂⟩
        exact ⟨⟨hx₁, hx₂⟩, hy₁.trans hy₂.symm⟩
      · rintro ⟨⟨hx₁, hx₂⟩, hfeq⟩
        exact ⟨f x₁, ⟨x₁, hx₁, rfl⟩, ⟨hx₁, hx₂⟩, rfl, hfeq.symm⟩
    · intro y₁ _ y₂ _ hyne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro ⟨x₁, x₂⟩ h₁ h₂
      simp only [Finset.mem_filter, Finset.mem_product] at h₁ h₂
      exact hyne (h₁.2.1.symm.trans h₂.2.1)
  have hreal : ((#X : ℕ) : ℝ) ^ 2 ≤
      ((#(X.image f) : ℕ) : ℝ) * ((#{p ∈ X ×ˢ X | f p.1 = f p.2} : ℕ) : ℝ) := by
    rw [hsum]
    refine hcs.trans_eq ?_
    congr 1
    · simp
    · exact_mod_cast hfiber
  exact_mod_cast hreal

open Classical in
theorem card_offDiag_sq_le_distinctDistances_mul_quadruples {d : ℕ} (P : Finset (ℝ^d)) :
    (#P * (#P - 1)) ^ 2 ≤
      distinctDistances P *
        #{q ∈ (P ×ˢ P) ×ˢ (P ×ˢ P) | dist q.1.2 q.2.2 = dist q.1.1 q.2.1} := by
  let f : (ℝ^d × ℝ^d) → ℝ := fun p ↦ dist p.1 p.2
  have hcs := card_sq_le_card_image_mul_card_fiber_eq P.offDiag f
  have hXcard : #P.offDiag = #P * (#P - 1) := by
    rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
  have himg : #(P.offDiag.image f) = distinctDistances P := rfl
  rw [hXcard, himg] at hcs
  refine hcs.trans (Nat.mul_le_mul_left _ ?_)
  let swapMid : (ℝ^d × ℝ^d) × (ℝ^d × ℝ^d) ↪ (ℝ^d × ℝ^d) × (ℝ^d × ℝ^d) :=
    ⟨fun q ↦ ((q.1.1, q.2.1), (q.1.2, q.2.2)), by
      intro ⟨⟨a₁, b₁⟩, ⟨p₁, q₁⟩⟩ ⟨⟨a₂, b₂⟩, ⟨p₂, q₂⟩⟩ h
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
      rfl⟩
  rw [← Finset.card_map swapMid]
  refine Finset.card_le_card ?_
  intro q hq
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag] at hq ⊢
  rcases hq with ⟨⟨⟨a, b⟩, ⟨p, q'⟩⟩, ⟨⟨⟨ha, hb, _⟩, ⟨hp, hq', _⟩⟩, hdist⟩, rfl⟩
  exact ⟨⟨⟨ha, hp⟩, ⟨hb, hq'⟩⟩, hdist.symm⟩

open Classical in
theorem card_parallel_quadruples_le {d : ℕ} (P : Finset (ℝ^d)) :
    #{q ∈ (P ×ˢ P) ×ˢ (P ×ˢ P) | q.1.2 - q.1.1 = q.2.2 - q.2.1} ≤ (#P) ^ 3 := by
  let φ : (ℝ^d × ℝ^d) × ℝ^d → (ℝ^d × ℝ^d) × (ℝ^d × ℝ^d) :=
    fun t ↦ (t.1, (t.2, t.2 + (t.1.2 - t.1.1)))
  have hsub : {q ∈ (P ×ˢ P) ×ˢ (P ×ˢ P) | q.1.2 - q.1.1 = q.2.2 - q.2.1} ⊆
      ((P ×ˢ P) ×ˢ P).image φ := by
    intro ⟨⟨a, p⟩, ⟨b, q⟩⟩ hq
    simp only [Finset.mem_filter, Finset.mem_product] at hq
    rw [Finset.mem_image]
    refine ⟨((a, p), b), ?_, ?_⟩
    · simp [hq.1.1.1, hq.1.1.2, hq.1.2.1]
    · simp only [φ, Prod.mk.injEq, true_and]
      rw [hq.2, add_sub_cancel]
  calc #{q ∈ (P ×ˢ P) ×ˢ (P ×ˢ P) | q.1.2 - q.1.1 = q.2.2 - q.2.1}
      ≤ #(((P ×ˢ P) ×ˢ P).image φ) := Finset.card_le_card hsub
    _ ≤ #((P ×ˢ P) ×ˢ P) := Finset.card_image_le
    _ = (#P) ^ 3 := by
      simp only [Finset.card_product]
      ring

/- ### 2. Generic Orthonormal Basis Rotation -/

/-- The moment curve `t ↦ (1, t, t^2, ..., t^m)` in `ℝ^(m + 1)`. -/
noncomputable def momentCurve (m : ℕ) (t : ℝ) : ℝ^(m + 1) :=
  WithLp.toLp 2 (fun i : Fin (m + 1) ↦ t ^ (i : ℕ))

lemma momentCurve_ne_zero (m : ℕ) (t : ℝ) : momentCurve m t ≠ 0 := by
  intro h
  have h0 := congr_fun (congr_arg WithLp.ofLp h) 0
  simp [momentCurve] at h0

/-- The univariate polynomial `∑ i, w_i X^i` associated with a vector `w ∈ ℝ^(m + 1)`. -/
noncomputable def vecPoly {m : ℕ} (w : ℝ^(m + 1)) : Polynomial ℝ :=
  ∑ i : Fin (m + 1), Polynomial.monomial (i : ℕ) (w.ofLp i)

lemma eval_vecPoly {m : ℕ} (w : ℝ^(m + 1)) (t : ℝ) :
    (vecPoly w).eval t = ⟪w, momentCurve m t⟫_ℝ := by
  simp only [vecPoly, Polynomial.eval_finsetSum, Polynomial.eval_monomial,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, momentCurve]
  refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

lemma vecPoly_ne_zero_of_ne_zero {m : ℕ} {w : ℝ^(m + 1)} (hw : w ≠ 0) :
    vecPoly w ≠ 0 := by
  intro h0
  apply hw
  ext i
  have hc := congr_arg (fun p : Polynomial ℝ ↦ p.coeff (i : ℕ)) h0
  simp only [vecPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
    Polynomial.coeff_zero] at hc
  rw [Finset.sum_eq_single i] at hc
  · simpa using hc
  · intro j _ hji
    exact if_neg (Fin.val_ne_of_ne hji)
  · intro hi
    exact absurd (Finset.mem_univ i) hi

open Classical in
theorem exists_unit_vec_inner_ne_zero {m : ℕ} (W : Finset (ℝ^(m + 1))) (hW : (0 : ℝ^(m + 1)) ∉ W) :
    ∃ e : ℝ^(m + 1), ‖e‖ = 1 ∧ ∀ w ∈ W, ⟪e, w⟫_ℝ ≠ 0 := by
  let badRoots : Finset ℝ := W.biUnion fun w ↦ (vecPoly w).roots.toFinset
  obtain ⟨t₀, ht₀⟩ := Infinite.exists_notMem_finset badRoots
  let v := momentCurve m t₀
  have hv_ne : v ≠ 0 := momentCurve_ne_zero m t₀
  let e : ℝ^(m + 1) := (‖v‖⁻¹) • v
  refine ⟨e, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv_ne)]
  · intro w hw hinner
    have hw_ne : w ≠ 0 := fun h ↦ hW (h ▸ hw)
    have hpoly_ne : vecPoly w ≠ 0 := vecPoly_ne_zero_of_ne_zero hw_ne
    rw [real_inner_comm, inner_smul_right, mul_eq_zero, inv_eq_zero, norm_eq_zero] at hinner
    have h_eval : (vecPoly w).eval t₀ = 0 := by
      rw [eval_vecPoly]
      exact hinner.resolve_left hv_ne
    apply ht₀
    rw [Finset.mem_biUnion]
    refine ⟨w, hw, ?_⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hpoly_ne]
    exact h_eval

open Classical in
theorem exists_generic_linearIsometryEquiv {m : ℕ} (P : Finset (ℝ^(m + 1))) :
    ∃ T : ℝ^(m + 1) ≃ₗᵢ[ℝ] ℝ^(m + 1),
      ∀ a ∈ P, ∀ p ∈ P, ∀ b ∈ P, ∀ q ∈ P,
        p - a ≠ q - b →
          (T (p - a)).ofLp (Fin.last m) ≠ (T (q - b)).ofLp (Fin.last m) := by
  let W : Finset (ℝ^(m + 1)) :=
    (((P ×ˢ P) ×ˢ (P ×ˢ P)).image fun q ↦ (q.1.2 - q.1.1) - (q.2.2 - q.2.1)).erase 0
  have hW : (0 : ℝ^(m + 1)) ∉ W := Finset.notMem_erase 0 _
  obtain ⟨e, he_norm, he_inner⟩ := exists_unit_vec_inner_ne_zero W hW
  let s : Set (Fin (m + 1)) := {Fin.last m}
  let v : Fin (m + 1) → ℝ^(m + 1) := fun _ ↦ e
  have hv : Orthonormal ℝ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    rw [Set.mem_singleton_iff] at hi hj
    subst hi hj
    simp [v, he_norm]
  have hcard : Module.finrank ℝ (ℝ^(m + 1)) = Fintype.card (Fin (m + 1)) :=
    finrank_euclideanSpace
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq hcard hv
  have hblast : b (Fin.last m) = e := hb (Fin.last m) (Set.mem_singleton _)
  refine ⟨b.repr, ?_⟩
  intro a ha p hp b' hb' q hq hne hlast
  have hinner : ⟪e, (p - a) - (q - b')⟫_ℝ = 0 := by
    rw [inner_sub_right, ← hblast, ← b.repr_apply_apply, ← b.repr_apply_apply]
    exact sub_eq_zero.mpr hlast
  have hmem : (p - a) - (q - b') ∈ W := by
    rw [Finset.mem_erase]
    refine ⟨sub_ne_zero.mpr hne, Finset.mem_image.mpr ⟨((a, p), (b', q)), ?_, rfl⟩⟩
    simp [ha, hp, hb', hq]
  exact he_inner _ hmem hinner

/- ### 3. Cayley Skew-Symmetric Action and `(d - 1)`-Flats in `ℝ^(2d - 1)` -/

/-- The skew-symmetric linear action `A(x) u` on `u ∈ ℝ^(m + 1)` parametrized by `x ∈ ℝ^m`,
where `(A(x) u)_i = -u_{m} x_i` for `0 ≤ i < m` and `(A(x) u)_m = ∑_{i < m} u_i x_i`. -/
noncomputable def skewAct {m : ℕ} (x : ℝ^m) (u : ℝ^(m + 1)) : ℝ^(m + 1) :=
  WithLp.toLp 2 (Fin.lastCases
    (∑ i : Fin m, u.ofLp i.castSucc * x.ofLp i)
    (fun i : Fin m ↦ -u.ofLp (Fin.last m) * x.ofLp i))

@[simp]
lemma skewAct_ofLp_castSucc {m : ℕ} (x : ℝ^m) (u : ℝ^(m + 1)) (i : Fin m) :
    (skewAct x u).ofLp i.castSucc = -u.ofLp (Fin.last m) * x.ofLp i := by
  simp [skewAct]

@[simp]
lemma skewAct_ofLp_last {m : ℕ} (x : ℝ^m) (u : ℝ^(m + 1)) :
    (skewAct x u).ofLp (Fin.last m) = ∑ i : Fin m, u.ofLp i.castSucc * x.ofLp i := by
  simp [skewAct]

lemma skewAct_sub {m : ℕ} (x : ℝ^m) (u₁ u₂ : ℝ^(m + 1)) :
    skewAct x (u₁ - u₂) = skewAct x u₁ - skewAct x u₂ := by
  ext i
  refine Fin.lastCases ?_ ?_ i
  · simp only [PiLp.sub_apply, skewAct_ofLp_last, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  · intro j
    simp only [PiLp.sub_apply, skewAct_ofLp_castSucc]
    ring

/-- Skew-symmetry identity: `⟪u, A(x) u⟫ = 0` for all `x ∈ ℝ^m` and `u ∈ ℝ^(m + 1)`. -/
theorem inner_self_skewAct_eq_zero {m : ℕ} (x : ℝ^m) (u : ℝ^(m + 1)) :
    ⟪u, skewAct x u⟫_ℝ = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_castSucc,
    skewAct_ofLp_last]
  simp only [skewAct_ofLp_castSucc]
  rw [Finset.sum_mul]
  have hsum : ∑ i : Fin m, -u.ofLp (Fin.last m) * x.ofLp i * u.ofLp i.castSucc =
      -(∑ i : Fin m, u.ofLp i.castSucc * x.ofLp i * u.ofLp (Fin.last m)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum, neg_add_cancel]

/-- Converse to skew-symmetry: if `w₁, w₂ ∈ ℝ^(m + 1)` satisfy `⟪w₁, w₂⟫ = 0` and
`w₁ (Fin.last m) ≠ 0`, then there is a unique `x ∈ ℝ^m` such that `w₂ = skewAct x w₁`. -/
theorem skewAct_eq_iff_inner_eq_zero {m : ℕ} {w₁ w₂ : ℝ^(m + 1)}
    (hw₁ : w₁.ofLp (Fin.last m) ≠ 0) :
    (∃ x : ℝ^m, w₂ = skewAct x w₁) ↔ ⟪w₁, w₂⟫_ℝ = 0 := by
  constructor
  · rintro ⟨x, rfl⟩
    exact inner_self_skewAct_eq_zero x w₁
  · intro hinner
    let x : ℝ^m := WithLp.toLp 2 (fun i : Fin m ↦ -w₂.ofLp i.castSucc / w₁.ofLp (Fin.last m))
    refine ⟨x, ?_⟩
    ext k
    refine Fin.lastCases ?_ ?_ k
    · rw [skewAct_ofLp_last]
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
        Fin.sum_univ_castSucc] at hinner
      have hlast : w₂.ofLp (Fin.last m) * w₁.ofLp (Fin.last m) =
          -(∑ i : Fin m, w₂.ofLp i.castSucc * w₁.ofLp i.castSucc) :=
        eq_neg_of_add_eq_zero_right hinner
      have hdiv : w₂.ofLp (Fin.last m) =
          -(∑ i : Fin m, w₂.ofLp i.castSucc * w₁.ofLp i.castSucc) / w₁.ofLp (Fin.last m) :=
        (eq_div_iff hw₁).mpr hlast
      rw [hdiv, neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [x]
      ring
    · intro i
      rw [skewAct_ofLp_castSucc]
      simp only [x]
      rw [neg_mul, mul_div_cancel₀ _ hw₁, neg_neg]

/-- The `m`-dimensional affine flat `F_{a, p} ⊆ ℝ^m × ℝ^(m + 1)` associated to `(a, p) ∈ (ℝ^d)^2`. -/
def Flat {m : ℕ} (a p : ℝ^(m + 1)) : Set (ℝ^m × ℝ^(m + 1)) :=
  {z | z.2 = (p + a) - skewAct z.1 (p - a)}

@[simp]
lemma mem_flat_iff {m : ℕ} {a p : ℝ^(m + 1)} {z : ℝ^m × ℝ^(m + 1)} :
    z ∈ Flat a p ↔ z.2 = (p + a) - skewAct z.1 (p - a) := Iff.rfl

/-- Algebraic identity: `⟪(p - a) - (q - b), (p + a) - (q + b)⟫ = dist p q ^ 2 - dist a b ^ 2`. -/
lemma inner_diff_sum_eq_dist_sq_sub {m : ℕ} (a p b q : ℝ^(m + 1)) :
    ⟪(p - a) - (q - b), (p + a) - (q + b)⟫_ℝ = dist p q ^ 2 - dist a b ^ 2 := by
  have h1 : (p - a) - (q - b) = (p - q) - (a - b) := by abel
  have h2 : (p + a) - (q + b) = (p - q) + (a - b) := by abel
  rw [h1, h2, inner_add_right, inner_sub_left (p - q) (a - b) (p - q),
    inner_sub_left (p - q) (a - b) (a - b), real_inner_comm (a - b) (p - q),
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, dist_eq_norm, dist_eq_norm]
  ring

/-- The unique intersection point of `Flat a p` and `Flat b q` when `(p - a)_m ≠ (q - b)_m`. -/
noncomputable def flatInterPoint {m : ℕ} (a p b q : ℝ^(m + 1)) : ℝ^m × ℝ^(m + 1) :=
  let x : ℝ^m := WithLp.toLp 2 fun i : Fin m ↦
    -((p + a) - (q + b)).ofLp i.castSucc / ((p - a) - (q - b)).ofLp (Fin.last m)
  (x, (p + a) - skewAct x (p - a))

/-- If `z ∈ Flat a p ∩ Flat b q`, then `dist p q = dist a b`. -/
theorem dist_eq_of_mem_flat_inter {m : ℕ} {a p b q : ℝ^(m + 1)} {z : ℝ^m × ℝ^(m + 1)}
    (hz : z ∈ Flat a p ∩ Flat b q) : dist p q = dist a b := by
  rcases hz with ⟨hz₁, hz₂⟩
  rw [mem_flat_iff] at hz₁ hz₂
  have hsub : (p + a) - (q + b) = skewAct z.1 ((p - a) - (q - b)) := by
    rw [skewAct_sub]
    have h := hz₁.symm.trans hz₂
    exact sub_eq_sub_iff_sub_eq_sub.mp h
  have hinner : ⟪(p - a) - (q - b), (p + a) - (q + b)⟫_ℝ = 0 := by
    rw [hsub]
    exact inner_self_skewAct_eq_zero z.1 ((p - a) - (q - b))
  rw [inner_diff_sum_eq_dist_sq_sub, sub_eq_zero, sq_eq_sq_iff_eq_or_eq_neg] at hinner
  rcases hinner with h | h
  · exact h
  · linarith [dist_nonneg (x := p) (y := q), dist_nonneg (x := a) (y := b)]

/-- Exact characterization of `Flat a p ∩ Flat b q` when `(p - a)_m ≠ (q - b)_m`. -/
theorem flat_inter_eq_singleton_of_dist_eq {m : ℕ} {a p b q : ℝ^(m + 1)}
    (hlast : (p - a).ofLp (Fin.last m) ≠ (q - b).ofLp (Fin.last m))
    (hdist : dist p q = dist a b) :
    Flat a p ∩ Flat b q = {flatInterPoint a p b q} := by
  have hw₁ : ((p - a) - (q - b)).ofLp (Fin.last m) ≠ 0 := sub_ne_zero.mpr hlast
  ext ⟨x, y⟩
  simp only [Set.mem_inter_iff, mem_flat_iff, Set.mem_singleton_iff, flatInterPoint, Prod.mk.injEq]
  constructor
  · rintro ⟨rfl, hy₂⟩
    have hsub : (p + a) - (q + b) = skewAct x ((p - a) - (q - b)) := by
      rw [skewAct_sub]
      exact sub_eq_sub_iff_sub_eq_sub.mp hy₂
    have hx : x = WithLp.toLp 2 fun i : Fin m ↦
        -((p + a) - (q + b)).ofLp i.castSucc / ((p - a) - (q - b)).ofLp (Fin.last m) := by
      ext i
      have hi := congr_fun (congr_arg WithLp.ofLp hsub) i.castSucc
      rw [skewAct_ofLp_castSucc] at hi
      change x.ofLp i = -((p + a) - (q + b)).ofLp i.castSucc / ((p - a) - (q - b)).ofLp (Fin.last m)
      rw [hi, neg_mul, neg_neg, mul_div_cancel_left₀ _ hw₁]
    exact ⟨hx, by rw [← hx]⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨rfl, ?_⟩
    have hinner : ⟪(p - a) - (q - b), (p + a) - (q + b)⟫_ℝ = 0 := by
      rw [inner_diff_sum_eq_dist_sq_sub, hdist, sub_self]
    obtain ⟨x₀, hx₀⟩ := (skewAct_eq_iff_inner_eq_zero hw₁).mpr hinner
    have hx₀_eq : (WithLp.toLp 2 fun i : Fin m ↦
        -((p + a) - (q + b)).ofLp i.castSucc / ((p - a) - (q - b)).ofLp (Fin.last m)) = x₀ := by
      ext i
      have hi := congr_fun (congr_arg WithLp.ofLp hx₀) i.castSucc
      rw [skewAct_ofLp_castSucc] at hi
      change -((p + a) - (q + b)).ofLp i.castSucc / ((p - a) - (q - b)).ofLp (Fin.last m) = x₀.ofLp i
      rw [hi, neg_mul, neg_neg, mul_div_cancel_left₀ _ hw₁]
    rw [hx₀_eq]
    rw [skewAct_sub] at hx₀
    exact sub_eq_sub_iff_sub_eq_sub.mpr hx₀

theorem flat_inter_nonempty_iff_dist_eq {m : ℕ} {a p b q : ℝ^(m + 1)}
    (hlast : (p - a).ofLp (Fin.last m) ≠ (q - b).ofLp (Fin.last m)) :
    (Flat a p ∩ Flat b q).Nonempty ↔ dist p q = dist a b := by
  constructor
  · rintro ⟨z, hz⟩
    exact dist_eq_of_mem_flat_inter hz
  · intro hdist
    rw [flat_inter_eq_singleton_of_dist_eq hlast hdist]
    exact Set.singleton_nonempty _

/-- Parallel distinct flats (`p - a = q - b` with `(a, p) ≠ (b, q)`) are disjoint. -/
theorem flat_inter_eq_empty_of_sub_eq {m : ℕ} {a p b q : ℝ^(m + 1)}
    (hsub : p - a = q - b) (hne : (a, p) ≠ (b, q)) :
    Flat a p ∩ Flat b q = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro ⟨x, y⟩ ⟨hy₁, hy₂⟩
  rw [mem_flat_iff] at hy₁ hy₂
  rw [← hsub] at hy₂
  have hsum : p + a = q + b := sub_left_inj.mp (hy₁.symm.trans hy₂)
  have hp : p = q := by
    ext i
    have h1 := congr_fun (congr_arg WithLp.ofLp hsub) i
    have h2 := congr_fun (congr_arg WithLp.ofLp hsum) i
    simp only [PiLp.sub_apply, PiLp.add_apply] at h1 h2
    linarith
  have ha : a = b := by
    ext i
    have h1 := congr_fun (congr_arg WithLp.ofLp hsub) i
    have h2 := congr_fun (congr_arg WithLp.ofLp hsum) i
    simp only [PiLp.sub_apply, PiLp.add_apply] at h1 h2
    linarith
  exact hne (Prod.ext ha hp)

/- ### 4. Global Foliation Bijection `Φ_a` and Explicit Inverse `Ψ_a` -/

/-- For fixed `a ∈ ℝ^(m + 1)`, the foliation map `Φ_a(x, u) = (x, 2a + u - A(x) u)`
sending `(x, p - a)` to the point on `Flat a p` with first coordinate `x`. -/
noncomputable def foliationMap {m : ℕ} (a : ℝ^(m + 1)) (xu : ℝ^m × ℝ^(m + 1)) :
    ℝ^m × ℝ^(m + 1) :=
  (xu.1, (2 : ℝ) • a + xu.2 - skewAct xu.1 xu.2)

/-- The explicit rational inverse `Ψ_a(x, y)` of `foliationMap a`. -/
noncomputable def foliationInv {m : ℕ} (a : ℝ^(m + 1)) (xy : ℝ^m × ℝ^(m + 1)) :
    ℝ^m × ℝ^(m + 1) :=
  let x := xy.1
  let w := xy.2 - (2 : ℝ) • a
  let ud : ℝ :=
    (w.ofLp (Fin.last m) + ∑ i : Fin m, w.ofLp i.castSucc * x.ofLp i) /
      (1 + ∑ i : Fin m, (x.ofLp i) ^ 2)
  let u : ℝ^(m + 1) := WithLp.toLp 2 (Fin.lastCases ud
    (fun i : Fin m ↦ w.ofLp i.castSucc - ud * x.ofLp i))
  (x, u)

lemma one_add_sum_sq_pos {m : ℕ} (x : ℝ^m) :
    0 < 1 + ∑ i : Fin m, (x.ofLp i) ^ 2 := by
  have h : 0 ≤ ∑ i : Fin m, (x.ofLp i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith

theorem foliationInv_foliationMap {m : ℕ} (a : ℝ^(m + 1)) (xu : ℝ^m × ℝ^(m + 1)) :
    foliationInv a (foliationMap a xu) = xu := by
  rcases xu with ⟨x, u⟩
  have hdenom : 1 + ∑ i : Fin m, (x.ofLp i) ^ 2 ≠ 0 := (one_add_sum_sq_pos x).ne'
  ext k
  · rfl
  · simp only [foliationInv, foliationMap]
    set w := (2 : ℝ) • a + u - skewAct x u - (2 : ℝ) • a
    have hw : w = u - skewAct x u := by
      dsimp [w]
      abel
    have hud : (w.ofLp (Fin.last m) + ∑ i : Fin m, w.ofLp i.castSucc * x.ofLp i) /
        (1 + ∑ i : Fin m, (x.ofLp i) ^ 2) = u.ofLp (Fin.last m) := by
      rw [div_eq_iff hdenom, hw]
      simp only [PiLp.sub_apply, skewAct_ofLp_last, skewAct_ofLp_castSucc]
      have hsum : ∑ i : Fin m, (u.ofLp i.castSucc - -u.ofLp (Fin.last m) * x.ofLp i) * x.ofLp i =
          (∑ i : Fin m, u.ofLp i.castSucc * x.ofLp i) +
            u.ofLp (Fin.last m) * ∑ i : Fin m, (x.ofLp i) ^ 2 := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hsum]
      ring
    refine Fin.lastCases ?_ ?_ k
    · simp [hud]
    · intro i
      simp only [Fin.lastCases_castSucc]
      rw [hud, hw]
      simp only [PiLp.sub_apply, skewAct_ofLp_castSucc]
      ring

theorem foliationMap_foliationInv {m : ℕ} (a : ℝ^(m + 1)) (xy : ℝ^m × ℝ^(m + 1)) :
    foliationMap a (foliationInv a xy) = xy := by
  rcases xy with ⟨x, y⟩
  have hdenom : 1 + ∑ i : Fin m, (x.ofLp i) ^ 2 ≠ 0 := (one_add_sum_sq_pos x).ne'
  ext k
  · rfl
  · simp only [foliationMap, foliationInv]
    set w := y - (2 : ℝ) • a
    set ud : ℝ := (w.ofLp (Fin.last m) + ∑ i : Fin m, w.ofLp i.castSucc * x.ofLp i) /
      (1 + ∑ i : Fin m, (x.ofLp i) ^ 2)
    set u : ℝ^(m + 1) := WithLp.toLp 2 (Fin.lastCases ud
      (fun i : Fin m ↦ w.ofLp i.castSucc - ud * x.ofLp i))
    have hu_last : u.ofLp (Fin.last m) = ud := by simp [u]
    have hu_cast : ∀ i : Fin m, u.ofLp i.castSucc = w.ofLp i.castSucc - ud * x.ofLp i := by
      intro i; simp [u]
    refine Fin.lastCases ?_ ?_ k
    · simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        skewAct_ofLp_last, hu_last, hu_cast]
      have hsum : ∑ i : Fin m, (w.ofLp i.castSucc - ud * x.ofLp i) * x.ofLp i =
          (∑ i : Fin m, w.ofLp i.castSucc * x.ofLp i) -
            ud * ∑ i : Fin m, (x.ofLp i) ^ 2 := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hsum]
      have hud_eq : ud * (1 + ∑ i : Fin m, (x.ofLp i) ^ 2) =
          w.ofLp (Fin.last m) + ∑ i : Fin m, w.ofLp i.castSucc * x.ofLp i :=
        div_mul_cancel₀ _ hdenom
      have hw_def : w.ofLp (Fin.last m) = y.ofLp (Fin.last m) - 2 * a.ofLp (Fin.last m) := by
        simp [w]
      linarith
    · intro i
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        skewAct_ofLp_castSucc, hu_last, hu_cast]
      have hw_def : w.ofLp i.castSucc = y.ofLp i.castSucc - 2 * a.ofLp i.castSucc := by
        simp [w]
      linarith

/-- The global bijection `ℝ^m × ℝ^(m + 1) ≃ ℝ^m × ℝ^(m + 1)` given by the foliation map at `a`. -/
noncomputable def foliationEquiv {m : ℕ} (a : ℝ^(m + 1)) :
    (ℝ^m × ℝ^(m + 1)) ≃ (ℝ^m × ℝ^(m + 1)) where
  toFun := foliationMap a
  invFun := foliationInv a
  left_inv := foliationInv_foliationMap a
  right_inv := foliationMap_foliationInv a

theorem mem_flat_iff_exists_foliationMap {m : ℕ} (a p : ℝ^(m + 1)) (z : ℝ^m × ℝ^(m + 1)) :
    z ∈ Flat a p ↔ foliationMap a (z.1, p - a) = z := by
  rcases z with ⟨x, y⟩
  simp only [mem_flat_iff, foliationMap, Prod.mk.injEq, true_and]
  have h2a : (2 : ℝ) • a + (p - a) = p + a := by
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    ring
  rw [h2a, eq_comm]

/-- The fiber projection `π_a(z) = a + (foliationInv a z).2` mapping every point `z ∈ Flat a p`
to its unique index `p ∈ ℝ^(m + 1)`. -/
noncomputable def flatProj {m : ℕ} (a : ℝ^(m + 1)) (z : ℝ^m × ℝ^(m + 1)) : ℝ^(m + 1) :=
  a + (foliationInv a z).2

theorem mem_flat_iff_flatProj_eq {m : ℕ} (a p : ℝ^(m + 1)) (z : ℝ^m × ℝ^(m + 1)) :
    z ∈ Flat a p ↔ flatProj a z = p := by
  rw [mem_flat_iff_exists_foliationMap]
  constructor
  · intro h
    have hinv := congr_arg (foliationInv a) h
    rw [foliationInv_foliationMap] at hinv
    have h2 : (foliationInv a z).2 = p - a := (congr_arg Prod.snd hinv).symm
    simp [flatProj, h2]
  · intro h
    have h2 : (foliationInv a z).2 = p - a := eq_sub_of_add_eq' h
    have h1 : (foliationInv a z).1 = z.1 := rfl
    have hpair : (z.1, p - a) = foliationInv a z := Prod.ext h1.symm h2.symm
    rw [hpair, foliationMap_foliationInv]

theorem flat_inter_same_base_eq_empty {m : ℕ} {a p q : ℝ^(m + 1)} (hne : p ≠ q) :
    Flat a p ∩ Flat a q = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro z ⟨hzp, hzq⟩
  rw [mem_flat_iff_flatProj_eq] at hzp hzq
  exact hne (hzp.symm.trans hzq)

theorem dist_flatProj_eq {m : ℕ} (a b : ℝ^(m + 1)) (z : ℝ^m × ℝ^(m + 1)) :
    dist (flatProj a z) (flatProj b z) = dist a b := by
  have hza : z ∈ Flat a (flatProj a z) := (mem_flat_iff_flatProj_eq a _ z).mpr rfl
  have hzb : z ∈ Flat b (flatProj b z) := (mem_flat_iff_flatProj_eq b _ z).mpr rfl
  exact dist_eq_of_mem_flat_inter ⟨hza, hzb⟩

open Classical in
theorem card_flats_through_point_le {m : ℕ} (P : Finset (ℝ^(m + 1))) (z : ℝ^m × ℝ^(m + 1)) :
    #{f ∈ P ×ˢ P | z ∈ Flat f.1 f.2} ≤ #P := by
  let φ : ℝ^(m + 1) → ℝ^(m + 1) × ℝ^(m + 1) := fun a ↦ (a, flatProj a z)
  have hsub : {f ∈ P ×ˢ P | z ∈ Flat f.1 f.2} ⊆ P.image φ := by
    intro ⟨a, p⟩ hf
    simp only [Finset.mem_filter, Finset.mem_product, mem_flat_iff_flatProj_eq] at hf
    rw [Finset.mem_image]
    exact ⟨a, hf.1.1, Prod.ext rfl hf.2⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/- ### 5. Isometry Invariance and Reduction to Intersecting Flats -/

open Classical in
theorem card_LinearIsometryEquiv_image {d : ℕ} (T : ℝ^d ≃ₗᵢ[ℝ] ℝ^d) (P : Finset (ℝ^d)) :
    #(P.image T) = #P :=
  Finset.card_image_of_injective P T.injective

open Classical in
theorem distinctDistances_LinearIsometryEquiv_image {d : ℕ} (T : ℝ^d ≃ₗᵢ[ℝ] ℝ^d)
    (P : Finset (ℝ^d)) :
    distinctDistances (P.image T) = distinctDistances P := by
  unfold distinctDistances distanceSet
  congr 1
  ext r
  simp only [Finset.mem_image, Finset.mem_offDiag, Prod.exists]
  constructor
  · rintro ⟨a', b', ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, hne⟩, rfl⟩
    refine ⟨a, b, ⟨ha, hb, fun h ↦ hne (congr_arg T h)⟩, (T.dist_map a b).symm⟩
  · rintro ⟨a, b, ⟨ha, hb, hne⟩, rfl⟩
    refine ⟨T a, T b, ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, T.injective.ne hne⟩, T.dist_map a b⟩

open Classical in
theorem exists_generic_finset_quadruple_bound {m : ℕ} (P : Finset (ℝ^(m + 1))) :
    ∃ P' : Finset (ℝ^(m + 1)),
      #P' = #P ∧
      distinctDistances P' = distinctDistances P ∧
      (∀ a ∈ P', ∀ p ∈ P', ∀ b ∈ P', ∀ q ∈ P',
        p - a ≠ q - b → (p - a).ofLp (Fin.last m) ≠ (q - b).ofLp (Fin.last m)) ∧
      (#P' * (#P' - 1)) ^ 2 ≤
        distinctDistances P' *
          ((#P') ^ 3 +
            #{q ∈ (P' ×ˢ P') ×ˢ (P' ×ˢ P') |
              q.1 ≠ q.2 ∧ (Flat q.1.1 q.1.2 ∩ Flat q.2.1 q.2.2).Nonempty}) := by
  obtain ⟨T, hT⟩ := exists_generic_linearIsometryEquiv P
  let P' := P.image T
  have hgen : ∀ a ∈ P', ∀ p ∈ P', ∀ b ∈ P', ∀ q ∈ P',
      p - a ≠ q - b → (p - a).ofLp (Fin.last m) ≠ (q - b).ofLp (Fin.last m) := by
    intro a' ha' p' hp' b' hb' q' hq' hne
    rcases Finset.mem_image.mp ha' with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hp' with ⟨p, hp, rfl⟩
    rcases Finset.mem_image.mp hb' with ⟨b, hb, rfl⟩
    rcases Finset.mem_image.mp hq' with ⟨q, hq, rfl⟩
    rw [← map_sub, ← map_sub] at hne ⊢
    exact hT a ha p hp b hb q hq fun h ↦ hne (congr_arg T h)
  refine ⟨P', card_LinearIsometryEquiv_image T P,
    distinctDistances_LinearIsometryEquiv_image T P, hgen, ?_⟩
  refine (card_offDiag_sq_le_distinctDistances_mul_quadruples P').trans
    (Nat.mul_le_mul_left _ ?_)
  have hsplit : {q ∈ (P' ×ˢ P') ×ˢ (P' ×ˢ P') | dist q.1.2 q.2.2 = dist q.1.1 q.2.1} ⊆
      {q ∈ (P' ×ˢ P') ×ˢ (P' ×ˢ P') | q.1.2 - q.1.1 = q.2.2 - q.2.1} ∪
      {q ∈ (P' ×ˢ P') ×ˢ (P' ×ˢ P') |
        q.1 ≠ q.2 ∧ (Flat q.1.1 q.1.2 ∩ Flat q.2.1 q.2.2).Nonempty} := by
    intro ⟨⟨a, p⟩, ⟨b, q⟩⟩ hq
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product] at hq ⊢
    rcases hq with ⟨⟨⟨ha, hp⟩, ⟨hb, hq⟩⟩, hdist⟩
    by_cases hpar : p - a = q - b
    · left
      exact ⟨⟨⟨ha, hp⟩, ⟨hb, hq⟩⟩, hpar⟩
    · right
      have hne : (a, p) ≠ (b, q) := by
        rintro ⟨rfl, rfl⟩
        exact hpar rfl
      have hlast := hgen a ha p hp b hb q hq hpar
      exact ⟨⟨⟨ha, hp⟩, ⟨hb, hq⟩⟩, hne, (flat_inter_nonempty_iff_dist_eq hlast).mpr hdist⟩
  calc #{q ∈ (P' ×ˢ P') ×ˢ (P' ×ˢ P') | dist q.1.2 q.2.2 = dist q.1.1 q.2.1}
      ≤ #({q ∈ (P' ×ˢ P') ×ˢ (P' ×ˢ P') | q.1.2 - q.1.1 = q.2.2 - q.2.1} ∪
          {q ∈ (P' ×ˢ P') ×ˢ (P' ×ˢ P') |
            q.1 ≠ q.2 ∧ (Flat q.1.1 q.1.2 ∩ Flat q.2.1 q.2.2).Nonempty}) :=
        Finset.card_le_card hsplit
    _ ≤ #{q ∈ (P' ×ˢ P') ×ˢ (P' ×ˢ P') | q.1.2 - q.1.1 = q.2.2 - q.2.1} +
          #{q ∈ (P' ×ˢ P') ×ˢ (P' ×ˢ P') |
            q.1 ≠ q.2 ∧ (Flat q.1.1 q.1.2 ∩ Flat q.2.1 q.2.2).Nonempty} :=
        Finset.card_union_le _ _
    _ ≤ (#P') ^ 3 +
          #{q ∈ (P' ×ˢ P') ×ˢ (P' ×ˢ P') |
            q.1 ≠ q.2 ∧ (Flat q.1.1 q.1.2 ∩ Flat q.2.1 q.2.2).Nonempty} :=
        Nat.add_le_add_right (card_parallel_quadruples_le P') _

/- ### 6. Zero-Dimensional Intersection Bound and Hyperplane Wall Bound -/

open Classical in
/-- If a set `W ⊆ ℝ^m × ℝ^(m + 1)` intersects every flat in `F` in at most `B` points,
then the number of pairs `(f₁, f₂) ∈ F ×ˢ (P ×ˢ P)` intersecting in `W` is at most
`#F * B * #P`. -/
theorem card_inter_in_set_le_of_finite_fibers {m : ℕ} (P : Finset (ℝ^(m + 1)))
    (F : Finset (ℝ^(m + 1) × ℝ^(m + 1))) (W : Set (ℝ^m × ℝ^(m + 1))) (B : ℕ)
    (hW : ∀ f ∈ F, ∃ S : Finset (ℝ^m × ℝ^(m + 1)), #S ≤ B ∧ Flat f.1 f.2 ∩ W ⊆ S) :
    #{q ∈ F ×ˢ (P ×ˢ P) | (Flat q.1.1 q.1.2 ∩ Flat q.2.1 q.2.2 ∩ W).Nonempty} ≤
      #F * B * #P := by
  choose S hS_card hS_sub using fun f (hf : f ∈ F) ↦ hW f hf
  let T : Finset ((ℝ^(m + 1) × ℝ^(m + 1)) × (ℝ^(m + 1) × ℝ^(m + 1))) :=
    F.attach.biUnion fun ⟨f₁, hf₁⟩ ↦
      (S f₁ hf₁).biUnion fun z ↦
        ({f₂ ∈ P ×ˢ P | z ∈ Flat f₂.1 f₂.2}).image fun f₂ ↦ (f₁, f₂)
  have hsub : {q ∈ F ×ˢ (P ×ˢ P) | (Flat q.1.1 q.1.2 ∩ Flat q.2.1 q.2.2 ∩ W).Nonempty} ⊆ T := by
    intro ⟨f₁, f₂⟩ hq
    simp only [Finset.mem_filter, Finset.mem_product] at hq
    rcases hq with ⟨⟨hf₁, hf₂⟩, z, ⟨hz₁, hz₂⟩, hzW⟩
    have hzS : z ∈ S f₁ hf₁ := hS_sub f₁ hf₁ ⟨hz₁, hzW⟩
    simp only [T, Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists,
      Finset.mem_image, Finset.mem_filter, Finset.mem_product]
    exact ⟨f₁, hf₁, z, hzS, f₂, ⟨hf₂, hz₂⟩, rfl⟩
  calc #{q ∈ F ×ˢ (P ×ˢ P) | (Flat q.1.1 q.1.2 ∩ Flat q.2.1 q.2.2 ∩ W).Nonempty}
      ≤ #T := Finset.card_le_card hsub
    _ ≤ ∑ f₁ ∈ F.attach, #((S f₁.1 f₁.2).biUnion fun z ↦
          ({f₂ ∈ P ×ˢ P | z ∈ Flat f₂.1 f₂.2}).image fun f₂ ↦ (f₁.1, f₂)) :=
        Finset.card_biUnion_le
    _ ≤ ∑ _f₁ ∈ F.attach, B * #P := by
        refine Finset.sum_le_sum fun ⟨f₁, hf₁⟩ _ ↦ ?_
        calc #((S f₁ hf₁).biUnion fun z ↦
              ({f₂ ∈ P ×ˢ P | z ∈ Flat f₂.1 f₂.2}).image fun f₂ ↦ (f₁, f₂))
            ≤ ∑ z ∈ S f₁ hf₁, #(({f₂ ∈ P ×ˢ P | z ∈ Flat f₂.1 f₂.2}).image fun f₂ ↦ (f₁, f₂)) :=
              Finset.card_biUnion_le
          _ ≤ ∑ _z ∈ S f₁ hf₁, #P := by
              refine Finset.sum_le_sum fun z _ ↦ ?_
              exact Finset.card_image_le.trans (card_flats_through_point_le P z)
          _ = #(S f₁ hf₁) * #P := by simp
          _ ≤ B * #P := Nat.mul_le_mul_right _ (hS_card f₁ hf₁)
    _ = #F * B * #P := by
        simp [mul_assoc]

/-- The affine hyperplane `{z | ⟪α, z.1⟫ + ⟪β, z.2⟫ = c}` in `ℝ^m × ℝ^(m + 1)`. -/
def Hyperplane {m : ℕ} (α : ℝ^m) (beta : ℝ^(m + 1)) (c : ℝ) : Set (ℝ^m × ℝ^(m + 1)) :=
  {z | ⟪α, z.1⟫_ℝ + ⟪beta, z.2⟫_ℝ = c}

/-- For a fixed `a` and generic `p ≠ q`, `Flat a p` and `Flat a q` cannot both lie in the
same proper hyperplane `Hyperplane α β c`. -/
theorem eq_of_flat_subset_hyperplane {m : ℕ} {α : ℝ^m} {beta : ℝ^(m + 1)} {c : ℝ}
    (hαβ : (α, beta) ≠ (0, 0)) {a p q : ℝ^(m + 1)}
    (hp : Flat a p ⊆ Hyperplane α beta c) (hq : Flat a q ⊆ Hyperplane α beta c)
    (hgen : p ≠ q → (p - q).ofLp (Fin.last m) ≠ 0) : p = q := by
  by_contra hne
  have hlast : (p - q).ofLp (Fin.last m) ≠ 0 := hgen hne
  have hmem_p : ∀ x : ℝ^m, ⟪α, x⟫_ℝ + ⟪beta, (p + a) - skewAct x (p - a)⟫_ℝ = c :=
    fun x ↦ @hp (x, (p + a) - skewAct x (p - a)) rfl
  have hmem_q : ∀ x : ℝ^m, ⟪α, x⟫_ℝ + ⟪beta, (q + a) - skewAct x (q - a)⟫_ℝ = c :=
    fun x ↦ @hq (x, (q + a) - skewAct x (q - a)) rfl
  have hdiff : ∀ x : ℝ^m, ⟪beta, (p - q) - skewAct x (p - q)⟫_ℝ = 0 := by
    intro x
    have h1 := hmem_p x
    have h2 := hmem_q x
    have h3 : ((p + a) - skewAct x (p - a)) - ((q + a) - skewAct x (q - a)) =
        (p - q) - skewAct x (p - q) := by
      simp only [skewAct_sub]
      abel
    rw [← h3, inner_sub_right]
    linarith
  have hbeta_perp : ⟪beta, p - q⟫_ℝ = 0 := by
    have h0 := hdiff 0
    have hskew0 : skewAct (0 : ℝ^m) (p - q) = 0 := by
      ext k; refine Fin.lastCases ?_ ?_ k <;> simp [skewAct]
    rw [hskew0, sub_zero] at h0
    exact h0
  have hskew_perp : ∀ x : ℝ^m, ⟪beta, skewAct x (p - q)⟫_ℝ = 0 := by
    intro x
    have hx := hdiff x
    rw [inner_sub_right, hbeta_perp, zero_sub, neg_eq_zero] at hx
    exact hx
  have hcoord : ∀ i : Fin m,
      beta.ofLp i.castSucc * (p - q).ofLp (Fin.last m) =
        beta.ofLp (Fin.last m) * (p - q).ofLp i.castSucc := by
    intro i
    let x : ℝ^m := PiLp.single 2 i 1
    have hx := hskew_perp x
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fin.sum_univ_castSucc, skewAct_ofLp_last] at hx
    simp only [skewAct_ofLp_castSucc, x, PiLp.single_apply] at hx
    have hsum1 : ∑ j : Fin m, -(p - q).ofLp (Fin.last m) * (if j = i then 1 else 0) *
        beta.ofLp j.castSucc = -(p - q).ofLp (Fin.last m) * beta.ofLp i.castSucc := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hsum2 : ∑ j : Fin m, (p - q).ofLp j.castSucc * (if j = i then 1 else 0) =
        (p - q).ofLp i.castSucc := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hsum1, hsum2] at hx
    linarith
  have hbeta_last : beta.ofLp (Fin.last m) = 0 := by
    have hip := hbeta_perp
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fin.sum_univ_castSucc] at hip
    have hmul : (p - q).ofLp (Fin.last m) *
        ((∑ i : Fin m, (p - q).ofLp i.castSucc * beta.ofLp i.castSucc) +
          (p - q).ofLp (Fin.last m) * beta.ofLp (Fin.last m)) = 0 := by
      rw [hip, mul_zero]
    have hrew : (p - q).ofLp (Fin.last m) *
        ((∑ i : Fin m, (p - q).ofLp i.castSucc * beta.ofLp i.castSucc) +
          (p - q).ofLp (Fin.last m) * beta.ofLp (Fin.last m)) =
        beta.ofLp (Fin.last m) *
          ((∑ i : Fin m, ((p - q).ofLp i.castSucc) ^ 2) +
            ((p - q).ofLp (Fin.last m)) ^ 2) := by
      rw [mul_add, Finset.mul_sum, mul_add, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hc := hcoord i
        linear_combination (p - q).ofLp i.castSucc * hc
      · ring
    rw [hrew, mul_eq_zero] at hmul
    refine hmul.resolve_right ?_
    have hpos : 0 < ((p - q).ofLp (Fin.last m)) ^ 2 := sq_pos_of_ne_zero hlast
    have hnonneg : 0 ≤ ∑ i : Fin m, ((p - q).ofLp i.castSucc) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith
  have hbeta_zero : beta = 0 := by
    ext k
    refine Fin.lastCases hbeta_last (fun i ↦ ?_) k
    have hc := hcoord i
    rw [hbeta_last, zero_mul, mul_eq_zero] at hc
    exact hc.resolve_right hlast
  have hα_zero : α = 0 := by
    have h0 := hmem_p 0
    rw [hbeta_zero, inner_zero_left, inner_zero_right, add_zero] at h0
    subst h0
    have h1 := hmem_p α
    rw [hbeta_zero, inner_zero_left, add_zero, real_inner_self_eq_norm_sq, sq_eq_zero_iff,
      norm_eq_zero] at h1
    exact h1
  exact hαβ (Prod.ext hα_zero hbeta_zero)

open Classical in
/-- Any proper affine hyperplane `Hyperplane α β c` in `ℝ^m × ℝ^(m + 1)` contains at most
`#P` flats of a generic point set `P`. -/
theorem card_flats_subset_hyperplane_le {m : ℕ} (P : Finset (ℝ^(m + 1)))
    {α : ℝ^m} {beta : ℝ^(m + 1)} {c : ℝ} (hαβ : (α, beta) ≠ (0, 0))
    (hgen : ∀ a ∈ P, ∀ p ∈ P, ∀ b ∈ P, ∀ q ∈ P,
      p - a ≠ q - b → (p - a).ofLp (Fin.last m) ≠ (q - b).ofLp (Fin.last m)) :
    #{f ∈ P ×ˢ P | Flat f.1 f.2 ⊆ Hyperplane α beta c} ≤ #P := by
  calc #{f ∈ P ×ˢ P | Flat f.1 f.2 ⊆ Hyperplane α beta c}
      = #(({f ∈ P ×ˢ P | Flat f.1 f.2 ⊆ Hyperplane α beta c}).image Prod.fst) := by
          refine (Finset.card_image_of_injOn ?_).symm
          intro f₁ hf₁ f₂ hf₂ hfst
          simp only [Finset.coe_filter, Finset.mem_product] at hf₁ hf₂
          rcases hf₁ with ⟨⟨ha₁, hp₁⟩, hsub₁⟩
          rcases hf₂ with ⟨⟨_, hp₂⟩, hsub₂⟩
          refine Prod.ext hfst ?_
          have hsub : Flat f₁.1 f₂.2 ⊆ Hyperplane α beta c := hfst ▸ hsub₂
          refine eq_of_flat_subset_hyperplane hαβ hsub₁ hsub (fun hne ↦ ?_)
          have hne_diff : f₁.2 - f₁.1 ≠ f₂.2 - f₁.1 := sub_left_inj.not.mpr hne
          have hlast := hgen f₁.1 ha₁ f₁.2 hp₁ f₁.1 ha₁ f₂.2 hp₂ hne_diff
          have hsub_last :
              (f₁.2 - f₂.2).ofLp (Fin.last m) =
                (f₁.2 - f₁.1).ofLp (Fin.last m) - (f₂.2 - f₁.1).ofLp (Fin.last m) := by
            have : f₁.2 - f₂.2 = (f₁.2 - f₁.1) - (f₂.2 - f₁.1) :=
              (sub_sub_sub_cancel_right f₁.2 f₂.2 f₁.1).symm
            rw [this, PiLp.sub_apply]
          rw [hsub_last]
          exact sub_ne_zero.mpr hlast
    _ ≤ #P := by
          refine Finset.card_le_card ?_
          intro a ha
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product] at ha
          rcases ha with ⟨f, ⟨⟨hf1, _⟩, _⟩, rfl⟩
          exact hf1

end Erdos1083
