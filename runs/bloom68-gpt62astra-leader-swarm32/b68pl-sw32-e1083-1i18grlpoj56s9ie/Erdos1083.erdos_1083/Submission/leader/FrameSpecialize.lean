import FormalConjecturesUtil

/-!
# Simultaneous specialization of bounded-degree tests

Given several clouds parametrized polynomially over an infinite field, all their
interpolation certificates at a single extension-field parameter can be realized
simultaneously at a base-field parameter, avoiding one prescribed divisor.
-/

noncomputable section

open MvPolynomial Matrix
namespace Erdos1083.FrameSpecialize

variable {K E τ σ γ : Type*} [Field K] [Field E] [Algebra K E]

/-- Surjectivity of evaluation on polynomials of degree at most `D`. -/
def Interpolates {F : Type*} [Field F] {ι σ : Type*} (x : ι → σ → F) (D : ℕ) : Prop :=
  ∀ f : ι → F, ∃ p : MvPolynomial σ F, p.totalDegree ≤ D ∧ ∀ i, eval (x i) p = f i

private theorem exists_eval_ne_zero [Infinite K] {μ : Type*} {P : MvPolynomial μ K}
    (h : P ≠ 0) : ∃ u : μ → K, eval u P ≠ 0 := by
  by_contra! hc
  exact h <| MvPolynomial.funext fun u => (hc u).trans (map_zero (eval u)).symm

/-- Finite products of determinants detect simultaneous surjectivity. Auxiliary
variables represent right inverses; their existence is needed at one point only. -/
theorem specialize_matrices [Infinite K]
    {G : Finset γ} {I J : γ → Type*} [∀ g, Fintype (I g)] [∀ g, Fintype (J g)]
    (A : ∀ g, Matrix (I g) (J g) (MvPolynomial τ K)) (u : τ → E)
    (δ : MvPolynomial τ K) (hδ : aeval u δ ≠ 0)
    (h : ∀ g ∈ G, Function.Surjective (((A g).map (aeval u)).mulVec)) :
    ∃ t : τ → K, eval t δ ≠ 0 ∧ ∀ g ∈ G, Function.Surjective (((A g).map (eval t)).mulVec) := by
  classical
  let aux := (g : γ) × J g × I g
  let Var := τ ⊕ aux
  let B (g : γ) : Matrix (J g) (I g) (MvPolynomial Var K) :=
    of fun j i => X (.inr ⟨g, j, i⟩)
  let A' (g : γ) : Matrix (I g) (J g) (MvPolynomial Var K) :=
    (A g).map (rename Sum.inl)
  let P (g : γ) := (A' g * B g).det
  let D : MvPolynomial Var K := (rename Sum.inl) δ
  let Z := D * ∏ g ∈ G, P g
  have hD : D ≠ 0 := by
    intro he
    apply hδ
    have := congrArg (aeval (Sum.elim u (fun _ : aux => 0))) he
    simpa [D, aeval_rename, Function.comp_def] using this
  have hP (g : γ) (hg : g ∈ G) : P g ≠ 0 := by
    obtain ⟨b, hb⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp (h g hg)
    let v (a : aux) : E := if ha : a.1 = g then b (ha ▸ a.2.1) (ha ▸ a.2.2) else 0
    let h' : MvPolynomial Var K →ₐ[K] E := aeval (Sum.elim u v)
    have heA : (A' g).map h' = (A g).map (aeval u) := by
      ext i j
      simp [h', A', aeval_rename, Function.comp_def]
    have heB : (B g).map h' = b := by ext i j; simp [B, h', v]
    intro hzero
    have hz : h' (P g) = 0 := by rw [hzero, map_zero]
    rw [show h' (P g) = ((A' g * B g).map h').det from h'.map_det _, Matrix.map_mul,
      heA, heB, hb, det_one] at hz
    exact one_ne_zero hz
  obtain ⟨w, hw⟩ := exists_eval_ne_zero (show Z ≠ 0 from
    mul_ne_zero hD (Finset.prod_ne_zero_iff.mpr hP))
  have hw' : eval w D ≠ 0 ∧ ∀ g ∈ G, eval w (P g) ≠ 0 := by
    simpa [Z, Finset.prod_ne_zero_iff] using hw
  refine ⟨w ∘ Sum.inl, (eval_rename Sum.inl w δ) ▸ hw'.1, fun g hg => ?_⟩
  let t := w ∘ Sum.inl
  have heA : (A' g).map (eval w) = (A g).map (eval t) := by
    ext i j; exact eval_rename _ _ _
  have hdet := hw'.2 g hg
  rw [show eval w (P g) = ((A' g * B g).map (eval w)).det from (eval w).map_det _,
    Matrix.map_mul, heA] at hdet
  have hs := Matrix.mulVec_surjective_iff_isUnit.mpr
    ((isUnit_iff_isUnit_det _).mpr hdet.isUnit)
  intro y
  obtain ⟨x, hx⟩ := hs y
  exact ⟨_, (Matrix.mulVec_mulVec x ((A g).map (eval t)) ((B g).map (eval w))).trans hx⟩

private abbrev Mon (σ : Type*) (D : ℕ) := {m : σ →₀ ℕ // m.degree ≤ D}

private noncomputable instance [Finite σ] (D : ℕ) : Fintype (Mon σ D) :=
  (Finsupp.finite_of_degree_le D).fintype

private def monMatrix {R ι : Type*} [CommSemiring R] (x : ι → σ → R) (D : ℕ) :
    Matrix ι (Mon σ D) R := of fun i m => m.val.prod fun j a => (x i j) ^ a

private def poly {F : Type*} [Field F] [Finite σ] {D : ℕ} (c : Mon σ D → F) :=
  ∑ m, monomial m.val (c m)

private theorem poly_degree {F : Type*} [Field F] [Finite σ] {D : ℕ} (c : Mon σ D → F) :
    (poly c).totalDegree ≤ D :=
  (totalDegree_finsetSum ..).trans <| Finset.sup_le fun m _ =>
    (totalDegree_monomial_le ..).trans m.2

private theorem poly_coeff [Finite σ] (p : MvPolynomial σ K) {D : ℕ} (hp : p.totalDegree ≤ D) :
    poly (fun m : Mon σ D => coeff m.val p) = p := by
  classical
  ext k
  simp only [poly, coeff_sum, coeff_monomial]
  by_cases hk : k.degree ≤ D
  · let m : Mon σ D := ⟨k, hk⟩
    rw [Finset.sum_eq_single_of_mem m (Finset.mem_univ m) fun a _ ha =>
      if_neg (fun h => ha (Subtype.ext h))]
    exact if_pos rfl
  · have he (m : Mon σ D) : m.val ≠ k := fun h => hk (h ▸ m.2)
    simp only [if_neg (he _), Finset.sum_const_zero]
    exact (notMem_support_iff.mp (fun hm => hk ((le_totalDegree hm).trans hp))).symm

private theorem eval_poly [Finite σ] {ι : Type*} (x : ι → σ → K) {D : ℕ}
    (c : Mon σ D → K) (i : ι) : eval (x i) (poly c) = ((monMatrix x D) *ᵥ c) i := by
  classical
  simp [poly, monMatrix, eval_monomial, mulVec, dotProduct, mul_comm]

private theorem interpolates_iff [Finite σ] {ι : Type*} (x : ι → σ → K) (D : ℕ) :
    Interpolates x D ↔ Function.Surjective (monMatrix x D).mulVec := by
  constructor
  · intro h f
    obtain ⟨p, hp, he⟩ := h f
    refine ⟨fun m => coeff m.val p, funext fun i => ?_⟩
    rw [← eval_poly, poly_coeff p hp, he]
  · intro h f
    obtain ⟨c, rfl⟩ := h f
    exact ⟨poly c, poly_degree c, eval_poly x c⟩

private theorem monMatrix_map {R S ι : Type*} [CommSemiring R] [CommSemiring S]
    (x : ι → σ → R) (D : ℕ) (φ : R →+* S) :
    (monMatrix x D).map φ = monMatrix (fun i j => φ (x i j)) D := by
  ext i m
  simp [monMatrix, map_finsuppProd]

/-- Simultaneous specialization for any finite collection of interpolation
blocks, with different numbers of samples and different test degrees in each. -/
theorem specialize_blocks [Finite σ] [Infinite K] {G : Finset γ} {I : γ → Type*}
    [∀ g, Fintype (I g)] (Y : ∀ g, I g → σ → MvPolynomial τ K) (D : γ → ℕ)
    (u : τ → E) (δ : MvPolynomial τ K) (hδ : aeval u δ ≠ 0)
    (H : ∀ g ∈ G, Interpolates (fun i j => aeval u (Y g i j)) (D g)) :
    ∃ t : τ → K, eval t δ ≠ 0 ∧
      ∀ g ∈ G, Interpolates (fun i j => eval t (Y g i j)) (D g) := by
  have h (g) (hg : g ∈ G) := (interpolates_iff ..).mp (H g hg)
  obtain ⟨t, ht, hs⟩ := specialize_matrices (fun g => monMatrix (Y g) (D g)) u δ hδ
    (fun g hg => by simpa only [← (aeval u (R := K)).coe_toRingHom, monMatrix_map] using h g hg)
  refine ⟨t, ht, fun g hg => (interpolates_iff ..).mpr ?_⟩
  simpa only [monMatrix_map] using hs g hg

/-- A common nonzero scaling of the sample coordinates costs no test degree. -/
theorem Interpolates.smul [Finite σ] {ι : Type*} {x : ι → σ → K} {D : ℕ}
    (H : Interpolates x D) {w : K} (hw : w ≠ 0) :
    Interpolates (fun i j => w * x i j) D := by
  classical
  apply (interpolates_iff ..).mpr
  intro y
  obtain ⟨c, hc⟩ := (interpolates_iff ..).mp H y
  refine ⟨fun m => c m / w ^ m.val.degree, funext fun i => ?_⟩
  rw [← hc]
  change ∑ m : Mon σ D, _ = ∑ m : Mon σ D, _
  apply Finset.sum_congr rfl
  intro m _
  change ((m.val.prod fun j a => (w * x i j)^a) * _) = _
  simp only [mul_pow, Finsupp.prod_mul]
  have hp : (m.val.prod fun _ a => w ^ a) = w ^ m.val.degree := Finset.prod_pow_eq_pow_sum ..
  rw [hp]
  change _ = (m.val.prod fun j a => (x i j)^a) * c m
  field_simp

/-- Kronecker-delta test equivalent to surjectivity on a finite block. -/
theorem interpolates_iff_deltas {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → σ → K) (D : ℕ) :
    Interpolates x D ↔ ∀ j, ∃ p : MvPolynomial σ K, p.totalDegree ≤ D ∧
      ∀ i, eval (x i) p = if i = j then 1 else 0 := by
  refine ⟨fun h j => h _, fun h f => ?_⟩
  choose p hd hp using h
  let P := ∑ j, C (f j) * p j
  refine ⟨P, (totalDegree_finsetSum ..).trans (Finset.sup_le fun j _ => ?_), fun i => ?_⟩
  · exact (totalDegree_mul ..).trans <| by simpa using hd j
  · simp [P, hp]

end Erdos1083.FrameSpecialize
