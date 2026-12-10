import Submission.FiberRank31

/-! # Generic-fiber multiplicity from bounded-degree interpolation

Over a generic fiber field, bounded delta polynomials give surjectivity both on values and
on first-order directional jets. With a linear chart specialized to the generic fiber, lift
independent monomials back to the ambient constant field. The sharp Hilbert upper bound
then yields approximate separators and a bounded-degree nonzero conormal witness.
-/

open MvPolynomial

namespace Erdos1083.FiberRank

noncomputable section

variable {K L A W σ τ ι : Type*} [Field K] [Field L] [Algebra K L]
  [CommRing A] [Algebra K A] [AddCommGroup W] [Module K W] [Module L W] [IsScalarTower K L W]

variable {V : Type*} [AddCommGroup V] [Module K V]

/-- Filtered-kernel version: the jet map `J` need only annihilate those relations of the
comparison map `φ` that occur within the claimed degree bound. In particular take `φ = J`
to bound the dimension of the actual filtered jet image. -/
theorem choose_slice_lower_filtered [Finite σ] [Fintype ι] [Fintype τ]
    (φ : MvPolynomial σ K →ₗ[K] V) (J : MvPolynomial σ K →ₗ[K] W)
    (b : τ → MvPolynomial σ K) (hb : ∀ j, (b j).totalDegree ≤ 1)
    (u : τ → L) (hu : AlgebraicIndependent K u)
    (hcomm : ∀ j x, J (b j * x) = u j • J x)
    (v : ι → MvPolynomial σ K) (s t : ℕ) (hv : ∀ i, (v i).totalDegree ≤ s)
    (hi : LinearIndependent L (fun i => J (v i)))
    (hker : ∀ f : MvPolynomial σ K, f.totalDegree ≤ s + t → φ f = 0 → J f = 0) :
    Fintype.card ι * (Fintype.card τ + t).choose t ≤
      Module.finrank K ((restrictTotalDegree σ K (s+t)).map φ) := by
  classical
  let F : (ι → restrictTotalDegree τ K t) →ₗ[K] MvPolynomial σ K :=
    { toFun := fun p => ∑ i, aeval b (p i).1 * v i
      map_add' := by intro p q; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by intro c p; simp [Finset.smul_sum] }
  have hd (p : ι → restrictTotalDegree τ K t) : (F p).totalDegree ≤ s+t := by
    apply totalDegree_finsetSum_le
    intro i _
    have h1 := (subst_totalDegree_le b hb (p i).1).trans ((mem_restrictTotalDegree _ _ _).mp (p i).2)
    exact (totalDegree_mul _ _).trans ((Nat.add_le_add h1 (hv i)).trans_eq <| Nat.add_comm _ _)
  let G := (φ.comp F).codRestrict ((restrictTotalDegree σ K (s+t)).map φ)
    (fun p => ⟨F p, (mem_restrictTotalDegree _ _ _).mpr (hd p), rfl⟩)
  have hG : Function.Injective G := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro p hp
    have hj := hker _ (hd p) (congrArg Subtype.val hp)
    change J (∑ i, aeval b (p i).1 * v i) = 0 at hj
    have hJ (f : MvPolynomial τ K) (x) : J (aeval b f * x) = aeval u f • J x :=
      eval_with_base (AlgHom.id K _) J b u hcomm _ _
    simp only [map_sum, hJ] at hj
    funext i
    apply Subtype.ext
    change (p i).1 = 0
    exact (algebraicIndependent_iff_injective_aeval.mp hu) <|
      (Fintype.linearIndependent_iff.mp hi _ hj i).trans (map_zero (aeval u)).symm
  simpa only [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    finrank_restrictTotalDegree] using LinearMap.finrank_le_finrank_of_injective hG

variable {ν : Type*}

/-- A surjective bounded-degree linear evaluation over an extension field already has a
basis among images of unit-coefficient monomials. In particular, the choice involves no
coefficients from that extension field. -/
theorem exists_monomial_frame [FiniteDimensional L W] (Q : MvPolynomial ν L →ₗ[L] W)
    (s : ℕ) (hs : ∀ w, ∃ f : MvPolynomial ν L, f.totalDegree ≤ s ∧ Q f = w) :
    ∃ e : Fin (Module.finrank L W) → ν →₀ ℕ,
      (∀ i, (e i).sum (fun _ a => a) ≤ s) ∧
      LinearIndependent L (fun i => Q (monomial (e i) 1)) := by
  classical
  let S : Set W := {w | ∃ m : ν →₀ ℕ, m.sum (fun _ a => a) ≤ s ∧ Q (monomial m 1) = w}
  have hS : Submodule.span L S = ⊤ := by
    apply top_unique
    intro w _
    obtain ⟨f, hf, rfl⟩ := hs w
    rw [as_sum f, map_sum]
    apply Submodule.sum_mem
    intro m hm
    have h1 : Q (monomial m 1) ∈ Submodule.span L S :=
      Submodule.subset_span ⟨m, (le_totalDegree hm).trans hf, rfl⟩
    simpa only [← map_smul, smul_monomial, smul_eq_mul, mul_one] using
      (Submodule.span L S).smul_mem (coeff m f) h1
  obtain ⟨w, hw, _, hi⟩ := Submodule.exists_fun_fin_finrank_span_eq L S
  have hcard : Module.finrank L (Submodule.span L S) = Module.finrank L W := by
    rw [hS, finrank_top]
  let g := finCongr hcard.symm
  choose e he hev using fun i => hw (g i)
  refine ⟨e, he, ?_⟩
  simp_rw [hev]
  exact hi.comp _ g.injective

/-- Generic-fiber interpolation over `L` implies a lower bound over `K`. A chart sends the
chosen base linear forms to scalars `u` and the transverse linear forms to variables, so each
unit-coefficient transverse monomial lifts to the ambient space without changing its degree.
The rank conclusion is insensitive to relations killed only up to degree `s+t`. -/
theorem choose_of_fiber [Finite σ] [Fintype τ] [FiniteDimensional L W]
    (φ : MvPolynomial σ K →ₗ[K] V)
    (chart : MvPolynomial σ K →ₐ[K] MvPolynomial ν L) (Q : MvPolynomial ν L →ₗ[L] W)
    (b : τ → MvPolynomial σ K) (hb : ∀ j, (b j).totalDegree ≤ 1)
    (u : τ → L) (hu : AlgebraicIndependent K u) (hbu : ∀ j, chart (b j) = C (u j))
    (y : ν → MvPolynomial σ K) (hy : ∀ j, (y j).totalDegree ≤ 1) (hxy : ∀ j, chart (y j) = X j)
    (s t : ℕ) (hs : ∀ w, ∃ f : MvPolynomial ν L, f.totalDegree ≤ s ∧ Q f = w)
    (hker : ∀ f : MvPolynomial σ K, f.totalDegree ≤ s+t → φ f = 0 → Q (chart f) = 0) :
    Module.finrank L W * (Fintype.card τ + t).choose t ≤
      Module.finrank K ((restrictTotalDegree σ K (s+t)).map φ) := by
  classical
  let J := (Q.restrictScalars K).comp chart.toLinearMap
  obtain ⟨e, he, hi⟩ := exists_monomial_frame Q s hs
  let v := fun i => aeval y (monomial (e i) (1 : K))
  have hX (i) : chart (v i) = monomial (e i) 1 := by
    dsimp only [v]
    simp only [aeval_monomial, map_one, one_mul, Finsupp.prod, map_prod, map_pow, hxy]
    rw [monomial_eq, C_1, one_mul]
    rfl
  have hJX : LinearIndependent L (fun i => J (v i)) := by
    change LinearIndependent L (fun i => Q (chart (v i)))
    simpa only [hX] using hi
  have hJb (j x) : J (b j * x) = u j • J x := by
    change Q (chart (b j * x)) = u j • Q (chart x)
    rw [map_mul, hbu, C_mul', map_smul]
  have hv (i) : (v i).totalDegree ≤ s :=
    (subst_totalDegree_le y hy _).trans ((totalDegree_monomial_le _ _).trans (he i))
  simpa only [Fintype.card_fin] using
    choose_slice_lower_filtered φ J b hb u hu hJb v s t hv hJX hker

/-- Evaluation of a directional derivative at a point. This definition does not require
choosing a module structure from evaluation on the value field. -/
noncomputable def firstDeriv (x d : ν → L) : MvPolynomial ν L →ₗ[L] L :=
  (aeval x).toLinearMap.comp (mkDerivation L (fun j => C (d j))).toLinearMap

@[simp] theorem firstDeriv_X (x d : ν → L) (j : ν) : firstDeriv x d (X j) = d j := by
  simp [firstDeriv]

@[simp] theorem firstDeriv_C (x d : ν → L) (c : L) : firstDeriv x d (C c) = 0 := by
  change aeval x ((mkDerivation L _ : Derivation L (MvPolynomial ν L) (MvPolynomial ν L))
    (algebraMap L (MvPolynomial ν L) c)) = 0
  simp

@[simp] theorem firstDeriv_mul (x d : ν → L) (f g : MvPolynomial ν L) :
    firstDeriv x d (f*g) = (aeval x f) * firstDeriv x d g + (aeval x g) * firstDeriv x d f := by
  simp [firstDeriv, Derivation.leibniz, smul_eq_mul]

private lemma firstDeriv_sq (x d : ν → L) (f : MvPolynomial ν L) :
    firstDeriv x d (f^2) = 2 * (aeval x f) * firstDeriv x d f := by
  rw [pow_two, firstDeriv_mul]
  ring

/-- Collect the values and first-order directional derivatives at the marked fiber points. -/
noncomputable def jetMap (x d : ι → ν → L) : MvPolynomial ν L →ₗ[L] ((ι → L) × (ι → L)) :=
  (LinearMap.pi fun i => (aeval (x i)).toLinearMap).prod (LinearMap.pi fun i => firstDeriv (x i) (d i))

/-- Bounded-degree value separators at marked points give full value-and-directional-derivative
interpolation in degree `2*s+1`, for any nonzero directions. The usual squared selectors
kill both jets at all competing points. -/
theorem jetMap_surjective_bounded [Fintype ι] (x d : ι → ν → L) (hd : ∀ i, ∃ j, d i j ≠ 0)
    (s : ℕ) (δ : ι → MvPolynomial ν L) (hdeg : ∀ i, (δ i).totalDegree ≤ s)
    (hself : ∀ i, aeval (x i) (δ i) = 1) (hother : ∀ i j, i ≠ j → aeval (x j) (δ i) = 0)
    (w : (ι → L) × (ι → L)) :
    ∃ f : MvPolynomial ν L, f.totalDegree ≤ 2*s+1 ∧ jetMap x d f = w := by
  classical
  choose k hk using hd
  let γ (i) := (w.2 i - 2 * w.1 i * firstDeriv (x i) (d i) (δ i)) / d i (k i)
  let g (i) : MvPolynomial ν L := C (w.1 i) + C (γ i) * (X (k i) - C (x i (k i)))
  have hg (i) : (g i).totalDegree ≤ 1 := by
    apply (totalDegree_add _ _).trans
    apply max_le
    · simp
    · apply (totalDegree_mul _ _).trans
      simpa using (totalDegree_sub_C_le (X (R := L) (k i)) (x i (k i))).trans_eq (totalDegree_X _)
  have hg0 (i) : aeval (x i) (g i) = w.1 i := by simp [g]
  have hg1 (i) : firstDeriv (x i) (d i) (g i) = γ i * d i (k i) := by simp [g]
  refine ⟨∑ i, (δ i)^2 * g i, totalDegree_finsetSum_le (fun i _ => ?_), ?_⟩
  · exact (totalDegree_mul _ _).trans <| Nat.add_le_add
      ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left 2 (hdeg i))) (hg i)
  apply Prod.ext <;> funext j
  · change aeval (x j) (∑ i, (δ i)^2 * g i) = w.1 j
    simp only [map_sum, map_mul, map_pow]
    rw [Fintype.sum_eq_single j, hself, hg0]
    · ring
    · intro i hij
      simp [hother _ _ hij]
  · change firstDeriv (x j) (d j) (∑ i, (δ i)^2 * g i) = w.2 j
    simp only [map_sum, firstDeriv_mul, map_pow, firstDeriv_sq]
    rw [Fintype.sum_eq_single j, hself, hg0, hg1]
    · dsimp [γ]
      field_simp [hk]
      ring
    · intro i hij
      simp [hother _ _ hij]

/-- Collect the values on a family of marked points on the generic fiber. -/
noncomputable def fiberEval (x : ι → ν → L) : MvPolynomial ν L →ₗ[L] (ι → L) :=
  LinearMap.pi fun i => (aeval (x i)).toLinearMap

private theorem fiberEval_surjective_bounded [Fintype ι] (x : ι → ν → L) (s : ℕ)
    (δ : ι → MvPolynomial ν L) (hdeg : ∀ i, (δ i).totalDegree ≤ s)
    (hself : ∀ i, aeval (x i) (δ i) = 1) (hother : ∀ i j, i ≠ j → aeval (x j) (δ i) = 0)
    (w : ι → L) : ∃ f : MvPolynomial ν L, f.totalDegree ≤ s ∧ fiberEval x f = w := by
  classical
  refine ⟨∑ i, C (w i) * δ i, totalDegree_finsetSum_le (fun i _ => ?_), ?_⟩
  · exact (totalDegree_mul _ _).trans (by simpa using hdeg i)
  · funext j
    change aeval (x j) (∑ i, C (w i) * δ i) = w j
    simp only [map_sum, map_mul, aeval_C]
    change ∑ i, w i * aeval (x j) (δ i) = w j
    rw [Fintype.sum_eq_single j, hself, mul_one]
    intro i hij
    simp [hother _ _ hij]

/-- Ordinary value-separator version of the generic-fiber Hilbert lower bound. -/
theorem choose_of_separators [Finite σ] [Fintype τ] [Fintype ι]
    (φ : MvPolynomial σ K →ₗ[K] V) (chart : MvPolynomial σ K →ₐ[K] MvPolynomial ν L)
    (b : τ → MvPolynomial σ K) (hb : ∀ j, (b j).totalDegree ≤ 1)
    (u : τ → L) (hu : AlgebraicIndependent K u) (hbu : ∀ j, chart (b j) = C (u j))
    (y : ν → MvPolynomial σ K) (hy : ∀ j, (y j).totalDegree ≤ 1) (hxy : ∀ j, chart (y j) = X j)
    (x : ι → ν → L) (s t : ℕ) (δ : ι → MvPolynomial ν L) (hdeg : ∀ i, (δ i).totalDegree ≤ s)
    (hself : ∀ i, aeval (x i) (δ i) = 1) (hother : ∀ i j, i ≠ j → aeval (x j) (δ i) = 0)
    (hker : ∀ f : MvPolynomial σ K, f.totalDegree ≤ s+t → φ f = 0 → ∀ i, aeval (x i) (chart f) = 0) :
    Fintype.card ι * (Fintype.card τ + t).choose t ≤
      Module.finrank K ((restrictTotalDegree σ K (s+t)).map φ) := by
  simpa only [Module.finrank_pi] using choose_of_fiber φ chart (fiberEval x) b hb u hu hbu y hy hxy s t
    (fiberEval_surjective_bounded x s δ hdeg hself hother) (fun f hf h => funext (hker f hf h))

/-- First-order version: the only new kernel assumption is that the directional derivative
also annihilates ambient relations up to the stated degree. -/
theorem choose_of_firstJets [Finite σ] [Fintype τ] [Fintype ι]
    (φ : MvPolynomial σ K →ₗ[K] V) (chart : MvPolynomial σ K →ₐ[K] MvPolynomial ν L)
    (b : τ → MvPolynomial σ K) (hb : ∀ j, (b j).totalDegree ≤ 1)
    (u : τ → L) (hu : AlgebraicIndependent K u) (hbu : ∀ j, chart (b j) = C (u j))
    (y : ν → MvPolynomial σ K) (hy : ∀ j, (y j).totalDegree ≤ 1) (hxy : ∀ j, chart (y j) = X j)
    (x d : ι → ν → L) (hd : ∀ i, ∃ j, d i j ≠ 0)
    (s t : ℕ) (δ : ι → MvPolynomial ν L) (hdeg : ∀ i, (δ i).totalDegree ≤ s)
    (hself : ∀ i, aeval (x i) (δ i) = 1) (hother : ∀ i j, i ≠ j → aeval (x j) (δ i) = 0)
    (hker : ∀ f : MvPolynomial σ K, f.totalDegree ≤ (2*s+1)+t → φ f = 0 →
      ∀ i, aeval (x i) (chart f) = 0 ∧ firstDeriv (x i) (d i) (chart f) = 0) :
    2 * Fintype.card ι * (Fintype.card τ + t).choose t ≤
      Module.finrank K ((restrictTotalDegree σ K ((2*s+1)+t)).map φ) := by
  have hz (f : MvPolynomial σ K) (hf : f.totalDegree ≤ (2*s+1)+t) (h : φ f = 0) :
      jetMap x d (chart f) = 0 := by
    apply Prod.ext
    · funext i
      change aeval (x i) (chart f) = 0
      exact (hker f hf h i).1
    · funext i
      change firstDeriv (x i) (d i) (chart f) = 0
      exact (hker f hf h i).2
  have hh := choose_of_fiber φ chart (jetMap x d) b hb u hu hbu y hy hxy (2*s+1) t
    (jetMap_surjective_bounded x d hd s δ hdeg hself hother) hz
  simpa only [Module.finrank_prod, Module.finrank_pi, two_mul] using hh

private lemma add_pow_succ_le (x y : ℕ) : ∀ k : ℕ,
    (x+y)^(k+1) ≤ x^(k+1) + (k+1)*y*(x+y)^k
  | 0 => by simp
  | k+1 => by
    have h₁ := Nat.mul_le_mul_right x (add_pow_succ_le x y k)
    have h₂ := Nat.mul_le_mul_left (((k+1)*y)*(x+y)^k) (Nat.le_add_right x y)
    calc
      (x+y)^(k+1+1) = (x+y)^(k+1)*x + (x+y)^(k+1)*y := by ring
      _ ≤ (x^(k+1)+(k+1)*y*(x+y)^k)*x + (x+y)^(k+1)*y := Nat.add_le_add_right h₁ _
      _ ≤ x^(k+1+1) + (k+1)*y*(x+y)^(k+1) + (x+y)^(k+1)*y := by
        have he : x^(k+1)*x = x^(k+1+1) := (pow_succ _ _).symm
        rw [add_mul, he]
        exact Nat.add_le_add_right (Nat.add_le_add_left (by simpa only [pow_succ, ← mul_assoc] using h₂) _) _
      _ = _ := by ring

/-- Enlarging a large degree bound by `s` changes the binomial dimension by at most 5/4.
An explicit sufficient hypothesis `t ≥ 5*k*(s+k)` is uniform in all affine sections. -/
theorem choose_five_fourths (k s t : ℕ) (h : 5*k*(s+k) ≤ t) :
    4*(k+(s+t)).choose (s+t) ≤ 5*(k+t).choose t := by
  have hratio : 4 * (s+t+k)^k ≤ 5 * t^k := by
    cases k with
    | zero => simp
    | succ k =>
      let y := s+(k+1)
      have hy : 5*(k+1)*y ≤ t+y := h.trans (Nat.le_add_right _ _)
      have h₁ := Nat.mul_le_mul_left 5 (add_pow_succ_le t y k)
      have h₂ := Nat.mul_le_mul_right ((t+y)^k) hy
      have he : (t+y) * (t+y)^k = (t+y)^(k+1) := (pow_succ' _ _).symm
      have hs : s+t+(k+1) = t+y := by dsimp [y]; omega
      rw [hs]
      rw [he] at h₂
      nlinarith only [h₁, h₂]
  have hlow : t^k ≤ (t+1).ascFactorial k :=
    (Nat.pow_le_pow_left (t.le_succ) _).trans (Nat.pow_succ_le_ascFactorial _ _)
  have hhigh := Nat.ascFactorial_le_pow_add (s+t) k
  have hsub : 4*(s+t+1).ascFactorial k ≤ 5*(t+1).ascFactorial k :=
    ((Nat.mul_le_mul_left 4 hhigh).trans hratio).trans (Nat.mul_le_mul_left _ hlow)
  rw [Nat.ascFactorial_eq_factorial_mul_choose, Nat.ascFactorial_eq_factorial_mul_choose] at hsub
  have he (n : ℕ) : (n+k).choose k = (k+n).choose n := by
    rw [Nat.add_comm n k, Nat.choose_symm_add]
  rw [he, he, mul_left_comm 4, mul_left_comm 5] at hsub
  exact Nat.le_of_mul_le_mul_left hsub (Nat.factorial_pos _)

/-- A quantitative branch-redirection bound, from lower and upper Hilbert comparisons at
the shifted degree. Here `p` is the parent's degree and `q` the summed alternative degree. -/
theorem four_alternatives_le (k s t p q : ℕ) (ht : 5*k*(s+k) ≤ t)
    (hupper : (p+q)*(k+t).choose t ≤ p*(k+(s+t)).choose (s+t)) : 4*q ≤ p := by
  have h1 := Nat.mul_le_mul_left 4 hupper
  have h2 := Nat.mul_le_mul_left p (choose_five_fourths k s t ht)
  have h3 : (4*(p+q))*(k+t).choose t ≤ (5*p)*(k+t).choose t := by
    nlinarith only [h1, h2]
  have hpos : 0 < (k+t).choose t := Nat.choose_pos (Nat.le_add_left _ _)
  have := Nat.le_of_mul_le_mul_right h3 hpos
  omega

/-- If the Hilbert upper bound uses just one copy of the sheet count, there must be an
actual bounded-degree relation with a nonzero directional derivative. This gives the cut
needed at a non-invariant component without imposing any condition on high-degree relations. -/
theorem exists_firstJet_witness [Finite σ] [Fintype τ] [Fintype ι] [Nonempty ι]
    (φ : MvPolynomial σ K →ₗ[K] V) (chart : MvPolynomial σ K →ₐ[K] MvPolynomial ν L)
    (b : τ → MvPolynomial σ K) (hb : ∀ j, (b j).totalDegree ≤ 1)
    (u : τ → L) (hu : AlgebraicIndependent K u) (hbu : ∀ j, chart (b j) = C (u j))
    (y : ν → MvPolynomial σ K) (hy : ∀ j, (y j).totalDegree ≤ 1) (hxy : ∀ j, chart (y j) = X j)
    (x d : ι → ν → L) (hd : ∀ i, ∃ j, d i j ≠ 0)
    (s t : ℕ) (δ : ι → MvPolynomial ν L) (hdeg : ∀ i, (δ i).totalDegree ≤ s)
    (hself : ∀ i, aeval (x i) (δ i) = 1) (hother : ∀ i j, i ≠ j → aeval (x j) (δ i) = 0)
    (hval : ∀ f : MvPolynomial σ K, φ f = 0 → ∀ i, aeval (x i) (chart f) = 0)
    (ht : 5 * Fintype.card τ * (2*s+1+Fintype.card τ) ≤ t)
    (hupper : Module.finrank K ((restrictTotalDegree σ K ((2*s+1)+t)).map φ) ≤
      Fintype.card ι * (Fintype.card τ + ((2*s+1)+t)).choose ((2*s+1)+t)) :
    ∃ f : MvPolynomial σ K, f.totalDegree ≤ (2*s+1)+t ∧ φ f = 0 ∧
      ∃ i, firstDeriv (x i) (d i) (chart f) ≠ 0 := by
  classical
  by_contra! hn
  have hL := choose_of_firstJets φ chart b hb u hu hbu y hy hxy x d hd s t δ hdeg hself hother
    (fun f hf h i => ⟨hval f h i, hn f hf h i⟩)
  have hq := four_alternatives_le (Fintype.card τ) (2*s+1) t (Fintype.card ι) (Fintype.card ι) ht
    (by simpa only [two_mul] using hL.trans hupper)
  have := Fintype.card_pos (α := ι)
  omega

end
end Erdos1083.FiberRank

#print axioms Erdos1083.FiberRank.choose_slice_lower

#print axioms Erdos1083.FiberRank.choose_slice_lower_filtered

#print axioms Erdos1083.FiberRank.exists_firstJet_witness
#print axioms Erdos1083.FiberRank.choose_of_separators
