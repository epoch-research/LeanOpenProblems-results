import FormalConjecturesUtil

/-! # Hilbert dimension gain from entire data rays

An affine zero set that contains the *line* through every data direction supports an extra
independent scale factor. Uniformly interpolable directions are rescaled onto many shells,
which are distinguished by a common polynomial (e.g. the squared norm of one unit-vector
coordinate). Nothing requires the ambient zero set to be a cone.
-/

namespace Erdos1083.RayRank

open MvPolynomial
open scoped BigOperators
noncomputable section

variable {K σ : Type*} [Field K]

/-- Scale every argument of a polynomial by `c`. -/
def dilate (c : K) : MvPolynomial σ K →ₐ[K] MvPolynomial σ K :=
  aeval (fun j : σ => C c * X j)

@[simp] theorem eval_dilate (c : K) (x : σ → K) (f : MvPolynomial σ K) :
    eval x (dilate c f) = eval (c • x) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [dilate]
  | add f g hf hg => simp [hf,hg]
  | mul_X f i hf =>
    simp only [map_mul, eval_X, hf]
    rw [dilate, aeval_X, map_mul, eval_C, eval_X]
    rfl

theorem totalDegree_dilate (c : K) (f : MvPolynomial σ K) : (dilate c f).totalDegree ≤ f.totalDegree := by
  classical
  have mon (a : σ →₀ ℕ) (b : K) : (dilate c (monomial a b)).totalDegree ≤ a.sum (fun _ e => e) := by
    change ((bind₁ (fun j => C c * X j)) (monomial a b)).totalDegree ≤ _
    rw [bind₁_monomial]
    apply (totalDegree_mul _ _).trans
    rw [totalDegree_C, zero_add]
    apply (totalDegree_finsetProd _ _).trans
    apply Finset.sum_le_sum
    intro j _
    have h : (C c * X (R := K) j).totalDegree ≤ 1 := (totalDegree_mul _ _).trans (by simp)
    exact (totalDegree_pow _ _).trans ((Nat.mul_le_mul_left _ h).trans_eq (Nat.mul_one _))
  conv_lhs => rw [f.as_sum, map_sum]
  exact totalDegree_finsetSum_le (fun m hm => (mon _ _).trans (le_totalDegree hm))

/-- A Lagrange indicator in one shell statistic. -/
def level {κ : Type*} [Fintype κ] [DecidableEq κ] (q : MvPolynomial σ K) (v : κ → K) (j : κ) :
    MvPolynomial σ K := ∏ l ∈ Finset.univ.erase j, C ((v j - v l)⁻¹) * (q - C (v l))

theorem totalDegree_level {κ : Type*} [Fintype κ] [DecidableEq κ] (q : MvPolynomial σ K)
    (v : κ → K) (j : κ) : (level q v j).totalDegree ≤ (Fintype.card κ - 1) * q.totalDegree := by
  apply (totalDegree_finsetProd _ _).trans
  calc
    _ ≤ ∑ _l ∈ Finset.univ.erase j, q.totalDegree := by
      apply Finset.sum_le_sum
      intro l _
      exact (totalDegree_mul _ _).trans (by simpa using totalDegree_sub_C_le q (v l))
    _ = _ := by simp

theorem eval_level {κ : Type*} [Fintype κ] [DecidableEq κ] (q : MvPolynomial σ K)
    {v : κ → K} (hv : Function.Injective v) (j l : κ) {x : σ → K} (hx : eval x q = v l) :
    eval x (level q v j) = if l = j then 1 else 0 := by
  classical
  rw [level, map_prod]
  split_ifs with he
  · subst l
    apply Finset.prod_eq_one
    intro i hi
    have hn : v j ≠ v i := hv.ne (Finset.ne_of_mem_erase hi).symm
    simp [hx, sub_ne_zero.mpr hn]
  · apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨he,Finset.mem_univ _⟩)
    simp [hx]

/-- If the unscaled points admit bounded Lagrange interpolation, then multiplying by the
level indicators gives Kronecker tests on *all* scaled copies at once. -/
theorem scaled_selectors {ι κ : Type*} [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (x : ι → σ → K) {D : ℕ} (h : ∀ i, ∃ f : MvPolynomial σ K, f.totalDegree ≤ D ∧
      ∀ l, eval (x l) f = if l = i then 1 else 0)
    (q : MvPolynomial σ K) (r v : κ → K) (hr : ∀ j, r j ≠ 0) (hv : Function.Injective v)
    (hq : ∀ i j, eval (r j • x i) q = v j) (i : ι) (j : κ) :
    ∃ F : MvPolynomial σ K, F.totalDegree ≤ D + (Fintype.card κ - 1) * q.totalDegree ∧
      ∀ a b, eval (r b • x a) F = if (a,b) = (i,j) then 1 else 0 := by
  classical
  obtain ⟨f,hD,hf⟩ := h i
  refine ⟨dilate (r j)⁻¹ f * level q v j, ?_, ?_⟩
  · exact (totalDegree_mul _ _).trans
      (Nat.add_le_add ((totalDegree_dilate _ _).trans hD) (totalDegree_level q v j))
  · intro a b
    rw [map_mul, eval_level _ hv j b (hq a b)]
    by_cases hbj : b = j
    · subst b
      simp [smul_smul, hr, hf, Prod.mk.injEq]
    · simp [hbj, Prod.mk.injEq]

variable {A : Type*} [CommRing A] [Algebra K A]

/-- In any algebra image that remembers evaluations on given points, finite interpolable
point labels lower-bound the rank of the bounded-degree filtered image. -/
theorem card_le_filtered_finrank {ι : Type*} [Fintype ι] [DecidableEq ι] [Finite σ]
    (x : ι → σ → K) (φ : MvPolynomial σ K →ₐ[K] A)
    (hk : ∀ f : MvPolynomial σ K, φ f = 0 → ∀ i, eval (x i) f = 0)
    (D : ℕ) (h : ∀ i, ∃ f : MvPolynomial σ K, f.totalDegree ≤ D ∧
       ∀ a, eval (x a) f = if a = i then 1 else 0) :
    Fintype.card ι ≤ Module.finrank K ((restrictTotalDegree σ K D).map φ.toLinearMap) := by
  classical
  choose f hD hf using h
  let V := (restrictTotalDegree σ K D).map φ.toLinearMap
  let v : ι → V := fun i => ⟨φ (f i), f i, (mem_restrictTotalDegree σ D _).mpr (hD i), rfl⟩
  have hv : LinearIndependent K v := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc j
    have he : φ (∑ i, C (c i) * f i) = 0 := by
      have e := congrArg (fun v : V => (v : A)) hc
      simpa [v, Algebra.smul_def] using e
    have hz := hk _ he j
    simpa [hf] using hz
  exact hv.fintype_card_le_finrank

/-- Abstract finite sampled rays estimate. Specializations include affine hypersurfaces,
prime ideal quotients, and full geometric evaluation rings. -/
theorem ray_shell_rank {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [Finite σ]
    (x : ι → σ → K) (φ : MvPolynomial σ K →ₐ[K] A)
    {D : ℕ} (h : ∀ i, ∃ f : MvPolynomial σ K, f.totalDegree ≤ D ∧
       ∀ a, eval (x a) f = if a = i then 1 else 0)
    (q : MvPolynomial σ K) (r v : κ → K) (hr : ∀ j, r j ≠ 0) (hv : Function.Injective v)
    (hq : ∀ i j, eval (r j • x i) q = v j)
    (hker : ∀ f : MvPolynomial σ K, φ f = 0 → ∀ i j, eval (r j • x i) f = 0) :
    Fintype.card ι * Fintype.card κ ≤
      Module.finrank K ((restrictTotalDegree σ K (D + (Fintype.card κ-1) * q.totalDegree)).map
        φ.toLinearMap) := by
  classical
  rw [← Fintype.card_prod]
  refine card_le_filtered_finrank (fun p : ι × κ => r p.2 • x p.1) φ (fun f hf p => hker f hf p.1 p.2) _ ?_
  rintro ⟨i,j⟩
  obtain ⟨F,hD,hF⟩ := scaled_selectors x h q r v hr hv hq i j
  exact ⟨F,hD,fun ⟨a,b⟩ => hF a b⟩

/-- In particular for unit-normalized directions with an affine radial quadratic label,
`k+1` distinct scalars give the one-power saving on any variety containing all the rays. -/
theorem unit_ray_rank [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι] [Finite σ]
    (x : ι → σ → K) (φ : MvPolynomial σ K →ₐ[K] A)
    {D : ℕ} (h : ∀ i, ∃ f : MvPolynomial σ K, f.totalDegree ≤ D ∧
       ∀ a, eval (x a) f = if a = i then 1 else 0)
    (q : MvPolynomial σ K) (hq : ∀ i (t : K), eval (t • x i) q = t^2)
    (hker : ∀ f : MvPolynomial σ K, φ f = 0 → ∀ i (t : K), eval (t • x i) f = 0)
    (k : ℕ) : Fintype.card ι * (k+1) ≤
      Module.finrank K ((restrictTotalDegree σ K (D + k * q.totalDegree)).map φ.toLinearMap) := by
  classical
  let r : Fin (k+1) → K := fun j => ((j.1+1 : ℕ) : K)
  have hr : ∀ i, r i ≠ 0 := fun i => Nat.cast_ne_zero.mpr (by omega)
  have hi : Function.Injective (fun i => r i ^2) := by
    intro a b hab
    simp only [r, ← Nat.cast_pow, Nat.cast_inj, Nat.pow_left_inj (by decide : 2≠0)] at hab
    exact Fin.ext (by omega)
  have H := ray_shell_rank x φ h q r (fun j => r j ^2) hr hi (fun i j => hq i (r j))
    (fun f hf i j => hker f hf i (r j))
  rw [Fintype.card_fin, Nat.add_sub_cancel] at H
  exact H

/-- Unit source--target pairs can take their radial quadratic entirely from the source
coordinate. The two sets of ordinary angular interpolation tests multiply; no Cartesian
assumption on the selected pairs is required. -/
theorem unit_pair_rank [CharZero K] {ι τ : Type*} [Fintype ι] [Fintype σ] [Finite τ]
    (u : ι → σ → K) (v : ι → τ → K)
    (hinj : Function.Injective (fun i => (u i, v i))) (hu : ∀ i, ∑ j, (u i j)^2 = 1)
    (φ : MvPolynomial (σ ⊕ τ) K →ₐ[K] A) {Du Dv : ℕ}
    (hsu : ∀ i, ∃ f : MvPolynomial σ K, f.totalDegree ≤ Du ∧ eval (u i) f = 1 ∧
       ∀ a, u a ≠ u i → eval (u a) f = 0)
    (hsv : ∀ i, ∃ f : MvPolynomial τ K, f.totalDegree ≤ Dv ∧ eval (v i) f = 1 ∧
       ∀ a, v a ≠ v i → eval (v a) f = 0)
    (hk : ∀ f : MvPolynomial (σ ⊕ τ) K, φ f = 0 → ∀ i (t : K), eval (t • Sum.elim (u i) (v i)) f = 0)
    (k : ℕ) : Fintype.card ι * (k+1) ≤
      Module.finrank K ((restrictTotalDegree (σ ⊕ τ) K (Du+Dv+2*k)).map φ.toLinearMap) := by
  classical
  let x := fun i => Sum.elim (u i) (v i)
  let q : MvPolynomial (σ ⊕ τ) K := ∑ j : σ, X (.inl j)^2
  have hq (i) (t : K) : eval (t • x i) q = t^2 := by
    simp [q, x, mul_pow, ← Finset.mul_sum, hu]
  have hdeg : q.totalDegree ≤ 2 := by
    apply totalDegree_finsetSum_le
    intro i _
    exact (totalDegree_pow _ _).trans (by simp)
  have hsel i : ∃ f : MvPolynomial (σ ⊕ τ) K, f.totalDegree ≤ Du+Dv ∧
      ∀ a, eval (x a) f = if a = i then 1 else 0 := by
    obtain ⟨f,hD,hs,hv₁⟩ := hsu i
    obtain ⟨g,hE,ht,hv₂⟩ := hsv i
    refine ⟨rename Sum.inl f * rename Sum.inr g,
      (totalDegree_mul _ _).trans (Nat.add_le_add ((totalDegree_rename_le _ _).trans hD)
        ((totalDegree_rename_le _ _).trans hE)), ?_⟩
    intro a
    rw [map_mul, eval_rename, eval_rename]
    change eval (u a) f * eval (v a) g = _
    by_cases ha : a = i
    · subst a; simp [hs,ht]
    · rw [if_neg ha]
      by_cases he : u a = u i
      · have hne : v a ≠ v i := fun hv => ha (hinj (Prod.ext he hv))
        rw [hv₂ a hne, mul_zero]
      · rw [hv₁ a he, zero_mul]
  refine (unit_ray_rank x φ hsel q hq hk k).trans (Submodule.finrank_mono (Submodule.map_mono ?_))
  intro f hf
  rw [mem_restrictTotalDegree] at hf ⊢
  exact hf.trans (Nat.add_le_add_left (by nlinarith) _)

end
end Erdos1083.RayRank
