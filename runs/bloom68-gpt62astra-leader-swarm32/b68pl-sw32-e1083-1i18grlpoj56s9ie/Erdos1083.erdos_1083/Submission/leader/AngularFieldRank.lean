import Submission.ProjectiveTransport
import Submission.RayRank

/-! # Angular rank after physical linear recovery and scalar extension

Projective marginal interpolation can be lifted to unit directions with opposite signs
distinguished. On the recovered paired rays the finite radial shell dimension saving holds
in *any extension field*, not just the field of the physical data.
-/

namespace Erdos1083.AngularFieldRank

open MvPolynomial ProjectiveTransport

variable {ι τ σ ν K : Type*} [Field K]

/-- Full tests on the different values of an indexed marginal, permitting repeated entries. -/
def Marginal (x : ι → σ → K) (D : ℕ) : Prop := ∀ i, ∃ f : MvPolynomial σ K,
  f.totalDegree ≤ D ∧ eval (x i) f = 1 ∧ ∀ j, x j ≠ x i → eval (x j) f = 0

noncomputable def patch (δ : (σ → K) →ₗ[K] K) (g : τ → (σ → K) →ₗ[K] K) (x : σ → K) : τ → K :=
  fun a => (δ x)⁻¹ * g a x

/-- Pass from projective-patch tests to ordinary point selectors on unit vectors, including
when *both* antipodal representatives of a direction are present in the physical list. -/
theorem marginal_of_patch [Fintype σ] [DecidableEq σ] [CharZero K]
    (x : ι → σ → K) (hu : ∀ i, ∑ j, (x i j)^2 = 1)
    (δ : (σ → K) →ₗ[K] K) (g : τ → (σ → K) →ₗ[K] K) (hδ : ∀ i, δ (x i) ≠ 0)
    (hsame : ∀ i l, patch δ g (x l) = patch δ g (x i) → x l = x i ∨ x l = -x i)
    {D : ℕ} (hp : Marginal (fun i => patch δ g (x i)) D) : Marginal x (D+1) := by
  classical
  intro i
  obtain ⟨f,hD,h1,h0⟩ := hp i
  let H := clear D (linearForm δ) (fun j => linearForm (g j)) f
  have hH (l : ι) : eval (x l) H = (δ (x l))^D * eval (patch δ g (x l)) f := by
    apply eval_clear hD (eval_linearForm δ (x l))
    intro j
    simp [patch, hδ]
  let w := 1 + ∑ j, C (x i j) * X j
  have he (y : σ → K) : eval y w = 1 + ∑ j, x i j * y j := by simp [w]
  have hself : eval (x i) w = 2 := by simpa [he, ← sq, hu] using (one_add_one_eq_two (R := K))
  have hopp : eval (-x i) w = 0 := by simp [he, ← sq, hu, Finset.sum_neg_distrib]
  let v := H * w
  have hv : eval (x i) v ≠ 0 := by simp [v, hH, h1, hself, hδ]
  refine ⟨C ((eval (x i) v)⁻¹) * v, (totalDegree_mul _ _).trans ?_, by simp [hv], ?_⟩
  · simp only [totalDegree_C, zero_add]
    apply (totalDegree_mul _ _).trans (Nat.add_le_add ?_ ?_)
    · simpa only [mul_one, H] using totalDegree_clear D 1 (totalDegree_linearForm δ) (fun j => totalDegree_linearForm (g j)) hD
    · apply (totalDegree_add _ _).trans (max_le (by simp) ?_)
      apply totalDegree_finsetSum_le; intro j _; exact (totalDegree_mul _ _).trans (by simp)
  · intro l hn
    by_cases hy : patch δ g (x l) = patch δ g (x i)
    · have hj := (hsame i l hy).resolve_left hn
      change eval (x l) (C _ * (H*w)) = 0
      simp only [map_mul, hj, hopp, mul_zero]
    · simp [v, hH, h0 l hy]

/-- The standard projective quotient of full coordinates satisfies the separation condition
automatically for two physically unit vectors. -/
theorem same_of_full_coordinates [Fintype σ] {x y : σ → K} {a b : K}
    (hx : ∑ j, (x j)^2 = 1) (hy : ∑ j, (y j)^2 = 1) (ha : a≠0)
    (he : a⁻¹ • x = b⁻¹ • y) : x = y ∨ x = -y := by
  have hvec := congrArg (fun z : σ → K => a • z) he
  simp only [smul_smul, mul_inv_cancel₀ ha, one_smul] at hvec
  let c := a*b⁻¹
  change x = c • y at hvec
  have hc : c^2 = 1 := by simpa [hvec, mul_pow, ← Finset.mul_sum, hy] using hx
  rcases (sq_eq_sq_iff_eq_or_eq_neg (b := (1:K))).mp (by simpa using hc) with h | h
  · left; simpa [h] using hvec
  · right; simpa [h] using hvec

variable {L A : Type*} [Field L] [CommRing A] [Algebra L A]

/-- After a linear recovery of the two physical angular marginals, each full ray in an
algebra image contributes `k+1` independent tests. Only physical scalar multiples in `K`
are needed among the owned points of the algebra over `L`. -/
theorem recovered_rank [Fintype σ] [DecidableEq σ] [Fintype τ] [Fintype ι] [CharZero K]
    (ζ : ι → σ → K) (r : ι → K) (u : ι → τ → K) (v : ι → ν → K)
    (lu : (σ → K) →ₗ[K] (τ → K)) (lv : (σ → K) →ₗ[K] (ν → K))
    (hui : ∀ i, lu (r i • ζ i) = u i) (hvi : ∀ i, lv (r i • ζ i) = v i)
    (hu : ∀ i, ∑ j, (u i j)^2 = 1) (hinj : Function.Injective (fun i => (u i, v i)))
    {Du Dv : ℕ} (ha : Marginal u Du) (hb : Marginal v Dv)
    (ρ : K →+* L) (φ : MvPolynomial σ L →ₐ[L] A)
    (hk : ∀ f : MvPolynomial σ L, φ f = 0 → ∀ i (c : K), eval (ρ ∘ (c • ζ i)) f = 0)
    (k : ℕ) : Fintype.card ι * (k+1) ≤
      Module.finrank L ((restrictTotalDegree σ L (Du+Dv+2*k)).map φ.toLinearMap) := by
  classical
  let x i := r i • ζ i
  let g (j : τ) := linearForm ((LinearMap.proj j).comp lu)
  let h (j : ν) := linearForm ((LinearMap.proj j).comp lv)
  have hg i : (fun j => eval (x i) (g j)) = u i := by ext j; simpa [g, x] using congrFun (hui i) j
  have hh i : (fun j => eval (x i) (h j)) = v i := by ext j; simpa [h, x] using congrFun (hvi i) j
  have hs i : ∃ f : MvPolynomial σ K, f.totalDegree ≤ Du+Dv ∧ ∀ l, eval (x l) f = if l=i then 1 else 0 := by
    obtain ⟨f,hD,hf,hf0⟩ := ha i
    obtain ⟨p,hE,hp,hp0⟩ := hb i
    refine ⟨subst g f * subst h p, (totalDegree_mul _ _).trans (Nat.add_le_add ?_ ?_), ?_⟩
    · exact (totalDegree_subst _ (fun j => totalDegree_linearForm ((LinearMap.proj j).comp lu))).trans ((mul_one _).le.trans hD)
    · exact (totalDegree_subst _ (fun j => totalDegree_linearForm ((LinearMap.proj j).comp lv))).trans ((mul_one _).le.trans hE)
    · intro l; rw [map_mul, eval_subst, eval_subst, hg, hh]
      by_cases hl : l=i
      · simpa [hl, hf] using hp
      · rw [if_neg hl]
        by_cases hU : u l = u i
        · rw [hp0 l (fun hV => hl (hinj (Prod.ext hU hV))), mul_zero]
        · rw [hf0 l hU, zero_mul]
  let q := ∑ j : τ, (g j)^2
  have hq i (c : K) : eval (c • x i) q = c^2 := by
    have hp j : eval (c • x i) (g j) = c * u i j := by
      dsimp only [g]; rw [eval_linearForm]
      change lu (c • x i) j = _
      rw [map_smul, show lu (x i) = u i from hui i]; rfl
    simp [q, hp, mul_pow, ← Finset.mul_sum, hu]
  let sc : Fin (k+1) → K := fun j => ((j.val+1 : ℕ) : K)
  have hsc j : sc j ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hin : Function.Injective (fun j => sc j ^ 2) := by
    intro a b h'
    simp only [sc, ← Nat.cast_pow, Nat.cast_inj, Nat.pow_left_inj (by decide : 2≠0)] at h'
    exact Fin.ext (by omega)
  have hdq : q.totalDegree ≤ 2 := by
    apply totalDegree_finsetSum_le; intro j _
    apply (totalDegree_pow _ _).trans
    exact (Nat.mul_le_mul_left 2 (totalDegree_linearForm _)).trans_eq (mul_one 2)
  rw [show Fintype.card ι*(k+1) = Fintype.card (ι × Fin (k+1)) by simp]
  apply RayRank.card_le_filtered_finrank (fun e : ι × Fin (k+1) => ρ ∘ (sc e.2 • x e.1)) φ
    (fun f hf e => by simpa [x,smul_smul] using hk f hf e.1 (sc e.2 * r e.1))
  rintro ⟨i,j⟩
  obtain ⟨f,hD,hf⟩ := RayRank.scaled_selectors x hs q sc (fun j => sc j^2) hsc hin (fun i j => hq i (sc j)) i j
  refine ⟨map ρ f, (totalDegree_map_le _ _).trans (hD.trans ?_), ?_⟩
  · simp only [Fintype.card_fin, Nat.add_sub_cancel]
    exact Nat.add_le_add_left ((Nat.mul_le_mul_left k hdq).trans_eq (Nat.mul_comm _ _)) _
  · rintro ⟨a,b⟩
    rw [← map_eval, hf]
    split <;> simp_all

end Erdos1083.AngularFieldRank
