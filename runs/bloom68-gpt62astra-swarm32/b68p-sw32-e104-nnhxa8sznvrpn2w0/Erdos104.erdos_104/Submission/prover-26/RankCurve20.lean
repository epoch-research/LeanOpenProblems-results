import Submission.CurveSigns20

/-!
# Occupied rank boxes on a plane curve

For an increasing sample of size `n` and positive width `k`, use one linear
wall at each *positive* multiple of `k` strictly below `n`. Counting nonnegative
wall signs recovers the rank quotient, including when the point is on a wall.
Thus the number of boxes hit by the actual finite relation is bounded by the
number of sign vectors realized by its points, not by the size of a full grid.
-/

namespace Erdos104.RankCurve20

open MvPolynomial Finset SignCritical20

/-- Index for the genuine internal cuts; empty also when the sample is empty. -/
abbrev Cut (n k : ℕ) := Fin ((n - 1) / k)

/-- The first rank in a new block, never a sentinel outside the sample. -/
def cutRank {n k : ℕ} (hk : 0 < k) (q : Cut n k) : Fin n :=
  ⟨(q.val + 1) * k, by
    have hm : (q.val + 1) * k ≤ n - 1 := (Nat.le_div_iff_mul_le hk).mp q.isLt
    have hp : 0 < (q.val + 1) * k := Nat.mul_pos (by omega) hk
    omega⟩

/-- The two coordinate families of linear tests. -/
noncomputable def rankWalls {n m k l : ℕ} (A : Fin n ↪o ℝ) (B : Fin m ↪o ℝ)
    (hk : 0 < k) (hl : 0 < l) : Cut n k ⊕ Cut m l → Poly :=
  Sum.elim (fun q => X 0 - C (A (cutRank hk q))) (fun q => X 1 - C (B (cutRank hl q)))

theorem sum_totalDegree_rankWalls_le {n m k l : ℕ} (A : Fin n ↪o ℝ) (B : Fin m ↪o ℝ)
    (hk : 0 < k) (hl : 0 < l) :
    ∑ j, (rankWalls A B hk hl j).totalDegree ≤ (n - 1) / k + (m - 1) / l := by
  calc ∑ j, (rankWalls A B hk hl j).totalDegree ≤ ∑ _ : Cut n k ⊕ Cut m l, 1 := by
        apply Finset.sum_le_sum
        rintro (q | q) _ <;> exact (totalDegree_sub ..).trans (by simp)
       _ = _ := by simp [Cut]

/-- Count nonnegative threshold signs. At equality, the higher block owns the sample. -/
def decodeAxis {c : ℕ} (v : Fin c → ℤ) : ℕ := (univ.filter fun j => 0 ≤ v j).card

private lemma intSign_nonneg (x : ℝ) : 0 ≤ (SignType.sign x : ℤ) ↔ 0 ≤ x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simp [hx, hx.not_ge]
  · simp
  · simp [hx, hx.le]

private lemma card_initial {c d : ℕ} (hd : d ≤ c) :
    (univ.filter fun q : Fin c => q.val < d).card = d := by
  rcases lt_or_eq_of_le hd with h | rfl
  · have he : (univ.filter fun q : Fin c => q.val < d) = Finset.Iio (⟨d,h⟩ : Fin c) := by
      ext q; simp [Fin.lt_def]
    rw [he, Fin.card_Iio]
  · simp

private lemma decodeAxis_sign {n k : ℕ} (A : Fin n ↪o ℝ) (hk : 0 < k) (i : Fin n) :
    decodeAxis (fun q : Cut n k => (SignType.sign (A i - A (cutRank hk q)) : ℤ)) = i.val / k := by
  unfold decodeAxis
  have H (q : Cut n k) : 0 ≤ (SignType.sign (A i - A (cutRank hk q)) : ℤ) ↔ q.val < i.val / k := by
    rw [intSign_nonneg, sub_nonneg, A.le_iff_le]
    exact (Nat.le_div_iff_mul_le hk).symm
  rw [Finset.filter_congr (fun q _ => H q)]
  exact card_initial (Nat.div_le_div_right (by have := i.isLt; omega : i.val ≤ n - 1))

/-- Rank quotient label, independent of the sample values. -/
def rankBox {n m : ℕ} (k l : ℕ) (p : Fin n × Fin m) : ℕ × ℕ := (p.1.val / k, p.2.val / l)

/-- Recover a box label solely from the ternary sign vector. -/
def decodeBox {c d : ℕ} (v : Fin c ⊕ Fin d → ℤ) : ℕ × ℕ :=
  (decodeAxis (v ∘ Sum.inl), decodeAxis (v ∘ Sum.inr))

theorem decodeBox_intSigns {n m k l : ℕ} (A : Fin n ↪o ℝ) (B : Fin m ↪o ℝ)
    (hk : 0 < k) (hl : 0 < l) (p : Fin n × Fin m) :
    decodeBox (intSigns (rankWalls A B hk hl) ![A p.1, B p.2]) = rankBox k l p := by
  simp [decodeBox, Function.comp_def, intSigns, rankWalls, decodeAxis_sign, rankBox]

/-- Exact internal-cut count on each axis. Only actual hits in `t` must lie on `f`. -/
theorem occupied_card_le_real_exact {n m k l : ℕ} (A : Fin n ↪o ℝ) (B : Fin m ↪o ℝ)
    (hk : 0 < k) (hl : 0 < l) {f : Poly} (hf : f ≠ 0) (t : Finset (Fin n × Fin m))
    (ht : ∀ p ∈ t, eval ![A p.1, B p.2] f = 0) :
    (t.image (rankBox k l)).card ≤
      f.totalDegree * (f.totalDegree + 2 + 2 * ((n - 1) / k + (m - 1) / l)) := by
  classical
  let P (p : Fin n × Fin m) : Input := ![A p.1, B p.2]
  let h := rankWalls A B hk hl
  have hs : ∀ w ∈ t.image P, eval w f = 0 := by
    intro w hw
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hw
    exact ht p hp
  calc (t.image (rankBox k l)).card = (((t.image P).image (intSigns h)).image decodeBox).card := by
        rw [image_image, image_image]
        apply congrArg Finset.card
        exact image_congr fun p _ => (decodeBox_intSigns A B hk hl p).symm
       _ ≤ ((t.image P).image (intSigns h)).card := card_image_le
       _ ≤ _ := (CurveSigns20.image_card_le h hf (t.image P) hs).trans (Nat.mul_le_mul_left _ (by
         have H := sum_totalDegree_rankWalls_le A B hk hl
         dsimp [h]; omega))

/-- Real support, with the convenient `n / k + m / l` bound. -/
theorem occupied_card_le_real {n m k l : ℕ} (A : Fin n ↪o ℝ) (B : Fin m ↪o ℝ)
    (hk : 0 < k) (hl : 0 < l) {f : Poly} (hf : f ≠ 0) (t : Finset (Fin n × Fin m))
    (ht : ∀ p ∈ t, eval ![A p.1, B p.2] f = 0) :
    (t.image (rankBox k l)).card ≤ f.totalDegree * (f.totalDegree + 2 + 2 * (n / k + m / l)) := by
  apply (occupied_card_le_real_exact A B hk hl hf t ht).trans
  apply Nat.mul_le_mul_left
  have hn := Nat.div_le_div_right (c := k) (Nat.sub_le n 1)
  have hm := Nat.div_le_div_right (c := l) (Nat.sub_le m 1)
  omega

section Projection

variable {F K σ : Type*} [Field F] [CommRing K] [Algebra F K]

/-- Apply a *linear functional*, not a ring homomorphism, to the coefficients. -/
noncomputable def projectCoeffs (L : K →ₗ[F] F) (g : MvPolynomial σ K) : MvPolynomial σ F :=
  AddMonoidAlgebra.map L.toAddMonoidHom g

@[simp] theorem coeff_projectCoeffs (L : K →ₗ[F] F) (g : MvPolynomial σ K) (d : σ →₀ ℕ) :
    coeff d (projectCoeffs L g) = L (coeff d g) := rfl

theorem support_projectCoeffs_subset (L : K →ₗ[F] F) (g : MvPolynomial σ K) :
    (projectCoeffs L g).support ⊆ g.support := by
  intro d hd
  apply mem_support_iff.mpr
  intro hz
  exact (mem_support_iff.mp hd) (by rw [coeff_projectCoeffs, hz, map_zero])

theorem totalDegree_projectCoeffs_le (L : K →ₗ[F] F) (g : MvPolynomial σ K) :
    (projectCoeffs L g).totalDegree ≤ g.totalDegree := Finset.sup_mono (support_projectCoeffs_subset L g)

/-- Projection commutes with evaluation at points over the base field. -/
theorem eval_projectCoeffs (L : K →ₗ[F] F) (g : MvPolynomial σ K) (x : σ → F) :
    eval x (projectCoeffs L g) = L (eval (fun i => algebraMap F K (x i)) g) := by
  classical
  induction g using MvPolynomial.induction_on' with
  | monomial d a =>
    have h : projectCoeffs L (monomial d a) = monomial d (L a) := AddMonoidAlgebra.map_single _ _ _
    rw [h, eval_monomial, eval_monomial]
    let w := d.prod fun i e => x i ^ e
    have hw : (d.prod fun i e => (algebraMap F K (x i)) ^ e) = algebraMap F K w := by simp [w, Finsupp.prod]
    rw [hw, mul_comm a, ← Algebra.smul_def, L.map_smul, smul_eq_mul, mul_comm]
  | add p q hp hq =>
    have h : projectCoeffs L (p + q) = projectCoeffs L p + projectCoeffs L q := AddMonoidAlgebra.map_add _ _ _
    rw [h, map_add, map_add, map_add, hp, hq]

/-- A single base-field polynomial covers *all* base-field zeros. Choose the
functional to detect one nonzero coefficient; no degree doubling, dimension
bound on the coefficient algebra, conjugation, or change of sample is needed. -/
theorem exists_base_support {g : MvPolynomial σ K} (hg : g ≠ 0) :
    ∃ f : MvPolynomial σ F, f ≠ 0 ∧ f.totalDegree ≤ g.totalDegree ∧
      ∀ x : σ → F, eval (fun i => algebraMap F K (x i)) g = 0 → eval x f = 0 := by
  obtain ⟨d, hd⟩ := support_nonempty.mpr hg
  obtain ⟨L, hL⟩ := Module.Projective.exists_dual_ne_zero F (mem_support_iff.mp hd)
  refine ⟨projectCoeffs L g, fun hz => hL ?_, totalDegree_projectCoeffs_le L g, ?_⟩
  · simpa only [coeff_projectCoeffs, coeff_zero] using congrArg (coeff d) hz
  · intro x hx; rw [eval_projectCoeffs, hx, map_zero]

end Projection

/-- Rank-grid bound for coefficients in any commutative real algebra. -/
theorem occupied_card_le_algebra {K : Type*} [CommRing K] [Algebra ℝ K] {n m k l : ℕ}
    (A : Fin n ↪o ℝ) (B : Fin m ↪o ℝ) (hk : 0 < k) (hl : 0 < l)
    {g : MvPolynomial (Fin 2) K} (hg : g ≠ 0) (t : Finset (Fin n × Fin m))
    (ht : ∀ p ∈ t, eval ![algebraMap ℝ K (A p.1), algebraMap ℝ K (B p.2)] g = 0) :
    (t.image (rankBox k l)).card ≤ g.totalDegree * (g.totalDegree + 2 + 2 * (n / k + m / l)) := by
  obtain ⟨f, hf, hdeg, hz⟩ := exists_base_support (F := ℝ) hg
  have ht' (p) (hp : p ∈ t) : eval ![A p.1, B p.2] f = 0 := by
    apply hz
    have hvec : (fun i => algebraMap ℝ K (![A p.1, B p.2] i)) =
        ![algebraMap ℝ K (A p.1), algebraMap ℝ K (B p.2)] := by funext i; fin_cases i <;> rfl
    rw [hvec]; exact ht p hp
  exact (occupied_card_le_real A B hk hl hf t ht').trans (Nat.mul_le_mul hdeg (by omega))

/-- Complex-coefficient interface using the ordinary casts `ℝ → ℂ`. -/
theorem occupied_card_le_complex {n m k l : ℕ} (A : Fin n ↪o ℝ) (B : Fin m ↪o ℝ)
    (hk : 0 < k) (hl : 0 < l) {g : MvPolynomial (Fin 2) ℂ} (hg : g ≠ 0)
    (t : Finset (Fin n × Fin m)) (ht : ∀ p ∈ t, eval ![(A p.1 : ℂ), (B p.2 : ℂ)] g = 0) :
    (t.image (rankBox k l)).card ≤ g.totalDegree * (g.totalDegree + 2 + 2 * (n / k + m / l)) :=
  occupied_card_le_algebra A B hk hl hg t ht

/-- Finite actual hit labels, possibly with repetitions of a rank pair; `e`
can be any uniform degree budget. No finiteness of the ambient label type is needed. -/
theorem hitLabels_card_le {Ω K : Type*} [CommRing K] [Algebra ℝ K] {n m k l e : ℕ}
    (A : Fin n ↪o ℝ) (B : Fin m ↪o ℝ) (hk : 0 < k) (hl : 0 < l)
    {g : MvPolynomial (Fin 2) K} (hg : g ≠ 0) (he : g.totalDegree ≤ e)
    (u : Finset Ω) (ij : Ω → Fin n × Fin m)
    (hu : ∀ a ∈ u, eval ![algebraMap ℝ K (A (ij a).1), algebraMap ℝ K (B (ij a).2)] g = 0) :
    (u.image (fun a => rankBox k l (ij a))).card ≤ e * (e + 2 + 2 * (n / k + m / l)) := by
  have h := occupied_card_le_algebra A B hk hl hg (u.image ij) (by
    intro p hp
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hp
    exact hu a ha)
  rw [image_image] at h
  exact h.trans (Nat.mul_le_mul he (by omega))

end Erdos104.RankCurve20
