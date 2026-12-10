import FormalConjecturesUtil

/-! # Controlling the diameter of an indexed pseudometric by sums of PSD forms -/

namespace E126

open Finset Matrix

section PSD

variable {ι : Type*} [Fintype ι]

private def form (M : Matrix ι ι ℝ) (u v : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, u i * M i j * v j

private lemma form_nonneg {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (u : ι → ℝ) :
    0 ≤ form M u u := by
  simpa only [form, dotProduct, mulVec, Pi.star_apply, star_trivial, mul_assoc, Finset.mul_sum]
    using hM.dotProduct_mulVec_nonneg u

private lemma form_add (M N : Matrix ι ι ℝ) (u v : ι → ℝ) :
    form (M+N) u v = form M u v + form N u v := by
  simp [form, Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

private lemma form_sum_nonneg {M : Matrix ι ι ℝ} (hM : M.PosSemidef) :
    0 ≤ ∑ i, ∑ j, M i j := by simpa [form] using form_nonneg hM (fun _ ↦ 1)

/-- Control of arbitrarily signed quadratic evaluations by twice the diagonal bound. -/
private lemma form_sign_upper {M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    {s : ι → ℝ} (hs : ∀ i, s i = -1 ∨ s i = 1) {B : ℝ}
    (hd : ∀ i, M i i ≤ B) (hoff : ∀ i j, i ≠ j → M i j ≤ 0) :
    form M s s ≤ (Fintype.card ι : ℝ) * (2*B) := by
  classical
  have h (i j : ι) : s i * M i j * s j + M i j ≤ if i=j then 2*B else 0 := by
    by_cases h : i=j
    · subst j
      rcases hs i with hi|hi <;> rw [if_pos rfl, hi] <;> linarith [hd i]
    · rw [if_neg h]
      rcases hs i with hi|hi <;> rcases hs j with hj|hj <;> rw [hi,hj] <;> linarith [hoff i j h]
  have hx := Finset.sum_le_sum (s:=(univ : Finset ι)) fun i _ ↦
    Finset.sum_le_sum (s:=(univ : Finset ι)) fun j _ ↦ h i j
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    Finset.sum_const, card_univ, nsmul_eq_mul] at hx
  dsimp only [form]
  linarith [form_sum_nonneg hM]

/-- Energy expansion for perturbing a vector by a single coordinate. -/
private lemma perturbed_form (M : Matrix ι ι ℝ) (u v : ι → ℝ) (t : ℝ) :
    form M (fun i ↦ u i - t * v i) (fun i ↦ u i - t * v i) =
      form M u u - t * form M u v - t * form M v u + t^2 * form M v v := by
  have hx (i j : ι) : (u i-t*v i)*M i j*(u j-t*v j) =
      u i*M i j*u j - t*(u i*M i j*v j) - t*(v i*M i j*u j) + t^2*(v i*M i j*v j) := by ring
  simp only [form, hx, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]

/-- A single row of an individual summand has small mass, using a test depending on that row. -/
private lemma row_test {S : Finset ℕ} {K : ℕ → Matrix ι ι ℝ} {p : ℕ} (hp : p ∈ S)
    (hPSD : ∀ p ∈ S, (K p).PosSemidef) (a : ι) (t T : ℝ)
    (hdiag : ∀ p ∈ S, ∀ i, K p i i ≤ T)
    (hoff : ∀ i j, i ≠ j → (∑ p ∈ S, K p i j) ≤ 0) :
    2*t*(∑ b, |K p a b|) ≤ T + t^2*((Fintype.card ι : ℝ)*(2*(S.card*T))) := by
  classical
  let e : ι → ℝ := fun b ↦ if a=b then 1 else 0
  let s : ι → ℝ := fun b ↦ if K p a b < 0 then -1 else 1
  have hs : ∀ b, s b = -1 ∨ s b = 1 := by intro b; dsimp [s]; split <;> simp
  have hmul (b : ι) : K p a b * s b = |K p a b| := by
    dsimp [s]; split <;> simp_all [abs_of_neg, abs_of_nonneg]
  have hsym (b : ι) : K p b a = K p a b := by simpa using (hPSD p hp).isHermitian.apply a b
  have hee : form (K p) e e = K p a a := by simp [e, form, ite_mul, mul_ite, Finset.sum_ite_eq]
  have hes : form (K p) e s = ∑ b, |K p a b| := by simp [e, form, ite_mul, Finset.sum_ite_eq, hmul]
  have hse : form (K p) s e = ∑ b, |K p a b| := by
    simp [e, form, mul_ite, Finset.sum_ite_eq, hsym, mul_comm (s _) (K p a _), hmul]
  let G := ∑ p ∈ S, K p
  have hbd : form (K p) s s ≤ (Fintype.card ι : ℝ)*(2*(S.card*T)) := by
    have hremove := Matrix.posSemidef_sum (S.erase p) (fun q hq ↦ hPSD q (mem_of_mem_erase hq))
    calc
      _ ≤ form (K p + ∑ q ∈ S.erase p, K q) s s := by
        rw [form_add]; linarith [form_nonneg hremove s]
      _ = form G s s := by rw [add_sum_erase _ _ hp]
      _ ≤ _ := by
        refine form_sign_upper (Matrix.posSemidef_sum S hPSD) hs ?_ ?_
        · intro i
          simpa [G, Matrix.sum_apply] using Finset.sum_le_sum fun q hq ↦ hdiag q hq i
        · simpa [G, Matrix.sum_apply] using hoff
  have h := form_nonneg (hPSD p hp) (fun i ↦ e i - t * s i)
  rw [perturbed_form, hee, hes, hse] at h
  linarith [hdiag p hp a, mul_le_mul_of_nonneg_left hbd (sq_nonneg t)]

/-- With PSD kernels controlling a pseudometric of diameter `T`, the number of points is
at most a constant times the cube of the number of kernels. -/
theorem cubic_row_bound (S : Finset ℕ) (K : ℕ → Matrix ι ι ℝ) (D : ι → ι → ℝ)
    {T : ℝ} (hT : 0 < T) (hdiam : ∃ x z, D x z = T) (htri : ∀ x y z, D x z ≤ D x y + D z y)
    (hPSD : ∀ p ∈ S, (K p).PosSemidef) (hdiag : ∀ p ∈ S, ∀ i, K p i i ≤ T)
    (hoff : ∀ i j, i ≠ j → (∑ p ∈ S, K p i j) ≤ 0)
    (hD : ∀ i j, D i j / 4 ≤ ∑ p ∈ S, |K p i j|) :
    Fintype.card ι ≤ 128*S.card^3 := by
  classical
  obtain ⟨x,z,hxz⟩ := hdiam
  have : Nonempty ι := ⟨x⟩
  let n : ℝ := Fintype.card ι
  let r : ℝ := S.card
  have hn : 0 < n := by dsimp [n]; positivity
  have hr : 0 < r := by
    by_contra! h
    change (S.card : ℝ) ≤ 0 at h
    have he : S = ∅ := Finset.card_eq_zero.mp (by exact_mod_cast le_antisymm h (Nat.cast_nonneg _))
    have h := hD x z
    simp [he, hxz] at h
    linarith
  let t := 8*r/n
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have row (a : ι) : 2*t*(∑ b, D a b/4) ≤ r*(T+t^2*(n*(2*(r*T)))) := by
    have he : ∑ b, D a b/4 ≤ ∑ p ∈ S, ∑ b, |K p a b| := by
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun b _ ↦ hD a b
    have kb := Finset.sum_le_sum (fun p hp ↦ row_test hp hPSD a t T hdiag hoff)
    simp only [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at kb
    exact (mul_le_mul_of_nonneg_left he (by positivity)).trans kb
  have lower : n * (T/4) ≤ (∑ b, D x b/4) + (∑ b, D z b/4) := by
    rw [← Finset.sum_add_distrib]
    have hl (b : ι) : T/4 ≤ D x b/4 + D z b/4 := by linarith [htri x b z]
    simpa [n] using Finset.sum_le_sum (s:=univ) (fun b _ ↦ hl b)
  have h := mul_le_mul_of_nonneg_left lower (show 0 ≤ 2*t by positivity)
  have hmain : (2*t)*(n*(T/4)) ≤ 2*(r*(T+t^2*(n*(2*(r*T))))) := by linarith [row x, row z]
  dsimp [t] at hmain
  field_simp at hmain
  have hfin : n ≤ 128*r^3 := by linarith only [hmain]
  dsimp [n,r] at hfin
  exact_mod_cast hfin

end PSD

end E126
