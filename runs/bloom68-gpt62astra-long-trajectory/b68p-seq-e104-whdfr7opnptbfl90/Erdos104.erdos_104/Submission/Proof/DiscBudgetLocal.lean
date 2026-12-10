import Submission.Proof.DiscBudgetRows
import Submission.Proof.DiscBudgetTrace
import Submission.Proof.SpanWallSpace
import Mathlib.RingTheory.Discriminant

/-! # Local discriminant estimate for a pole-bounded field basis -/

namespace Audit104.DiscBudget
open Height LocalDeriv SpanWall Module
noncomputable section
open scoped Classical
variable {k K F ι : Type*} [Field k] [Field K] [Field F] [Fintype ι]

/-- A matrix whose entries are all in the maximal ideal pays at least its size
in the determinant, with orders normalized on the base field. -/
private theorem card_le_ord_det [Algebra k K] (Q : Place k K) {z : K} (hz : Q.ord z = 1)
    (M : Matrix ι ι K) (hM : M.det ≠ 0) (h : ∀ i j, Q.valuation (M i j) < 1) :
    (Fintype.card ι : ℤ) ≤ Q.ord M.det := by
  have hz₀ : z ≠ 0 := fun he ↦ by simp [he] at hz
  let N : Matrix ι ι Q.integers := Matrix.of fun i j ↦ ⟨M i j / z, Q.mem_integers_iff_ord_nonneg.mpr (by
    rcases eq_or_ne (M i j) 0 with he | he
    · simp [he]
    · have hp := (Q.valuation_lt_one_iff_ord_pos he).1 (h i j)
      rw [Q.ord_div he hz₀, hz]; omega)⟩
  have he : M = z • N.map (algebraMap Q.integers K) := by
    ext i j; change M i j = z * (M i j / z); field_simp
  have hd : M.det = z ^ Fintype.card ι * (N.det : K) := by
    rw [he, Matrix.det_smul]
    exact congrArg (_ * ·) ((algebraMap Q.integers K).map_det N).symm
  have h₀ : (N.det : K) ≠ 0 := fun he ↦ hM (by rw [hd, he, mul_zero])
  have hp := Valuation.ord_zpow Q.valuation z (Fintype.card ι : ℤ)
  change Q.ord (z ^ (Fintype.card ι : ℤ)) = (Fintype.card ι : ℤ) * Q.ord z at hp
  rw [zpow_natCast, hz, mul_one] at hp
  rw [hd, Q.ord_mul (pow_ne_zero _ hz₀) h₀, hp]
  exact le_add_of_nonneg_right (Q.mem_integers_iff_ord_nonneg.mp N.det.2)

section Pair
variable [Algebra K F]

private def pairMap (y : ι → F) : F →ₗ[K] (ι → K) := LinearMap.pi fun j ↦ Algebra.traceForm K F (y j)

private theorem pairDet_swap (v w : ι → F) : rowDet (pairMap (K := K) v) w = rowDet (pairMap (K := K) w) v := by
  apply Eq.trans _ (Matrix.det_transpose _)
  apply congrArg Matrix.det
  ext i j
  change Algebra.trace K F (v j * w i) = Algebra.trace K F (w i * v j)
  rw [mul_comm]

private theorem pairDet_self (v : ι → F) : rowDet (pairMap v) v = Algebra.discr K v := by
  apply congrArg Matrix.det
  ext i j
  change Algebra.trace K F (v j * v i) = Algebra.trace K F (v i * v j)
  rw [mul_comm]

end Pair

variable [IsAlgClosed k] [CharZero k] [Algebra k F] [Algebra (RatFunc k) F]
  [IsScalarTower k (RatFunc k) F] [FunctionField k F]
local notation "K₀" => RatFunc k

/-- Local bound with a signed downstairs discriminant order. `s` is the full
zero fiber of the pulled-back base uniformizer. On one side of the pairing
clear to order one; on the other side clear to order zero. All resulting
traces are in the base maximal ideal. -/
theorem local_discr_bound (Q : Place k K₀) {z : K₀} (hz : Q.ord z = 1)
    (s : Finset (Place k F)) (hs : ∀ P, P ∈ s ↔ 0 < P.ord (algebraMap K₀ F z))
    (b : Basis ι K₀ F) {A : Div k F} (hb : ∀ i, b i ∈ L A) :
    (Fintype.card ι : ℤ) ≤ Q.ord (Algebra.discr K₀ b) + 2 * (∑ P ∈ s, A P : ℕ) + s.card := by
  have hz₀ : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hpos (P : s) := (hs P).1 P.2
  have hbound (P : s) (i : ι) : -(A P : ℤ) ≤ (P : Place k F).ord (b i) := by
    have h := hb i P; unfold Place.pole at h; omega
  obtain ⟨v,l,hl,hv,hel⟩ := clear_digits ((↑) : s → Place k F) z hpos (fun _ ↦ 1)
    (fun P ↦ A P + 1) b (fun P i ↦ Or.inr (by push_cast; linarith [hbound P i]))
  obtain ⟨w,r,hr,hw,her⟩ := clear_digits ((↑) : s → Place k F) z hpos (fun _ ↦ 0)
    (fun P ↦ A P) b (fun P i ↦ Or.inr (by simpa using hbound P i))
  let M := Matrix.of fun i ↦ pairMap (K := K₀) w (v i)
  have hd : M.det = z ^ (l+r) * Algebra.discr K₀ b := by
    change rowDet (pairMap w) v = _
    rw [hel, pairDet_swap w, her, pairDet_self, pow_add, mul_assoc]
  have hb₀ := Algebra.discr_not_zero_of_basis K₀ b
  have hM : M.det ≠ 0 := hd ▸ mul_ne_zero (pow_ne_zero _ hz₀) hb₀
  have hm := card_le_ord_det Q hz M hM (fun i j ↦ by
    change Q.valuation (Algebra.trace K₀ F (w j * v i)) < 1
    apply trace_lt_one Q (z := z) (by omega)
    intro P hp
    let u : s := ⟨P,(hs P).2 hp⟩
    have h := ge_mul (hw u j) (hv u i)
    rcases h with h | h
    · simp [h]
    · rcases eq_or_ne (w j * v i) 0 with h₀ | h₀
      · simp [h₀]
      · exact (P.valuation_lt_one_iff_ord_pos h₀).2 h)
  have hpow := Valuation.ord_zpow Q.valuation z ((l+r : ℕ) : ℤ)
  change Q.ord (z ^ ((l+r : ℕ) : ℤ)) = _ * Q.ord z at hpow
  rw [zpow_natCast, hz, mul_one] at hpow
  rw [hd, Q.ord_mul (pow_ne_zero _ hz₀) hb₀, hpow] at hm
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_attach, nsmul_eq_mul,
    mul_one, Finset.univ_eq_attach, Finset.sum_attach] at hl hr
  simp only [Nat.cast_id] at hl
  omega

end
end Audit104.DiscBudget
