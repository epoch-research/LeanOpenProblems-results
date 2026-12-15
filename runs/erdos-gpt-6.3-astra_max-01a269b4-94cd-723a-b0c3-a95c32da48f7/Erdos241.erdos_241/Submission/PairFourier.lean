import Submission.Shifts

/-!
# Shifted pair sums and their discrete Fourier transform

Use the orthogonality of the characters of order dividing `L = 2N+H`.
The integers whose collisions we count lie in `[0,L)`. We separate out
any `K` low nonzero frequencies together with their negatives.
-/

open Finset Real
open Complex (I)
open scoped ComplexConjugate

namespace Erdos241.Shifts

noncomputable section

def root (L : ℕ) : ℂ := Complex.exp (2 * (π : ℂ) * I / L)

def wave (L k a : ℕ) : ℂ := root L ^ (a*k)

def coeff (A : Finset ℕ) (L k : ℕ) : ℂ := ∑ a ∈ A, wave L k a

variable {A : Finset ℕ} {N H L K : ℕ}

lemma wave_exp (L k a : ℕ) : wave L k a =
    Complex.exp (↑(k * (2*π*a/L) : ℝ) * I) := by
  unfold wave root
  rw [← Complex.exp_nat_mul]
  push_cast
  congr 1
  ring

lemma norm_wave (L k a : ℕ) : ‖wave L k a‖ = 1 := by
  rw [wave_exp, Complex.norm_exp_ofReal_mul_I]

private lemma unit_wave (L k a : ℕ) : wave L k a * conj (wave L k a) = 1 := by
  rw [mul_comm, Complex.conj_mul', norm_wave]
  simp

lemma coeff_neg (A : Finset ℕ) (k : ℕ) (hk : k ≤ L) (hl : 0 < L) :
    coeff A L (L-k) = conj (coeff A L k) := by
  unfold coeff
  rw [map_sum]
  refine sum_congr rfl (fun a _ ↦ ?_)
  apply mul_left_cancel₀ (show wave L k a ≠ 0 by simp [wave, root, Complex.exp_ne_zero])
  rw [unit_wave, wave, wave, ← pow_add, ← Nat.left_distrib, Nat.add_sub_of_le hk,
    mul_comm a L, pow_mul]
  exact (congrArg (· ^ a) (Complex.isPrimitiveRoot_exp L hl.ne').pow_eq_one).trans (one_pow _)

private lemma orthog (hl : 0 < L) {a b : ℕ} (ha : a < L) (hb : b < L) :
    ∑ k ∈ range L, wave L k a * conj (wave L k b) = if a = b then (L:ℂ) else 0 := by
  split_ifs with e
  · simp [e, unit_wave]
  have hr : IsPrimitiveRoot (root L) L := Complex.isPrimitiveRoot_exp L hl.ne'
  let z := root L ^ a * conj (root L ^ b)
  have hz : z ^ L = 1 := by
    unfold z
    rw [mul_pow, ← map_pow, ← pow_mul, ← pow_mul, mul_comm a L, mul_comm b L,
      pow_mul, pow_mul, hr.pow_eq_one]
    simp
  have hz' : z ≠ 1 := by
    have he := unit_wave L 1 b
    simp only [wave, mul_one] at he
    intro hf
    apply e (hr.pow_inj ha hb _)
    exact mul_right_cancel₀ (right_ne_zero_of_mul (he.trans_ne one_ne_zero)) (hf.trans he.symm)
  have ht := geom_sum_mul z L
  rw [hz, sub_self] at ht
  have h := (mul_eq_zero.mp ht).resolve_right (sub_ne_zero.mpr hz')
  simpa only [wave, pow_mul, z, mul_pow, map_pow] using h

lemma parseval {α : Type*} (hl : 0 < L) (s : Finset α) (f : α → ℕ)
    (hf : ∀ a ∈ s, f a < L) :
    (∑ k ∈ range L, ‖∑ a ∈ s, wave L k (f a)‖ ^ 2) =
      L * (#{p ∈ s ×ˢ s | f p.1 = f p.2} : ℝ) := by
  let t := s ×ˢ s
  let v := fun (k : ℕ) (p : α × α) ↦ wave L k (f p.1) * conj (wave L k (f p.2))
  apply Complex.ofReal_injective
  push_cast
  calc
    _ = ∑ k ∈ range L, ∑ p ∈ t, v k p := by
      refine sum_congr rfl (fun k _ ↦ ?_)
      rw [← Complex.conj_mul', mul_comm, map_sum]
      simp only [t, v, sum_product, sum_mul, mul_sum]
      rw [sum_comm]
    _ = ∑ p ∈ t, if f p.1 = f p.2 then (L:ℂ) else 0 := by
      rw [sum_comm]
      apply sum_congr rfl
      intro p hp
      exact orthog hl (hf _ (mem_product.mp hp).1) (hf _ (mem_product.mp hp).2)
    _ = _ := by rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

private lemma pair_parseval (hs : A ⊆ Icc 1 N) (hl : 0 < 2*N+H) :
    (∑ k ∈ range (2*N+H), ‖coeff A (2*N+H) k‖ ^ 4 * ‖coeff (range H) (2*N+H) k‖ ^ 2) =
      (2*N+H:ℕ) * (#(collisions A H) : ℝ) := by
  have hf : ∀ p ∈ box A H, value p < 2*N+H := by
    rintro ⟨a,b,i⟩ hp
    simp only [box, mem_product, mem_range] at hp
    change a+b+i < _
    have := mem_Icc.mp (hs hp.1)
    have := mem_Icc.mp (hs hp.2.1)
    omega
  rw [collisions, ← parseval hl _ _ hf]
  refine sum_congr rfl (fun k _ ↦ ?_)
  have h : ∑ p ∈ box A H, wave (2*N+H) k (value p) =
      coeff A (2*N+H) k * (coeff A (2*N+H) k * coeff (range H) (2*N+H) k) := by
    simp only [box, value, coeff, wave, sum_product, add_mul, pow_add, ← mul_sum, ← sum_mul,
      mul_assoc]
  rw [h, norm_mul, norm_mul]; ring

private lemma sum_low (f : ℕ → ℝ) (hf : ∀ k, 0 ≤ f k) (hK : 2*K < L)
    (he : ∀ k ≤ L, f (L-k) = f k) :
    f 0 + 2 * ∑ i ∈ range K, f (i+1) ≤ ∑ k ∈ range L, f k := by
  let t := (range K).image fun i ↦ L-(i+1)
  have ht : ∑ k ∈ t, f k = ∑ i ∈ range K, f (i+1) := by
    unfold t
    rw [sum_image]
    · refine sum_congr rfl (fun i hi ↦ he _ ?_)
      simp only [mem_range] at hi; omega
    · intro a ha b hb he
      dsimp at he
      simp only [mem_coe, mem_range] at ha hb
      omega
  have hd : Disjoint (range (K+1)) t := by
    rw [disjoint_left]
    simp only [mem_range, t, mem_image]
    rintro k hk ⟨i,hi,rfl⟩
    omega
  have hu : range (K+1) ∪ t ⊆ range L := by
    intro k hk
    simp only [mem_union, t, mem_range, mem_image] at hk ⊢
    rcases hk with h|⟨i,hi,rfl⟩ <;> omega
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hu (fun k _ _ ↦ hf k))
  rw [sum_union hd, ht, sum_range_succ']
  exact le_of_eq (by ring)

lemma pair_low (hs : A ⊆ Icc 1 N) (hK : 2*K < 2*N+H) :
    (#A:ℝ)^4 * H^2 + 2 * (∑ i ∈ range K,
      ‖coeff A (2*N+H) (i+1)‖ ^ 4 * ‖coeff (range H) (2*N+H) (i+1)‖ ^ 2) ≤
      (2*N+H:ℕ) * (#(collisions A H) : ℝ) := by
  have hl : 0 < 2*N+H := by omega
  have h := sum_low (fun k ↦ ‖coeff A (2*N+H) k‖^4 * ‖coeff (range H) (2*N+H) k‖^2)
    (fun _ ↦ by positivity) hK (fun k hk ↦ by
      rw [coeff_neg _ k hk hl, coeff_neg _ k hk hl, Complex.norm_conj, Complex.norm_conj])
  have hz (s : Finset ℕ) : ‖coeff s (2*N+H) 0‖ = (#s:ℝ) := by
    simp [coeff, wave]
  rw [pair_parseval hs hl, hz, hz, card_range] at h
  exact h

end
end Erdos241.Shifts
