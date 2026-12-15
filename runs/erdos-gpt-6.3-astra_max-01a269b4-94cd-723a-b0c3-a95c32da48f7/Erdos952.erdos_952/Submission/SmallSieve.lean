import Submission.Modulus
import Submission.Weights
/-! A small upper-bound sieve by multiplying second-moment majorants.
Each group has two units of expected hits. Its quadratic majorant costs
only two prime factors per term. -/
noncomputable section
namespace Moat.Sieve
open Finset
open scoped BigOperators

variable {N u : ℕ} {I J : Finset SP} {X : ℕ → ℝ} {a B : ℝ}

private theorem pseudo_sum (J : Finset SP) (Y : SP → ℕ → ℝ) (d : SP → ℝ)
    (h : ∀ i ∈ J, Pseudo N I (Y i) (d i) B) :
    Pseudo N I (fun m ↦ ∑ i ∈ J, Y i m) (∑ i ∈ J, d i) (J.card * B) := by
  intro q _ hq f hf
  simp_rw [sum_mul]
  rw [sum_comm, mul_sum, sum_mul, ← sum_sub_distrib]
  exact (abs_sum_le_sum_abs ..).trans ((sum_le_sum (g := fun _ ↦ (q:ℝ)*B)
    (fun i hi ↦ h i hi q hq f hf)).trans (by rw [sum_const, nsmul_eq_mul]; exact le_of_eq (by ring)))

private theorem pseudo_square (h : Pseudo N (I \ J) X a B) (hB : 0 ≤ B) (hs : J ⊆ I)
    (hp : ∀ i ∈ I, i.p < 2^u) (H : (i : SP) → F i → ℝ)
    (hm : ∀ i ∈ J, (𝔼 x, H i x) = 0) (hb : ∀ i ∈ J, ∀ x, |H i x| ≤ 1) :
    Pseudo N I (fun m ↦ X m * (∑ i ∈ J, H i m)^2)
      (a * (∑ i ∈ J, 𝔼 x, (H i x)^2)) (B * E (4*u)) := by
  let Y (i k : SP) (m : ℕ) := X m * H i m * H k m
  let d (i k : SP) := if i = k then a * (𝔼 x, (H i x)^2) else 0
  have bound (i) (hi : i ∈ J) : (i.p:ℝ) ≤ E u := by rw [← E_natCast]; exact_mod_cast (hp _ (hs hi)).le
  have hi' (i) (hi : i ∈ J) : i ∉ I \ J := fun h ↦ (mem_sdiff.mp h).2 hi
  have hl (i) (hi : i ∈ J) : insert i (I \ J) ⊆ I := insert_subset (hs hi) sdiff_subset
  have part (i) (hi : i ∈ J) (k) (hk : k ∈ J) :
      Pseudo N I (Y i k) (d i k) (B * E u * E u) := by
    dsimp only [Y, d]
    split
    · rename_i he; subst k
      simp_rw [mul_assoc, ← sq]
      refine (h.mul (hi' i hi) (fun x ↦ (H i x)^2) (fun x ↦ ?_)).mono (hl i hi) ?_
      · rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hb i hi x)
      · rw [sq, ← mul_assoc]
        exact (mul_le_mul_of_nonneg_left (bound i hi) hB).trans
          (le_mul_of_one_le_right (mul_nonneg hB (E_nonneg _)) (one_le_E (Int.natCast_nonneg u)))
    · rename_i he
      have hkm : k ∉ insert i (I \ J) := by simp only [mem_insert]; exact not_or.mpr ⟨Ne.symm he,hi' k hk⟩
      have hh := ((h.mul (hi' i hi) (H i) (hb i hi)).mul hkm (H k) (hb k hk)).mono
        (insert_subset (hs hk) (hl i hi))
        (mul_le_mul (mul_le_mul_of_nonneg_left (bound i hi) hB) (bound k hk)
          (Nat.cast_nonneg _) (by positivity))
      simpa only [hm i hi, mul_zero, zero_mul] using hh
  have pp := pseudo_sum J (fun i m ↦ ∑ k ∈ J, Y i k m) (fun i ↦ ∑ k ∈ J, d i k)
    (fun i hi ↦ pseudo_sum J (Y i) (d i) (part i hi))
  have sy (m) : (∑ i ∈ J, ∑ k ∈ J, Y i k m) = X m * (∑ i ∈ J, H i m)^2 := by
    simp only [Y, ← mul_sum, ← sum_mul, sq, mul_assoc]
  have sd : (∑ i ∈ J, ∑ k ∈ J, d i k) = a * (∑ i ∈ J, 𝔼 x, (H i x)^2) := by
    rw [mul_sum]
    refine sum_congr rfl fun i hi ↦ ?_
    simp [d,hi]
  simp only [sy,sd] at pp
  have hc : (J.card:ℝ) ≤ E u := by
    rw [← E_natCast, Nat.cast_le, ← card_image_of_injective J SP.inj, ← card_range (2^u)]
    exact card_le_card (image_subset_iff.mpr fun i hi ↦ mem_range.mpr (hp i (hs hi)))
  refine pp.mono (Subset.refl _) ?_
  refine (mul_le_mul hc (mul_le_mul_of_nonneg_right hc (by positivity)) (by positivity) (E_nonneg _)).trans ?_
  rw [show (4:ℤ)*u = (u:ℤ)*↑(4:ℕ) by push_cast; ring, ← E_pow]
  exact le_of_eq (by ring)

private theorem majorant (N k : ℕ) (hp : ∀ i ∈ I, i.p < 2^u) (A : Lists)
    (hr : 3*(k:ℝ) ≤ ∑ i ∈ I, rate A i) :
    ∃ X a, 0 ≤ a ∧ a ≤ E (-(k:ℤ)) ∧ Pseudo N I X a (2*E (4*(u:ℤ)*k)) ∧
      (∀ m, 0 ≤ X m) ∧ ∀ m : ℕ, (∀ i ∈ I, (m : F i) ∉ A i) → X m = 1 := by
  induction k generalizing I with
  | zero =>
    refine ⟨fun _ ↦ 1,1,zero_le_one,by simp,?_,fun _ ↦ zero_le_one,fun _ _ ↦ rfl⟩
    exact (pseudo_one N).mono (empty_subset _) (by simp)
  | succ k ih =>
    rw [Nat.cast_succ] at hr
    obtain ⟨J,hJ,hlo,hhi⟩ := pick_group I A (by linarith [Nat.cast_nonneg (α:=ℝ) k])
    have hr' : 3*(k:ℝ) ≤ ∑ i ∈ I \ J, rate A i := by
      rw [← sum_sdiff hJ] at hr; linarith
    obtain ⟨X,a,ha,ha',h,hX,hX'⟩ := ih (fun i hi ↦ hp i (mem_sdiff.mp hi).1) hr'
    obtain ⟨H,hm,hb,hv,hd⟩ := weight A hlo
    have hv' : 0 ≤ (∑ i ∈ J, 𝔼 x, (H i x)^2) := sum_nonneg fun _ _ ↦ expect_nonneg fun _ _ ↦ sq_nonneg _
    have pp := pseudo_square h (by positivity) hJ hp H hm hb
    refine ⟨_,_,mul_nonneg ha hv',?_,pp.mono (Subset.refl _) ?_,fun m ↦ mul_nonneg (hX m) (sq_nonneg _),?_⟩
    · refine (mul_le_mul ha' hv hv' (E_nonneg _)).trans ?_
      rw [← E_one, E_inv, E_mul, E_le]; omega
    · rw [mul_assoc, E_mul]; exact le_of_eq (by push_cast; ring_nf)
    · intro m hM
      rw [hd m (fun i hi ↦ hM i (hJ hi)), hX' m (fun i hi ↦ hM i (mem_sdiff.mp hi).1)]; norm_num

theorem small_sieve (k : ℕ) (hp : ∀ i ∈ I, i.p < 2^u) (A : Lists)
    (hr : 3*(k:ℝ) ≤ ∑ i ∈ I, rate A i) {n : ℕ} {W : Finset ℕ} (hW : W ⊆ times n)
    (hav : ∀ m ∈ W, ∀ i ∈ I, (m : F i) ∉ A i) :
    (W.card:ℝ) ≤ E ((n:ℤ)-k) + E (1+4*(u:ℤ)*k) := by
  obtain ⟨X,a,_,ha,h,hX,hX'⟩ := majorant (2^n) k hp A hr
  have hh := (abs_le.mp (h 1 (fun _ _ ↦ Nat.coprime_one_left _) (fun _ ↦ 1) (by simp))).2
  simp only [mul_one, Fintype.expect_const, Nat.cast_one, one_mul, E_natCast] at hh
  have sw : ∑ m ∈ W, X m = (W.card:ℝ) := by rw [sum_congr rfl fun m hm ↦ hX' m (hav m hm)]; simp
  rw [← sw]
  refine (sum_le_sum_of_subset_of_nonneg hW (fun m _ _ ↦ hX m)).trans ?_
  exact (sub_le_iff_le_add'.mp hh).trans (add_le_add ((mul_le_mul_of_nonneg_left ha (E_nonneg _)).trans
    (by rw [E_mul, sub_eq_add_neg])) (E_two_mul _).le)
end Moat.Sieve
