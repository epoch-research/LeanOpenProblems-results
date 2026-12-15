import Submission.Bonferroni
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Order.Ring.Pow

/-!
# Prime blocks and sieve weights

Sift successively through the primes in `(z, z²]`, starting with 2.
The reciprocal sum of each block is at most 4, by comparison with a
factorial. With the truncation order increasing by two per block back
from the last one, the relative errors are summable and the total
coefficient cost stays polynomial in the sifting limit.
-/

noncomputable section
namespace Erdos972.Sieve
open Finset

/-- The divisor probabilities in the independent model. -/
def model : Vec := fun i => (i : ℝ)⁻¹

variable {s t : Finset ℕ} {z : ℕ}

lemma prod_prime_pows_dvd {n : ℕ} (hs : ∀ p ∈ s, Nat.Prime p) (f : ℕ → ℕ)
    (hd : ∀ p ∈ s, p ^ f p ∣ n) : ∏ p ∈ s, p ^ f p ∣ n := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hs' : ∀ r ∈ s, Nat.Prime r := fun _ hr => hs _ (mem_insert_of_mem hr)
    have hd' : ∀ r ∈ s, r ^ f r ∣ n := fun _ hr => hd _ (mem_insert_of_mem hr)
    have hc : Nat.Coprime (p ^ f p) (∏ r ∈ s, r ^ f r) := by
      refine Nat.coprime_prod_right_iff.mpr fun r hr => ?_
      exact (((Nat.coprime_primes (hs p (mem_insert_self ..)) (hs' r hr)).mpr
        (by rintro rfl; contradiction)).pow_left _).pow_right _
    rw [prod_insert hp]
    exact hc.mul_dvd_of_dvd_of_dvd (hd _ (mem_insert_self ..)) (ih hs' hd')

lemma prod_prime_dvd {n : ℕ} (hs : ∀ p ∈ s, Nat.Prime p) (hd : ∀ p ∈ s, p ∣ n) :
    ∏ p ∈ s, p ∣ n := by
  simpa using prod_prime_pows_dvd (n := n) hs (fun _ => 1) (by simpa using hd)

private lemma sum_div_upper (hz : 1 < z) (hs : ∀ p ∈ s, Nat.Prime p)
    (hl : ∀ p ∈ s, z < p) : (∑ p ∈ s, z^2 / p) ≤ 2 * z^2 := by
  have hd : ∀ p ∈ s, p ^ (z^2 / p) ∣ (z^2).factorial := by
    intro p hp
    rw [(hs p hp).pow_dvd_iff_le_factorization (Nat.factorial_pos _).ne',
      Nat.factorization_factorial (hs p hp) (by omega : Nat.log p (z^2) < Nat.log p (z^2) + 2)]
    have hb : 1 ∈ Ico 1 (Nat.log p (z^2) + 2) := mem_Ico.mpr ⟨le_rfl, by omega⟩
    simpa using single_le_sum (f := fun i => z^2 / p^i) (fun _ _ => Nat.zero_le _) hb
  apply (Nat.pow_le_pow_iff_right hz).mp
  rw [← prod_pow_eq_pow_sum, pow_mul]
  exact le_trans (prod_le_prod (fun _ _ => Nat.zero_le _)
    (fun p hp => Nat.pow_le_pow_left (hl p hp).le _))
    ((Nat.le_of_dvd (Nat.factorial_pos _) (prod_prime_pows_dvd hs (fun p => z^2 / p) hd)).trans
      (Nat.factorial_le_pow _))

lemma model_le_half {p : ℕ} (hp : p.Prime) : model p ≤ 1 / 2 := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  rw [model, ← one_div]
  gcongr

lemma model_unit (hs : ∀ p ∈ s, Nat.Prime p) : ∀ p ∈ s, model p ∈ Set.Icc (0 : ℝ) 1 := by
  exact fun p hp => ⟨by unfold model; positivity, (model_le_half (hs p hp)).trans (by norm_num)⟩

/-- An elementary upper bound on the reciprocal-prime mass of a block. -/
lemma sum_block (hz : 1 < z) (hs : ∀ p ∈ s, Nat.Prime p)
    (hl : ∀ p ∈ s, z < p) (hr : ∀ p ∈ s, p ≤ z^2) :
    ∑ p ∈ s, model p ≤ 4 := by
  have h₁ : (0 : ℝ) < (z : ℝ)^2 := by positivity
  apply le_of_mul_le_mul_left _ h₁
  have h₂ : (∑ p ∈ s, (↑(z^2 / p : ℕ) : ℝ)) ≤ 2 * (z : ℝ)^2 := by
    exact_mod_cast sum_div_upper hz hs hl
  calc
    _ = ∑ p ∈ s, (z : ℝ)^2 * model p := mul_sum ..
    _ ≤ 2 * ∑ p ∈ s, (↑(z^2 / p : ℕ) : ℝ) := by
      rw [mul_sum]
      refine sum_le_sum fun p hp => ?_
      have h₀ := (hs p hp).pos
      have hk : 0 < z^2 / p := Nat.div_pos (hr p hp) h₀
      have h : z^2 ≤ (2 * (z^2 / p)) * p := calc
        _ ≤ p * (z^2 / p + 1) := (Nat.lt_mul_div_succ _ h₀).le
        _ ≤ p * (2 * (z^2 / p)) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := mul_comm ..
      rw [model, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      exact_mod_cast h
    _ ≤ _ := by linarith

lemma one_sub_sum_le {x : Vec} (hx : ∀ i ∈ s, x i ∈ Set.Icc (0 : ℝ) 1) :
    1 - ∑ i ∈ s, x i ≤ sift s x := by
  induction s using Finset.induction_on with
  | empty => simp [sift]
  | @insert i s hi ih =>
    have hs : ∀ j ∈ s, x j ∈ Set.Icc (0 : ℝ) 1 := fun _ h => hx _ (mem_insert_of_mem h)
    obtain ⟨hl, hu⟩ := hx i (mem_insert_self ..)
    have hei : sift (insert i s) x = (1 - x i) * sift s x := prod_insert hi
    rw [hei, sum_insert hi]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ih hs) (sub_nonneg.mpr hu))
    linarith only [mul_nonneg hl (sum_nonneg (fun j hj => (hs j hj).1))]

private lemma power_le_one_sub {a : ℝ} (h : 0 ≤ a) (h' : a ≤ 1/2) :
    (1 - a / 8) ^ 16 ≤ 1 - a := by
  have h₁ : 1 + 2 * a ≤ (1 + a/8) ^ 16 := by
    have ht := one_add_mul_le_pow (show (-2 : ℝ) ≤ a / 8 by linarith) 16
    norm_num at ht
    linarith only [ht]
  have h₂ : 1 ≤ (1 - a) * (1 + 2 * a) := by nlinarith
  have h₃ : 0 ≤ 1 - a/8 := by linarith
  apply le_of_mul_le_mul_right _ (by positivity : 0 < 1 + 2 * a)
  refine le_trans (mul_le_mul_of_nonneg_left h₁ (pow_nonneg h₃ 16)) ?_
  rw [← mul_pow]
  exact (pow_le_one₀ (mul_nonneg h₃ (by positivity)) (by nlinarith)).trans h₂

private lemma sift_block_lower (hs : ∀ p ∈ s, Nat.Prime p) (h : ∑ i ∈ s, model i ≤ 4) :
    (1/2 : ℝ)^16 ≤ sift s model := by
  let x : Vec := fun p => model p * (1/8)
  have hx : ∀ i ∈ s, x i ∈ Set.Icc (0 : ℝ) 1 := by
    intro i hi
    obtain ⟨hl,hu⟩ := model_unit hs i hi
    exact ⟨mul_nonneg hl (by norm_num), by dsimp [x]; linarith⟩
  have h' : (1/2 : ℝ) ≤ 1 - ∑ i ∈ s, x i := by
    dsimp [x]
    rw [← sum_mul]
    linarith
  refine (pow_le_pow_left₀ (by norm_num) (h'.trans (one_sub_sum_le hx)) 16).trans ?_
  rw [sift, ← prod_pow, sift]
  refine prod_le_prod (fun i hi => pow_nonneg (sub_nonneg.mpr (hx i hi).2) _) (fun i hi => ?_)
  dsimp [x]
  rw [mul_one_div]
  exact power_le_one_sub (model_unit hs i hi).1 (model_le_half (hs i hi))

private lemma elem_block_le (s : Finset ℕ) (h : ∑ i ∈ s, model i ≤ 4) (n : ℕ) :
    ((n : ℝ) + 1) * elem s (n+1) model ≤ 4 * elem s n model := by
  have hx : ∀ i ∈ s, 0 ≤ model i := by intros; unfold model; positivity
  exact (succ_mul_elem_le hx n).trans (mul_le_mul_of_nonneg_right h (elem_nonneg hx _))

private lemma fact_elem_le (s : Finset ℕ) (h : ∑ i ∈ s, model i ≤ 4) (n : ℕ) :
    (n.factorial : ℝ) * elem s n model ≤ 4^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
    linarith only [ih, mul_le_mul_of_nonneg_left (elem_block_le s h n) (Nat.cast_nonneg n.factorial)]

private lemma elem_tail (s : Finset ℕ) (h : ∑ i ∈ s, model i ≤ 4) (j : ℕ) :
    elem s (8+j) model ≤ 2 * (1/2 : ℝ)^j := by
  induction j with
  | zero =>
    have hu := fact_elem_le s h 8
    norm_num [Nat.factorial] at hu ⊢
    linarith
  | succ j ih =>
    have hx : ∀ i ∈ s, 0 ≤ model i := by intros; unfold model; positivity
    have h₀ := mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (elem_nonneg hx (8+j+1))
    have hu := elem_block_le s h (8+j)
    push_cast at hu
    rw [pow_succ]
    rw [← add_assoc 8 j 1]
    linarith only [h₀, hu, ih, elem_nonneg hx (8+j+1)]

/-- Truncation level of the block `j` steps from the top. -/
def level (j : ℕ) : ℕ := 28 + 2*j

lemma level_even (j : ℕ) : Even (level j) := ⟨14+j, by unfold level; omega⟩

private lemma last_small {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p)
    (h : ∑ i ∈ s, model i ≤ 4) (j : ℕ) :
    elem s (level j) model ≤ (1/2 : ℝ)^j / 8 * part s (level j) model := by
  have ht : (1/2 : ℝ)^16 ≤ part s (level j) model :=
    (sift_block_lower hs h).trans (sandwich (model_unit hs) (level_even j)).1
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (by positivity))
  rw [show level j = 8 + (20 + 2*j) by unfold level; omega]
  refine (elem_tail s h (20 + 2*j)).trans ?_
  rw [pow_add]
  have hs' := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 ≤ 1)
    (show j ≤ 2*j by omega)
  linarith

private lemma sift_all_eq_inv (hz : 1 ≤ z) : sift (Icc 2 z) model = (z : ℝ)⁻¹ := by
  induction z, hz using Nat.le_induction with
  | base => simp [sift]
  | succ n hn ih =>
    unfold sift at *
    rw [prod_Icc_succ_top (by omega : 2 ≤ n + 1), ih, model]
    push_cast
    field_simp
    ring

private lemma subset_Icc (hs : s ⊆ z.primesLE) : s ⊆ Icc 2 z := by
  intro p hp
  exact mem_Icc.mpr ⟨Nat.two_le_of_mem_primesLE (hs hp), Nat.le_of_mem_primesLE (hs hp)⟩

lemma sift_lower (hz : 1 ≤ z) : (z : ℝ)⁻¹ ≤ sift z.primesLE model := by
  rw [← sift_all_eq_inv hz, sift, sift]
  refine prod_le_prod_of_subset_of_le_one (subset_Icc Subset.rfl) ?_ ?_
  · intro i hi
    have hi' : (1 : ℝ) ≤ i := by exact_mod_cast le_trans (by decide) (mem_Icc.mp hi).1
    exact sub_nonneg.mpr (inv_le_one_of_one_le₀ hi')
  · intro i _ _
    exact sub_le_self _ (by unfold model; positivity)

lemma total_weight (hz : 1 < z) (hs : s ⊆ z.primesLE) :
    1 + ∑ i ∈ s, (i : ℝ) ≤ (z : ℝ)^2 := by
  have hc := card_le_card (subset_Icc hs)
  rw [Nat.card_Icc] at hc
  have hc' : (s.card : ℝ) + 1 ≤ z := by exact_mod_cast (by omega : s.card + 1 ≤ z)
  have hu := sum_le_card_nsmul s (fun i => (i : ℝ)) z
    (fun _ hi => Nat.cast_le.mpr (Nat.le_of_mem_primesLE (hs hi)))
  rw [nsmul_eq_mul] at hu
  have hz' : (1 : ℝ) ≤ z := by exact_mod_cast hz.le
  nlinarith

/-- `A` bounds the sifted indicator above, and `D` bounds the loss between
the two. Both have cost at most `C` and in the model the relative loss is
at most `δ`. -/
structure Major (s : Finset ℕ) (δ C : ℝ) (A D : Weight) : Prop where
  costA : Cost s C A
  costD : Cost s C D
  approx : ∀ x : Vec, (∀ p ∈ s, x p ∈ Set.Icc (0 : ℝ) 1) →
    sift s x ≤ A x ∧ A x - sift s x ≤ D x
  small : D model ≤ δ * A model

lemma major_block (hz : 1 < z) (hs : s ⊆ z.primesLE) (h : ∑ i ∈ s, model i ≤ 4) (j : ℕ) :
    Major s ((1/2 : ℝ)^j / 8) ((z : ℝ)^(2 * level j)) (part s (level j))
      (elem s (level j)) := by
  have hw := pow_le_pow_left₀ (by positivity) (total_weight hz hs) (level j)
  rw [← pow_mul] at hw
  exact ⟨(cost_part _ _).mono hw, (cost_last _ _).mono hw,
    fun _ hx => sandwich hx (level_even j),
    last_small (fun _ hi => Nat.prime_of_mem_primesLE (hs hi)) h j⟩

variable {δ ε C C' : ℝ} {A D A' D' : Weight}

lemma Major.relax (h : Major s δ C A D) (hs : ∀ p ∈ s, Nat.Prime p)
    (hδ : δ ≤ ε) (hc : C ≤ C') : Major s ε C' A D := by
  have hm := model_unit hs
  have ha : 0 ≤ A model := (sift_nonneg (fun i hi => (hm i hi).2)).trans (h.approx _ hm).1
  exact ⟨h.costA.mono hc, h.costD.mono hc, h.approx,
    h.small.trans (mul_le_mul_of_nonneg_right hδ ha)⟩

lemma Major.mul (h : Major s δ C A D) (h' : Major t ε C' A' D')
    (hs : ∀ p ∈ s, Nat.Prime p) (ht : ∀ p ∈ t, Nat.Prime p) (hd : Disjoint s t)
    (hc : 0 ≤ C) (hc' : 0 ≤ C') :
    Major (s ∪ t) (δ + ε) (2 * (C * C')) (A * A') (D * A' + A * D') := by
  refine ⟨(h.costA.mul h'.costA hc hd).mono ?_, ?_, ?_, ?_⟩
  · linarith only [mul_nonneg hc hc']
  · rw [two_mul]
    exact (h.costD.mul h'.costA hc hd).add (h.costA.mul h'.costD hc hd)
  · intro x hx
    have h₁ : ∀ p ∈ s, x p ∈ Set.Icc (0 : ℝ) 1 := fun _ hp => hx _ (mem_union_left _ hp)
    have h₂ : ∀ p ∈ t, x p ∈ Set.Icc (0 : ℝ) 1 := fun _ hp => hx _ (mem_union_right _ hp)
    obtain ⟨ha, hb⟩ := h.approx _ h₁
    obtain ⟨ha',hb'⟩ := h'.approx _ h₂
    have hn := sift_nonneg (fun i hi => (h₁ i hi).2)
    have hn' := sift_nonneg (fun i hi => (h₂ i hi).2)
    have hp : sift (s ∪ t) x = sift s x * sift t x := prod_union hd
    rw [hp, Pi.mul_apply, Pi.add_apply, Pi.mul_apply, Pi.mul_apply]
    refine ⟨mul_le_mul ha ha' hn' (hn.trans ha), ?_⟩
    linarith only [mul_le_mul_of_nonneg_right hb (hn'.trans ha'),
      mul_le_mul_of_nonneg_left hb' (hn.trans ha),
      mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr ha')]
  · have ha := (sift_nonneg (fun i hi => (model_unit hs i hi).2)).trans
      (h.approx _ (model_unit hs)).1
    have ha' := (sift_nonneg (fun i hi => (model_unit ht i hi).2)).trans
      (h'.approx _ (model_unit ht)).1
    simp only [Pi.add_apply, Pi.mul_apply]
    linarith only [mul_le_mul_of_nonneg_right h.small ha', mul_le_mul_of_nonneg_left h'.small ha]

/-- A sequence of sifting limits which square at each step. -/
def cutoff : ℕ → ℕ
  | 0 => 2
  | n+1 => (cutoff n)^2

lemma cutoff_ge (n : ℕ) : 2 ≤ cutoff n := by
  induction n with
  | zero => simp [cutoff]
  | succ n ih => rw [cutoff]; exact ih.trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)

lemma cost_exponents (j : ℕ) {r : ℝ} (hr : 2 ≤ r) :
    2 * (r^(8*(j+1)+122) * (r^2)^(2 * level j)) ≤ (r^2)^(8*j+122) := by
  have hr' : 1 ≤ r := by linarith
  rw [← pow_mul, ← pow_mul, ← pow_add]
  refine le_trans (mul_le_mul_of_nonneg_right hr (pow_nonneg (by linarith : 0 ≤ r) _)) ?_
  rw [← pow_succ']
  exact pow_le_pow_right₀ hr' (by unfold level; omega)

private theorem major_cutoff (n j : ℕ) :
    ∃ A D, Major (cutoff n).primesLE ((1/2 : ℝ)^j / 4) ((cutoff n : ℝ)^(8*j+122)) A D := by
  induction n generalizing j with
  | zero =>
    have hx : Nat.primesLE 2 = {2} := by decide
    have hs : ∑ i ∈ Nat.primesLE 2, model i ≤ 4 := by norm_num [hx, model]
    have h := major_block (by decide : 1 < 2) Subset.rfl hs j
    refine ⟨_, _, h.relax (fun _ hp => Nat.prime_of_mem_primesLE hp) ?_ ?_⟩
    · linarith only [show 0 ≤ (1/2 : ℝ)^j by positivity]
    · exact pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ ↑(2:ℕ)) (by unfold level; omega)
  | succ n ih =>
    obtain ⟨A,D,h⟩ := ih (j+1)
    let z := cutoff n
    let t := (z^2).primesLE \ z.primesLE
    have hz : 1 < z := cutoff_ge n
    have hz' : 1 < z^2 := hz.trans_le (Nat.le_self_pow (by decide : 2 ≠ 0) _)
    have ht : t ⊆ (z^2).primesLE := sdiff_subset
    have ht' : ∀ p ∈ t, Nat.Prime p := fun _ hp => Nat.prime_of_mem_primesLE (ht hp)
    have hu : ∀ p ∈ t, z < p := by
      intro p hp
      by_contra! hle
      exact (mem_sdiff.mp hp).2 (Nat.mem_primesLE.mpr ⟨hle, ht' p hp⟩)
    have hh := sum_block hz ht' hu (fun _ hp => Nat.le_of_mem_primesLE (ht hp))
    have h' := major_block hz' ht hh j
    have hm := h.mul h' (fun _ hp => Nat.prime_of_mem_primesLE hp) ht'
      disjoint_sdiff (by positivity) (by positivity)
    have he : z.primesLE ∪ t = (z^2).primesLE := union_sdiff_of_subset
      (Nat.primesLE_mono (Nat.le_self_pow (by decide : 2 ≠ 0) _))
    change ∃ A D, Major (z^2).primesLE _ ((↑(z^2) : ℝ) ^ (8*j+122)) A D
    rw [show (cutoff n).primesLE ∪ t = (z^2).primesLE from he] at hm
    refine ⟨_, _, hm.relax (fun _ hp => Nat.prime_of_mem_primesLE hp) ?_ ?_⟩
    · rw [pow_succ]
      linarith
    · rw [Nat.cast_pow]
      exact cost_exponents j (by exact_mod_cast cutoff_ge n)

/-- At every sifting limit the same pair of polynomials works for
all indicator vectors and for the independent model. -/
theorem weights (n : ℕ) :
    ∃ A D, Major (cutoff n).primesLE (1/4) ((cutoff n : ℝ)^122) A D := by
  simpa using major_cutoff n 0

end Erdos972.Sieve
