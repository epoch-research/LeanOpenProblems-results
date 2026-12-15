import Submission.Restriction

/-! Both long sections have small residue masks. The choice of moduli is made
at a much shorter scale, using the uniformity in `penalty_tail`. -/
namespace Erdos431
open Finset Real Filter
noncomputable section
variable {z p q k : ℕ} {U V : Finset ℕ} {A B : Set ℕ}

structure Packet (z : ℕ) (D : Finset ℕ) : Prop where
  size : #D = z^2
  primes : D ⊆ (z^4).primesLE \ (z^3).primesLE

theorem Packet.pos {D : Finset ℕ} (h : Packet z D) : 0 < ∏ p ∈ D, p :=
  prod_pos fun _ hp ↦ (Nat.prime_of_mem_primesLE (mem_sdiff.mp (h.primes hp)).1).pos

theorem residues_coprime (U : Finset ℕ) (h : p.Coprime q) :
    #(residues U (p*q)) ≤ #(residues U p) * #(residues U q) := by
  let g (u : ℕ) := ((u : ZMod p),(u : ZMod q))
  let T := U.image g
  have hf (t : ↥T) : ∃ u ∈ U, g u = t.val := mem_image.mp t.property
  choose f hf he using hf
  have hU : residues U (p*q) ⊆ univ.image (fun t : ↥T ↦ (f t : ZMod (p*q))) := by
    intro x hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    let t : ↥T := ⟨g u,mem_image_of_mem g hu⟩
    refine mem_image.mpr ⟨t,mem_univ _,?_⟩
    have hh : g (f t) = g u := he t
    simpa only [g,Prod.mk.injEq,ZMod.natCast_eq_natCast_iff,Nat.modEq_and_modEq_iff_modEq_mul h]
      using hh
  have hs : T ⊆ residues U p ×ˢ residues U q := image_subset_iff.mpr fun u hu ↦
    mem_product.mpr ⟨mem_image_of_mem _ hu,mem_image_of_mem _ hu⟩
  refine ((card_le_card hU).trans card_image_le).trans ?_
  rw [card_univ,Fintype.card_coe,← card_product]; exact card_le_card hs

private theorem penalty_size (hu : U.Nonempty) (h : penalty U p ≤ 1/2) :
    (#(residues U p):ℝ) ≤ (2/3)*p := by
  have hi : 0 < (#(residues U p):ℝ) := Nat.cast_pos.mpr (residues_pos hu p)
  have hh := (le_max_right _ _).trans h
  unfold biasFactor invOcc at hh
  rw [← mul_div_assoc,mul_one] at hh
  have hx : 3/2 ≤ (p:ℝ) / #(residues U p) := by linarith only [hh]
  rw [le_div_iff₀ hi] at hx; linarith

private theorem mask_size (hu : U.Nonempty) (D : Finset ℕ) (h : ∀ p ∈ D, p.Prime)
    (hh : ∀ p ∈ D, penalty U p ≤ 1/2) :
    (#(residues U (∏ p ∈ D, p)):ℝ) ≤ (2/3)^#D * ((∏ p ∈ D, p : ℕ):ℝ) := by
  induction D using Finset.induction_on with
  | empty =>
    simp only [card_empty,pow_zero,prod_empty,Nat.cast_one,mul_one]
    have hl := card_le_univ (residues U 1)
    rw [ZMod.card] at hl; exact_mod_cast hl
  | @insert p D hp ih =>
    have hpr := h p (mem_insert_self ..)
    have hD (i : ℕ) (hi : i ∈ D) := h i (mem_insert_of_mem hi)
    have hc : p.Coprime (∏ i ∈ D, i) := by
      apply hpr.coprime_iff_not_dvd.mpr
      intro hd
      apply hp
      rw [← Nat.primeFactors_prod hD]
      exact Nat.mem_primeFactors.mpr ⟨hpr,hd,(prod_pos fun i hi ↦ (hD i hi).pos).ne'⟩
    rw [card_insert_of_notMem hp,prod_insert hp,Nat.cast_mul,pow_succ]
    have ht := mul_le_mul (penalty_size hu (hh p (mem_insert_self ..)))
      (ih hD (fun i hi ↦ hh i (mem_insert_of_mem hi))) (by positivity) (by positivity)
    refine (Nat.cast_le (α := ℝ) |>.mpr (residues_coprime U hc)).trans ?_
    rw [Nat.cast_mul]; exact ht.trans (le_of_eq (by ring))

private theorem block_mass (hz : 0 < z) (hl : 100 ≤ log z) :
    1/5 ≤ ∑ p ∈ (z^4).primesLE \ (z^3).primesLE, 1/(p:ℝ) := by
  let D := (z^4).primesLE \ (z^3).primesLE
  let w (p : ℕ) := log p / p
  have h := prime_weight_lower (pow_pos hz 4)
  have h' := prime_weight_upper (pow_pos hz 3)
  have hs : (z^3).primesLE ⊆ (z^4).primesLE := Nat.primesLE_mono (Nat.pow_le_pow_right hz (by decide))
  have he : ∑ p ∈ D, w p + ∑ p ∈ (z^3).primesLE, w p = ∑ p ∈ (z^4).primesLE, w p :=
    sum_sdiff hs
  have hu : ∑ p ∈ D, w p ≤ log ((z^4:ℕ):ℝ) * ∑ p ∈ D, 1/(p:ℝ) := by
    rw [mul_sum]
    refine sum_le_sum fun p hp ↦ ?_
    obtain ⟨h₁,h₂⟩ := Nat.mem_primesLE.mp (mem_sdiff.mp hp).1
    rw [← mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_right (log_le_log (Nat.cast_pos.mpr h₂.pos) (by exact_mod_cast h₁))
      (by positivity)
  simp only [Nat.cast_pow,log_pow,Nat.cast_ofNat] at h h' hu
  apply le_of_mul_le_mul_left _ (show 0 < log z by linarith)
  unfold w at he hu
  unfold D at he hu
  linarith only [h,h',hu,he,hl,log_le_self (show 0 ≤ (4:ℝ) by norm_num)]

private theorem select_packet (hz : 100 ≤ z) (hl : 100 ≤ log z)
    (hu : ∑ p ∈ (z^4).primesLE \ (z^3).primesLE, penalty U p / p ≤ 1/100)
    (hv : ∑ p ∈ (z^4).primesLE \ (z^3).primesLE, penalty V p / p ≤ 1/100) :
    ∃ D, Packet z D ∧ ∀ p ∈ D, penalty U p ≤ 1/2 ∧ penalty V p ≤ 1/2 := by
  let P := (z^4).primesLE \ (z^3).primesLE
  let good p := penalty U p ≤ 1/2 ∧ penalty V p ≤ 1/2
  let D := P.filter good
  have hh : z^2 ≤ #D := by
    by_contra! hd
    have h0 : (100:ℝ) ≤ z := by exact_mod_cast hz
    have hz' : 0 < z := by omega
    have hf (p : ℕ) (hp : p ∈ P) : 1/(p:ℝ) ≤
        (if good p then 1/(z:ℝ)^3 else 0) + 2*(penalty U p / p + penalty V p / p) := by
      obtain ⟨hp,hp'⟩ := mem_sdiff.mp hp
      have hpr := Nat.prime_of_mem_primesLE hp
      have hp0 : 0 < (p:ℝ) := Nat.cast_pos.mpr hpr.pos
      have hs := penalty_nonneg U p
      have ht := penalty_nonneg V p
      split
      · have hz3 : z^3 < p := lt_of_not_ge fun hz3 ↦ hp' (Nat.mem_primesLE.mpr ⟨hz3,hpr⟩)
        exact le_add_of_le_of_nonneg (one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast hz3.le)) (by positivity)
      · rename_i hn; unfold good at hn
        rw [zero_add,← add_div,← mul_div_assoc,div_le_div_iff_of_pos_right hp0]
        by_cases h : penalty U p ≤ 1/2
        · linarith [lt_of_not_ge (show ¬ penalty V p ≤ 1/2 from fun he ↦ hn ⟨h,he⟩)]
        · linarith
    have hb := (block_mass hz' hl).trans (sum_le_sum hf)
    rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,← mul_sum,sum_add_distrib] at hb
    have hk : (#D:ℝ) * (1/(z:ℝ)^3) ≤ 1/100 := by
      rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by norm_num)]
      have h1 : (#D:ℝ) ≤ (z:ℝ)^2 := by exact_mod_cast hd.le
      linarith only [h1,mul_le_mul_of_nonneg_left h0 (sq_nonneg (z:ℝ))]
    unfold D P at *
    linarith only [hb,hk,hu,hv]
  obtain ⟨D',hh',hd'⟩ := exists_subset_card_eq hh
  refine ⟨D',⟨hd',hh'.trans (filter_subset _ _)⟩,fun p hp ↦ (mem_filter.mp (hh' hp)).2⟩

theorem Decomposition.masks (h : Decomposition A B k) (hA : A.Infinite) (hB : B.Infinite) :
    ∀ᶠ z : ℕ in atTop, ∀ U V : Finset ℕ, U.Nonempty → V.Nonempty →
      (∀ u ∈ U, u ∈ A) → (∀ v ∈ V, v ∈ B) →
      ∃ D, Packet z D ∧ ∀ t : ℕ, t = ∏ p ∈ D, p →
        (#(residues U t):ℝ) ≤ (2/3)^(z^2) * t ∧ (#(residues V t):ℝ) ≤ (2/3)^(z^2) * t := by
  obtain ⟨a,ha⟩ := h.penalty_tail hA hB (by norm_num : (0:ℝ) < 1/100)
  obtain ⟨b,hb⟩ := h.symm.penalty_tail hB hA (by norm_num : (0:ℝ) < 1/100)
  filter_upwards [eventually_ge_atTop a,eventually_ge_atTop b,eventually_ge_atTop 100,
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
      (eventually_ge_atTop 100)] with z haz hbz hz hl
  intro U V hu hv hU hV
  have hsub (a : ℕ) (haz : a ≤ z) (W : Finset ℕ) :
      (∑ p ∈ (z^4).primesLE \ (z^3).primesLE, penalty W p / p) ≤
      ∑ p ∈ (z^4).primesLE \ a.primesLE, penalty W p / p :=
    sum_le_sum_of_subset_of_nonneg (sdiff_subset_sdiff (Subset.refl _)
      (Nat.primesLE_mono (haz.trans (Nat.le_self_pow (by decide) _))))
      (fun p _ _ ↦ div_nonneg (penalty_nonneg _ _) (by positivity))
  obtain ⟨D,hd,hh⟩ := select_packet hz hl ((hsub a haz U).trans (ha _ hu hU _))
    ((hsub b hbz V).trans (hb _ hv hV _))
  have hpr (p : ℕ) (hp : p ∈ D) := Nat.prime_of_mem_primesLE (mem_sdiff.mp (hd.primes hp)).1
  refine ⟨D,hd,?_⟩
  rintro _ rfl
  rw [← hd.size]
  exact ⟨mask_size hu D hpr (fun p hp ↦ (hh p hp).1),mask_size hv D hpr (fun p hp ↦ (hh p hp).2)⟩
end
end Erdos431
