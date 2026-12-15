import Submission.Flow
import Submission.MarkExpand

/-! Removing the common dilation from the physical stripe. -/
namespace E821.Band
open Finset Real
open scoped Classical BigOperators
variable (b : Band) {ι : Type} [Fintype ι] [DecidableEq ι]

/-- For injective labels, a nonzero mask forces divisibility by the whole product. -/
private lemma mask_support (s : b.Labels ι) (t : ℕ) (hs : Function.Injective s)
    (hd : ¬ b.prod univ s ∣ t) : b.mask s t = 0 := by
  rw [mask, if_neg]
  intro hit
  apply hd
  rw [← b.prod_active s hs, b.cardP_dvd]
  intro p hp
  rw [b.marks_mem, ← ZMod.natCast_eq_zero_iff]
  simpa only [Pi.natCast_apply] using hit p hp

/-- Keep the original interval as a cutoff after writing `t = d * u`. -/
private lemma dilate_sum {Z R d : ℕ} (hZ : 1 ≤ Z) (hd : 0 < d) (f : ℕ → ℂ)
    (hoff : ∀ t, ¬ d ∣ t → f t = 0) :
    ∑ t ∈ Ico Z R, f t = ∑ u ∈ Icc 1 R, if d * u ∈ Ico Z R then f (d * u) else 0 := by
  symm
  rw [← sum_filter]
  refine sum_of_injOn (d * ·) (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hd h)
    (fun _ hu => (mem_filter.mp hu).2) ?_ (fun _ _ => rfl)
  intro t ht hout
  apply hoff t
  rintro ⟨u, rfl⟩
  obtain ⟨hlo, hhi⟩ := mem_Ico.mp ht
  have hpos : 0 < u := by
    by_contra! hu
    rw [Nat.eq_zero_of_le_zero hu, mul_zero] at hlo
    omega
  have hu : u ∈ Icc 1 R := mem_Icc.mpr ⟨hpos, (Nat.le_mul_of_pos_left u hd).trans hhi.le⟩
  exact hout ⟨u, mem_filter.mpr ⟨hu, ht⟩, rfl⟩

/-- The common labels cancel one copy of the product density. The remaining
factor from the first label is precisely the inverse dilation. -/
private lemma rescale_weight (T : Finset ι) {A : Finset ι} {s z : b.Labels ι}
    (hs : b.same A s z) :
    (b.L : ℂ) ^ Fintype.card ι * ((b.labels ι).w s : ℂ) * ((b.labels ι).w z : ℂ) *
        (b.link A s z : ℂ) * (b.prod T s : ℂ) * (b.prod A z : ℂ) =
      (b.L : ℂ)⁻¹ ^ A.card * (b.prod Tᶜ s : ℂ)⁻¹ := by
  have hL : (b.L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr b.Lpos.ne'
  have hp (S : Finset ι) (x : b.Labels ι) : (b.prod S x : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (b.prod_pos S x).ne'
  have hz : b.prod Aᶜ s = b.prod Aᶜ z := b.prod_congr fun i hi => hs i (mem_compl.mp hi)
  rw [link, if_pos hs, hz, iid_W, iid_W, ← b.prod_union_comp T s,
    ← b.prod_union_comp A z, ← card_add_card_compl A]
  push_cast
  rw [pow_add, inv_pow]
  field_simp [hp]

/-- The negative wave removes the logarithm of the dilation from the phase. -/
private lemma dilate_phase (τ : ℝ) (T : Finset ι) (s : b.Labels ι) (u : ℕ) (hu : 0 < u)
    (a c y : ℂ) :
    a * (c * b.wave (-τ) T s *
      (((b.prod Tᶜ s * u : ℕ) : ℂ)⁻¹ * e (τ * log (b.prod Tᶜ s * u : ℕ)) * y)) =
    a * (b.prod Tᶜ s : ℂ)⁻¹ * (c * ((u : ℂ)⁻¹ * e (τ * log u)) * y) := by
  have hd := b.prod_pos Tᶜ s
  have he : b.wave (-τ) T s * e (τ * log (b.prod Tᶜ s * u : ℕ)) = e (τ * log u) := by
    rw [wave, ← e_add, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    congr 1
    ring
  rw [← he, Nat.cast_mul (α := ℂ), mul_inv]
  ac_rfl

/-- Change variables for one edge and one smoothing shift. -/
private lemma rescale_shift (Z R l B h : ℕ) (hZ : 1 ≤ Z) (τ : ℝ) {F G : ℕ → ℂ}
    (hf : b.invariant F) (hg : b.invariant G) {T I : Finset ι} (hi : Disjoint T I)
    {s z : b.Labels ι} (hc : b.cool l (T ∪ I) s z) (hs : b.same (T ∪ I) s z) (w : ℕ) :
    (∑ t ∈ Ico Z R, (b.L : ℂ)⁻¹ ^ (T ∪ I).card *
      (b.coeff B I s w * b.wave (-τ) T s *
        ((t : ℂ)⁻¹ * e (τ * log t) * b.ink F G s z t (b.move h T I s w)))) =
    ∑ u ∈ Icc 1 R, (b.L : ℂ) ^ Fintype.card ι * (((u : ℂ)⁻¹ * e (τ * log u)) *
      (((b.labels ι).w s : ℂ) * (((b.labels ι).w z : ℂ) * ((b.link (T ∪ I) s z : ℂ) *
        (b.coeff B I s w * ((b.restrictInk Z R l h T I s z w u : ℂ) *
          (F u * G (b.dest h I s w u)))))))) := by
  rw [dilate_sum hZ (b.prod_pos Tᶜ s) _ ?_]
  · refine sum_congr rfl fun u hu => ?_
    by_cases ht : b.prod Tᶜ s * u ∈ Ico Z R
    · rw [if_pos ht, restrictInk, if_pos ht, b.dilate_phase τ T s u (mem_Icc.mp hu).1,
        ← b.rescale_weight T hs, ink, b.move_dest h T I hi,
        b.invariant_prod hf, b.invariant_prod hg, pigment, if_pos hc]
      simp only [Complex.ofReal_mul, Complex.ofReal_natCast]
      ac_rfl
    · simp [restrictInk, ht]
  · intro t ht
    have hnot : ¬ b.prod univ s ∣ t := by
      rw [← b.prod_union_comp T s]
      exact fun hd => ht ((dvd_mul_left _ _).trans hd)
    simp [ink, b.mask_support s t hc.1.1 hnot]

-- Pass the position and label sums through the signed slot averages.
private lemma sum_block {α : Type} (X : Finset α) (l m : ℕ)
    (f : α → Finset ι → Finset ι → ℂ) :
    (∑ x ∈ X, block l m (f x)) = block l m (fun T I => ∑ x ∈ X, f x T I) := by
  simp only [block, ← expect_sum_comm, mul_sum]
  refine expect_congr rfl fun T _ => expect_congr rfl fun U _ => ?_
  rw [sum_comm]

private lemma mul_block (a : ℂ) (l m : ℕ) (f : Finset ι → Finset ι → ℂ) :
    a * block l m f = block l m (fun T I => a * f T I) := by
  simp only [block, mul_expect, mul_sum]
  refine expect_congr rfl fun T _ => expect_congr rfl fun U _ => sum_congr rfl fun I _ => ?_
  rw [mul_left_comm]

/-- The harmonic stripe sum is the normalized flow with the original cutoff
transported to the rescaled position. -/
theorem rescale (Z R l m B h : ℕ) (hZ : 1 ≤ Z) (τ : ℝ) (F G : ℕ → ℂ)
    (hf : b.invariant F) (hg : b.invariant G) :
    (∑ t ∈ Ico Z R, b.stripe ι l m B h τ F G t) =
      (b.L : ℂ) ^ Fintype.card ι * ∑ u ∈ Icc 1 R,
        ((u : ℂ)⁻¹ * e (τ * Real.log u)) *
          b.flow l m B h F G (b.restrictInk (ι := ι) Z R l h) u := by
  simp only [stripe, flow, sum_block, mul_block]
  unfold block
  refine expect_congr rfl fun T _ => expect_congr rfl fun U hU => sum_congr rfl fun I hI => ?_
  have hi : Disjoint T I := (mem_avoid.mp hU).1.mono_right (mem_powerset.mp hI)
  apply congrArg ((-1 : ℂ) ^ I.card * ·)
  simp only [strand, Law.c, mul_sum]
  rw [sum_comm, sum_comm (s := Icc 1 R)]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_comm, sum_comm (s := Icc 1 R)]
  refine sum_congr rfl fun z _ => ?_
  by_cases hc : b.cool l (T ∪ I) s z ∧ b.same (T ∪ I) s z
  · simp only [if_pos hc]
    rw [sum_comm, sum_comm (s := Icc 1 R)]
    exact sum_congr rfl fun w _ => b.rescale_shift Z R l B h hZ τ hf hg hi hc.1 hc.2 w
  · by_cases hs : b.same (T ∪ I) s z
    · have hn : ¬ b.cool l (T ∪ I) s z := fun h => hc ⟨h, hs⟩
      simp [restrictInk, pigment, hn]
    · simp [link, hs]

end E821.Band
