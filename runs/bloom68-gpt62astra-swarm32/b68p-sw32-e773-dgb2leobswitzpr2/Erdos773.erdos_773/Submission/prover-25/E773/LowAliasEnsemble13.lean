import Submission.E773.LowAlias13
import Submission.E773.LowAliasFrame13
import Submission.E773.LowAliasLabels13
import Submission.E773.Transposition10

/-! # Small alias packets on all nonzero physical labels

Inactive angles have empty lag sets, and the angle denominator is left unchanged.
The two independent parameters are the prime budget `K` and the trim budget `J`.
-/
namespace E773.Alias13
noncomputable section
open Finset MeasureTheory

/-- Iterate the same affine inequality over a finite set. `avg ∅ _` is zero. -/
private lemma avg_le_affine {ι : Type*} (A : Finset ι) {f g : ι → ℝ} {C c T : ℝ}
    (hC : 0 ≤ C) (hc : 0 ≤ c) (h : ∀ a ∈ A, f a ≤ C+c*g a) (ht : avg A g ≤ T) :
    avg A f ≤ C+c*T := by
  apply le_trans _ (add_le_add_right (mul_le_mul_of_nonneg_left ht hc) C)
  unfold avg
  by_cases hA : A.Nonempty
  · have hcard : (0:ℝ) < A.card := by exact_mod_cast card_pos.mpr hA
    apply (div_le_iff₀ hcard).mpr
    apply (sum_le_sum h).trans_eq
    rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
    field_simp
  · simp [not_nonempty_iff_eq_empty.mp hA, hC]

/-- Small entries in the packet for any choice of slot at each active angle, summed
with the original angular and physical-lag weights. The shape of `S a` is arbitrary;
it need not contain every lag and it may be empty on arbitrarily many angles. -/
theorem low_alias_ensemble {l K J Y : ℕ} (B : PrimeBand l) (hK : Budget l K)
    (henough : B.enough K) (hKl : K ≤ l) (hY : 0 < Y) (S : Ang → Finset ℤ)
    (c m : Ang → ℕ)
    (hslot : ∀ a ∈ B.angles, (S a).Nonempty →
      PacketScale13.slot (D a).toNat (U a).toNat (V a).toNat (c a) (m a))
    (htrim : ∀ a ∈ B.angles, (S a).Nonempty →
      (height l : ℤ) ≤ (J : ℤ)*U a ∧ (height l : ℤ) ≤ (J : ℤ)*V a)
    (hlag : ∀ a ∈ B.angles, ∀ k ∈ S a, |D a*k| ≤ (bigN l : ℤ))
    {z : RF} (hs : supp (pos (bigN l)) z) (hz : ∀ n, |z n| ≤ 1) {τ : ℝ} (hτ : 0 ≤ τ) :
    avg B.angles (fun a => (D a : ℝ)/(bigN l : ℝ) *
      ∑ k ∈ S a, ∑ b ∈ range (PacketScale13.baseCount (bigN l) (U a).toNat (V a).toNat),
        (lowSq (PacketScale13.baseCount (bigN l) (U a).toNat (V a).toNat) (m a)
          (fun x => ‖W (bigN l) z ((c a : ℤ)*k) x‖) τ b)^2) ≤
      27*(J:ℝ)*(2*(Y:ℝ)^5+1)^2*τ^2 + 9*(J:ℝ)^2*(28*(4*(K:ℝ)^2)^2/Y) := by
  let G (a : Ang) : ℝ := ∑ g ∈ box (2*bigN l), ∫ x : T, ‖W (bigN l) z g x‖^2 *
    ∑ v ∈ (torsionGrid (frameDen a)).filter (2*Y^5 < addOrderOf ·), ‖W (bigN l) z g (x+v)‖^2
  have tail : avg B.angles G ≤ 28*(4*(K:ℝ)^2)^2/Y :=
    band_tail B hK henough hKl hY z hs hz _
  apply avg_le_affine B.angles (by positivity) (by positivity) _ tail
  intro a ha
  by_cases hS : (S a).Nonempty
  · obtain ⟨hu,hv⟩ := htrim a ha hS
    have H := band_slot_data B ha (hslot a ha hS) hu hv
    have htrans : strideTail (bigN l) (c a) (m a) (2*Y^5) z ≤ G a := by
      dsimp only [G]; rw [← H.hden]
      exact transposition10_mul_sum _ _ _ _ H.hc H.hm H.hcop z hs
    have hcast : ((D a).toNat : ℤ) = D a := Int.toNat_of_nonneg (by
      have H' := B.frame_spec ha; exact (H'.pos_U.trans H'.lt_UD).le)
    have Hlow := low_alias_angle H.hN H.hc H.hP H.hm H.hcd H.hdN H.hdc H.hL H.hLK
      (S := S a) (by simpa only [hcast] using hlag a ha) hs hz hτ (2*Y^5)
    have hreal : ((D a).toNat : ℝ) = (D a : ℝ) := by exact_mod_cast hcast
    rw [hreal, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] at Hlow
    exact Hlow.trans (add_le_add_right (mul_le_mul_of_nonneg_left htrans (by positivity)) _)
  · have hG : 0 ≤ G a := sum_nonneg (fun g _ => integral_nonneg (fun x =>
      mul_nonneg (sq_nonneg _) (sum_nonneg (fun _ _ => sq_nonneg _))))
    simp only [not_nonempty_iff_eq_empty.mp hS, sum_empty, mul_zero]
    positivity

/-- Exact weighted-label version. Conditions on slots, good angles and physical lags
are required only on labels actually retained in `R`. -/
theorem low_alias_labels {l K J Y : ℕ} (B : PrimeBand l) (hK : Budget l K)
    (henough : B.enough K) (hKl : K ≤ l) (hY : 0 < Y) (R : Finset (Ang × ℤ))
    (c m : Ang → ℕ) (hR : ∀ r ∈ R, r.1 ∈ B.angles)
    (hslot : ∀ r ∈ R, PacketScale13.slot (D r.1).toNat (U r.1).toNat (V r.1).toNat (c r.1) (m r.1))
    (htrim : ∀ r ∈ R, (height l : ℤ) ≤ (J : ℤ)*U r.1 ∧ (height l : ℤ) ≤ (J : ℤ)*V r.1)
    (hlag : ∀ r ∈ R, |D r.1*r.2| ≤ (bigN l : ℤ))
    {z : RF} (hs : supp (pos (bigN l)) z) (hz : ∀ n, |z n| ≤ 1) {τ : ℝ} (hτ : 0 ≤ τ) :
    (∑ r ∈ R, (D r.1 : ℝ)/((bigN l:ℝ)*B.angles.card) *
      ∑ b ∈ range (PacketScale13.baseCount (bigN l) (U r.1).toNat (V r.1).toNat),
        (lowSq (PacketScale13.baseCount (bigN l) (U r.1).toNat (V r.1).toNat) (m r.1)
          (fun x => ‖W (bigN l) z ((c r.1 : ℤ)*r.2) x‖) τ b)^2) ≤
      27*(J:ℝ)*(2*(Y:ℝ)^5+1)^2*τ^2 + 9*(J:ℝ)^2*(28*(4*(K:ℝ)^2)^2/Y) := by
  apply sum_labels_le_of_avg (N := bigN l) (F := fun a k => ∑ b ∈ range (PacketScale13.baseCount (bigN l) (U a).toNat (V a).toNat), (lowSq (PacketScale13.baseCount (bigN l) (U a).toNat (V a).toNat) (m a) (fun x => ‖W (bigN l) z ((c a:ℤ)*k) x‖) τ b)^2) hR
  apply low_alias_ensemble B hK henough hKl hY (lagFiber R) c m _ _ _ hs hz hτ
  · rintro a _ ⟨k,hk⟩; exact hslot (a,k) (mem_lagFiber.mp hk)
  · rintro a _ ⟨k,hk⟩; exact htrim (a,k) (mem_lagFiber.mp hk)
  · intro a _ k hk; exact hlag (a,k) (mem_lagFiber.mp hk)

end
end E773.Alias13
