import Submission.Heavy
import Submission.Height

/-! A polynomial bound by covering the set by heavy classes. -/

open Finset
namespace E126Core
noncomputable section

private theorem sum_K_nonpos (S : Finset ℕ) (x y : ℕ) (hne : x ≠ y)
    (h : (x+y).primeFactors ⊆ S) : ∑ p ∈ S, K p x y * Real.log p ≤ 0 := by
  simp only [K, sub_mul, sum_sub_distrib, sum_factor_log_eq S _ h, sub_nonpos]
  have hle : Nat.dist x y ≤ x + y := by unfold Nat.dist; omega
  refine (sum_factor_log_le ..).trans (Real.log_le_log ?_ (by exact_mod_cast hle))
  have hd : Nat.dist x y ≠ 0 := hne ∘ Nat.eq_of_dist_eq_zero
  positivity

/-- A single center-prime class contains at most `6 * #S^2` elements. -/
theorem heavy_class_bound (B S : Finset ℕ) (c p : ℕ) (H : ℝ) (hc : c ≠ 0) (hpS : p ∈ S)
    (hH : 4 * Real.log 2 ≤ H) (hpos : ∀ x ∈ B, x ≠ 0)
    (hprime : ∀ q ∈ S, q.Prime)
    (hmax : ∀ x ∈ B, ∀ y ∈ B, hgt x y ≤ H)
    (hsum : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → (x+y).primeFactors ⊆ S)
    (hclass : ∀ x ∈ B, heavy H S.card p c x) : B.card ≤ 6 * S.card ^ 2 := by
  classical
  by_cases hzero : B.card = 0
  · simp [hzero]
  have hmpos : (0 : ℝ) < B.card := by exact_mod_cast Nat.pos_of_ne_zero hzero
  have hs : 0 < S.card := card_pos.mpr ⟨p,hpS⟩
  have hs' : (0:ℝ) < S.card := by exact_mod_cast hs
  have hs1 : (1:ℝ) ≤ S.card := by exact_mod_cast hs
  have hH' : 0 < H := by linarith [Real.log_pos (show (1:ℝ) < 2 by norm_num)]
  let T := H + Real.log 2
  let t := H / (4 * (S.card:ℝ))
  let W (q : ℕ) : ℝ := ∑ ij ∈ B.offDiag, K q ij.1 ij.2 * Real.log q
  have hmT : 0 ≤ (B.card:ℝ) * T := by dsimp [T]; positivity
  have hsumW : ∑ q ∈ S, W q ≤ 0 := by
    dsimp [W]
    rw [sum_comm]
    apply sum_nonpos
    intro ⟨x,y⟩ hxy
    obtain ⟨hx,hy,hne⟩ := mem_offDiag.mp hxy
    exact sum_K_nonpos S x y hne (hsum x hx y hy hne)
  have hqW (q : ℕ) (hq : q ∈ S) : -((B.card:ℝ) * T) ≤ W q := by
    have hq' := hprime q hq
    have hcut := cutoff_mul_log_le H hH'.le q hq'
    have hge := energy_ge B q (cutoff H q) hq' hpos (fun x hx y hy hne =>
      valuation_cutoff H q x y hq' (hpos _ hx) (hpos _ hy) hne (hmax _ hx _ hy))
    calc
      -((B.card:ℝ) * T) ≤ -(B.card:ℝ) * (cutoff H q) * Real.log q := by
        nlinarith only [mul_le_mul_of_nonneg_left hcut hmpos.le, show T = _ from rfl]
      _ ≤ (∑ ij ∈ B.offDiag, K q ij.1 ij.2) * Real.log q :=
        mul_le_mul_of_nonneg_right hge (Real.log_natCast_nonneg _)
      _ = W q := sum_mul ..
  have hrem : -((B.card:ℝ) * T) * S.card ≤ ∑ q ∈ S.erase p, W q := calc
    -((B.card:ℝ) * T) * S.card ≤ -((B.card:ℝ) * T) * (S.erase p).card :=
      mul_le_mul_of_nonpos_left (by exact_mod_cast card_erase_le) (by linarith only [hmT])
    _ = ∑ _q ∈ S.erase p, -((B.card:ℝ) * T) := by simp [mul_comm]
    _ ≤ _ := sum_le_sum fun q hq => hqW q (mem_erase.mp hq).2
  have hupper : W p ≤ (B.card:ℝ) * T * S.card := by
    linarith only [hrem, hsumW, sum_erase_add S W hpS]
  have hpair : (B.offDiag.card:ℝ) * t ≤ W p := by
    calc
      (B.offDiag.card:ℝ) * t = ∑ _ ∈ B.offDiag, t := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro ⟨a,b⟩ hab
        obtain ⟨ha,hb,hnab⟩ := mem_offDiag.mp hab
        exact heavy_co_class S p c a b H hH' hs (hprime p hpS) hc (hpos a ha) (hpos b hb) hnab (hclass a ha) (hclass b hb)
  have hev := hpair.trans hupper
  have hmm : B.card ≤ B.card * B.card := Nat.le_mul_self _
  rw [offDiag_card, Nat.cast_sub hmm, Nat.cast_mul] at hev
  have hev' : (B.card:ℝ)*(((B.card:ℝ)-1)*t) ≤ (B.card:ℝ)*(T*S.card) := by nlinarith only [hev]
  have hred := le_of_mul_le_mul_left hev' hmpos
  change ((B.card:ℝ)-1)*(H/(4*(S.card:ℝ))) ≤ T*S.card at hred
  rw [← mul_div_assoc] at hred
  have hmain := (div_le_iff₀ (show 0 < 4*(S.card:ℝ) by positivity)).mp hred
  have hdiff : ((B.card:ℝ)-1)*H ≤ (5*(S.card:ℝ)^2)*H := calc
    _ ≤ (T*S.card)*(4*S.card) := hmain
    _ = (4 * (H+Real.log 2)) * (S.card:ℝ)^2 := by dsimp [T]; ring
    _ ≤ (5*H) * (S.card:ℝ)^2 := mul_le_mul_of_nonneg_right (by linarith only [hH]) (sq_nonneg _)
    _ = _ := by ring
  have hh := le_of_mul_le_mul_right hdiff hH'
  have hss : (1:ℝ) ≤ (S.card:ℝ)^2 := one_le_pow₀ hs1
  have hh' : (B.card:ℝ) ≤ 6*(S.card:ℝ)^2 := by linarith only [hh,hss]
  exact_mod_cast hh'

/-- A covering by two centers and the prime in each heavy congruence class. -/
theorem card_cubic (A S : Finset ℕ) (hpos : ∀ x ∈ A, x ≠ 0) (hbig : 300 ≤ A.card)
    (hprime : ∀ p ∈ S, p.Prime) (hsum : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → (x+y).primeFactors ⊆ S) :
    A.card ≤ 12 * S.card ^ 3 := by
  classical
  obtain ⟨H, hH, hmax, c,hc,d,hd, hfar⟩ := height_setup A hpos hbig
  have hH' : 0 < H := by linarith [Real.log_pos (show (1:ℝ) < 2 by norm_num)]
  let B (z p : ℕ) := A.filter (heavy H S.card p z)
  have hclass (z : ℕ) (hz : z ∈ A) (p : ℕ) (hpS : p ∈ S) : (B z p).card ≤ 6 * S.card ^ 2 := by
    apply heavy_class_bound (B z p) S z p H (hpos z hz) hpS hH _ hprime
    · exact fun x hx y hy => hmax x (mem_filter.mp hx).1 y (mem_filter.mp hy).1
    · exact fun x hx y hy hne => hsum x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 hne
    · exact fun _ hx => (mem_filter.mp hx).2
    · exact fun x hx => hpos x (mem_filter.mp hx).1
  have hrow (z : ℕ) (hz : z ∈ A) : (S.biUnion (B z)).card ≤ S.card * (6*S.card^2) :=
    card_biUnion_le_card_mul S (B z) _ (hclass z hz)
  have hinc (x z : ℕ) (hx : x ∈ A) (hz : z ∈ A) (h : H/2 ≤ hgt z x) : x ∈ S.biUnion (B z) := by
    have hne : z ≠ x := by rintro rfl; rw [hgt_self] at h; linarith only [hH',h]
    obtain ⟨p,hp,hp'⟩ := heavy_exists S z x H hH (hpos z hz) (hpos x hx) (hsum z hz x hx hne)
      (h.trans (hgt_le_log_sum z x (hpos z hz) (hpos x hx)))
    exact mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨hx,hp'⟩⟩
  have hsub : A ⊆ S.biUnion (B c) ∪ S.biUnion (B d) := fun x hx => by
    rcases hfar x hx with h | h
    · exact mem_union_left _ (hinc x c hx hc h)
    · exact mem_union_right _ (hinc x d hx hd h)
  calc
    A.card ≤ _ := card_le_card hsub
    _ ≤ _ := card_union_le ..
    _ ≤ S.card * (6*S.card^2) + S.card * (6*S.card^2) := add_le_add (hrow c hc) (hrow d hd)
    _ = _ := by ring

end
end E126Core
