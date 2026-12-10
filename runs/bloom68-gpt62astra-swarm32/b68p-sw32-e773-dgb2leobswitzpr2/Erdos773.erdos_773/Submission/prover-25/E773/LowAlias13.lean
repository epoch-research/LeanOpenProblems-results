import Submission.E773.WQuadrature13
import Submission.E773.AliasSplit13
import Submission.E773.PacketScale13
/-! # Fourth-moment estimate for the small entries of a physical ambiguity packet

The estimate keeps the outer angle, nonzero-lag, and integer-grid normalizations. It is
used for a bounded slot of the hybrid argument, not for an arbitrary `L²` input. -/
namespace E773.Alias13
open Finset MeasureTheory
noncomputable section

/-- High-order Haar integral, at one integer lag. -/
def pairTail (N m Q : ℕ) (z : RF) (h : ℤ) : ℝ :=
  ∑ v ∈ (torsionGrid m).filter (Q < addOrderOf ·), ∫ x : T, ‖W N z h x‖^2 * ‖W N z h (x+v)‖^2

lemma pairTail_nonneg (N m Q : ℕ) (z : RF) (h : ℤ) : 0 ≤ pairTail N m Q z h :=
  sum_nonneg fun _ _ => integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)

/-- The quantity on the left of physical transposition (5). -/
def strideTail (N c m Q : ℕ) (z : RF) : ℝ := (c:ℝ) *
  ∑ h ∈ (box (2*N)).filter (fun h : ℤ => (c:ℤ) ∣ h), pairTail N m Q z h

lemma strideTail_nonneg (N c m Q : ℕ) (z : RF) : 0 ≤ strideTail N c m Q z :=
  mul_nonneg (Nat.cast_nonneg c) (sum_nonneg fun h _ => pairTail_nonneg N m Q z h)

lemma derivative_l2sq_le_one {N : ℕ} (hN : 0<N) {z : RF} (hs : supp (pos N) z)
    (hb : ∀ n, |z n| ≤ 1) (h : ℤ) : l2sq N (fun n => z (n+h) * z n) ≤ 1 := by
  unfold l2sq mean
  apply (div_le_iff₀ (by exact_mod_cast hN : 0<(N:ℝ))).mpr
  rw [one_mul]
  have hsub : pos N ⊆ box N := fun n hn => by simp [box,pos] at hn ⊢; omega
  rw [← sum_subset hsub (fun n _ hnp => show (z (n+h)*z n)^2=0 by simp [hs n hnp])]
  calc
    ∑ n ∈ pos N, (z (n+h)*z n)^2 ≤ ∑ _ ∈ pos N, (1:ℝ) := by
      apply sum_le_sum
      intro n _
      have hp : |z (n+h)*z n| ≤ 1 := by simpa [abs_mul] using mul_le_mul (hb (n+h)) (hb n) (abs_nonneg _) zero_le_one
      nlinarith [abs_nonneg (z (n+h)*z n), sq_abs (z (n+h)*z n), mul_self_le_mul_self (abs_nonneg _) hp]
    _ = _ := by simp [pos,Int.card_Icc]

lemma sum_lowSq_sq_le {N P m : ℕ} (hP : 0<P) (hm : 0 < m) (hL : 4*N<P*m)
    (z : RF) (h : ℤ) {τ : ℝ} (hτ : 0≤τ) (Q : ℕ) :
    (∑ b ∈ range P, (lowSq P m (fun x => ‖W N z h x‖) τ b)^2) ≤
    (Q+1:ℝ)^2 * τ^2 * (((P*m:ℕ):ℝ)/(N:ℝ)*l2sq N (fun n => z (n+h)*z n)) +
    (P*m:ℕ)*pairTail N m Q z h := by
  have hsplit := alias_low_high hP hm (fun x => ‖W N z h x‖) (fun _ => norm_nonneg _) hτ Q
  simp_rw [quadW_pair hL z h] at hsplit
  rw [sum_grid_W_sq (by omega) z h,← mul_sum] at hsplit
  exact hsplit

lemma sum_pairTail_shift_le {N d c m Q : ℕ} {z : RF} {S : Finset ℤ} (hc : 0<c)
    (hcd : c≤d) (hS : ∀ k∈S, |(d:ℤ)*k| ≤ (N:ℤ)) :
    (∑ k ∈ S, pairTail N m Q z ((c:ℤ)*k)) ≤
      ∑ h ∈ (box (2*N)).filter (fun h : ℤ => (c:ℤ) ∣ h), pairTail N m Q z h := by
  let f := fun k : ℤ => (c:ℤ)*k
  have hs : S.image f ⊆ (box (2*N)).filter (fun h : ℤ => (c:ℤ) ∣ h) := by
    intro h hh
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hh
    refine mem_filter.mpr ⟨?_,dvd_mul_right _ _⟩
    have hx : |(c:ℤ)*k| ≤ (N:ℤ) := le_trans (by
      simp only [abs_mul,abs_of_nonneg (show 0 ≤ (c:ℤ) by positivity),abs_of_nonneg (show 0 ≤ (d:ℤ) by positivity)]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcd) (abs_nonneg k)) (hS k hk)
    obtain ⟨h₁,h₂⟩ := abs_le.mp hx
    simp only [box,mem_Icc,f,Nat.cast_mul,Nat.cast_two]
    omega
  rw [← sum_image (f := fun h=> pairTail N m Q z h) (g:=f)
    (mul_right_injective₀ (by exact_mod_cast hc.ne' : (c:ℤ)≠0)).injOn]
  exact sum_le_sum_of_subset_of_nonneg hs fun h _ _ => pairTail_nonneg N m Q z h

/-- A finite angle may choose its own lag set, periods and stride. No alias moments are needed
from the unbounded slot. The high-energy term is ready for Haar transposition. -/
lemma low_alias_angle {N d c m P K : ℕ} (hN : 0<N) (hc : 0<c) (hP : 0<P) (hm : 0 < m)
    (hcd : c≤d) (hdN : d≤N) (hdc : d≤K*c) (hL : 4*N<P*m) (hLK : P*m≤9*K*N)
    {S : Finset ℤ} (hS : ∀ k∈S, |(d:ℤ)*k| ≤ (N:ℤ))
    {z : RF} (hs : supp (pos N) z) (hb : ∀ n, |z n| ≤ 1) {τ : ℝ} (hτ : 0≤τ) (Q : ℕ) :
    (d:ℝ)/(N:ℝ) * (∑ k ∈ S, ∑ b∈range P, (lowSq P m (fun x=> ‖W N z ((c:ℤ)*k) x‖) τ b)^2) ≤
    27*K*(Q+1:ℝ)^2*τ^2 + 9*(K:ℝ)^2*strideTail N c m Q z := by
  have hNp : 0<(N:ℝ) := by exact_mod_cast hN
  have hd : 0<d := hc.trans_le hcd
  have hmass : (d:ℝ)/N*S.card ≤ 3 := by
    have h := PacketScale13.lag_weight_le (d:ℤ) (by exact_mod_cast hd) (by exact_mod_cast hdN) S hS
    rw [Int.cast_natCast] at h
    rw [div_mul_eq_mul_div,div_le_iff₀ hNp]; exact h
  have hfrac : (↑(P*m):ℝ)/N ≤ 9*(K:ℝ) := (div_le_iff₀ hNp).2 (by exact_mod_cast hLK)
  have hprod : (d:ℝ)/N*(↑(P*m):ℝ) ≤ 9*(K:ℝ)^2*c := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hNp]
    calc
      _ ≤ (K*(c:ℝ))*(9*K*N) := by
        apply mul_le_mul (by exact_mod_cast hdc) (by exact_mod_cast hLK) (by positivity) (by positivity)
      _ = _ := by ring
  let G := fun k : ℤ => pairTail N m Q z ((c:ℤ)*k)
  let Y : ℝ := (Q+1:ℝ)^2*τ^2
  have hmain (k : ℤ) : Y*(((P*m:ℕ):ℝ)/(N:ℝ)*l2sq N (fun n => z (n+(c:ℤ)*k)*z n)) ≤ Y*(9*K) := by
    apply mul_le_mul_of_nonneg_left _ (by dsimp [Y]; positivity)
    simpa only [mul_one] using mul_le_mul hfrac (derivative_l2sq_le_one hN hs hb ((c:ℤ)*k)) (by dsimp [l2sq,mean]; positivity) (by positivity)
  have hpt (k : ℤ) : ∑ b ∈ range P, (lowSq P m (fun x => ‖W N z ((c:ℤ)*k) x‖) τ b)^2 ≤ Y*(9*K) + (P*m:ℕ)*G k :=
    (sum_lowSq_sq_le hP hm hL z _ hτ Q).trans (add_le_add_left (hmain k) _)
  have hR := mul_le_mul_of_nonneg_left (sum_le_sum (fun k (_ : k∈S) => hpt k)) (by positivity : 0≤(d:ℝ)/N)
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at hR
  apply hR.trans
  rw [mul_add]
  apply add_le_add
  · calc
      _ = ((d:ℝ)/N*S.card) * (Y*(9*K)) := by ring
      _ ≤ 3*(Y*(9*K)) := mul_le_mul_of_nonneg_right hmass (by dsimp [Y]; positivity)
      _ = _ := by dsimp [Y]; ring
  · have hs' := sum_pairTail_shift_le (z:=z) (Q:=Q) (m:=m) hc hcd hS
    calc
      _ = ((d:ℝ)/N*((P*m:ℕ):ℝ))*(∑ k∈S, G k) := by rw [← mul_sum]; ring
      _ ≤ _ := mul_le_mul hprod hs' (sum_nonneg (fun k _=>pairTail_nonneg _ _ _ _ _)) (by positivity)
      _ = _ := by unfold strideTail; ring

end
end E773.Alias13
