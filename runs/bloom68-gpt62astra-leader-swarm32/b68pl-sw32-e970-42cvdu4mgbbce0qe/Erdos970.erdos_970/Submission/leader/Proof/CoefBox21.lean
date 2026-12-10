import Submission.Proof.TrueRow21

/-! # Compact coefficient envelope by division of actual Selberg multiples -/

set_option autoImplicit true
set_option relaxedAutoImplicit true


set_option maxHeartbeats 1100000
noncomputable section
open Finset
open scoped BigOperators Classical
namespace Erdos970.Box21

/-- Unnormalized coefficient envelope: weights may carry either sign. -/
def star (D : Finset ℕ) (d : ℕ) : ℝ := d*∑ v∈D.filter (fun v => d∣v), (v.totient:ℝ)⁻¹

lemma pf_le {n : ℕ} (hn : 0<n) : (n.primeFactors.card:ℝ) * Real.log 2 ≤ Real.log (n:ℝ) := by
  have h₀ : 2^n.primeFactors.card ≤ n := (Finset.pow_card_le_prod _ id _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)).trans (Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd _))
  have h := Real.log_le_log (by positivity : 0<(2:ℝ)^n.primeFactors.card) (by exact_mod_cast h₀ : (2:ℝ)^_ ≤ (n:ℝ))
  rwa [Real.log_pow] at h

lemma linear_prod {ι} (L : Finset ι) (f : ι→ℝ) (hf : ∀ i∈L, 0≤f i ∧ f i≤1) :
    1-(∑ i∈L,f i) ≤ ∏ i∈L,(1-f i) := by
  induction L using Finset.induction_on with
  | empty => simp
  | insert a L ha ih =>
    have har := hf a (mem_insert_self ..); have hs := fun i (hh : i∈L) => hf i (mem_insert_of_mem hh)
    rw [prod_insert ha,sum_insert ha]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ih hs) (by linarith : 0≤1-f a))
    nlinarith [mul_nonneg har.1 (sum_nonneg (fun i h => (hs i h).1))]

lemma rough_totient {W n : ℕ} (hn : 0<n) (hW : 0<W) (hrough : avoids W.primesLE n) (hsize : 4*Real.log n ≤ W) :
    (n:ℝ) ≤ 2*n.totient := by
  have hh : (n.primeFactors.card:ℝ) ≤ (W:ℝ)/2 := by
    have hc : 0≤(n.primeFactors.card:ℝ) := Nat.cast_nonneg _
    nlinarith [pf_le hn, mul_nonneg hc (show 0≤Real.log 2-1/2 by linarith [Real.log_two_gt_d9])]
  have hW' : 0<(W:ℝ) := by exact_mod_cast hW
  have hrough' (p) (h : p∈n.primeFactors) : W<p := by
    refine lt_of_not_ge (fun hp => ?_)
    exact hrough p (Nat.mem_primesLE.mpr ⟨hp,Nat.prime_of_mem_primeFactors h⟩) (Nat.dvd_of_mem_primeFactors h)
  have hs : ∑ p∈n.primeFactors,(p:ℝ)⁻¹ ≤ 1/2 := calc
    _ ≤ ∑ _ ∈ n.primeFactors, (W:ℝ)⁻¹ := sum_le_sum (fun p hp => inv_anti₀ hW' (by exact_mod_cast (hrough' _ hp).le))
    _ ≤ _ := by simp only [sum_const,nsmul_eq_mul,←div_eq_mul_inv]; apply (div_le_iff₀ hW').mpr; linarith
  have hlow := linear_prod n.primeFactors (fun p => (p:ℝ)⁻¹) (fun p hp => ⟨by positivity,
    inv_le_one_of_one_le₀ (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le)⟩)
  have hcast := congrArg (fun y:ℚ => (y:ℝ)) (Nat.totient_eq_mul_prod_factors n)
  push_cast at hcast
  calc
    _ = (n:ℝ)*(2*(1/2)) := by ring
    _ ≤ (n:ℝ)*(2*∏ p∈n.primeFactors, (1-(p:ℝ)⁻¹)) := by gcongr; linarith
    _ = _ := by rw [hcast]; ring

lemma cofactor_le {d v R T w : ℕ} (hd : 0<d) (hR : v≤ R) (hr : R ≤ w^T*d) : v/d ≤ w^T :=
  (Nat.div_le_div_right (hR.trans hr)).trans_eq (Nat.mul_div_cancel _ hd)

/-- The cost of a coefficient just below the square-root boundary is
uniform in the complete sets of sieving primes and all masks; only the
fixed depth `T` matters. -/
theorem star_le (T : ℕ) {w W : ℕ} (hw : 2≤w) (hW : w≤W) {d R : ℕ} (hd : 0<d)
    (hR : 4*Real.log R ≤ W) (hr : R ≤ w^T*d) (D : Finset ℕ)
    (hD : ∀ v∈D, 0<v ∧ v≤R ∧ avoids W.primesLE v) : star D d ≤ 2*ledger T := by
  let E := D.filter fun v => d∣v
  have hs : (E.image (·/d)) ⊆ gcds (depth w T) (avoids W.primesLE) := by
    intro n hn; obtain ⟨v,hv,rfl⟩ := mem_image.mp hn; obtain ⟨hV,hdv⟩ := mem_filter.mp hv
    obtain ⟨hv,hrv,hav⟩ := hD _ hV
    have h₁ := Nat.one_le_div_iff hd |>.2 (Nat.le_of_dvd hv hdv)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨h₁,(cofactor_le hd hrv hr).trans (depth_bounds (by omega) _).1⟩,
      avoids_hered _ _ hav _ (Nat.div_dvd_of_dvd hdv)⟩
  have inj : Set.InjOn (·/d) ↑E := by
    intro x hx y hy he; change x/d = y/d at he
    rw [←Nat.div_mul_cancel (mem_filter.mp hx).2,←Nat.div_mul_cancel (mem_filter.mp hy).2,he]
  have hcore : w.primesLE ⊆ W.primesLE := fun p hp => Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primesLE hp).trans hW, Nat.prime_of_mem_primesLE hp⟩
  have hg := (fixed_budgets hw 1 T (by decide) W.primesLE hcore).1
  calc
    _ = ∑ v∈E, (d:ℝ)/(v.totient:ℝ) := by unfold star; rw [mul_sum]; exact sum_congr rfl (fun _ _ => (div_eq_mul_inv ..).symm)
    _ ≤ ∑ v∈E, 2*(1/((v/d:ℕ):ℝ)) := by
      apply sum_le_sum; intro v hv; obtain ⟨hV,hdv⟩ := mem_filter.mp hv
      obtain ⟨hv',hrv,hav⟩ := hD _ hV
      have hφ : 0<(v.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hv'
      have hq : 0<v/d := (Nat.one_le_div_iff hd).2 (Nat.le_of_dvd hv' hdv)
      have hz : (d:ℝ)*(↑(v/d):ℝ) = v := by exact_mod_cast (mul_comm ..).trans (Nat.div_mul_cancel hdv)
      have hv'' : 4*Real.log v ≤ W := (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by exact_mod_cast hrv)) (by norm_num : (0:ℝ)≤4)).trans hR
      have H := rough_totient hv' (by omega) hav hv''
      rw [←mul_div_assoc,mul_one]; apply (div_le_div_iff₀ hφ (by exact_mod_cast hq)).mpr; linarith
    _ = 2*harm (E.image (·/d)) := by unfold harm; rw [sum_image inj,mul_sum]
    _ ≤ _ := by apply mul_le_mul_of_nonneg_left _ (by norm_num); exact (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans hg

end Erdos970.Box21
