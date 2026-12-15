import Submission.AvDenom
import Submission.AvEuler
import Submission.AvMix
import Submission.AvTrunc

/-!
# Two averaged moments of the multidimensional sieve

The common (unconditioned) moment involves a product of `k` quadratic
loads. At a prime site the quadratic load is replaced by the *square* of a
linear load. The logarithmic cost of truncation is controlled in the very
same average, before comparing these two quantities.
-/

open Finset Real Filter
noncomputable section
namespace Erdos5.Av

variable {k l w z R : ℕ} {W : ℕ → ℕ} {X T : ℕ} {x : Chart k}

def combine (f : Levels k l → Levels k l → ℝ) := ∑ r, ∑ s, price r * price s * f r s

def tax (k l : ℕ) := combine (fun (_ _ : Levels k l) => 1)

def model (w z k l : ℕ) := (lin w z l)^2 * (quad w z l)^(k-1)

def spanPower (k l : ℕ) := 100000*k*l

theorem price_nn (r : Levels k l) : 0 ≤ price r :=
  prod_nonneg fun i _ => by unfold coin; positivity

theorem combine_mono {f g : Levels k l → Levels k l → ℝ} (h : ∀ r s, f r s ≤ g r s) :
    combine f ≤ combine g :=
  sum_le_sum fun r _ => sum_le_sum fun s _ =>
    mul_le_mul_of_nonneg_left (h r s) (mul_nonneg (price_nn r) (price_nn s))

theorem tax_nn (k l : ℕ) : 0 ≤ tax k l :=
  sum_nonneg fun r _ => sum_nonneg fun s _ => mul_nonneg
    (mul_nonneg (price_nn r) (price_nn s)) zero_le_one

theorem combine_add (f g : Levels k l → Levels k l → ℝ) :
    combine (fun r s => f r s + g r s) = combine f + combine g := by
  simp only [combine, mul_add, sum_add_distrib]

theorem combine_smul (c : ℝ) (f : Levels k l → Levels k l → ℝ) :
    combine (fun r s => c * f r s) = c * combine f := by
  simp only [combine, mul_sum, mul_left_comm c]

theorem combine_const (c : ℝ) : combine (fun (_ _ : Levels k l) => c) = c * tax k l := by
  simpa only [mul_one, tax] using combine_smul c (fun (_ _ : Levels k l) => 1)

theorem combine_sum {ι : Type*} (I : Finset ι) (f : ι → Levels k l → Levels k l → ℝ) :
    (∑ i ∈ I, combine (f i)) = combine (fun r s => ∑ i ∈ I, f i r s) := by
  simp only [combine, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun r _ => sum_comm

theorem total_sq (x : Chart k) (P : Finset ℕ) (z R l n t : ℕ) :
    (total x P z R l n t)^2 = combine fun r s : Levels k l =>
      scale x P z R r n t * scale x P z R s n t := by
  rw [total, sq, sum_mul_sum, combine]
  refine sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
  ring

theorem worth_sq (x : Chart k) (P : Finset ℕ) (w X z R l t : ℕ) :
    worth w X (fun n => (total x P z R l n t)^2) = combine fun r s : Levels k l =>
      worth w X (fun n => scale x P z R r n t * scale x P z R s n t) := by
  unfold worth
  simp_rw [total_sq]
  exact combine_sum _ (fun n r s => scale x P z R r n t * scale x P z R s n t)

theorem gain_sq (x : Chart k) (P : Finset ℕ) (V X z : ℕ) (W : ℕ → ℕ) (R T l : ℕ) (j : Fin k) :
    gainSum V X W T j (fun n t => (total x P z R l n t)^2) = combine fun r s : Levels k l =>
      gainSum V X W T j (fun n t => scale x P z R r n t * scale x P z R s n t) := by
  unfold gainSum
  simp_rw [total_sq, div_eq_inv_mul]
  let f := fun m t r s => scale x P z R (r : Levels k l) (m-W j.val*t) t *
    scale x P z R (s : Levels k l) (m-W j.val*t) t
  change (∑ m ∈ (Ioc V X).filter Nat.Prime, log (m:ℝ) * ((T:ℝ)⁻¹ * (∑ t ∈ Icc 1 T, combine (f m t)))) = _
  simp_rw [combine_sum _ (f _), ← combine_smul]
  exact combine_sum _ (fun (m : ℕ) r s => log m * ((T:ℝ)⁻¹ * (∑ t ∈ Icc 1 T, f m t r s)))

/-- All local Euler product comparisons needed at this cutoff. -/
structure SiteScale (w z k l : ℕ) : Prop where
  good : ∀ r s : Levels k l,
    ((∏ p ∈ zone w z l, (1 + active z r s p * (1 + 4*k/(p:ℝ)) / p)) ≤
      2 * ∏ i, common w z r s i) ∧
    ∀ j : Fin k, ∀ R : ℕ, 1 < R →
      extra w z r s j * (3/4 - (2*log z / log R) * work r s j) ≤
        (∏ p ∈ zone w z l, (1 + gain z r s j p / p)) *
          (1 - ∑ p ∈ zone w z l, (1/(p:ℝ) + log p / log R) * (gain z r s j p / p))
  size : 2 ≤ w
  width : k < w
  base : w ≤ z
  len : 1 ≤ l
  power : 2^l ≤ k

namespace SiteScale
variable (H : SiteScale w z k l)

include H

theorem zone_primes : ∀ p ∈ zone w z l, p.Prime ∧ w < p ∧ k < p := by
  intro p hp
  obtain ⟨ha,hb⟩ := mem_sdiff.mp hp
  obtain ⟨h, _⟩ := Sift.mem_small.mp ha
  have hwp : w < p := lt_of_not_ge fun he => hb (Sift.mem_small.mpr ⟨h,he⟩)
  exact ⟨h,hwp,H.width.trans hwp⟩

theorem pset : Primes (zone w z l) := fun p hp => (H.zone_primes p hp).1

theorem worth_total (hx : ∀ p ∈ zone w z l, Marks p k W (x p))
    (hr : 2 ≤ R) (X t : ℕ) :
    worth w X (fun n => (total x (zone w z l) z R l n t)^2) ≤
      2 * X * Sift.den w * (quad w z l)^k + ((primorial w:ℝ) * (R:ℝ)^10) * tax k l := by
  have hp := (Sift.den_pos w).le
  rw [worth_sq]
  let f := fun r s : Levels k l => 2 * X * Sift.den w * ∏ i, common w z r s i
  let c := (primorial w:ℝ) * (R:ℝ)^10
  refine (combine_mono (g := fun r s => f r s + c) (fun r s => ?_)).trans_eq ?_
  · refine (denom H.zone_primes hx hr z t r s).trans ?_
    refine add_le_add ?_ le_rfl
    unfold f
    exact (mul_le_mul_of_nonneg_left (H.good r s).1 (by positivity : 0 ≤ X * Sift.den w)).trans_eq
      (by ring)
  · rw [combine_add, combine_const]
    unfold f
    rw [combine_smul]
    simp only [combine, mix_common, c]

private theorem fixed_mass (hx : ∀ p ∈ zone w z l, Marks p k W (x p)) (ht : 0 < T)
    (hr : 1 < R) (r s : Levels k l) (j : Fin k) :
    extra w z r s j * (3/4 - (2*log z / log R) * work r s j) ≤
      mass x (zone w z l) z W R T r s j := by
  have h (p) (hp : p ∈ zone w z l) := cond_bounds (H.pset p hp) (hx p hp) z r s j
  refine ((H.good r s).2 j R hr).trans ?_
  refine (trunc H.pset ht hr (lowM z r s j) (fun p hp a b => ((h p hp).2.1 a b).1)
    (fun _ _ => rfl) (fun p => gain z r s j p / p) (fun p hp => (h p hp).2.2.1)).trans ?_
  refine sum_le_sum fun a _ => sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact prod_le_prod (fun p hp => ((h p hp).2.1 _ _).1) (fun p hp => ((h p hp).2.1 _ _).2)

theorem mass_total (hx : ∀ p ∈ zone w z l, Marks p k W (x p)) (ht : 0 < T)
    (hr : 1 < R) (he : R = z^(spanPower k l)) (j : Fin k) :
    model w z k l / 2 ≤ combine (fun r s : Levels k l => mass x (zone w z l) z W R T r s j) := by
  have ha : 0 < log z := log_pos (Nat.one_lt_cast.mpr (H.size.trans H.base))
  have hR := log_pos (Nat.one_lt_cast.mpr hr)
  have hk : 0 < k := (Nat.two_pow_pos l).trans_le H.power
  have hl := H.len
  have hmodel : 0 ≤ model w z k l := by
    have hq : 0 ≤ quad w z l := le_trans (by have := Sift.den_pos w; positivity)
      (level_bounds H.size H.base hl).2.1
    unfold model; positivity
  have hm := mix_work H.size H.base H.len H.power j
  let a := 2*log z / log R
  have hcost : a * (1002*k*l) ≤ 1/4 := by
    rw [show a = _ from rfl, div_mul_eq_mul_div, div_le_div_iff₀ hR (by norm_num)]
    rw [he, Nat.cast_pow, log_pow, spanPower]
    push_cast
    have hp : 0 ≤ log z * k * l := by positivity
    linarith only [hp]
  let U := fun r s : Levels k l => extra w z r s j
  let D := fun r s : Levels k l => extra w z r s j * work r s j
  have hu : combine U = model w z k l := mix_extra w z l j
  have hd : combine D ≤ 1002*k*l * model w z k l := by
    simpa only [combine, D, model, mul_assoc] using hm
  refine le_trans ?_ (combine_mono (fun r s => H.fixed_mass hx ht hr r s j))
  have eq (r s : Levels k l) : extra w z r s j * (3/4 - (2*log z / log R) * work r s j) =
      3/4 * U r s + (-a) * D r s := by unfold U D a; ring
  simp_rw [eq]
  rw [combine_add, combine_smul, combine_smul, hu]
  linarith only [mul_le_mul_of_nonneg_left hd (by unfold a; positivity : 0 ≤ a),
    mul_le_mul_of_nonneg_right hcost hmodel]

end SiteScale
end Erdos5.Av
