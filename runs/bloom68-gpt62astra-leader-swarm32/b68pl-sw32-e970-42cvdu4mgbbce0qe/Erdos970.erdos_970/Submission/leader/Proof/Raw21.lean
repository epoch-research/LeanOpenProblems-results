import Submission.Proof.CoefBox21

/-! # Compact signed raw overlap in macroscopic natural dyads

The only analytic inputs are the ordinary dyadic interval upper sieve
and the weak Mertens lower bound. There are no per-coefficient, per-pair
weight, or cofactor discrepancy hypotheses. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true


set_option maxHeartbeats 1200000
noncomputable section
open Finset Filter
open scoped BigOperators Classical
namespace Erdos970.Box21

/-- Recover the compact range of divisor-star multiples on each original
arm. This does not involve the arbitrary partition indexing. -/
lemma arm_window {X T w R d e : ℕ} (hd : 0<d) (hd' : d≤R) (he : 0<e) (he' : e≤R) (hR : R^2 ≤ X)
    (hc : (X:ℝ)/(d.lcm e:ℝ) ≤ (w:ℝ)^T) : R ≤ w^T*d ∧ R ≤ w^T*e := by
  have h := (div_le_iff₀ (by exact_mod_cast Nat.lcm_pos hd he)).mp hc
  have hn : X ≤ w^T*(d.lcm e) := by exact_mod_cast h
  have hub := (pow_two R ▸ hR).trans (hn.trans (Nat.mul_le_mul_left _ (Nat.le_of_dvd (Nat.mul_pos hd he) (Nat.lcm_dvd_mul ..))))
  have hRpos := hd.trans_le hd'
  constructor <;> apply Nat.le_of_mul_le_mul_right _ hRpos
  · exact hub.trans ((le_of_eq (mul_assoc ..).symm).trans (Nat.mul_le_mul_left _ he'))
  · exact hub.trans (calc w^T*(d*e) = w^T*e*d := by ring
                        _ ≤ _ := Nat.mul_le_mul_left _ hd')

/-- Domination from the usual signed sum over original multiples; valid
without any squarefreeness or heredity of `D`. -/
lemma signed_star (D : Finset ℕ) (d : ℕ) (ε : ℕ→ℝ) (hε : ∀ v∈D, |ε v| ≤ 1) :
    |∑ v∈D.filter (fun v => d∣v), ε v * ((d:ℝ)/(v.totient:ℝ))| ≤ star D d := by
  unfold star; rw [mul_sum]
  apply (abs_sum_le_sum_abs ..).trans; apply sum_le_sum; intro v hv
  rw [abs_mul,abs_of_nonneg (show 0 ≤ (d:ℝ)/(v.totient:ℝ) by positivity),div_eq_mul_inv]
  exact mul_le_of_le_one_left (by positivity) (hε v (mem_filter.mp hv).1)

lemma Dense.thin_to {B R J P α β t} (H : Dense B R J P α t) (hβα : β≤α) : Dense B R J P β t :=
  {H with density := (show β*(arm P t.2.1).card*(arm P t.2.2).card ≤ _ by gcongr).trans_lt H.density}

lemma Dense.pop_pos {B R J P α t} (H : Dense B R J P α t) (hα : 0≤α) :
    0<(arm P t.2.1).card*(arm P t.2.2).card := by
  have hx : 0 < ((edges B t).card : ℝ) := (by positivity : 0≤α*(arm P t.2.1).card*(arm P t.2.2).card).trans_lt H.density
  have hc := card_le_card H.natural
  rw [card_product] at hc
  exact (Nat.cast_pos.mp hx).trans_le hc

/-- Anomalous raw products with a pointwise dominating upper bound on
the *coefficients' formula*, not their compact magnitudes. -/
theorem raw_receipt {K : ℝ} (hK : 0≤K) (hcaps : DyadicCap K) (hvol : LowerVolume) (T s : ℕ) (hs : 0<s)
    (η : ℝ) (hη : 0<η) : ∃ α> (0:ℝ), α ≤ 1 ∧ ∀ᶠ w:ℕ in atTop, ∀ (W Y R : ℕ) (A : ℤ) (D : Finset ℕ)
    (B : Finset Pair) (a b : ℕ→ℝ), w≤W → R^2≤Y → 0<R → 4*Real.log R ≤ W →
    (∀d∈D, 0<d ∧ d≤R ∧ avoids W.primesLE d) → B ⊆ D ×ˢ D →
    (∀x∈B, (w:ℝ)^(1/(s:ℝ)) ≤ (Y:ℝ)/(x.1.lcm x.2:ℝ) ∧ (Y:ℝ)/(x.1.lcm x.2:ℝ) ≤ (w:ℝ)^T) →
    (∀d∈D, |a d| ≤ star D d ∧ |b d| ≤ star D d) →
    η*(Y*vol w) ≤ (∑ x∈B, a x.1*b x.2 *delta A Y W (x.1.lcm x.2)) →
    ∃ t, Dense B R (depth w T) (avoids W.primesLE) α t := by
  obtain ⟨C,hC,hb⟩ := true_amplitude hK hcaps hvol s hs
  obtain ⟨α,hα,H⟩ := selberg_box T η (2*ledger T) C hη hC.le
  obtain ⟨c,hc,hV⟩ := hvol
  refine ⟨min α 1,lt_min hα zero_lt_one,min_le_right ..,?_⟩
  filter_upwards [hb,hV,eventually_ge_atTop 2] with w hw hV hw2 W Y R A D B a b hW hY hR hsize hD hB hn hab hraw
  have HV : 0<vol w := pos_of_mul_pos_right (hc.trans_le hV) (Real.log_natCast_nonneg _)
  have hY0 : 0<(Y:ℝ) := by exact_mod_cast lt_of_lt_of_le (by positivity) hY
  have hcore : w.primesLE⊆W.primesLE := fun p hp => Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primesLE hp).trans hW,Nat.prime_of_mem_primesLE hp⟩
  let memD (x) (hx : x∈B) := mem_product.mp (hB hx)
  have hwin x (hx : x∈B) := arm_window (hD _ (memD x hx).1).1 (hD _ (memD x hx).1).2.1 (hD _ (memD x hx).2).1 (hD _ (memD x hx).2).2.1 hY (hn _ hx).2
  obtain ⟨t,ht⟩ := H w R W.primesLE B a b (delta A Y W) (Y:ℝ) (Y*vol w) hw2 hR hcore (by exact_mod_cast hY)
    (mul_pos hY0 HV) (fun x hx => hD _ (memD x hx).1) (fun x hx => hD _ (memD x hx).2) (fun x hx => (hn _ hx).2)
    (fun x hx => ⟨(hab _ (memD x hx).1).1.trans (star_le T hw2 hW (hD _ (memD x hx).1).1 hsize (hwin _ hx).1 D hD),
      (hab _ (memD x hx).2).2.trans (star_le T hw2 hW (hD _ (memD x hx).2).1 hsize (hwin _ hx).2 D hD)⟩)
    (fun x hx => hw W hW Y _ A (Nat.lcm_pos (hD _ (memD x hx).1).1 (hD _ (memD x hx).2).1)
      (avoids_lcm (fun _ => Nat.prime_of_mem_primesLE) (hD _ (memD x hx).1).2.2 (hD _ (memD x hx).2).2.2) (hn _ hx).1) hraw
  exact ⟨t,ht.thin_to (min_le_left ..)⟩

end Erdos970.Box21
