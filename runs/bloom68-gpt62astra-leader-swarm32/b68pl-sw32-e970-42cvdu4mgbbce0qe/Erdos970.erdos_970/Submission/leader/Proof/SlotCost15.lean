import Submission.Proof.Label15
/-! Affordability at the exact signed row endpoint and the actual Selberg pair-log budget. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.SlotCost15
open Finset Filter Erdos970.HistLink15 Erdos970.Row15 Erdos970.PrimeBank15 Erdos970.ShelfGrid15
open scoped Classical
noncomputable section

/-- *Integer* lower bounds survive identifying the number of q-multiples exactly. No
extra 1 or class shift appears even for a row starting at a negative integer. -/
theorem size_ge (a:ℤ) {Y q z:ℕ} (hq:0<q) (h:z*q≤Y) : z ≤ size a Y q := by
  have h' : (a:ℚ)/q + z ≤ ((a:ℚ)+Y)/q := by
    rw [div_add',div_le_div_iff_of_pos_right (by exact_mod_cast hq)]
    · exact add_le_add_right (by exact_mod_cast h) _
    · exact_mod_cast (Nat.ne_of_gt hq)
  have e := Int.ceil_le_ceil h'
  rw [Int.ceil_add_natCast] at e
  unfold size first
  simp only [Int.cast_add,Int.cast_natCast]
  have ed := Int.toNat_le_toNat (show (z:ℤ)≤⌈((a:ℚ)+Y)/q⌉ - ⌈(a:ℚ)/q⌉ by omega)
  simpa only [Int.toNat_natCast] using ed

theorem size_le (a:ℤ) {Y q z:ℕ} (hq:0<q) (h:Y≤z*q) : size a Y q≤z := by
  have h' : ((a:ℚ)+Y)/q ≤ (a:ℚ)/q + z := by
    rw [div_add',div_le_div_iff_of_pos_right (by exact_mod_cast hq)]
    · exact add_le_add_right (by exact_mod_cast h) _
    · exact_mod_cast (Nat.ne_of_gt hq)
  have e := Int.ceil_le_ceil h'
  rw [Int.ceil_add_natCast] at e
  unfold size first
  simp only [Int.cast_add,Int.cast_natCast]
  have ed := Int.toNat_le_toNat (show ⌈((a:ℚ)+Y)/q⌉ - ⌈(a:ℚ)/q⌉≤(z:ℤ) by omega)
  simpa only [Int.toNat_natCast] using ed

/-- The very `MaskedBins1.level` integer, for an ordered pair d,e. -/
def level (b R d e:ℕ) := Nat.log b (R/d) + Nat.log b (R/e) + Nat.log b (d.gcd e)

theorem q_level {b R d e:ℕ} (hd:0<d) (he:0<e) (hdR:d≤R) (heR:e≤R) :
    b^(level b R d e)*d.lcm e ≤ R*R := by
  have h1 := Nat.pow_log_le_self b (ne_of_gt (Nat.div_pos hdR hd))
  have h2 := Nat.pow_log_le_self b (ne_of_gt (Nat.div_pos heR he))
  have h3 := Nat.pow_log_le_self b (ne_of_gt (Nat.gcd_pos_of_pos_left e hd))
  simp only [level,pow_add]
  calc
    _ ≤ ((R/d)*(R/e))*(d.gcd e)*d.lcm e := by gcongr
    _ = ((R/d)*d)*((R/e)*e) := by rw [Nat.mul_assoc _ (d.gcd e),Nat.gcd_mul_lcm]; ring
    _ ≤ _ := Nat.mul_le_mul (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _)

theorem slot_lb {b N R Y d e:ℕ} (hb:0<b) (a:ℤ) (hd:0<d) (he:0<e) (hdR:d≤R) (heR:e≤R) (hR:R*R≤Y) :
    b^(N*(level b R d e / N)) ≤ size a Y (d.lcm e) := by
  refine size_ge a (Nat.lcm_pos hd he) (le_trans ?_ ((q_level (b:=b) hd he hdR heR).trans hR))
  apply Nat.mul_le_mul_right
  exact Nat.pow_le_pow_right hb (by rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _)

/-- The tiny base used by the root mesh. -/
def base (b N:ℕ) := b^(J*N)

theorem slot_rpow {b N R Y d e:ℕ} (hb:0<b) (a:ℤ) (hd:0<d) (he:0<e) (hdR:d≤R) (heR:e≤R) (hR:R*R≤Y) :
    (base b N:ℝ)^((level b R d e /N:ℕ)/(J:ℝ)) ≤ size a Y (d.lcm e) := by
  have h := slot_lb (N:=N) hb a hd he hdR heR hR
  unfold base
  simp only [Nat.cast_pow]
  rw [←Real.rpow_natCast,←Real.rpow_mul (Nat.cast_nonneg b)]
  have ee (k:ℕ) : ((J*N:ℕ):ℝ)*(k/(J:ℝ))=((N*k:ℕ):ℝ) := by norm_num [J]; ring
  rw [ee,Real.rpow_natCast]; exact_mod_cast h

theorem q_above {b R d e:ℕ} (hb:1<b) (hd:0<d) (he:0<e) :
    (R+1)*(R+1) ≤ b^(level b R d e+3)*d.lcm e := by
  have hh x (hx:0<x) : R+1 ≤ b^(Nat.log b (R/x)+1)*x := by
    have h := Nat.lt_pow_succ_log_self hb (R/x)
    exact (Nat.div_lt_iff_lt_mul hx).mp h
  have h₁ := hh d hd; have h₂ := hh e he
  have h₃ := (Nat.lt_pow_succ_log_self hb (d.gcd e)).le
  calc
    _ ≤ (b^(Nat.log b (R/d)+1)*d)*(b^(Nat.log b (R/e)+1)*e) := Nat.mul_le_mul h₁ h₂
    _ = ((b^(Nat.log b (R/d)+1) * b^(Nat.log b (R/e)+1))*(d.gcd e))*d.lcm e := by rw [Nat.mul_assoc _ (d.gcd e),Nat.gcd_mul_lcm]; ring
    _ ≤ ((b^(Nat.log b (R/d)+1) * b^(Nat.log b (R/e)+1))*b^(Nat.log b (d.gcd e)+1))*d.lcm e := by gcongr
    _ = _ := by simp only [←pow_add,level]; congr 2; omega

theorem slot_compact {b N Y d e K:ℕ} (hb:1<b) (hN:0<N) (a:ℤ) (hd:0<d) (he:0<e)
    (hK:level b Y.sqrt d e/N≤K) : size a Y (d.lcm e) ≤ (base b N)^(K+1) := by
  have hc := (Nat.div_lt_iff_lt_mul hN).mp (Nat.lt_succ_of_le hK)
  change level b Y.sqrt d e < (K+1)*N at hc
  have hr : level b Y.sqrt d e + 3 ≤ (J*N)*(K+1) := by
    have hpos : 0<(K+1)*N := mul_pos (Nat.succ_pos _) hN
    rw [Nat.mul_assoc,Nat.mul_comm N (K+1)]; dsimp [J]; omega
  unfold base; rw [←pow_mul]
  apply size_le a (Nat.lcm_pos hd he)
  exact (Nat.lt_succ_sqrt Y).le.trans ((q_above hb hd he).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hr)))

/-- A half-grid extra cost over the power upper bound for the prime in a cell.
This leaves another half-grid of room per label below the integer price k. -/
def rate (w:ℝ) (k:ℕ) : ℝ := w^(-((k:ℝ)-1/2)/J)

theorem rate_prod (w:ℝ) (hw:0<w) (r:List ℕ) :
    (r.map (rate w)).prod = w^(-((r.sum:ℝ)-(r.length:ℝ)/2)/J) := by
  induction r with
  | nil => simp [J]
  | cons k t ih =>
    rw [List.map_cons,List.prod_cons,ih,rate,←Real.rpow_add hw]
    simp only [List.sum_cons,Nat.cast_add,List.length_cons,Nat.cast_one]
    congr 1; ring

/-- Affordability on the **full** histogram surviving a cost cutoff. -/
theorem affordable (w:ℝ) (hw:1≤w) {t n:ℕ} (hn:w^((t:ℝ)/J) ≤ n)
    {r:List ℕ} (hr:r≠[]) (hs:r.sum≤t) : w^(1/(2*(J:ℝ))) ≤ n*(r.map (rate w)).prod := by
  have h0 : 0<w := zero_lt_one.trans_le hw
  have hl := List.length_pos_iff.mpr hr
  rw [rate_prod _ h0]
  calc
    _ ≤ w^((r.length:ℝ)/(2*J)) := by apply Real.rpow_le_rpow_of_exponent_le hw; gcongr; exact_mod_cast hl
    _ = w^((r.sum:ℝ)/J) * w^(-((r.sum:ℝ)-(r.length:ℝ)/2)/J) := by rw [←Real.rpow_add h0]; congr 1; ring
    _ ≤ _ := by gcongr; exact (Real.rpow_le_rpow_of_exponent_le hw (by gcongr)).trans hn

/-- The local scale given by the integer cell is the actual prime's power scale. -/
theorem cost_power (w:ℝ) (hw:1≤w) {p:ℕ} (hp:p∈medium w) :
    w^(1+((primeCost w p:ℝ)-2)/J) < p ∧ (p:ℝ)≤w^(1+((primeCost w p:ℝ)-1)/J) ∧ 2≤primeCost w p := by
  obtain ⟨a,ha,h⟩ := cell_of_prime w hw hp
  have hh := Erdos970.Mertens10.mem_primeBand (p:=p) (A:=edge w a) (B:=edge w (a+1)) (Real.rpow_nonneg (zero_le_one.trans hw) _) (Real.rpow_nonneg (zero_le_one.trans hw) _)
  rw [shell,Nat.add_sub_cancel] at h
  obtain ⟨_,h1,h2⟩ := hh.mp h
  have hx : p∈shell w (a+1) := by simpa only [shell,Nat.add_sub_cancel] using h
  rw [primeCost_eq w hw p a hx]
  norm_num [edge,exponent,J] at h1 h2 ⊢
  refine ⟨h1,?_⟩; rw [show (a:ℝ)+2-1=a+1 by ring]; exact h2

theorem height (w:ℝ) (hw:1≤w) {p:ℕ} (hp:p∈medium w) :
    w^((997:ℝ)/1000) ≤ rate w (primeCost w p)*(p:ℝ) := by
  have h0 : 0<w := zero_lt_one.trans_le hw
  have ee (k:ℕ) : w^((997:ℝ)/1000) = rate w k * w^(1+((k:ℝ)-2)/J) := by
    rw [rate,←Real.rpow_add h0]; congr 1; dsimp [J]; ring
  rw [ee (primeCost w p)]
  exact mul_le_mul_of_nonneg_left (cost_power _ hw hp).1.le (Real.rpow_nonneg h0.le _)

/-- Every actual bin has reciprocal observation cost ≤w^(-.997); also every
included prime costs at most w^.999 in expected cardinality weighted by 1/p. -/
theorem rate_range (w:ℝ) (hw:1≤w) {p:ℕ} (hp:p∈medium w) :
    0<rate w (primeCost w p) ∧ rate w (primeCost w p)≤1 ∧
    rate w (primeCost w p)*(p:ℝ) ≤ w^((999:ℝ)/1000) := by
  have h0 := zero_lt_one.trans_le hw
  obtain ⟨_,h2,hk⟩ := cost_power _ hw hp
  have ck : 2≤(primeCost w p:ℝ) := by exact_mod_cast hk
  refine ⟨Real.rpow_pos_of_pos h0 _,Real.rpow_le_one_of_one_le_of_nonpos hw (by dsimp [J]; linarith),?_⟩
  refine (mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg h0.le _)).trans_eq ?_
  rw [←Real.rpow_add h0]; congr 1; dsimp [J]; ring

/-- True expected size for independent budgeted sampling on the actual medium primes;
no PNT or π(x) upper estimate needed. -/
theorem budget_mass : ∀ᶠ w:ℝ in atTop,
    (∑p∈medium w, rate w (primeCost w p)) ≤ w^((999:ℝ)/1000) := by
  have hσ := (power_mass 1 2 (by norm_num) (by norm_num)).eventually_lt_const
    (show Real.log (2/1:ℝ)<1 by rw [div_one]; linarith [Real.log_two_lt_d9])
  filter_upwards [hσ,eventually_ge_atTop (1:ℝ)] with w hσ hw
  have hs : (∑p∈medium w, (p:ℝ)⁻¹) ≤ 1 := by simpa only [medium,Real.rpow_one,Real.rpow_two] using hσ.le
  calc
    _ ≤ ∑ p∈medium w, w^((999:ℝ)/1000)*(p:ℝ)⁻¹ := by
      apply sum_le_sum; intro p hp
      have pp : 0<(p:ℝ) := by exact_mod_cast (mem_filter.mp hp).2.pos
      rw [←div_eq_mul_inv]; exact (le_div_iff₀ pp).mpr (rate_range w hw hp).2.2
    _ ≤ _ := by rw [←mul_sum]; exact mul_le_of_le_one_right (Real.rpow_nonneg (zero_le_one.trans hw) _) hs

#print axioms slot_compact
#print axioms budget_mass
#print axioms slot_rpow
#print axioms affordable
#print axioms height
end
end Erdos970.SlotCost15
