import FormalConjecturesUtil
import Submission.Proof.TicketFund15

/-! Bilinear mixing of two bounded coefficient sequences via inverse residues modulo an
arbitrary integer.  The frequency need not be invertible modulo that integer. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true


open Finset Complex
open scoped ComplexConjugate
namespace Erdos970.ResidueMix4
noncomputable section
variable {q : ℕ} [NeZero q]

private lemma characterL2 (f : ZMod q → ℂ) :
    ∑ u : ZMod q, ‖∑ y : ZMod q, f y * ZMod.stdAddChar (u*y)‖^2 =
      (q:ℝ)*∑ y, ‖f y‖^2 := by
  classical
  apply Complex.ofReal_injective
  push_cast
  simp_rw [← Complex.ofReal_pow, Complex.sq_norm, ← Complex.mul_conj]
  simp only [map_sum, map_mul, sum_mul, mul_sum]
  let φ := ZMod.stdAddChar (N:=q)
  have hterm (u x y : ZMod q) :
      f x * φ (u*x) * ((starRingEnd ℂ) (f y) * (starRingEnd ℂ) (φ (u*y))) =
      f x * (starRingEnd ℂ) (f y) * φ (u*(x-y)) := by
    rw [mul_sub, sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj]; ring
  change (∑ u, ∑ y, ∑ x, f x * φ (u*x) *
    ((starRingEnd ℂ) (f y) * (starRingEnd ℂ) (φ (u*y)))) = _
  simp_rw [hterm]
  rw [sum_comm]; apply sum_congr rfl; intro x _
  rw [sum_comm]
  simp_rw [← mul_sum]
  dsimp only [φ]
  simp_rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q), ZMod.card,
    sub_eq_zero, Nat.cast_ite, Nat.cast_zero, mul_ite, mul_zero]
  simp; ring

theorem fiber_mixing {α β : Type*} (S : Finset α) (T : Finset β)
    (x : α → ZMod q) (y : β → ZMod q) (a : α → ℂ) (b : β → ℂ)
    (d e : ℕ) (hd : ∀ u, (S.filter fun m ↦ x m = u).card ≤ d)
    (he : ∀ u, (T.filter fun n ↦ y n = u).card ≤ e) :
    ‖∑ m ∈ S, ∑ n ∈ T, a m*b n*ZMod.stdAddChar (x m * y n)‖^2 ≤
      q*(d:ℝ)*e*(∑ m ∈ S, ‖a m‖^2)*(∑ n ∈ T, ‖b n‖^2) := by
  classical
  let B (v : ZMod q) := ∑ n ∈ T.filter (fun n ↦ y n = v), b n
  let F (u : ZMod q) := ∑ v : ZMod q, B v * ZMod.stdAddChar (u*v)
  have hF (u) : F u = ∑ n ∈ T, b n * ZMod.stdAddChar (u*y n) := by
    change ∑ v : ZMod q, (∑ n ∈ T.filter _, b n)*_ = _
    simp_rw [sum_mul]; rw [← sum_fiberwise T y (fun n ↦ b n*_)]; apply sum_congr rfl
    intro v _; apply sum_congr rfl; intro n hn; rw [(mem_filter.mp hn).2]
  have hB (v) : ‖B v‖^2 ≤ (e:ℝ)*∑ n ∈ T.filter (fun n ↦ y n = v), ‖b n‖^2 := by
    let V := T.filter fun n ↦ y n = v
    have h1 := norm_sum_le V b
    have h2 := sum_mul_sq_le_sq_mul_sq V (fun _ ↦ (1:ℝ)) (fun n ↦ ‖b n‖)
    simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at h2
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (h2.trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast he v) (by positivity)))
  have hF2 : ∑ u, ‖F u‖^2 ≤ q*(e:ℝ)*∑ n ∈ T, ‖b n‖^2 := by
    rw [show (∑ u, ‖F u‖^2) = q*∑ v, ‖B v‖^2 from characterL2 B]
    rw [mul_assoc]; gcongr
    convert sum_le_sum (s:=univ) (fun v _ ↦ hB v) using 1
    rw [← mul_sum, sum_fiberwise]
  have hS2 : ∑ m ∈ S, ‖F (x m)‖^2 ≤ (d:ℝ)*∑ u, ‖F u‖^2 := by
    rw [← sum_fiberwise' S x (fun u ↦ ‖F u‖^2), mul_sum]
    simp only [sum_const, nsmul_eq_mul]
    exact sum_le_sum (fun u _ ↦ mul_le_mul_of_nonneg_right (by exact_mod_cast hd u) (by positivity))
  have hw : (∑ m ∈ S, ∑ n ∈ T, a m*b n*ZMod.stdAddChar (x m * y n)) =
      ∑ m ∈ S, a m*F (x m) := by simp_rw [hF, mul_sum, mul_assoc]
  rw [hw]
  have h1 := norm_sum_le S (fun m ↦ a m*F (x m)); simp only [norm_mul] at h1
  calc _ ≤ (∑ m ∈ S, ‖a m‖*‖F (x m)‖)^2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
       _ ≤ _ := sum_mul_sq_le_sq_mul_sq S _ _
       _ ≤ (∑ m ∈ S, ‖a m‖^2)*(d*(q*(e:ℝ)*∑ n ∈ T, ‖b n‖^2)) := by
         apply mul_le_mul_of_nonneg_left _ (by positivity)
         exact hS2.trans (mul_le_mul_of_nonneg_left hF2 (by positivity))
       _ = _ := by ring

omit [NeZero q] in
private lemma fiber_bound {X : Finset ℕ} {t M : ℕ} (h : ℕ → ZMod q)
    (hx : ∀ n ∈ X, n < 2*M)
    (hm : ∀ m ∈ X, ∀ n ∈ X, h m = h n → m ≡ n [MOD t]) (v : ZMod q) :
    (X.filter fun n ↦ h n = v).card ≤ 2*M/t + 1 := by
  rw [← card_range (2*M/t+1)]
  apply card_le_card_of_injOn (fun n ↦ n/t)
  · intro n hn
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hx _ (mem_filter.mp hn).1).le))
  · intro m hm' n hn' heq
    obtain ⟨hma,hmb⟩ := mem_filter.mp hm'; obtain ⟨hna,hnb⟩ := mem_filter.mp hn'
    have hr : m%t = n%t := hm _ hma _ hna (hmb.trans hnb.symm)
    change m/t = n/t at heq
    rw [← Nat.div_add_mod m t, hr, heq, Nat.div_add_mod]

private lemma mul_inv_congr {m n j : ℕ} (hm : m.Coprime q) (hn : n.Coprime q)
    (c : (ZMod q)ˣ)
    (h : c*(j:ZMod q)*(m:ZMod q)⁻¹ = c*(j:ZMod q)*(n:ZMod q)⁻¹) :
    m ≡ n [MOD q / q.gcd j] := by
  apply Nat.ModEq.cancel_left_div_gcd (NeZero.pos q)
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  push_cast
  have hh := c.isUnit.mul_left_cancel (by simpa only [mul_assoc] using h)
  calc (j:ZMod q)*m = ((j:ZMod q)*(n:ZMod q)⁻¹)*((m:ZMod q)*n) := by
           rw [show ((j:ZMod q)*(n:ZMod q)⁻¹)*((m:ZMod q)*n) = j*m*((n:ZMod q)*(n:ZMod q)⁻¹) by ring,
             ZMod.coe_mul_inv_eq_one _ hn, mul_one]
       _ = _ := by
           rw [← hh, show ((j:ZMod q)*(m:ZMod q)⁻¹)*((m:ZMod q)*n) = j*n*((m:ZMod q)*(m:ZMod q)⁻¹) by ring,
             ZMod.coe_mul_inv_eq_one _ hm, mul_one]

/-- Incomplete bilinear sum. The amplitude loss from the frequency is at most its gcd with `q`.
The dyad upper cutoffs allow arbitrary masks, including dynamic one-dimensional intervals. -/
theorem inverse_bilinear {M N j : ℕ} (c : (ZMod q)ˣ) (S T : Finset ℕ)
    (a b : ℕ → ℂ) (hS : ∀ m ∈ S, m < 2*M ∧ m.Coprime q)
    (hT : ∀ n ∈ T, n < 2*N ∧ n.Coprime q) :
    ‖∑ m ∈ S, ∑ n ∈ T, a m*b n*ZMod.stdAddChar
      ((c:ZMod q)*(j:ZMod q)*(m:ZMod q)⁻¹*(n:ZMod q)⁻¹)‖^2 ≤
      q*(↑(2*M/(q/q.gcd j):ℕ)+1:ℝ)*(↑(2*N/q:ℕ)+1)*
        (∑ m ∈ S, ‖a m‖^2)*(∑ n ∈ T, ‖b n‖^2) := by
  convert fiber_mixing S T (fun m ↦ (c:ZMod q)*(j:ZMod q)*(m:ZMod q)⁻¹) (fun n ↦ (n:ZMod q)⁻¹)
    a b (2*M/(q/q.gcd j)+1) (2*N/q+1) ?_ ?_ using 1 <;> try (push_cast; rfl)
  · exact fiber_bound _ (fun m hm ↦ (hS _ hm).1)
      (fun m hm n hn H ↦ mul_inv_congr (hS _ hm).2 (hS _ hn).2 c H)
  · apply fiber_bound _ (fun n hn ↦ (hT _ hn).1)
    intro m hm n hn H
    simpa using mul_inv_congr (j:=1) (hT _ hm).2 (hT _ hn).2 1 (by simpa using H)

private lemma l2_cap (S : Finset ℕ) (M : ℕ) (a : ℕ → ℂ) (U : ℝ)
    (hS : S.card ≤ M) (ha : ∀ m ∈ S, ‖a m‖ ≤ U) :
    ∑ m ∈ S, ‖a m‖^2 ≤ M*U^2 := by
  calc _ ≤ ∑ _m ∈ S, U^2 := sum_le_sum (fun m hm ↦ pow_le_pow_left₀ (norm_nonneg _) (ha m hm) _)
       _ = S.card*U^2 := by simp
       _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hS) (sq_nonneg U)

/-- In the long-box regime `q≤M,N` this is a relative `3√(j/q)` bound with no primality
condition on `q`. It applies unchanged to partial boxes because only upper cardinality and
coordinate bounds occur. Absorb the sign of a negative frequency into `c`. -/
theorem moderate_rect {M N j : ℕ} (hj : 0<j) (hqM : q ≤ M) (hqN : q ≤ N)
    (c : (ZMod q)ˣ) (S T : Finset ℕ) (a b : ℕ → ℂ) {U V : ℝ}
    (hU : 0 ≤ U) (hV : 0 ≤ V) (hS : ∀ m ∈ S, m < 2*M ∧ m.Coprime q)
    (hT : ∀ n ∈ T, n < 2*N ∧ n.Coprime q) (hSM : S.card ≤ M) (hTN : T.card ≤ N)
    (ha : ∀ m ∈ S, ‖a m‖ ≤ U) (hb : ∀ n ∈ T, ‖b n‖ ≤ V) :
    ‖∑ m ∈ S, ∑ n ∈ T, a m*b n*ZMod.stdAddChar
      ((c:ZMod q)*(j:ZMod q)*(m:ZMod q)⁻¹*(n:ZMod q)⁻¹)‖ ≤
      3*M*N*U*V*Real.sqrt ((j:ℝ)/q) := by
  have hqp : (0:ℝ) < q := by exact_mod_cast NeZero.pos q
  have hgp : (0:ℝ) < q.gcd j := by exact_mod_cast Nat.gcd_pos_of_pos_left j (NeZero.pos q)
  have hjg : (q.gcd j:ℝ) ≤ j := by exact_mod_cast Nat.le_of_dvd hj (Nat.gcd_dvd_right q j)
  have hD := @Nat.cast_div_le ℝ _ _ _ (2*M) (q/q.gcd j)
  rw [Nat.cast_div (Nat.gcd_dvd_left q j) hgp.ne', Nat.cast_mul, Nat.cast_ofNat] at hD
  have hD' : ((2*M/(q/q.gcd j):ℕ):ℝ)+1 ≤ 3*M*j/q := by
    refine (add_le_add hD (le_refl (1:ℝ))).trans ?_
    rw [div_div_eq_mul_div, le_div_iff₀ hqp, add_mul, div_mul_cancel₀ _ hqp.ne', one_mul]
    have hj1 : (1:ℝ) ≤ j := by exact_mod_cast hj
    have hqm : (q:ℝ) ≤ M := by exact_mod_cast hqM
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) M) (sub_nonneg.mpr hjg),
        mul_nonneg (Nat.cast_nonneg (α:=ℝ) M) (sub_nonneg.mpr hj1)]
  have hE := @Nat.cast_div_le ℝ _ _ _ (2*N) q
  push_cast at hE
  have hE' : ((2*N/q:ℕ):ℝ)+1 ≤ 3*N/q := by
    apply (add_le_add hE (le_refl (1:ℝ))).trans
    apply (le_div_iff₀ hqp).mpr
    rw [add_mul, div_mul_cancel₀ _ hqp.ne', one_mul]
    have hqn : (q:ℝ) ≤ N := by exact_mod_cast hqN
    linarith
  have h1 := inverse_bilinear (j:=j) c S T a b hS hT
  have h2 : q*(↑(2*M/(q/q.gcd j):ℕ)+1:ℝ)*(↑(2*N/q:ℕ)+1)*(∑ m ∈ S, ‖a m‖^2)*
        (∑ n ∈ T, ‖b n‖^2) ≤ q*(3*M*j/q:ℝ)*(3*N/q)*(M*U^2)*(N*V^2) := by
    gcongr
    · exact l2_cap _ _ _ _ hSM ha
    · exact l2_cap _ _ _ _ hTN hb
  have h3 : q*(3*M*j/q:ℝ)*(3*N/q)*(M*U^2)*(N*V^2) =
      (3*M*N*U*V*Real.sqrt ((j:ℝ)/q))^2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    field_simp
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (h1.trans (h2.trans_eq h3))

#print axioms moderate_rect
end
end Erdos970.ResidueMix4
