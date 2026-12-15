import Submission.SieveMass

/-!
# Bounding a section by sieving against another section

If `U,V` have no sums divisible by the primes up to `y`, the larger sieve
on `U` forces a lower bound for the sieve factors of `V`. We use their
products on denominators having at most two prime divisors to turn this
into a bound for the size of `V`.
-/
namespace Erdos431
open Finset Real Filter
noncomputable section

variable {X Q y : ℕ} {U V : Finset ℕ}

theorem sieve_count (hu : U.Nonempty) (hU : ∀ u ∈ U, u ≤ X)
    (F : Finset (Finset ℕ)) (hF : ∀ D ∈ F, ∀ p ∈ D, p.Prime)
    (hQ : ∀ D ∈ F, (∏ p ∈ D, p) ≤ Q) :
    (#U : ℝ) * (∑ D ∈ F, ∏ p ∈ D, biasFactor U p) ≤
      (2 + 8 * π^2) * ((X : ℝ) + 1 + Q^2) := by
  have h := centered_sieve hu (fun _ ↦ 1) hU F hF hQ ({∅} : Finset (Finset ℕ))
  simp [totalGain, gain] at h
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr (card_pos.mpr hu) : 0 < (#U:ℝ))
  rw [mul_right_comm, ← sq]
  exact h

/-- Fraction of the residue classes hit by `U`. -/
def occ (U : Finset ℕ) (p : ℕ) : ℝ := #(residues U p) / (p:ℝ)

theorem occ_nonneg (U : Finset ℕ) (p : ℕ) : 0 ≤ occ U p := by unfold occ; positivity

theorem occ_pos (hu : U.Nonempty) {p : ℕ} (hp : p.Prime) : 0 < occ U p :=
  div_pos (Nat.cast_pos.mpr (residues_pos hu p)) (Nat.cast_pos.mpr hp.pos)

theorem occ_le_one (U : Finset ℕ) {p : ℕ} (hp : p.Prime) : occ U p ≤ 1 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  refine (div_le_one (Nat.cast_pos.mpr hp.pos : (0:ℝ) < p)).mpr ?_
  exact_mod_cast (card_le_univ (residues U p)).trans (ZMod.card p).le

theorem occ_le_bias (hv : V.Nonempty) {p : ℕ} (hp : p.Prime)
    (h : ∀ u ∈ U, ∀ v ∈ V, ¬ p ∣ u + v) : occ U p ≤ biasFactor V p := by
  have hq := joint_residues hp h
  have hqr : (#(residues U p):ℝ) + #(residues V p) ≤ p := by exact_mod_cast hq
  have hl : (0:ℝ) < #(residues V p) := Nat.cast_pos.mpr (residues_pos hv p)
  calc
    occ U p ≤ (#(residues U p):ℝ) / #(residues V p) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) hl (by linarith [Nat.cast_nonneg (α:=ℝ) #(residues U p)])
    _ ≤ biasFactor V p := by unfold biasFactor invOcc; field_simp; linarith

/-- Use a family of prime sets with products bounded by `y^2` to sieve `V`. -/
theorem opposing_sieve (hy : 0 < y) (hv : V.Nonempty) (hV : ∀ v ∈ V, v ≤ y^4)
    (h : ∀ p ∈ y.primesLE, ∀ u ∈ U, ∀ v ∈ V, ¬ p ∣ u + v)
    (F : Finset (Finset ℕ)) (hF : ∀ D ∈ F, D ⊆ y.primesLE)
    (hQ : ∀ D ∈ F, (∏ p ∈ D, p) ≤ y^2) :
    (#V : ℝ) * (∑ D ∈ F, ∏ p ∈ D, occ U p) ≤
      (3 * (2 + 8 * π^2)) * (y:ℝ)^4 := by
  have he := sieve_count hv hV F
    (fun D hd p hp ↦ Nat.prime_of_mem_primesLE (hF D hd hp)) hQ
  calc
    _ ≤ (#V : ℝ) * (∑ D ∈ F, ∏ p ∈ D, biasFactor V p) := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun D hd ↦ ?_) (by positivity)
      exact prod_le_prod (fun p _ ↦ occ_nonneg U p)
        (fun p hp ↦ occ_le_bias hv (Nat.prime_of_mem_primesLE (hF D hd hp)) (h p (hF D hd hp)))
    _ ≤ _ := by
      apply he.trans
      push_cast
      have hs : (1:ℝ) ≤ (y:ℝ)^4 := one_le_pow₀ (by exact_mod_cast hy)
      linarith only [mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2 + 8 * π^2)]

/-- Cost of allowing an ordered pair rather than an unordered set. -/
private theorem two_factor (P : Finset ℕ) (w : ℕ → ℝ)
    (hw : ∀ p ∈ P, 0 ≤ w p ∧ w p ≤ 1) :
    (∑ p ∈ P, w p)^2 ≤ 2 * ∑ D ∈ smallSets P 2, ∏ p ∈ D, w p := by
  let S := P ×ˢ P
  let g (v : ℕ × ℕ) : Finset ℕ := {v.1, v.2}
  have hg (v : ℕ × ℕ) (hv : v ∈ S) : g v ∈ smallSets P 2 := by
    obtain ⟨h1,h2⟩ := mem_product.mp hv
    exact mem_smallSets.mpr ⟨by intro p hp; simp [g] at hp; grind, card_le_two⟩
  have he : (∑ p ∈ P, w p)^2 = ∑ v ∈ S, w v.1 * w v.2 := by
    rw [sq, sum_mul, sum_product]; simp only [mul_sum]
  rw [he, ← sum_fiberwise_of_maps_to hg, mul_sum]
  refine sum_le_sum fun D hD ↦ ?_
  let T := S.filter fun v ↦ g v = D
  have hT : #T ≤ 2 := by
    refine (card_le_card_of_injOn Prod.fst (t := D) ?_ ?_).trans (mem_smallSets.mp hD).2
    · intro v hv
      change v.1 ∈ D
      rw [← (mem_filter.mp hv).2]
      simp [g]
    · rintro ⟨a,b⟩ hx ⟨c,d⟩ hy he
      change a = c at he
      subst c
      have he := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
      have hb : b = a ∨ b = d := by
        have h : b ∈ g (a,d) := he ▸ (show b ∈ g (a,b) by simp [g])
        simpa [g] using h
      have hd : d = a ∨ d = b := by
        have h : d ∈ g (a,b) := he.symm ▸ (show d ∈ g (a,d) by simp [g])
        simpa [g] using h
      simp only [Prod.mk.injEq, true_and]
      omega
  calc
    _ ≤ ∑ _v ∈ T, ∏ p ∈ D, w p := by
      refine sum_le_sum fun v hv ↦ ?_
      obtain ⟨hS, h⟩ := mem_filter.mp hv
      rw [← h]
      unfold g
      by_cases he : v.1 = v.2
      · have hw' := hw _ (mem_product.mp hS).2
        rw [he, pair_eq_singleton, prod_singleton]
        exact mul_le_of_le_one_left hw'.1 hw'.2
      · rw [prod_pair he]
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hT)
        (prod_nonneg fun p hp ↦ (hw p ((mem_smallSets.mp hD).1 hp)).1)

private theorem log2_lb : (1:ℝ) / 2 ≤ log 2 := by
  have h := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
  norm_num at h ⊢
  exact h

theorem eventually_prime_lower :
    ∀ᶠ n : ℕ in atTop, (n:ℝ) ≤ 4 * #(n.primesLE) * log n := by
  have ho := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (isLittleO_log_id_atTop.def (by norm_num : (0:ℝ) < 1 / 8))
  filter_upwards [ho, eventually_ge_atTop 2] with n hlog hn
  change ‖log (n : ℝ)‖ ≤ 1/8 * ‖(n : ℝ)‖ at hlog
  have hn' : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  rw [Real.norm_of_nonneg (log_natCast_nonneg _), Real.norm_of_nonneg hn0.le] at hlog
  have h2 : log ((n : ℝ) + 1) ≤ log n + log n := by
    rw [← log_mul hn0.ne' hn0.ne']
    exact log_le_log (by positivity) (by nlinarith)
  have h3 := (Chebyshev.psi_ge n).trans (Chebyshev.psi_le_primeCounting_mul_log n)
  rw [Nat.primesLE_card_eq_primeCounting]
  linarith only [hlog,h2,h3,mul_le_mul_of_nonneg_left log2_lb hn0.le]

private theorem reciprocal_bound (hy : 0 < y) (hl : 1 ≤ log y)
    (hu : U.Nonempty) (hU : ∀ u ∈ U, u ≤ y^4) :
    min (#U : ℝ) y * (∑ p ∈ y.primesLE, 1 / occ U p) ≤
      16 * (y:ℝ)^2 * log y := by
  let d := min (#U:ℝ) y
  have hm : 0 < (#U:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hu)
  have hy' : (0:ℝ) < y := by exact_mod_cast hy
  have hd : 0 ≤ d := by unfold d; positivity
  have hdm : d ≤ (#U:ℝ) := min_le_left _ _
  have hdy : d ≤ (y:ℝ) := min_le_right _ _
  have hr : ∑ p ∈ y.primesLE, 1 / occ U p ≤
      2 * y * ∑ p ∈ y.primesLE, log p / #(residues U p) := by
    rw [mul_sum]
    refine sum_le_sum fun p hp ↦ ?_
    have hple : (p:ℝ) ≤ y := by exact_mod_cast Nat.le_of_mem_primesLE hp
    have h2 : (1:ℝ)/2 ≤ log p := log2_lb.trans
      (log_le_log (by norm_num) (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le))
    unfold occ
    rw [one_div_div, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith only [hple,mul_le_mul_of_nonneg_left h2 hy'.le]
  have hs := larger_sieve (by positivity) U hu hU y
  rw [Nat.cast_pow, log_pow] at hs
  push_cast at hs
  have hs' : d * (4 * log y + log 4 * y / #U) ≤ 8 * y * log y := by
    have h1 : d * (log 4 * y / #U) ≤ log 4 * y := by
      apply (mul_le_mul_of_nonneg_right hdm
        (div_nonneg (mul_nonneg (log_nonneg (by norm_num)) hy'.le) hm.le)).trans
      rw [mul_div_cancel₀ _ hm.ne']
    linarith only [h1,mul_le_mul_of_nonneg_right (log_le_self (by norm_num : (0:ℝ) ≤ 4)) hy'.le,
      mul_le_mul_of_nonneg_right hdy (show 0 ≤ log y by linarith),
      mul_le_mul_of_nonneg_left hl hy'.le]
  have hr' := hr.trans (mul_le_mul_of_nonneg_left hs (by positivity))
  change d * _ ≤ _
  refine (mul_le_mul_of_nonneg_left hr' hd).trans ?_
  linarith only [mul_le_mul_of_nonneg_left hs' hy'.le]

/-- A lower bound for the sum of occupied fractions over the smaller primes. -/
theorem occ_sum_lower (hy : 2 ≤ y) (hl : 1 ≤ log y)
    (hp : (y:ℝ) ≤ 4 * #(y.primesLE) * log y)
    (hu : U.Nonempty) (hU : ∀ u ∈ U, u ≤ y^4) :
    min (#U : ℝ) y ≤ 256 * (∑ p ∈ y.primesLE, occ U p) * (log y)^3 := by
  have hy' : 0 < y := by omega
  have hn : (y.primesLE).Nonempty := ⟨2, Nat.mem_primesLE.mpr ⟨hy,Nat.prime_two⟩⟩
  have hpos : ∀ p ∈ y.primesLE, 0 < occ U p := fun p hp ↦ occ_pos hu (Nat.prime_of_mem_primesLE hp)
  have hw := sum_pos hpos hn
  have hc := sq_sum_div_le_sum_sq_div y.primesLE (fun _ ↦ (1:ℝ)) hpos
  simp only [sum_const, nsmul_eq_mul, mul_one, one_pow] at hc
  have hc' := (div_le_iff₀ hw).mp hc
  let d := min (#U:ℝ) y
  have hd : 0 ≤ d := by unfold d; positivity
  have hr := reciprocal_bound hy' hl hu hU
  change d * _ ≤ _ at hr
  have he : d * (#(y.primesLE):ℝ)^2 ≤
      (16 * (y:ℝ)^2 * log y) * (∑ p ∈ y.primesLE, occ U p) := by
    apply (mul_le_mul_of_nonneg_left hc' hd).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hr hw.le
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < (y:ℝ)^2)
  change d * _ ≤ _
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hp 2) hd,
    mul_le_mul_of_nonneg_right he (sq_nonneg (log y))]

def doubleConst : ℝ := 256^2 * 2 * (3 * (2 + 8 * π^2))

theorem double_sieve (hy : 2 ≤ y) (hl : 1 ≤ log y)
    (hp : (y:ℝ) ≤ 4 * #(y.primesLE) * log y)
    (hu : U.Nonempty) (hU : ∀ u ∈ U, u ≤ y^4)
    (hv : V.Nonempty) (hV : ∀ v ∈ V, v ≤ y^4)
    (h : ∀ p ∈ y.primesLE, ∀ u ∈ U, ∀ v ∈ V, ¬ p ∣ u + v) :
    (#V : ℝ) * min (#U:ℝ) y ^ 2 ≤ doubleConst * (y:ℝ)^4 * (log y)^6 := by
  have hn : 0 < y := by omega
  have hh := opposing_sieve hn hv hV h (smallSets y.primesLE 2)
    (fun _ hd ↦ (mem_smallSets.mp hd).1) (by
      intro D hD
      obtain ⟨hsub, hcard⟩ := mem_smallSets.mp hD
      exact (prod_le_pow_card D (fun p ↦ p) y
        (fun p hp ↦ Nat.le_of_mem_primesLE (hsub hp))).trans (Nat.pow_le_pow_right hn hcard))
  have ht := two_factor y.primesLE (occ U) (fun p hp ↦
    ⟨occ_nonneg U p, occ_le_one U (Nat.prime_of_mem_primesLE hp)⟩)
  have ho := occ_sum_lower hy hl hp hu hU
  have he : (#V:ℝ) * (∑ p ∈ y.primesLE, occ U p)^2 ≤
      2 * (3 * (2 + 8 * π^2)) * (y:ℝ)^4 := by
    linarith only [hh,mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg #V)]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ho 2) (Nat.cast_nonneg _)).trans ?_
  unfold doubleConst
  linarith only [mul_le_mul_of_nonneg_right he (show 0 ≤ (log y)^6 by positivity)]

end
end Erdos431
