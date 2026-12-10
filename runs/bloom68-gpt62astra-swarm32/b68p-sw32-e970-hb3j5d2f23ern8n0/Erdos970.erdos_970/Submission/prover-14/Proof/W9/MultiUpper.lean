import FormalConjecturesUtil

/-!  # The elementary orthogonal upper-sieve basis -/
namespace SUpper9
open Finset

def modProd (S : Finset ℕ) : ℕ := ∏ p ∈ S, p

def trunc (Q : Finset ℕ) (D : ℕ) := Q.powerset.filter fun S => modProd S ≤ D

noncomputable def dens (F : ℕ → Finset ℕ) (p : ℕ) : ℝ := ((F p).card : ℝ) / p

noncomputable def odds (F : ℕ → Finset ℕ) (p : ℕ) : ℝ := dens F p / (1 - dens F p)

noncomputable def mass (F : ℕ → Finset ℕ) (S : Finset ℕ) : ℝ := ∏ p ∈ S, odds F p

noncomputable def part (F : ℕ → Finset ℕ) (Q : Finset ℕ) (D : ℕ) : ℝ :=
  ∑ S ∈ trunc Q D, mass F S

noncomputable def vol (F : ℕ → Finset ℕ) (Q : Finset ℕ) : ℝ := ∏ p ∈ Q, (1 - dens F p)

noncomputable def atom (F : ℕ → Finset ℕ) (p j : ℕ) : ℝ :=
  if j % p ∈ F p then -1 else odds F p

noncomputable def basis (F : ℕ → Finset ℕ) (S : Finset ℕ) (j : ℕ) : ℝ := ∏ p ∈ S, atom F p j

end SUpper9

/- # Full-period orthogonality of the upper-sieve basis

Reduction modulo a prime and the product of the remaining primes is a bijection
onto the Cartesian product of their residue ranges. Iterating this splits the
Gram sum into local sums: a prime in just one support contributes a centered
atom, and a prime in both supports contributes its second moment.
-/

namespace SUpper9

open Finset

/-- The binary CRT change of variables, with arbitrary weights on the two residue ranges. -/
private theorem sum_crt_pair {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hc : m.Coprime n)
    (a b : ℕ → ℝ) :
    (∑ j ∈ range (m * n), a (j % m) * b (j % n)) =
      (∑ r ∈ range m, a r) * ∑ s ∈ range n, b s := by
  let f (j : ℕ) := (j % m, j % n)
  have hi : Set.InjOn f (range (m * n)) := by
    intro x hx y hy e
    have em : x ≡ y [MOD m] := congrArg Prod.fst e
    have en : x ≡ y [MOD n] := congrArg Prod.snd e
    have emn := Nat.mod_lcm em en
    rw [hc.lcm_eq_mul] at emn
    exact emn.eq_of_lt_of_lt (mem_range.mp hx) (mem_range.mp hy)
  have full : (range (m * n)).image f = range m ×ˢ range n := by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨j, _, rfl⟩ := mem_image.mp hz
      exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt j hm), mem_range.mpr (Nat.mod_lt j hn)⟩
    · rw [card_image_of_injOn hi]
      simp
  calc
    _ = ∑ z ∈ (range (m * n)).image f, a z.1 * b z.2 :=
      (sum_image (f := fun z : ℕ × ℕ => a z.1 * b z.2) hi).symm
    _ = _ := by simp only [full, sum_product, ← mul_sum, ← sum_mul]

/-- A product of arbitrary residue weights sums over a full period as a product of sums. -/
theorem sum_prod_crt (g : ℕ → ℕ → ℝ) {U : Finset ℕ} (hp : ∀ p ∈ U, p.Prime) :
    (∑ j ∈ range (modProd U), ∏ p ∈ U, g p (j % p)) = ∏ p ∈ U, ∑ r ∈ range p, g p r := by
  induction U using Finset.induction_on with
  | empty => simp [modProd]
  | @insert p U hpU ih =>
    have pp := hp p (mem_insert_self ..)
    have hU (q) (hq : q ∈ U) := hp q (mem_insert_of_mem hq)
    have hM : 0 < modProd U := prod_pos fun q hq => (hU q hq).pos
    have hc : p.Coprime (modProd U) := Nat.Coprime.prod_right fun q hq =>
      (Nat.coprime_primes pp (hU q hq)).mpr fun e => hpU (e ▸ hq)
    have hins : modProd (insert p U) = p * modProd U := prod_insert hpU
    simp only [hins, prod_insert hpU]
    rw [← ih hU]
    calc
      _ = ∑ j ∈ range (p * modProd U), g p (j % p) * (∏ q ∈ U, g q ((j % modProd U) % q)) := by
        refine sum_congr rfl fun j _ => congrArg (g p (j % p) * ·) (prod_congr rfl fun q hq => ?_)
        rw [Nat.mod_mod_of_dvd _ (show q ∣ modProd U from dvd_prod_of_mem (fun t : ℕ => t) hq)]
      _ = _ := sum_crt_pair pp.pos hM hc (g p) (fun j => ∏ q ∈ U, g q (j % q))

/-- On the canonical range there are exactly `card (F p)` forbidden residues. -/
private theorem sum_apply_atom {F : ℕ → Finset ℕ} {p : ℕ} (hF : F p ⊆ range p) (k : ℝ → ℝ) :
    (∑ r ∈ range p, k (atom F p r)) =
      ((F p).card : ℝ) * k (-1) + ((p : ℝ) - (F p).card) * k (odds F p) := by
  have hcard : (F p).card ≤ p := (card_le_card hF).trans_eq (card_range p)
  calc
    _ = ∑ r ∈ range p, if r ∈ F p then k (-1) else k (odds F p) := by
      refine sum_congr rfl fun r hr => ?_
      simp only [atom, Nat.mod_eq_of_lt (mem_range.mp hr), apply_ite k]
    _ = _ := by
      rw [sum_ite, filter_mem_eq_of_subset hF, filter_notMem_eq_sdiff]
      simp only [sum_const, nsmul_eq_mul, card_sdiff_of_subset hF, card_range, Nat.cast_sub hcard]

private theorem nonhits_mul_odds {F : ℕ → Finset ℕ} {p : ℕ} (hν : (F p).card < p) :
    ((p : ℝ) - (F p).card) * odds F p = (F p).card := by
  have hc : ((F p).card : ℝ) < p := by exact_mod_cast hν
  have hp := ((Nat.cast_nonneg (F p).card).trans_lt hc).ne'
  rw [odds, dens, one_sub_div hp, div_div_div_cancel_right₀ hp, mul_div_cancel₀ _ (sub_ne_zero.mpr hc.ne')]

/-- The atom is centered on a complete residue range. -/
theorem sum_atom {F : ℕ → Finset ℕ} {p : ℕ} (hF : F p ⊆ range p) (hν : (F p).card < p) :
    (∑ r ∈ range p, atom F p r) = 0 := by
  calc
    _ = ((F p).card : ℝ) * (-1) + ((p : ℝ) - (F p).card) * odds F p := sum_apply_atom hF id
    _ = 0 := by rw [nonhits_mul_odds hν]; ring

/-- The unnormalized second moment is the modulus times the local odds. -/
theorem sum_atom_sq {F : ℕ → Finset ℕ} {p : ℕ} (hF : F p ⊆ range p) (hν : (F p).card < p) :
    (∑ r ∈ range p, atom F p r ^ 2) = (p : ℝ) * odds F p := by
  calc
    _ = ((F p).card : ℝ) * (-1 : ℝ) ^ 2 + ((p : ℝ) - (F p).card) * odds F p ^ 2 :=
      sum_apply_atom hF (· ^ 2)
    _ = _ := by linear_combination (odds F p - 1) * nonhits_mul_odds hν

/-- The mean of an atom over one period is zero. -/
theorem mean_atom {F : ℕ → Finset ℕ} {p : ℕ} (hF : F p ⊆ range p) (hν : (F p).card < p) :
    (∑ r ∈ range p, atom F p r) / p = 0 := by rw [sum_atom hF hν, zero_div]

/-- The mean square of an atom over one period is its local odds. -/
theorem mean_atom_sq {F : ℕ → Finset ℕ} {p : ℕ} (hF : F p ⊆ range p) (hν : (F p).card < p) :
    (∑ r ∈ range p, atom F p r ^ 2) / p = odds F p := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast ((Nat.zero_le _).trans_lt hν).ne'
  rw [sum_atom_sq hF hν, div_eq_iff hp, mul_comm]

/-- The full-period Gram matrix of the sieve basis is diagonal with normalized diagonal `mass`. -/
theorem gram_period {F : ℕ → Finset ℕ} {Q S T : Finset ℕ}
    (hp : ∀ p ∈ Q, p.Prime) (hF : ∀ p ∈ Q, F p ⊆ range p)
    (hν : ∀ p ∈ Q, (F p).card < p) (hS : S ⊆ Q) (hT : T ⊆ Q) :
    (∑ j ∈ range (modProd (S ∪ T)), basis F S j * basis F T j) =
      (modProd (S ∪ T) : ℝ) * (if S = T then mass F S else 0) := by
  let g (p r : ℕ) := (if p ∈ S then atom F p r else 1) * (if p ∈ T then atom F p r else 1)
  have hU : S ∪ T ⊆ Q := union_subset hS hT
  calc
    _ = ∑ j ∈ range (modProd (S ∪ T)), ∏ p ∈ S ∪ T, g p (j % p) := by
      refine sum_congr rfl fun j _ => ?_
      simp only [g, basis, atom, Nat.mod_mod, prod_mul_distrib, prod_ite_mem,
        inter_eq_right.mpr (subset_union_left : S ⊆ S ∪ T),
        inter_eq_right.mpr (subset_union_right : T ⊆ S ∪ T)]
    _ = ∏ p ∈ S ∪ T, ∑ r ∈ range p, g p r := sum_prod_crt g fun p h => hp p (hU h)
    _ = _ := by
      by_cases h : S = T
      · subst T
        rw [if_pos rfl, union_self, modProd, Nat.cast_prod, mass, ← prod_mul_distrib]
        refine prod_congr rfl fun p hpS => ?_
        simpa only [g, if_pos hpS, sq] using sum_atom_sq (hF p (hS hpS)) (hν p (hS hpS))
      · rw [if_neg h, mul_zero]
        obtain ⟨p, hpD⟩ := symmDiff_nonempty.mpr h
        have hpU := symmDiff_subset_union hpD
        apply prod_eq_zero hpU
        have hz := sum_atom (hF p (hU hpU)) (hν p (hU hpU))
        rcases mem_symmDiff.mp hpD with ⟨hs, ht⟩ | ⟨ht, hs⟩ <;> simpa [g, hs, ht] using hz

end SUpper9

/- # Truncation of the independent subset distribution -/

namespace SUpper9

open Finset

/-- The probability of choosing exactly `S` when each `p ∈ Q` is chosen
independently with probability `dens F p`. Used for `S ⊆ Q`. -/
private noncomputable def subsetWeight (F : ℕ → Finset ℕ) (Q S : Finset ℕ) : ℝ :=
  (∏ p ∈ S, dens F p) * vol F (Q \ S)

private theorem subsetWeight_total (F : ℕ → Finset ℕ) (Q : Finset ℕ) :
    ∑ S ∈ Q.powerset, subsetWeight F Q S = 1 := by
  simp [subsetWeight, vol, ← prod_add]

/-- The mean of an additive statistic is the sum of its one-prime means. -/
private theorem subsetWeight_mean (F : ℕ → Finset ℕ) (Q : Finset ℕ) (g : ℕ → ℝ) :
    ∑ S ∈ Q.powerset, subsetWeight F Q S * (∑ p ∈ S, g p) =
      ∑ p ∈ Q, dens F p * g p := by
  induction Q using Finset.induction_on with
  | empty => simp
  | insert p Q hp ih =>
    rw [sum_powerset_insert hp, ← sum_add_distrib, sum_insert hp]
    calc
      _ = ∑ S ∈ Q.powerset, (dens F p * g p * subsetWeight F Q S +
            subsetWeight F Q S * (∑ q ∈ S, g q)) := by
        refine sum_congr rfl fun S hS => ?_
        have hpS := notMem_of_mem_powerset_of_notMem hS hp
        have hpD : p ∉ Q \ S := notMem_mono sdiff_subset hp
        simp only [subsetWeight, vol, insert_sdiff_of_notMem Q hpS, insert_sdiff_insert,
          sdiff_insert_of_notMem hp, prod_insert hpD, prod_insert hpS, sum_insert hpS]
        ring
      _ = _ := by rw [sum_add_distrib, ← mul_sum, subsetWeight_total, mul_one, ih]

private theorem subsetWeight_mean_log {F : ℕ → Finset ℕ} {Q : Finset ℕ}
    (hp : ∀ p ∈ Q, p.Prime) :
    ∑ S ∈ Q.powerset, subsetWeight F Q S * Real.log (modProd S) =
      ∑ p ∈ Q, dens F p * Real.log p := by
  rw [← subsetWeight_mean F Q (fun p => Real.log p)]
  refine sum_congr rfl fun S hS => congrArg (subsetWeight F Q S * ·) ?_
  rw [modProd, Nat.cast_prod]
  apply Real.log_prod
  intro p hpS
  exact_mod_cast (hp p (mem_powerset.mp hS hpS)).ne_zero

private theorem one_sub_dens_pos {F : ℕ → Finset ℕ} {p : ℕ} (h : (F p).card < p) :
    0 < 1 - dens F p := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Nat.zero_le _).trans_lt h
  exact sub_pos.mpr ((div_lt_one hp).mpr (by exact_mod_cast h))

private theorem subsetWeight_nonneg {F : ℕ → Finset ℕ} {Q : Finset ℕ}
    (hν : ∀ p ∈ Q, (F p).card < p) (S : Finset ℕ) : 0 ≤ subsetWeight F Q S := by
  apply mul_nonneg
  · exact prod_nonneg fun _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · exact prod_nonneg fun p hp => (one_sub_dens_pos (hν p (mem_sdiff.mp hp).1)).le

private theorem subsetWeight_eq_mass_mul_vol {F : ℕ → Finset ℕ} {Q S : Finset ℕ}
    (hν : ∀ p ∈ Q, (F p).card < p) (hS : S ⊆ Q) :
    subsetWeight F Q S = mass F S * vol F Q := by
  have h : mass F S * vol F S = ∏ p ∈ S, dens F p := by
    rw [mass, vol, ← prod_mul_distrib]
    exact prod_congr rfl fun p hp => div_mul_cancel₀ _ (one_sub_dens_pos (hν p (hS hp))).ne'
  have hvol : vol F (Q \ S) * vol F S = vol F Q := prod_sdiff hS
  rw [subsetWeight, ← h, mul_assoc, mul_comm (vol F S), hvol]

private theorem subsetWeight_trunc {F : ℕ → Finset ℕ} {Q : Finset ℕ} {D : ℕ}
    (hν : ∀ p ∈ Q, (F p).card < p) :
    ∑ S ∈ trunc Q D, subsetWeight F Q S = part F Q D * vol F Q := by
  rw [part, sum_mul]
  exact sum_congr rfl fun _ hS =>
    subsetWeight_eq_mass_mul_vol hν (mem_powerset.mp (mem_filter.mp hS).1)

/-- If the expected log modulus is at most `4 * log y`, truncating the modulus
at `y ^ 8` retains at least half the mass. -/
theorem trunc_mass {F : ℕ → Finset ℕ} {Q : Finset ℕ} {y : ℕ} (hy : 2 ≤ y)
    (hp : ∀ p ∈ Q, p.Prime) (hν : ∀ p ∈ Q, (F p).card < p)
    (hlog : ∑ p ∈ Q, dens F p * Real.log p ≤ 4 * Real.log y) :
    1 / 2 ≤ part F Q (y ^ 8) * vol F Q := by
  let bad := Q.powerset.filter fun S => ¬ modProd S ≤ y ^ 8
  have hsplit : part F Q (y ^ 8) * vol F Q + ∑ S ∈ bad, subsetWeight F Q S = 1 := by
    rw [← subsetWeight_trunc hν, ← subsetWeight_total F Q]
    exact sum_filter_add_sum_filter_not Q.powerset (fun S => modProd S ≤ y ^ 8) (subsetWeight F Q)
  have htail : (∑ S ∈ bad, subsetWeight F Q S) * (8 * Real.log y) ≤ 4 * Real.log y := by
    calc
      _ = ∑ S ∈ bad, subsetWeight F Q S * (8 * Real.log y) := sum_mul ..
      _ ≤ ∑ S ∈ bad, subsetWeight F Q S * Real.log (modProd S) := by
        refine sum_le_sum fun S hS => mul_le_mul_of_nonneg_left ?_ (subsetWeight_nonneg hν S)
        have hlarge : y ^ 8 < modProd S := lt_of_not_ge (mem_filter.mp hS).2
        have hpos : (0 : ℝ) < ((y ^ 8 : ℕ) : ℝ) := by
          exact_mod_cast (Nat.pow_pos (n := 8) (by omega : 0 < y))
        calc
          8 * Real.log y = Real.log ((y ^ 8 : ℕ) : ℝ) := by simp [Real.log_pow]
          _ ≤ _ := Real.log_le_log hpos (by exact_mod_cast hlarge.le)
      _ ≤ ∑ S ∈ Q.powerset, subsetWeight F Q S * Real.log (modProd S) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun S _ _ =>
          mul_nonneg (subsetWeight_nonneg hν S) (Real.log_natCast_nonneg _)
      _ ≤ _ := (subsetWeight_mean_log hp).le.trans hlog
  have hlogy : 0 < Real.log (y : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < y from hy))
  have hbad : (∑ S ∈ bad, subsetWeight F Q S) ≤ 1 / 2 := by
    apply (mul_le_mul_iff_left₀ (mul_pos (by norm_num : (0 : ℝ) < 8) hlogy)).mp
    linarith only [htail]
  linarith only [hsplit, hbad]

end SUpper9

/- # Logarithmic cost of the primes in a sieve -/

namespace SUpper9
open Finset ArithmeticFunction

/-- Count multiples of each prime, then bound the contribution at `i` by the sum of
von Mangoldt over all divisors of `i`, which is `log i`. -/
private theorem log_cost_multiples {Q : Finset ℕ} (hp : ∀ p ∈ Q, p.Prime) (y : ℕ) :
    (∑ p ∈ Q, (↑(y / p) : ℝ) * Real.log p) ≤ y * Real.log y := by
  classical
  calc
    (∑ p ∈ Q, (↑(y / p) : ℝ) * Real.log p) =
        ∑ p ∈ Q, ∑ i ∈ Ioc 0 y, if p ∣ i then vonMangoldt p else 0 := by
      refine sum_congr rfl fun p h ↦ ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul, Nat.Ioc_filter_dvd_card_eq_div,
        vonMangoldt_apply_prime (hp p h)]
    _ = ∑ i ∈ Ioc 0 y, ∑ p ∈ Q, if p ∣ i then vonMangoldt p else 0 := sum_comm
    _ ≤ ∑ _i ∈ Ioc 0 y, Real.log y := by
      refine sum_le_sum fun i hi ↦ ?_
      obtain ⟨hi₀, hiy⟩ := mem_Ioc.mp hi
      rw [← sum_filter]
      calc
        _ ≤ ∑ d ∈ i.divisors, vonMangoldt d :=
          sum_le_sum_of_subset_of_nonneg
            (fun p h ↦ Nat.mem_divisors.mpr ⟨(mem_filter.mp h).2, hi₀.ne'⟩)
            (fun _ _ _ ↦ vonMangoldt_nonneg)
        _ = Real.log i := vonMangoldt_sum
        _ ≤ Real.log y := Real.log_le_log (by exact_mod_cast hi₀) (by exact_mod_cast hiy)
    _ = y * Real.log y := by simp [nsmul_eq_mul]

private theorem div_le_twice_natDiv {p y : ℕ} (hp : 0 < p) (hpy : p ≤ y) :
    (y : ℝ) / p ≤ 2 * (↑(y / p) : ℝ) := by
  have hq : 1 ≤ y / p := Nat.div_pos hpy hp
  apply (div_le_iff₀ (Nat.cast_pos.mpr hp : 0 < (p : ℝ))).mpr
  exact_mod_cast calc
    y ≤ p * (y / p + 1) := (Nat.lt_mul_div_succ y hp).le
    _ ≤ p * (2 * (y / p)) := Nat.mul_le_mul_left _ (by omega)
    _ = 2 * (y / p) * p := Nat.mul_comm _ _

/-- A prime with at most two forbidden classes costs `dens F p * log p`;
the total cost up to `y` is at most `4 * log y`. -/
theorem prime_cost {F : ℕ → Finset ℕ} {Q : Finset ℕ} {y : ℕ}
    (hy : 2 ≤ y) (hp : ∀ p ∈ Q, p.Prime) (hpy : ∀ p ∈ Q, p ≤ y)
    (h2 : ∀ p ∈ Q, (F p).card ≤ 2) :
    (∑ p ∈ Q, dens F p * Real.log p) ≤ 4 * Real.log y := by
  have hy₀ : 0 < (y : ℝ) := Nat.cast_pos.mpr (by omega)
  apply (mul_le_mul_iff_right₀ hy₀).mp
  calc
    (y : ℝ) * (∑ p ∈ Q, dens F p * Real.log p) =
        ∑ p ∈ Q, (F p).card * ((y : ℝ) / p) * Real.log p := by
      rw [mul_sum]
      exact sum_congr rfl fun p _ ↦ by unfold dens; ring
    _ ≤ ∑ p ∈ Q, (2 * (2 * (↑(y / p) : ℝ))) * Real.log p := by
      refine sum_le_sum fun p h ↦ mul_le_mul_of_nonneg_right ?_ (Real.log_natCast_nonneg p)
      exact mul_le_mul (by exact_mod_cast h2 p h) (div_le_twice_natDiv (hp p h).pos (hpy p h))
        (by positivity) (by norm_num)
    _ = 4 * (∑ p ∈ Q, (↑(y / p) : ℝ) * Real.log p) := by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ ↦ by ring
    _ ≤ 4 * (y * Real.log y) :=
      mul_le_mul_of_nonneg_left (log_cost_multiples hp y) (by norm_num)
    _ = y * (4 * Real.log y) := by ring

end SUpper9

/- # Upper sieve by finite orthogonal projection -/
namespace SUpper9
open Finset

private theorem odds_nonneg_le {F : ℕ → Finset ℕ} {p : ℕ} (h : (F p).card < p) :
    0 ≤ odds F p ∧ odds F p ≤ p := by
  have hp : (0:ℝ) < p := by exact_mod_cast (Nat.zero_le _).trans_lt h
  have h' : (F p).card + 1 ≤ p := h
  have hd : 1 ≤ (p:ℝ) - (F p).card := by exact_mod_cast (show (1:ℤ) ≤ (p:ℤ) - (F p).card by omega)
  have he : odds F p = ((F p).card:ℝ)/((p:ℝ) - (F p).card) := by
    rw [odds, dens, one_sub_div hp.ne', div_div_div_cancel_right₀ hp.ne']
  rw [he]
  have hc : ((F p).card : ℝ) ≤ p := by exact_mod_cast h.le
  exact ⟨div_nonneg (by positivity) (by linarith), (div_le_iff₀ (by linarith : (0:ℝ)<p-(F p).card)).mpr
    (hc.trans (le_mul_of_one_le_right hp.le hd))⟩

private theorem abs_basis_le {F : ℕ → Finset ℕ} {S : Finset ℕ} (h : ∀p∈S,(F p).card<p) (j : ℕ) :
    |basis F S j| ≤ modProd S := by
  rw [basis, Finset.abs_prod, modProd, Nat.cast_prod]
  refine prod_le_prod (fun _ _ => abs_nonneg _) (fun p hp => ?_)
  rw [atom]; split
  · rw [abs_neg, abs_one]; exact_mod_cast Nat.succ_le_of_lt ((Nat.zero_le _).trans_lt (h p hp))
  · rw [abs_of_nonneg (odds_nonneg_le (h p hp)).1]; exact (odds_nonneg_le (h p hp)).2

private theorem prod_pos' {Q : Finset ℕ} (hp : ∀p∈Q,p.Prime) : 0 < modProd Q :=
  prod_pos fun p h => (hp p h).pos

private theorem card_trunc (Q : Finset ℕ) (hp : ∀p∈Q,p.Prime) (D : ℕ) : (trunc Q D).card ≤ D := by
  have hS {S : Finset ℕ} (h : S ∈ trunc Q D) : S ⊆ Q := mem_powerset.mp (mem_filter.mp h).1
  have hi : Set.InjOn modProd (trunc Q D) := by
    intro S h T h' e
    simpa only [modProd, Nat.primeFactors_prod (fun p hpS ↦ hp p (hS h hpS)),
      Nat.primeFactors_prod (fun p hpT ↦ hp p (hS h' hpT))] using congrArg Nat.primeFactors e
  have hsub : (trunc Q D).image modProd ⊆ Icc 1 D := by
    intro d hd; obtain ⟨S,h,rfl⟩ := mem_image.mp hd
    exact mem_Icc.mpr ⟨prod_pos' (fun p hpS => hp p (hS h hpS)), (mem_filter.mp h).2⟩
  have hc := card_le_card hsub
  simpa only [card_image_of_injOn hi, Nat.card_Icc, Nat.add_sub_cancel] using hc

private theorem shift {F : ℕ → Finset ℕ} {S : Finset ℕ} {m : ℕ} (h : ∀p∈S,p∣m) (k j : ℕ) :
    basis F S (k*m+j) = basis F S j := by
  apply prod_congr rfl; intro p hp
  have hd : p ∣ k*m := dvd_mul_of_dvd_right (h p hp) _
  rw [atom, Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, zero_add, Nat.mod_mod, atom]

private theorem gram_upper {F : ℕ → Finset ℕ} {Q S T : Finset ℕ} {D : ℕ}
    (hp : ∀p∈Q,p.Prime) (hc : ∀p∈Q,F p ⊆ range p) (hν : ∀p∈Q,(F p).card<p)
    (hs : S ∈ trunc Q D) (ht : T ∈ trunc Q D) (ℓ : ℕ) :
    (∑ j ∈ range ℓ, basis F S j * basis F T j) ≤
      (ℓ:ℝ)*(if S=T then mass F S else 0) + (D:ℝ)^4 := by
  let M := modProd (S∪T)
  let f j := basis F S j * basis F T j
  let δ := if S=T then mass F S else 0
  have hS := mem_powerset.mp (mem_filter.mp hs).1
  have hT := mem_powerset.mp (mem_filter.mp ht).1
  have hsD : (modProd S:ℝ) ≤ D := by exact_mod_cast (mem_filter.mp hs).2
  have htD : (modProd T:ℝ) ≤ D := by exact_mod_cast (mem_filter.mp ht).2
  have hU := union_subset hS hT
  have hMp : 0 < M := prod_pos' (fun p h => hp p (hU h))
  have hMe : M * modProd (S ∩ T) = modProd S * modProd T := Finset.prod_union_inter
  have hMD : (M:ℝ) ≤ (D:ℝ)^2 := by
    have hi : 1 ≤ modProd (S∩T) := prod_pos' (fun p h => hp p (hS (mem_inter.mp h).1))
    have h : M ≤ modProd S * modProd T := by simpa only [hMe] using Nat.le_mul_of_pos_right M hi
    exact (show (M:ℝ) ≤ (modProd S:ℝ)*modProd T by exact_mod_cast h).trans (by
      rw [sq]; exact mul_le_mul hsD htD (by positivity) (by positivity))
  have hδ : 0 ≤ δ := by dsimp only [δ]; split <;> first | exact prod_nonneg (fun p h => (odds_nonneg_le (hν p (hS h))).1) | rfl
  have hper (k j : ℕ) : f (k*M+j) = f j := by
    dsimp only [f]
    rw [shift (m:=M) (S:=S) (fun p h => dvd_prod_of_mem (fun q:ℕ => q) (mem_union_left T h)) k j,
      shift (m:=M) (S:=T) (fun p h => dvd_prod_of_mem (fun q:ℕ => q) (mem_union_right S h)) k j]
  have hfull (k : ℕ) : (∑j∈range (k*M), f j) = (k:ℝ)*M*δ := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, sum_range_add, ih]
      simp only [hper, Nat.cast_add_one]
      have h := gram_period hp hc hν hS hT
      change (∑j∈range M, f j) = (M:ℝ)*δ at h
      rw [h]; ring
  have hf (j : ℕ) : f j ≤ (D:ℝ)^2 := by
    calc
      _ ≤ |f j| := le_abs_self _
      _ = |basis F S j| * |basis F T j| := abs_mul ..
      _ ≤ (D:ℝ)*D := mul_le_mul ((abs_basis_le (fun p hp => hν p (hS hp)) _).trans hsD)
        ((abs_basis_le (fun p hp => hν p (hT hp)) _).trans htD) (abs_nonneg _) (by positivity)
      _ = _ := (sq _).symm
  have split : ℓ / M * M + ℓ % M = ℓ := Nat.div_add_mod' ..
  have e : ∑j∈range ℓ, f j = (↑(ℓ/M:ℕ):ℝ)*M*δ + ∑j∈range (ℓ%M), f j := by
    conv_lhs => rw [←split, sum_range_add]
    simp only [hfull,hper]
  change (∑j∈range ℓ, f j) ≤ (ℓ:ℝ)*δ+(D:ℝ)^4
  rw [e]
  apply add_le_add
  · apply mul_le_mul_of_nonneg_right _ hδ; exact_mod_cast Nat.div_mul_le_self ℓ M
  · calc
      _ ≤ ∑ _j∈range (ℓ%M), (D:ℝ)^2 := sum_le_sum (fun j _ => hf j)
      _ = (↑(ℓ%M:ℕ):ℝ)*(D:ℝ)^2 := by simp
      _ ≤ (D:ℝ)^2*(D:ℝ)^2 := mul_le_mul_of_nonneg_right
        ((show (↑(ℓ%M:ℕ):ℝ) ≤ M by exact_mod_cast (Nat.mod_lt _ hMp).le).trans hMD) (sq_nonneg _)
      _ = _ := by ring

/-- Upper sieve for at most two canonical bad residues. The truncated orthogonal projection
onto squarefree moduli `≤ y⁸` has mass at least half the complete projection, and CRT on
two such moduli costs at most `y⁴⁸` over all pairs. -/
theorem sieve_upper (Q : Finset ℕ) (F : ℕ → Finset ℕ) {y : ℕ}
    (hP : ∀p∈Q,p.Prime) (hQ : ∀p∈Q,p≤y) (hF : ∀p∈Q,F p⊆range p)
    (h₂ : ∀p∈Q,(F p).card≤2) (hν : ∀p∈Q,(F p).card<p) (ℓ : ℕ) :
    (((range ℓ).filter fun j => ∀p∈Q,j%p ∉ F p).card:ℝ) ≤
      2*(ℓ:ℝ)*vol F Q + (↑(max 2 y):ℝ)^48 := by
  let z := max 2 y
  let D := z^8
  let U := trunc Q D
  let G := part F Q D
  let R := (range ℓ).filter fun j => ∀ p ∈ Q, j % p ∉ F p
  let A (j : ℕ) := ∑S∈U,basis F S j
  have hz : 2≤z := le_max_left ..
  have hD : 1≤D := Nat.one_le_pow _ _ (by omega)
  have hsub {S : Finset ℕ} (h : S∈U) : S⊆Q := mem_powerset.mp (mem_filter.mp h).1
  have hm {S : Finset ℕ} (h : S∈U) : 0 ≤ mass F S := prod_nonneg fun p hS => (odds_nonneg_le (hν p (hsub h hS))).1
  have he : ∅∈U := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simpa only [modProd, prod_empty] using hD⟩
  have hG : 1≤G := by simpa only [G,part,U,mass,prod_empty] using single_le_sum (f:=mass F) (fun _ h => hm h) he
  have htr := trunc_mass (F:=F) hz hP hν (prime_cost hz hP (fun p h => (hQ p h).trans (le_max_right ..)) h₂)
  change 1/2 ≤ G*vol F Q at htr
  have htest (j) (hj : j∈R) : A j=G := by
    apply sum_congr rfl; intro S hS
    apply prod_congr rfl; intro p hp
    exact if_neg ((mem_filter.mp hj).2 p (hsub hS hp))
  have hactual : (R.card:ℝ)*G^2 ≤ ∑j∈range ℓ, (A j)^2 := calc
    _ = ∑_j∈R, G^2 := by simp
    _ = ∑j∈R, (A j)^2 := sum_congr rfl fun j hj => by rw [htest j hj]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun j _ _ => sq_nonneg _
  have hmodel : (∑j∈range ℓ, (A j)^2) ≤ (ℓ:ℝ)*G+(D:ℝ)^6 := by
    calc
      _ = ∑j∈range ℓ, ∑S∈U, ∑T∈U, basis F S j * basis F T j := by
        apply sum_congr rfl; intro j _; simp only [A,sq,sum_mul,mul_sum]; exact sum_comm
      _ = ∑S∈U, ∑T∈U, ∑j∈range ℓ, basis F S j * basis F T j := by
        rw [sum_comm]; exact sum_congr rfl (fun S _ => sum_comm)
      _ ≤ ∑S∈U, ∑T∈U, ((ℓ:ℝ)*(if S=T then mass F S else 0) + (D:ℝ)^4) :=
        sum_le_sum (fun _ hS => sum_le_sum fun _ hT => gram_upper hP hF hν hS hT ℓ)
      _ = (ℓ:ℝ)*G + U.card*(U.card*(D:ℝ)^4) := by
        simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, sum_ite_eq]
        congr 2; exact sum_congr rfl (fun S hS => if_pos hS)
      _ ≤ _ := by
        have hc : (U.card:ℝ) ≤ D := by exact_mod_cast card_trunc Q hP D
        calc
          _ ≤ (ℓ:ℝ)*G + D*((D:ℝ)*(D:ℝ)^4) := by gcongr
          _ = _ := by ring
  have hsum := hactual.trans hmodel
  have hp : 0<G^2 := by positivity
  have hmain : (ℓ:ℝ)*G ≤ (2*(ℓ:ℝ)*vol F Q) * G^2 := by
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htr (show (0:ℝ)≤2*ℓ by positivity))
      (show 0≤G by linarith)
    linarith only [show (2*(ℓ:ℝ)*(1/2))*G ≤ (2*(ℓ:ℝ)*(G*vol F Q))*G from h,
      show (2*(ℓ:ℝ)*(G*vol F Q))*G = 2*(ℓ:ℝ)*vol F Q*G^2 by ring]
  have hrest : (D:ℝ)^6 ≤ (z:ℝ)^48*G^2 := by
    have hD' : (D:ℝ)^6=(z:ℝ)^48 := by simp [D, ← pow_mul]
    rw [hD']; exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hG)
  apply (mul_le_mul_iff_left₀ hp).mp
  exact hsum.trans ((add_le_add hmain hrest).trans_eq (add_mul ..).symm)

end SUpper9

namespace W9
open Finset
/-- The caller-facing coarse form of the orthogonal projection upper sieve. -/
theorem multi_upper (Q : Finset ℕ) (F : ℕ → Finset ℕ) {y : ℕ}
    (hP : ∀ p ∈ Q, p.Prime) (hQ : ∀ p ∈ Q, p ≤ y) (hF : ∀ p ∈ Q, F p ⊆ range p)
    (h₂ : ∀ p ∈ Q, (F p).card ≤ 2) (hν : ∀ p ∈ Q, (F p).card < p) (ℓ : ℕ) :
    (((range ℓ).filter fun j => ∀ p ∈ Q, j % p ∉ F p).card : ℝ) ≤
      4 * (ℓ : ℝ) * (∏ p ∈ Q, (1 - ((F p).card : ℝ) / p)) + ((max 2 y : ℕ) : ℝ) ^ 2000 := by
  apply (SUpper9.sieve_upper Q F hP hQ hF h₂ hν ℓ).trans
  have hv : 0≤SUpper9.vol F Q := prod_nonneg fun p h => sub_nonneg.mpr
    ((div_le_one (by exact_mod_cast (hP p h).pos : (0:ℝ)<p)).mpr (by exact_mod_cast (hν p h).le))
  change 2*(ℓ:ℝ)*SUpper9.vol F Q + _ ≤ 4*(ℓ:ℝ)*SUpper9.vol F Q + _
  apply add_le_add
  · exact mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α:=ℝ) ℓ]) hv
  · apply pow_le_pow_right₀ _ (by omega)
    exact_mod_cast (show 1 ≤ max 2 y from (by omega))
end W9
