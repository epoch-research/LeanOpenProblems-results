import Submission.Discrete

/-!
# The large sieve in Ramanujan form

On a grid of size `m` divisible by all the denominators in use, group
the Fourier samples by reduced denominator. For squarefree denominators
those groups give precisely the forms `ramForm`.
-/

namespace Erdos431
open Finset Real
noncomputable section

variable {m q X Q : ℕ} {D : Finset ℕ}

def denom (m j : ℕ) : ℕ := m / m.gcd j

def shell (m : ℕ) (D : Finset ℕ) : Finset ℕ :=
  (range m).filter fun j ↦ denom m j = ∏ p ∈ D, p

def grid (m q : ℕ) := (range m).filter fun j ↦ m ∣ q * j

theorem denom_dvd (hm : 0 < m) (j q : ℕ) :
    denom m j ∣ q ↔ m ∣ q * j := by
  have hg := Nat.gcd_pos_of_pos_left j hm
  have hc := Nat.coprime_div_gcd_div_gcd hg
  have h : m ∣ q * j ↔ m / m.gcd j ∣ q * (j / m.gcd j) := by
    conv_rhs => rw [← Nat.mul_dvd_mul_iff_left hg, Nat.mul_div_cancel' (Nat.gcd_dvd_left m j),
      mul_left_comm, Nat.mul_div_cancel' (Nat.gcd_dvd_right m j)]
  rw [h]
  exact ⟨fun hd ↦ dvd_mul_of_dvd_left hd _, hc.dvd_of_dvd_mul_right⟩

private theorem factors_pos (hD : ∀ p ∈ D, p.Prime) : 0 < ∏ p ∈ D, p :=
  prod_pos fun _ hp ↦ (hD _ hp).pos

private theorem factors_coprime (hD : ∀ p ∈ D, p.Prime) {p : ℕ}
    (hp : p.Prime) (hpD : p ∉ D) : p.Coprime (∏ i ∈ D, i) := by
  apply hp.coprime_iff_not_dvd.mpr
  intro h
  apply hpD
  rw [← Nat.primeFactors_prod hD]
  exact Nat.mem_primeFactors.mpr ⟨hp, h, (factors_pos hD).ne'⟩

private theorem factors_sqfree (hD : ∀ p ∈ D, p.Prime) : Squarefree (∏ p ∈ D, p) := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert p D hp ih =>
    have hp' := hD p (mem_insert_self _ _)
    have hD' (i : ℕ) (hi : i ∈ D) := hD i (mem_insert_of_mem hi)
    rw [prod_insert hp, Nat.squarefree_mul (factors_coprime hD' hp' hp)]
    exact ⟨hp'.squarefree, ih hD'⟩

private theorem hit_prod (hD : ∀ p ∈ D, p.Prime) (u v : ℕ) :
    ∏ p ∈ D, hit u v p = hit u v (∏ p ∈ D, p) := by
  induction D using Finset.induction_on with
  | empty => rw [prod_empty, prod_empty, hit, if_pos (Subsingleton.elim _ _)]
  | @insert p D hp ih =>
    have hp' := hD p (mem_insert_self _ _)
    have hD' (i : ℕ) (hi : i ∈ D) := hD i (mem_insert_of_mem hi)
    rw [prod_insert hp, prod_insert hp, ih hD']
    simp only [hit, ZMod.natCast_eq_natCast_iff,
      ← Nat.modEq_and_modEq_iff_modEq_mul (factors_coprime hD' hp' hp)]
    split_ifs <;> norm_num <;> grind

private theorem shell_disjoint (m : ℕ) (F : Finset (Finset ℕ))
    (hF : ∀ S ∈ F, ∀ p ∈ S, p.Prime) : (↑F : Set (Finset ℕ)).PairwiseDisjoint (shell m) := by
  intro D hD E hE hne
  apply disjoint_left.mpr
  intro j hd he
  have h := (mem_filter.mp hd).2.symm.trans (mem_filter.mp he).2
  exact hne ((Nat.primeFactors_prod (hF D hD)).symm.trans
    ((congrArg Nat.primeFactors h).trans (Nat.primeFactors_prod (hF E hE))))

private theorem grid_eq (hm : 0 < m) (hD : ∀ p ∈ D, p.Prime) :
    grid m (∏ p ∈ D, p) = D.powerset.biUnion (shell m) := by
  ext j
  simp only [grid, shell, mem_filter, mem_biUnion, mem_powerset, ← denom_dvd hm]
  constructor
  · rintro ⟨hj, hd⟩
    have hsq := Squarefree.squarefree_of_dvd hd (factors_sqfree hD)
    exact ⟨_, (Nat.primeFactors_mono hd (factors_pos hD).ne').trans
      (Nat.primeFactors_prod hD).le, hj, (Nat.prod_primeFactors_of_squarefree hsq).symm⟩
  · rintro ⟨E, he, hj, h⟩
    exact ⟨hj, h.symm ▸ prod_dvd_prod_of_subset E D (fun p ↦ p) he⟩

private theorem trig_scale (hm : 0 < m) (hq : q ∣ m) (U : Finset ℕ)
    (f : ℕ → ℂ) (a : ℕ) : trig U f m (m / q * a) = trig U f q a := by
  have hq' : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_zero_of_dvd_ne_zero hm.ne' hq)
  have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hdiv : ((m / q : ℕ) : ℂ) * q = m := by exact_mod_cast Nat.div_mul_cancel hq
  have h : root m ^ (m / q) = root q := by
    unfold root
    rw [← Complex.exp_nat_mul]
    congr 1
    field_simp
    rw [← hdiv]
  unfold trig
  refine sum_congr rfl fun u _ ↦ ?_
  rw [pow_mul, ← pow_mul (root m) u, mul_comm u, pow_mul, h]

theorem grid_formula (hm : 0 < m) (hq : q ∣ m) : grid m q = (range q).image (m / q * ·) := by
  have hp : 0 < q := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hm.ne' hq)
  have hc : 0 < m / q := Nat.div_pos (Nat.le_of_dvd hm hq) hp
  ext j
  rw [grid, mem_filter, mem_range, mem_image, ← Nat.mul_dvd_mul_iff_left hp]
  have hiff : m ∣ q * j ↔ m / q ∣ j := by
    conv_rhs => rw [← Nat.mul_dvd_mul_iff_left hp, Nat.mul_div_cancel' hq]
  rw [Nat.mul_dvd_mul_iff_left hp, hiff]
  constructor
  · rintro ⟨hlt, a, rfl⟩
    refine ⟨a, mem_range.mpr (Nat.lt_of_mul_lt_mul_left (a := m / q) ?_), rfl⟩
    rwa [Nat.div_mul_cancel hq]
  · rintro ⟨a, ha, rfl⟩
    exact ⟨(Nat.mul_lt_mul_of_pos_left (mem_range.mp ha) hc).trans_eq
      (Nat.div_mul_cancel hq), dvd_mul_right _ _⟩

private theorem grid_sum (hm : 0 < m) (hq : q ∣ m) (U : Finset ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ grid m q, ‖trig U (fun u ↦ f u) m j‖^2 =
      (q : ℝ) * ∑ u ∈ U, ∑ v ∈ U, f u * f v * hit u v q := by
  have hp : 0 < q := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hm.ne' hq)
  have hc : 0 < m / q := Nat.div_pos (Nat.le_of_dvd hm hq) hp
  have h := grid_formula hm hq
  rw [h, sum_image (fun _ _ _ _ ↦ Nat.eq_of_mul_eq_mul_left hc)]
  simp_rw [trig_scale hm hq]
  apply Complex.ofReal_injective
  rw [trig_sum hp]
  simp

private theorem ram_sum (hD : ∀ p ∈ D, p.Prime) (U : Finset ℕ) (f : ℕ → ℝ) :
    ∑ E ∈ D.powerset, ramForm U f E =
      ((∏ p ∈ D, p : ℕ) : ℝ) * ∑ u ∈ U, ∑ v ∈ U, f u * f v * hit u v (∏ p ∈ D, p) := by
  unfold ramForm
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun v _ ↦ ?_
  rw [← mul_sum, ← Finset.prod_add_one]
  simp only [sub_add_cancel, prod_mul_distrib, hit_prod hD, Nat.cast_prod]
  ring

theorem shell_sum (hm : 0 < m) (hD : ∀ p ∈ D, p.Prime) (hd : (∏ p ∈ D, p) ∣ m)
    (U : Finset ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ shell m D, ‖trig U (fun u ↦ f u) m j‖^2 = ramForm U f D := by
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    have hE (E : Finset ℕ) (he : E ∈ D.powerset) (p : ℕ) (hp : p ∈ E) :=
      hD p (mem_powerset.mp he hp)
    have h := (grid_sum hm hd U f).trans (ram_sum hD U f).symm
    rw [grid_eq hm hD, sum_biUnion (shell_disjoint _ _ hE)] at h
    have hmem : D ∈ D.powerset := mem_powerset.mpr (Subset.refl _)
    rw [← sum_erase_add _ _ hmem, ← sum_erase_add _ (ramForm U f) hmem] at h
    apply add_left_cancel (a := ∑ E ∈ D.powerset.erase D, ramForm U f E)
    refine Eq.trans ?_ h
    congr 1
    refine sum_congr rfl fun E he ↦ ?_
    obtain ⟨hne,he⟩ := mem_erase.mp he
    exact (ih E (ssubset_of_subset_of_ne (mem_powerset.mp he) hne) (hE E he)
      ((prod_dvd_prod_of_subset E D (fun p ↦ p) (mem_powerset.mp he)).trans hd)).symm

private theorem shells_spaced {k : ℕ} (hm : 0 < m) (hk : Q^2 * k ≤ m)
    (F : Finset (Finset ℕ)) (hF : ∀ D ∈ F, ∀ p ∈ D, p.Prime)
    (hQ : ∀ D ∈ F, (∏ p ∈ D, p) ≤ Q) : Spaced (F.biUnion (shell m)) m k := by
  have h (j : ℕ) (hj : j ∈ F.biUnion (shell m)) :
      j < m ∧ ∃ r : ℕ, 0 < r ∧ r ≤ Q ∧ m ∣ r * j := by
    obtain ⟨D, hd, hj⟩ := mem_biUnion.mp hj
    obtain ⟨hlt, he⟩ := mem_filter.mp hj
    exact ⟨mem_range.mp hlt, _, factors_pos (hF D hd), hQ D hd,
      (denom_dvd hm j _).mp (dvd_of_eq he)⟩
  have hgap (i j : ℕ) (hi : i ∈ F.biUnion (shell m)) (hij : i < j)
      (r : ℕ) (hr : 0 < r) (hrQ : r ≤ Q) (hd : m ∣ r*j) : i+k ≤ j := by
    obtain ⟨_, q, hq, hqQ, hqj⟩ := h _ hi
    have hd' : m ∣ q*r*(j-i) := by
      rw [Nat.mul_sub, mul_assoc, mul_right_comm q r i, mul_comm (q*i) r]
      exact Nat.dvd_sub (dvd_mul_of_dvd_right hd _) (dvd_mul_of_dvd_right hqj _)
    have he : q*r*k ≤ q*r*(j-i) := calc
      _ ≤ Q^2 * k := Nat.mul_le_mul_right k (by rw [sq]; exact Nat.mul_le_mul hqQ hrQ)
      _ ≤ m := hk
      _ ≤ _ := Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos hq hr) (by omega)) hd'
    have := Nat.le_of_mul_le_mul_left he (Nat.mul_pos hq hr)
    omega
  constructor
  · intro j hj
    obtain ⟨hj', r, hr, hrQ, _⟩ := h j hj
    exact hgap j m hj hj' r hr hrQ (dvd_mul_left m r)
  · intro i hi j hj hij
    obtain ⟨_, r, hr, hrQ, hd⟩ := h j hj
    exact hgap i j hi hij r hr hrQ hd

/-- Large sieve for any collection of squarefree denominators not exceeding `Q`. -/
theorem large_sieve (U : Finset ℕ) (f : ℕ → ℝ) (hU : ∀ u ∈ U, u ≤ X)
    (F : Finset (Finset ℕ)) (hF : ∀ D ∈ F, ∀ p ∈ D, p.Prime)
    (hQ : ∀ D ∈ F, (∏ p ∈ D, p) ≤ Q) :
    ∑ D ∈ F, ramForm U f D ≤
      (2 + 8 * π^2) * ((X : ℝ) + 1 + Q^2) * ∑ u ∈ U, (f u)^2 := by
  let k := Q.factorial
  let m := (X + 1 + Q^2) * k
  have hk : 0 < k := Nat.factorial_pos _
  have hXm : X < m := lt_of_lt_of_le (show X < X+1+Q^2 by omega)
    (Nat.le_mul_of_pos_right _ hk)
  have hm := (Nat.zero_le _).trans_lt hXm
  have hd (D : Finset ℕ) (h : D ∈ F) : (∏ p ∈ D, p) ∣ m :=
    dvd_mul_of_dvd_right (Nat.dvd_factorial (factors_pos (hF D h)) (hQ D h)) _
  have hsp := shells_spaced hm (k := k) (Nat.mul_le_mul_right k (by omega : Q^2 ≤ X + 1 + Q^2)) F hF hQ
  have hX : k * X ≤ m := by rw [mul_comm]; exact Nat.mul_le_mul_right k (by omega : X ≤ X + 1 + Q^2)
  have hs := trig_sampling hm hk hXm hX hsp U (fun u ↦ f u) hU
  rw [sum_biUnion (shell_disjoint _ _ hF)] at hs
  have he (D : Finset ℕ) (h : D ∈ F) := shell_sum hm (hF D h) (hd D h) U f
  rw [sum_congr rfl he] at hs
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hk : (0:ℝ) < k)
  refine hs.trans (le_of_eq ?_)
  simp only [m, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]
  ring

/-- The same bound applies to simultaneous amplification of centered correlations. -/
theorem centered_sieve {U : Finset ℕ} (hu : U.Nonempty) (f : ℕ → ℝ) (hU : ∀ u ∈ U, u ≤ X)
    (F : Finset (Finset ℕ)) (hF : ∀ D ∈ F, ∀ p ∈ D, p.Prime)
    (hQ : ∀ D ∈ F, (∏ p ∈ D, p) ≤ Q) (W : Finset (Finset ℕ)) :
    ∑ J ∈ W, corr U f J * totalGain U F J ≤
      (2 + 8 * π^2) * ((X : ℝ) + 1 + Q^2) * ∑ u ∈ U, (f u)^2 :=
  (corr_amp hu F hF f W).trans (large_sieve U f hU F hF hQ)

end
end Erdos431
