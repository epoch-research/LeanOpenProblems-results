import Submission.DoubleSieve

/-!
# Separate estimates for the two counting functions

The two-prime estimate leaves a dichotomy: the opposite section is either
at least a square root up to logarithms, or at most polylogarithmic. In the
second case even the sieve taking account of just 32 fixed points of that
section excludes prime coverage. The constants in the final bound are
absolute; the starting point can depend on the decomposition.
-/

namespace Erdos431
open Finset Real Filter
noncomputable section

variable {A B : Set ℕ} {k : ℕ}

private def seedCost (r : ℕ) :=
  (64:ℝ)^16 * (2 * exp (16 * (log 4 + ∑ p ∈ r.primesLE, 1 / (p:ℝ)))) *
    (3 * (2 + 8 * π^2))

private theorem seed_sieve {r z : ℕ} (hr : 32 ≤ r) (hz : r ≤ z)
    {S U V : Finset ℕ} (hS : #S = 32) (hSr : ∀ s ∈ S, s ≤ r) (hsu : S ⊆ U)
    (hv : V.Nonempty) (hV : ∀ v ∈ V, v ≤ (z^64)^4)
    (h : ∀ p ∈ (z^64).primesLE, ∀ u ∈ U, ∀ v ∈ V, ¬ p ∣ u + v) :
    (#V:ℝ) * (log (↑(z^64 : ℕ)))^16 ≤ seedCost r * (↑(z^64 : ℕ):ℝ)^4 := by
  have hz0 : 0 < z := by omega
  let F := denominators r z (z^128)
  have hF (D : Finset ℕ) (hD : D ∈ F) : D ⊆ z.primesLE \ r.primesLE :=
    mem_powerset.mp (mem_filter.mp hD).1
  have hp (D : Finset ℕ) (hD : D ∈ F) (p : ℕ) (hpd : p ∈ D) : 32 / (p:ℝ) ≤ occ U p := by
    obtain ⟨h1,h2⟩ := mem_sdiff.mp (hF D hD hpd)
    have hpr : r < p := lt_of_not_ge fun he ↦ h2 (Nat.mem_primesLE.mpr
      ⟨he,Nat.prime_of_mem_primesLE h1⟩)
    have hinj : Set.InjOn (fun s : ℕ ↦ (s:ZMod p)) S := by
      intro a ha b hb he
      exact ((ZMod.natCast_eq_natCast_iff ..).mp he).eq_of_lt_of_lt
        ((hSr _ ha).trans_lt hpr) ((hSr _ hb).trans_lt hpr)
    have he : 32 ≤ #(residues U p) := by
      rw [← hS, ← card_image_of_injOn hinj]
      exact card_le_card (image_mono _ hsu)
    exact div_le_div_of_nonneg_right (by exact_mod_cast he) (by positivity)
  have ht := opposing_sieve (by positivity) hv hV h F
    (fun D hD ↦ ((hF D hD).trans sdiff_subset).trans
      (Nat.primesLE_mono (Nat.le_self_pow (by decide) z)))
    (fun D hD ↦ by rw [← pow_mul]; exact (mem_filter.mp hD).2)
  have hsum : (#V:ℝ) * (∑ D ∈ F, ∏ p ∈ D, 32 / (p:ℝ)) ≤
      (3 * (2 + 8 * π^2)) * (↑(z^64 : ℕ):ℝ)^4 := by
    refine le_trans ?_ ht
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun D hd ↦
      prod_le_prod (fun p _ ↦ by positivity) (hp D hd)) (by positivity)
  let E := 2 * exp (16 * (log 4 + ∑ p ∈ r.primesLE, 1 / (p:ℝ)))
  have he : 0 ≤ E := by unfold E; positivity
  have hm : (log z)^16 ≤ E * (∑ D ∈ F, ∏ p ∈ D, 32 / (p:ℝ)) := sieve_mass hr hz
  change _ ≤ (64:ℝ)^16 * E * (3 * (2 + 8 * π^2)) * _
  conv_lhs => rw [Nat.cast_pow,log_pow, mul_pow]
  have h64 : ((64:ℕ):ℝ) = 64 := by norm_num
  rw [h64]
  linarith only [mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg #V),
    mul_le_mul_of_nonneg_left hsum he]

theorem doubleConst_pos : 0 < doubleConst := by unfold doubleConst; positivity

private theorem section_numeric {m n y L C : ℝ}
    (hy : 0 < y) (hm : 0 < m) (hn : 0 < n) (hl : 0 < L) (hc : 0 < C)
    (hl' : 32^2 * C * doubleConst < L^8)
    (hprod : y^4 ≤ 32 * m * n * L)
    (hpair : n * min m y ^ 2 ≤ doubleConst * y^4 * L^6)
    (hseed : n * L^16 ≤ C * y^4) : n ≤ doubleConst * y^2 * L^6 := by
  rcases le_total y m with h | h
  · rw [min_eq_right h] at hpair
    apply le_of_mul_le_mul_right _ (pow_pos hy 2)
    linarith only [hpair]
  rw [min_eq_left h] at hpair
  have hD := doubleConst_pos
  have hb : m ≤ 32 * doubleConst * L^7 := by
    apply le_of_mul_le_mul_right _ (mul_pos hn hm)
    linarith only [hpair, mul_le_mul_of_nonneg_right hprod
      (show 0 ≤ doubleConst * L^6 by positivity)]
  have ha : L^16 ≤ 32 * C * m * L := by
    apply le_of_mul_le_mul_left _ hn
    linarith only [hseed, mul_le_mul_of_nonneg_left hprod hc.le]
  exfalso
  linarith only [ha, mul_le_mul_of_nonneg_left hb (mul_pos hc hl).le,
    mul_lt_mul_of_pos_right hl' (pow_pos hl 8)]

/-- A scale-independent constant for perfect fourth-power sections. -/
private def sectionConst : ℝ := 3 + 2 * doubleConst

private theorem sectionConst_pos : 0 < sectionConst := by
  unfold sectionConst; have := doubleConst_pos; positivity

private theorem Decomposition.section_power (h : Decomposition A B k) (hA : A.Infinite) :
    ∀ᶠ z : ℕ in atTop, (#(sectionLe B ((z^64)^4)) : ℝ) ≤
      sectionConst * (↑(z^64:ℕ):ℝ)^2 * (log ↑(z^64:ℕ))^6 := by
  obtain ⟨S, hSA, hS⟩ := hA.exists_subset_card_eq 32
  let r := 32 + S.sup id
  have hr : 32 ≤ r := Nat.le_add_right _ _
  have hSr (s : ℕ) (hs : s ∈ S) : s ≤ r :=
    (le_sup (f := id) hs).trans (Nat.le_add_left _ _)
  have hyz := tendsto_pow_atTop (α := ℕ) (n := 64) (by decide)
  have hxz := (tendsto_pow_atTop (α := ℕ) (n := 4) (by decide)).comp hyz
  have hlz := tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hyz)
  have hlz' := (tendsto_pow_atTop (α := ℝ) (n := 8) (by decide)).comp hlz
  filter_upwards [eventually_ge_atTop r, hyz.eventually (eventually_ge_atTop k),
    hyz.eventually eventually_prime_lower, hxz.eventually h.many_pairs,
    hlz.eventually (eventually_ge_atTop 1), hlz'.eventually (eventually_gt_atTop
      (32^2 * seedCost r * doubleConst))] with z hz hk hp hprod hl hl'
  let y := z^64
  let U := sectionLe A (y^4)
  let W := sectionLe B (y^4)
  let V := W \ range (y^2 + 1)
  have hzy : z ≤ y := Nat.le_self_pow (by decide) _
  have hy : 2 ≤ y := by omega
  have hsu : S ⊆ U := fun s hs ↦ mem_sectionLe.mpr
    ⟨((((hSr _ hs).trans hz).trans hzy).trans (Nat.le_self_pow (by decide) _)), hSA hs⟩
  have hu : U.Nonempty := (card_pos.mp (by omega : 0 < #S)).mono hsu
  have hU (u : ℕ) (hu : u ∈ U) := (mem_sectionLe.mp hu).1
  have hV (v : ℕ) (hv : v ∈ V) := (mem_sectionLe.mp (mem_sdiff.mp hv).1).1
  have hcross (p : ℕ) (hp : p ∈ y.primesLE) (u : ℕ) (hu : u ∈ U) (v : ℕ) (hv : v ∈ V) :
      ¬ p ∣ u + v := by
    obtain ⟨hw,hh⟩ := mem_sdiff.mp hv
    have hy' := Nat.le_self_pow (by decide : 2 ≠ 0) y
    have hv' : y^2 + 1 ≤ v := le_of_not_gt (fun h ↦ hh (mem_range.mpr h))
    have hk' : k ≤ y := hk
    have hpy := Nat.le_of_mem_primesLE hp
    exact h.avoid (mem_sectionLe.mp hu).2 (mem_sectionLe.mp hw).2
      (Nat.prime_of_mem_primesLE hp).one_lt (by omega) (by omega)
  have hcard : #W ≤ #V + (y^2 + 1) := by
    have he := le_card_sdiff (range (y^2 + 1)) W
    rw [card_range] at he
    unfold V
    omega
  have hy0 : (0:ℝ) < y := Nat.cast_pos.mpr (by omega)
  change 1 ≤ log y at hl
  change 32^2 * seedCost r * doubleConst < (log y)^8 at hl'
  have hl0 : 0 < log y := by linarith
  change (#W:ℝ) ≤ sectionConst * (y:ℝ)^2 * (log y)^6
  have hD := doubleConst_pos
  by_cases hv : y^2 + 1 ≤ #V
  · have hW : (#W:ℝ) ≤ 2 * #V := by exact_mod_cast (by omega : #W ≤ 2 * #V)
    have hv' : V.Nonempty := card_pos.mp (by omega)
    have hcount : (y:ℝ)^4 ≤ 32 * #U * #V * log y := by
      change log 2 / 2 * ↑(y^4 : ℕ) ≤ (#U:ℝ) * #W * log ↑(y^4:ℕ) at hprod
      rw [Nat.cast_pow, log_pow] at hprod
      push_cast at hprod
      have h2 : (1:ℝ) / 2 ≤ log 2 := by
        have hh := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
        norm_num at hh ⊢; exact hh
      linarith only [hprod, mul_le_mul_of_nonneg_right h2 (show 0 ≤ (y:ℝ)^4 by positivity),
        mul_le_mul_of_nonneg_left hW (show 0 ≤ (#U:ℝ) * log y by positivity)]
    have hh := double_sieve hy hl hp hu hU hv' hV hcross
    have hs := seed_sieve hr hz hS hSr hsu hv' hV hcross
    have hb := section_numeric hy0 (Nat.cast_pos.mpr (card_pos.mpr hu))
      (Nat.cast_pos.mpr (card_pos.mpr hv')) hl0 (show 0 < seedCost r by unfold seedCost; positivity)
      hl' hcount hh hs
    unfold sectionConst
    linarith only [hW,hb,show 0 ≤ (y:ℝ)^2 * (log y)^6 by positivity]
  · have hW : (#W:ℝ) ≤ 3 * (y:ℝ)^2 := by
      exact_mod_cast (by have := Nat.le_self_pow (by decide : 2 ≠ 0) y; omega : #W ≤ 3 * y^2)
    apply hW.trans
    have hle : 3 ≤ sectionConst := by unfold sectionConst; linarith
    rw [← mul_one (3 * (y:ℝ)^2)]
    gcongr
    exact one_le_pow₀ hl

/-- An absolute counting constant for the summands. -/
def sizeBound : ℝ := sectionConst * 2^128

theorem sizeBound_pos : 0 < sizeBound := by
  have := sectionConst_pos; unfold sizeBound; positivity

private theorem power_bracket {x : ℕ} (hx : 2^256 < x) :
    ∃ z : ℕ, x ≤ (z^64)^4 ∧ z^64 ≤ x ∧ (↑(z^64:ℕ):ℝ)^2 ≤ 2^128 * √x := by
  have he : ∃ z : ℕ, x ≤ z^256 := ⟨x, Nat.le_self_pow (by decide) _⟩
  let z := Nat.find he
  have hl : x ≤ z^256 := Nat.find_spec he
  have hz : 2 < z := lt_of_not_ge fun h ↦ not_le_of_gt hx (hl.trans (Nat.pow_le_pow_left h 256))
  have hsmall : (z-1)^256 < x := lt_of_not_ge (Nat.find_min he (by change z-1 < z; omega))
  have hzz : z ≤ (z-1)^4 := calc
    z ≤ 2 * (z - 1) := by omega
    _ ≤ (z-1) * (z-1) := Nat.mul_le_mul_right _ (by omega)
    _ = (z-1)^2 := (sq _).symm
    _ ≤ (z-1)^4 := Nat.pow_le_pow_right (by omega) (by decide)
  refine ⟨z, by rw [← pow_mul]; exact hl, ?_, ?_⟩
  · apply (Nat.pow_le_pow_left hzz _).trans
    rw [← pow_mul]
    exact hsmall.le
  have h1 : (z:ℝ) ≤ 2 * ↑(z-1:ℕ) := by exact_mod_cast (by omega : z ≤ 2 * (z-1))
  have h2 : ((↑(z-1:ℕ):ℝ)^128)^2 ≤ x := by
    rw [← pow_mul]; exact_mod_cast hsmall.le
  rw [Nat.cast_pow, ← pow_mul, show 64 * 2 = 128 by decide]
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) h1 _).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (le_sqrt_of_sq_le h2) (by positivity)

/-- Separate upper bound, assuming just that the other summand is infinite. -/
theorem Decomposition.section_upper (h : Decomposition A B k) (hA : A.Infinite) :
    ∀ᶠ x : ℕ in atTop, (#(sectionLe B x) : ℝ) ≤ sizeBound * √x * (log x)^6 := by
  obtain ⟨r,hr⟩ := eventually_atTop.mp (h.section_power hA)
  filter_upwards [eventually_gt_atTop (2^256:ℕ), eventually_ge_atTop (r^256)] with x hx hxr
  obtain ⟨z, hz, hzx, hs⟩ := power_bracket hx
  have hrz : r ≤ z := (Nat.pow_le_pow_iff_left (n:=256) (by decide)).mp
    (hxr.trans (by rw [← pow_mul] at hz; exact hz))
  have hz' : 0 < z := by
    by_contra! h
    have : z = 0 := by omega
    simp [this] at hz
    omega
  have hsub : sectionLe B x ⊆ sectionLe B ((z^64)^4) := fun y hy ↦
    mem_sectionLe.mpr ⟨(mem_sectionLe.mp hy).1.trans hz,(mem_sectionLe.mp hy).2⟩
  refine (Nat.cast_le.mpr (card_le_card hsub)).trans ((hr z hrz).trans ?_)
  have hl : log ↑(z^64:ℕ) ≤ log x := log_le_log (by positivity) (by exact_mod_cast hzx)
  have hcn := sectionConst_pos
  have hl' := pow_le_pow_left₀ (log_natCast_nonneg _) hl 6
  unfold sizeBound
  rw [mul_assoc sectionConst _ (√x)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hs hcn.le) hl' (by positivity) (by positivity)

/-- Complementary lower bound from prime coverage and the upper bound. -/
theorem Decomposition.section_lower (h : Decomposition A B k) (hA : A.Infinite) :
    ∀ᶠ x : ℕ in atTop, log 2 / 2 * √x ≤
      sizeBound * (#(sectionLe A x):ℝ) * (log x)^7 := by
  filter_upwards [h.many_pairs, h.section_upper hA, eventually_gt_atTop 0] with x hc hu hx
  have hx' : 0 < (x:ℝ) := by exact_mod_cast hx
  have hL := log_natCast_nonneg x
  apply le_of_mul_le_mul_left _ (sqrt_pos_of_pos hx')
  rw [mul_left_comm, ← sq, sq_sqrt hx'.le]
  exact hc.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)) hL).trans
    (le_of_eq (by ring)))

end
end Erdos431
