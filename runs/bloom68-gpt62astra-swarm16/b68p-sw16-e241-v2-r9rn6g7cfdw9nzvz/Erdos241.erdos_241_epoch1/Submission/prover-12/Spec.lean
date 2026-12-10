import FormalConjecturesUtil
import Submission.Bose
import Submission.PrimeGap
import Submission.OrderedDiff
import Submission.CompletionBound
import Submission.QuadraticCompletion
import Submission.SingerGap

/-!
# Erdős Problem 241

*References:*
- [erdosproblems.com/30](https://www.erdosproblems.com/30)
- [erdosproblems.com/241](https://www.erdosproblems.com/241)
- [BoCh62] Bose, R. C. and Chowla, S., Theorems in the additive theory of numbers. Comment. Math.
  Helv. (1962/63), 141-147.
- [Gr01] Green, Ben, The number of squares and {$B_h[g]$} sets. Acta Arith. (2001), 365-390.
- [Gu04] Guy, Richard K., Unsolved problems in number theory. (2004), xviii+437.
- [Wh24] White, Ethan Patrick, An optimal $L^2$ autoconvolution inequality. Canad. Math. Bull.
  67 (2024), 108-121. [doi:10.4153/S0008439523000565](https://doi.org/10.4153/S0008439523000565)
-/

open Filter Finset
open scoped Asymptotics

namespace Erdos241

/--
Let $f(N)$ be the maximum size of $A\subseteq \{1,\ldots,N\}$ such that the sums $a+b+c$ with
$a,b,c\in A$ are all distinct (aside from the trivial coincidences).

Formalization note: this is generalized to allow for different $r$.
-/
noncomputable def f (N r : ℕ) : ℕ :=
  open scoped Classical in
  letI candidates := (Icc 1 N).powerset.filter (fun A ↦
    ∀ m₁ m₂ : Multiset ℕ,
      m₁.card = r → m₂.card = r →
      (∀ x ∈ m₁, x ∈ A) → (∀ x ∈ m₂, x ∈ A) →
      m₁.sum = m₂.sum → m₁ = m₂)
  candidates.sup card

/-- Every admissible set contributes its cardinality to the supremum defining `f`. -/
private theorem card_le_f_of_uniqueSums {N r : ℕ} {A : Finset ℕ}
    (hA : A ⊆ Icc 1 N) (hu : UniqueSums A r) : A.card ≤ f N r := by
  classical
  unfold f
  exact Finset.le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_powerset.mpr hA, hu⟩)

/-- The Bose–Chowla construction gives the asymptotic lower bound for every `r ≥ 2`. -/
theorem eventually_lower_f {r : ℕ} (hr : 2 ≤ r) (c : ℝ) (hc₀ : 0 < c) (hc₁ : c < 1) :
    ∀ᶠ N : ℕ in atTop, c * (N : ℝ) ^ ((1 : ℝ) / (r : ℝ)) ≤ (f N r : ℝ) := by
  have hr₀ : 0 < r := by omega
  have hroot : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ ((1 : ℝ) / (r : ℝ))) atTop atTop :=
    (tendsto_rpow_atTop (div_pos zero_lt_one (Nat.cast_pos.mpr hr₀))).comp
      tendsto_natCast_atTop_atTop
  filter_upwards [hroot.eventually (PrimeGap.eventually_exists_prime_between hc₀ hc₁)] with N hN
  obtain ⟨p, hp, hlow, hhigh⟩ := hN
  have hpow : (p : ℝ) ^ r ≤ (N : ℝ) := by
    simpa only [one_div, Real.rpow_inv_natCast_pow (Nat.cast_nonneg N) hr₀.ne'] using
      pow_le_pow_left₀ (Nat.cast_nonneg p : 0 ≤ (p : ℝ)) hhigh.le r
  have hfit : p ^ r ≤ N := by exact_mod_cast hpow
  obtain ⟨A, hA, hcard, hu⟩ := exists_BoseChowla_prime p r hp hr
  have hsub : A ⊆ Icc 1 N := hA.trans (Icc_subset_Icc_right ((Nat.sub_le _ _).trans hfit))
  have hf : p ≤ f N r := hcard ▸ card_le_f_of_uniqueSums hsub hu
  exact hlow.le.trans (by exact_mod_cast hf)

/-- The lower bound in Erdős problem 241. -/
theorem eventually_lower_f_three (c : ℝ) (hc₀ : 0 < c) (hc₁ : c < 1) :
    ∀ᶠ N : ℕ in atTop, c * (N : ℝ) ^ ((1 : ℝ) / 3) ≤ (f N 3 : ℝ) :=
  eventually_lower_f (r := 3) (by decide) c hc₀ hc₁

/-- For `r ≥ 2`, the asymptotic equivalence is equivalent to just its upper bound. -/
theorem isEquivalent_f_iff_upper {r : ℕ} (hr : 2 ≤ r) :
    ((fun N : ℕ ↦ (f N r : ℝ)) ~[atTop] (fun N : ℕ ↦ (N : ℝ) ^ ((1 : ℝ) / (r : ℝ)))) ↔
      ∀ c : ℝ, 1 < c → ∀ᶠ N : ℕ in atTop,
        (f N r : ℝ) ≤ c * (N : ℝ) ^ ((1 : ℝ) / (r : ℝ)) := by
  have hpos : ∀ᶠ N : ℕ in atTop, 0 < (N : ℝ) ^ ((1 : ℝ) / (r : ℝ)) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _
  rw [Asymptotics.isEquivalent_iff_tendsto_one (hpos.mono fun _ hN ↦ hN.ne')]
  constructor
  · intro h c hc
    filter_upwards [hpos, h.eventually_le_const hc] with N hp hN
    exact (div_le_iff₀ hp).mp hN
  · intro hupper
    -- Squeeze the ratio inside each open interval `(a,b)` about 1.
    apply tendsto_order_unbounded (exists_gt _) (exists_lt _)
    intro a b ha hb
    obtain ⟨c, hac, hc₁⟩ := exists_between (max_lt ha zero_lt_one)
    obtain ⟨d, hd₁, hdb⟩ := exists_between hb
    have hc₀ : 0 < c := (le_max_right a 0).trans_lt hac
    filter_upwards [hpos, eventually_lower_f hr c hc₀ hc₁, hupper d hd₁] with N hp hl hu
    exact ⟨((le_max_left a 0).trans_lt hac).trans_le ((le_div_iff₀ hp).mpr hl),
      ((div_le_iff₀ hp).mpr hu).trans_lt hdb⟩

/-- Erdős problem 241 is exactly the remaining upper estimate for `r = 3`. -/
theorem erdos_241_iff_upper :
    ((fun N ↦ (f N 3 : ℝ)) ~[atTop] (fun N ↦ (N : ℝ) ^ ((1 : ℝ) / 3))) ↔
      ∀ c : ℝ, 1 < c → ∀ᶠ N : ℕ in atTop,
        (f N 3 : ℝ) ≤ c * (N : ℝ) ^ ((1 : ℝ) / 3) :=
  isEquivalent_f_iff_upper (r := 3) (by decide)

open scoped Topology

/-- `f N r` is attained by an admissible subset of the interval. -/
theorem exists_uniqueSums_card_eq_f (N r : ℕ) :
    ∃ A : Finset ℕ, A ⊆ Icc 1 N ∧ UniqueSums A r ∧ A.card = f N r := by
  classical
  let C := (Icc 1 N).powerset.filter fun A ↦ UniqueSums A r
  have hne : C.Nonempty := by
    refine ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),?_⟩⟩
    intro m n _ _ hm hn _
    have he : ∀ s : Multiset ℕ, (∀ x ∈ s, x ∈ (∅ : Finset ℕ)) → s = 0 := by
      intro s h
      by_contra hne
      obtain ⟨z,hz⟩ := Multiset.exists_mem_of_ne_zero hne
      exact notMem_empty z (h z hz)
    rw [he m hm, he n hn]
  obtain ⟨A,hA,he⟩ := exists_mem_eq_sup C hne Finset.card
  obtain ⟨hs,hu⟩ := mem_filter.mp hA
  exact ⟨A,mem_powerset.mp hs,hu,he.symm⟩

/-- A quantitative upper bound from the smoothed positive-gap test. -/
theorem f_cube_le_four (N : ℕ) : f N 3 ^ 3 ≤ 4*N + 7*(f N 3)^2 := by
  obtain ⟨A,hA,hu,e⟩ := exists_uniqueSums_card_eq_f N 3
  simpa only [← e] using OrderedDiff.finite_cube_four hu hA

/-- Uniform finite root bound. -/
theorem f_le_cube_root_add (N : ℕ) :
    (f N 3 : ℝ) ≤ (4*(N : ℝ)) ^ ((1 : ℝ) / 3) + 7 := by
  let x : ℝ := f N 3
  let r : ℝ := (4*(N : ℝ)) ^ ((1 : ℝ) / 3)
  have hr : 0 ≤ r := Real.rpow_nonneg (by positivity) _
  have hr3 : r^3 = 4*N := by
    simpa only [r, one_div, Nat.cast_ofNat] using Real.rpow_inv_natCast_pow (show (0:ℝ)≤4*N by positivity) (by decide : (3:ℕ) ≠ 0)
  have h : x^3 ≤ 4*(N : ℝ) + 7*x^2 := by dsimp [x]; exact_mod_cast f_cube_le_four N
  change x ≤ r + 7
  by_contra! bad
  have hxpos : 0 < x := by linarith
  have h1 : 4*N < x^2*(x-7) := by nlinarith [mul_pos (sq_pos_of_pos hxpos) (sub_pos.mpr bad), mul_nonneg hr (by nlinarith : 0≤x^2-r^2)]
  nlinarith

/-- The coefficient in the upper bound can be taken arbitrarily close to `4^(1/3)`. -/
theorem eventually_upper_f_three (c : ℝ) (hc : (4 : ℝ)^((1 : ℝ) / 3) < c) :
    ∀ᶠ N : ℕ in atTop, (f N 3 : ℝ) ≤ c*(N : ℝ)^((1 : ℝ) / 3) := by
  have hroot : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ ((1 : ℝ)/3)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : 0 < (1 : ℝ) / 3)).comp tendsto_natCast_atTop_atTop
  have dpos := sub_pos.mpr hc
  filter_upwards [hroot.eventually_ge_atTop (7/(c - (4 : ℝ)^((1 : ℝ) / 3)))] with N hN
  have h := (div_le_iff₀ dpos).mp hN
  have h₁ := f_le_cube_root_add N
  rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg N)] at h₁
  linarith

/-- The power-law exponent for the problem is exactly `1/3`. -/
theorem tendsto_log_f_three :
    Tendsto (fun N : ℕ ↦ Real.log (f N 3) / Real.log N) atTop (𝓝 ((1 : ℝ)/3)) := by
  let u : ℝ := (4 : ℝ)^((1 : ℝ)/3) + 1
  have hu : 0 < u := by dsimp [u]; positivity
  have htop : Tendsto (fun N : ℕ ↦ Real.log N) atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlim (c : ℝ) : Tendsto (fun N : ℕ ↦ Real.log c / Real.log N + (1 : ℝ)/3) atTop (𝓝 ((1 : ℝ)/3)) := by
    simpa only [zero_add] using (tendsto_const_nhds (x := Real.log c) |>.div_atTop htop).add_const ((1 : ℝ)/3)
  have hl := eventually_lower_f_three (1/2) (by norm_num) (by norm_num)
  have hr := eventually_upper_f_three u (by dsimp [u]; linarith)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlim (1/2)) (hlim u)
  · filter_upwards [hl,eventually_gt_atTop (1 : ℕ)] with N hN hpos
    have hn : (1:ℝ) < N := by exact_mod_cast hpos
    have hp : 0 < (N : ℝ)^((1 : ℝ)/3) := Real.rpow_pos_of_pos (by linarith) _
    have hd := Real.log_pos hn
    have h := Real.log_le_log (show 0 < (1:ℝ)/2 * (N : ℝ)^((1 : ℝ)/3) by positivity) hN
    rw [Real.log_mul (by norm_num) hp.ne', Real.log_rpow (by linarith)] at h
    field_simp [ne_of_gt hd]
    linarith
  · filter_upwards [hr,hl,eventually_gt_atTop (1 : ℕ)] with N hN hlo hpos
    have hn : (1:ℝ) < N := by exact_mod_cast hpos
    have hp : 0 < (N : ℝ)^((1 : ℝ)/3) := Real.rpow_pos_of_pos (by linarith) _
    have hd := Real.log_pos hn
    have hp' : (0:ℝ) < f N 3 := lt_of_lt_of_le (by positivity) hlo
    have h := Real.log_le_log hp' hN
    rw [Real.log_mul hu.ne' hp.ne', Real.log_rpow (by linarith)] at h
    field_simp [ne_of_gt hd]
    linarith

/-- Limiting upper estimates need only be checked at projective-line cardinalities.
The sets are arbitrary ordinary integer sets, not assumed to have projective structure. -/
theorem equivalent_iff_prime_card_tests :
    ((fun N ↦ (f N 3 : ℝ)) ~[atTop] (fun N ↦ (N : ℝ) ^ ((1 : ℝ)/3))) ↔
      ∀ c : ℝ, 1 < c → ∀ᶠ N : ℕ in atTop,
        ∀ (p : ℕ) (A : Finset ℕ), p.Prime → A ⊆ Icc 1 N → UniqueSums A 3 →
          A.card = p+1 → (p : ℝ)+1 ≤ c*(N : ℝ)^((1 : ℝ)/3) := by
  rw [erdos_241_iff_upper]
  constructor
  · intro h c hc
    filter_upwards [h c hc] with N hN
    intro p A _ hs hu he
    have hcard := card_le_f_of_uniqueSums hs hu
    rw [he] at hcard
    exact le_trans (by exact_mod_cast hcard) hN
  · intro h c hc
    obtain ⟨d,hd,hdc⟩ := exists_between hc
    let e := d/c
    have he0 : 0 < e := by dsimp [e]; positivity
    have he1 : e < 1 := (div_lt_one (by linarith)).mpr hdc
    have ht : Tendsto (fun N : ℕ ↦ (N : ℝ)^((1 : ℝ)/3)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : 0<(1:ℝ)/3)).comp tendsto_natCast_atTop_atTop
    have hct : Tendsto (fun N : ℕ ↦ c * (N : ℝ)^((1 : ℝ)/3)) atTop atTop :=
      ht.const_mul_atTop (by linarith)
    filter_upwards [h d hd, hct.eventually (PrimeGap.eventually_exists_prime_between he0 he1)] with N hN hprime
    by_contra! bad
    obtain ⟨p,hp,hleft,hright⟩ := hprime
    change e*(c*(N : ℝ)^((1:ℝ)/3)) < p at hleft
    change (p:ℝ) < c*(N : ℝ)^((1:ℝ)/3) at hright
    have hk : p < f N 3 := by exact_mod_cast hright.trans bad
    obtain ⟨A,hA,hu,he⟩ := exists_uniqueSums_card_eq_f N 3
    obtain ⟨B,hBA,hB⟩ := Finset.exists_subset_card_eq (s := A) (n := p+1) (by omega)
    have hu' : UniqueSums B 3 := fun m n hm hn sm sn e ↦ hu m n hm hn
      (fun x hx ↦ hBA (sm x hx)) (fun x hx ↦ hBA (sn x hx)) e
    have htest := hN p B hp (hBA.trans hA) hu' hB
    have ec : e*c=d := div_mul_cancel₀ _ (by linarith)
    rw [← mul_assoc, ec] at hleft
    linarith

/-- A sufficient completion condition permitting all three losses in the finite ledger.
The test only ranges over sets of prime-plus-one cardinality, with a center budget
calibrated by the quartic Singer packing. -/
theorem equivalent_of_quadratic_completions
    (h : ∀ d : ℝ, 1 < d → ∀ᶠ N : ℕ in atTop, ∀ (p : ℕ) (A : Finset ℕ),
      p.Prime → A ⊆ Icc 1 N → UniqueSums A 3 → A.card = p+1 →
        ∃ (m : ℕ) (B : Finset (ZMod m)), 0 < m ∧ p.choose 2 ≤ B.card ∧
          (m : ℝ) + CompletionBound.defects m A B ≤ d*N) :
    (fun N ↦ (f N 3 : ℝ)) ~[atTop] (fun N ↦ (N : ℝ) ^ ((1 : ℝ)/3)) := by
  apply equivalent_iff_prime_card_tests.mpr
  intro c hc
  obtain ⟨d,hd,hdc⟩ := exists_between hc
  have hd3 : 1 < d^3 := by nlinarith [sq_nonneg (d-1), mul_pos (sub_pos.mpr hd) (show 0 < d^2 + d + 1 by positivity)]
  have ht : Tendsto (fun N : ℕ ↦ (N : ℝ)^((1 : ℝ)/3)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : 0<(1:ℝ)/3)).comp tendsto_natCast_atTop_atTop
  filter_upwards [h (d^3) hd3, ht.eventually_ge_atTop (3/(c-d))] with N hN hlarge
  intro p A hp hA hu he
  obtain ⟨m,B,hm,hB,hmB⟩ := hN p A hp hA hu he
  let : NeZero m := ⟨hm.ne'⟩
  have hbound := CompletionBound.finite_bound m hu B (by simpa [he] using hB)
  let r : ℝ := (N : ℝ)^((1 : ℝ)/3)
  have hr3 : r^3 = N := by
    simpa only [r,one_div,Nat.cast_ofNat] using Real.rpow_inv_natCast_pow (Nat.cast_nonneg N) (by decide : (3:ℕ) ≠ 0)
  let x : ℝ := p+1
  have hx : x^3 ≤ (m:ℝ) + 3*x^2 + CompletionBound.defects m A B := by dsimp [x]; rw [he] at hbound; exact_mod_cast hbound
  have hr : 0 ≤ r := Real.rpow_nonneg (Nat.cast_nonneg N) _
  have hz : 0 ≤ d*r := by positivity
  have hx' : x^3 ≤ (d*r)^3 + 3*x^2 := by rw [mul_pow, hr3]; linarith
  have hxr : x ≤ d*r+3 := by
    by_contra! bad
    have x2 : (d*r)^2 ≤ x^2 := pow_le_pow_left₀ hz (by linarith) 2
    nlinarith only [hx', mul_pos (by dsimp [x]; positivity : 0 < x^2) (sub_pos.mpr bad),mul_le_mul_of_nonneg_left x2 hz]
  change x ≤ c*r
  change 3/(c-d) ≤ r at hlarge
  linarith [(div_le_iff₀ (sub_pos.mpr hdc)).mp hlarge]

/-- A disproof requires a fixed excess at unbounded `N`, even when label counts
are required to be projective-line sizes. -/
theorem not_equivalent_iff_prime_card_witnesses :
    (¬ ((fun N ↦ (f N 3 : ℝ)) ~[atTop] (fun N ↦ (N : ℝ) ^ ((1 : ℝ)/3)))) ↔
      ∃ c : ℝ, 1 < c ∧ ∀ n : ℕ, ∃ N ≥ n, ∃ (p : ℕ) (A : Finset ℕ),
        p.Prime ∧ A ⊆ Icc 1 N ∧ UniqueSums A 3 ∧ A.card = p+1 ∧
        c*(N : ℝ)^((1 : ℝ)/3) < (p : ℝ)+1 := by
  rw [equivalent_iff_prime_card_tests]
  simp only [eventually_atTop]
  push Not
  rfl

/-- Every fixed-excess counterfamily has an extensive sum of completion defects
at every near-endpoint test period, for *every* choice of the quadratic centers. -/
theorem disproof_requires_extensive_completion_defects
    (h : ¬ ((fun N ↦ (f N 3 : ℝ)) ~[atTop] (fun N ↦ (N : ℝ)^((1 : ℝ)/3)))) :
    ∃ d : ℝ, 0 < d ∧ ∀ n : ℕ, ∃ N ≥ n, ∃ (p : ℕ) (A : Finset ℕ),
      p.Prime ∧ A ⊆ Icc 1 N ∧ UniqueSums A 3 ∧ A.card = p+1 ∧
      ∀ (m : ℕ) (B : Finset (ZMod m)), 0 < m → p.choose 2 ≤ B.card →
        (m:ℝ) ≤ (1+d)*N → d*N ≤ (CompletionBound.defects m A B : ℝ) := by
  obtain ⟨c,hc,h⟩ := not_equivalent_iff_prime_card_witnesses.mp h
  obtain ⟨s,hs,hsc⟩ := exists_between hc
  let d := (s^3-1)/2
  have hs3 : 1 < s^3 := by nlinarith [mul_pos (sub_pos.mpr hs) (show 0 < s^2+s+1 by positivity)]
  have hd : 0 < d := by dsimp [d]; positivity [sub_pos.mpr hs3]
  refine ⟨d,hd,?_⟩
  intro n
  have ht : Tendsto (fun N : ℕ ↦ (N : ℝ)^((1 : ℝ)/3)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : 0 < (1:ℝ)/3)).comp tendsto_natCast_atTop_atTop
  obtain ⟨n',hn'⟩ := eventually_atTop.mp (ht.eventually_ge_atTop (3/(c-s)))
  obtain ⟨N,hN,p,A,hp,hA,hu,ha,hlarge⟩ := h (max n n')
  refine ⟨N,(le_max_left ..).trans hN,p,A,hp,hA,hu,ha,?_⟩
  intro m B hm hB hper
  let : NeZero m := ⟨hm.ne'⟩
  let r : ℝ := (N : ℝ)^((1 : ℝ)/3)
  have hr3 : r^3 = N := by
    simpa only [r,one_div,Nat.cast_ofNat] using Real.rpow_inv_natCast_pow (Nat.cast_nonneg N) (by decide : (3:ℕ) ≠ 0)
  have hr : 0 ≤ r := Real.rpow_nonneg (Nat.cast_nonneg N) _
  have gap := (div_le_iff₀ (sub_pos.mpr hsc)).mp (hn' N <| (le_max_right ..).trans hN)
  change 3 ≤ r*(c-s) at gap
  let k : ℝ := p+1
  change c*r < k at hlarge
  have hs' : s*r+3 ≤ k := by linarith
  have hsr : 0 ≤ s*r := by positivity
  have hcmp : (s*r)^3 ≤ k^3-3*k^2 := by
    have h2 : (s*r)^2 ≤ k^2 := pow_le_pow_left₀ hsr (by linarith) 2
    nlinarith only [mul_le_mul_of_nonneg_left h2 hsr, mul_le_mul_of_nonneg_right hs' (sq_nonneg k)]
  rw [mul_pow, hr3] at hcmp
  have hbound := CompletionBound.finite_bound m hu B (by simpa [ha] using hB)
  have hbound' : k^3 ≤ (m:ℝ) + 3*k^2 + CompletionBound.defects m A B := by dsimp [k]; rw [ha] at hbound; exact_mod_cast hbound
  have he : s^3=(1+d)+d := by dsimp [d]; ring
  rw [he,add_mul] at hcmp
  linarith

/-- Even after subtracting an arbitrarily large fixed multiple of `p` from `p³`,
the projective-line cardinality is achievable for all sufficiently large primes. -/
theorem eventually_prime_lower_below_cube (C : ℕ) : ∀ᶠ p : ℕ in atTop,
    p.Prime → p+1 ≤ f (p^3-C*p) 3 := by
  filter_upwards [SingerGap.eventually_cropped_prime C] with p h
  intro hp
  obtain ⟨A,hA,e,hu⟩ := h hp
  exact e ▸ card_le_f_of_uniqueSums hA hu

/-- The cardinality actually certified by `eventually_prime_lower_below_cube`
remains asymptotically at the conjectured constant, for each fixed `C`. -/
theorem tested_cropped_ratio (C : ℕ) :
    Tendsto (fun p : ℕ ↦ (((p : ℝ)+1)^3) / ((p^3 - C*p : ℕ) : ℝ)) atTop (𝓝 1) := by
  have hinv : Tendsto (fun p : ℕ ↦ (p : ℝ)⁻¹) atTop (𝓝 0) := tendsto_natCast_atTop_atTop.inv_tendsto_atTop
  have hlim : Tendsto (fun p : ℕ ↦ (1 + (p : ℝ)⁻¹)^3 / (1 - (C : ℝ)*((p : ℝ)⁻¹)^2)) atTop (𝓝 1) := by
    have h₁ := (hinv.const_add 1).pow 3
    have h₂ := ((hinv.pow 2).const_mul (C:ℝ)).const_sub 1
    simpa [Pi.div_def] using h₁.div h₂ (by norm_num)
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (C+1)] with p hp
  have hp' : (p:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hCp : C*p ≤ p^3 := by nlinarith [Nat.mul_le_mul_right p hp.le, Nat.pow_le_pow_left (by omega : 1 ≤ p) 2]
  rw [Nat.cast_sub hCp,Nat.cast_mul,Nat.cast_pow]
  field_simp [hp']

/-- Disproof is equivalent to cropping at a fixed fraction of the projective-line cube. -/
theorem not_equivalent_iff_fixed_cube_crop :
    (¬ ((fun N ↦ (f N 3 : ℝ)) ~[atTop] (fun N ↦ (N : ℝ)^((1 : ℝ)/3)))) ↔
      ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ n : ℕ, ∃ p ≥ n, p.Prime ∧
        p+1 ≤ f ⌊δ * ((p:ℝ)+1)^3⌋₊ 3 := by
  rw [not_equivalent_iff_prime_card_witnesses]
  constructor
  · rintro ⟨c,hc,h⟩
    have hc' : 0 < c := by linarith
    have h3 : 1 < c^3 := one_lt_pow₀ hc (by decide)
    refine ⟨(c^3)⁻¹, by positivity, inv_lt_one_of_one_lt₀ h3, ?_⟩
    intro n
    obtain ⟨N,hN,p,A,hp,ha,hu,he,hs⟩ := h (n^3)
    let r := (N:ℝ)^((1:ℝ)/3)
    have hr : 0 ≤ r := Real.rpow_nonneg (Nat.cast_nonneg N) _
    have hr3 : r^3 = N := by simpa only [r,one_div,Nat.cast_ofNat] using Real.rpow_inv_natCast_pow (Nat.cast_nonneg N) (by decide : (3:ℕ)≠0)
    change c*r < (p:ℝ)+1 at hs
    have hn : (n:ℝ) ≤ r := by
      apply le_of_pow_le_pow_left₀ (n := 3) (by decide) hr
      rw [hr3]; exact_mod_cast hN
    have np : n < p+1 := by exact_mod_cast (show (n:ℝ) < p+1 by nlinarith [mul_nonneg (sub_nonneg.mpr hc.le) hr])
    have hs' := pow_lt_pow_left₀ hs (by positivity : 0 ≤ c*r) (by decide : 3 ≠ 0)
    rw [mul_pow,hr3] at hs'
    have fit : N ≤ ⌊(c^3)⁻¹*((p:ℝ)+1)^3⌋₊ := Nat.le_floor <| by rw [inv_mul_eq_div,le_div_iff₀ (by positivity),mul_comm]; exact hs'.le
    refine ⟨p,by omega,hp,?_⟩
    rw [← he]
    classical
    unfold f
    exact le_sup (f := card) (mem_filter.mpr ⟨mem_powerset.mpr (ha.trans (Icc_subset_Icc_right fit)),hu⟩)
  · rintro ⟨δ,h0,h1,h⟩
    let s := δ^((1:ℝ)/3)
    have hs : 0 < s := Real.rpow_pos_of_pos h0 _
    have hs' : s < 1 := Real.rpow_lt_one h0.le h1 (by norm_num)
    have hs3 : s^3 = δ := by simpa only [s,one_div,Nat.cast_ofNat] using Real.rpow_inv_natCast_pow h0.le (by decide : (3:ℕ)≠0)
    obtain ⟨c,hc,hcs⟩ := exists_between (one_lt_inv_iff₀.mpr ⟨hs,hs'⟩)
    refine ⟨c,hc,?_⟩
    intro n
    obtain ⟨p,hp,hP,hf⟩ := h n
    let N := ⌊δ * ((p:ℝ)+1)^3⌋₊
    obtain ⟨A,hA,hu,e⟩ := exists_uniqueSums_card_eq_f N 3
    obtain ⟨B,hBA,hB⟩ := exists_subset_card_eq (s := A) (n := p+1) (by change p+1 ≤ f N 3 at hf; omega)
    have hu' : UniqueSums B 3 := fun m l hm hl sm sl eq ↦ hu m l hm hl (fun _ hx ↦ hBA (sm _ hx)) (fun _ hx ↦ hBA (sl _ hx)) eq
    have hle := card_le_card (hBA.trans hA)
    simp [Nat.card_Icc,hB] at hle
    refine ⟨N,by omega,p,B,hP,hBA.trans hA,hu',hB,?_⟩
    let r := (N:ℝ)^((1:ℝ)/3)
    have hr3 : r^3 = N := by simpa only [r,one_div,Nat.cast_ofNat] using Real.rpow_inv_natCast_pow (Nat.cast_nonneg N) (by decide : (3:ℕ)≠0)
    have hr : r ≤ s*((p:ℝ)+1) := by
      apply le_of_pow_le_pow_left₀ (n := 3) (by decide) (by positivity)
      rw [hr3,mul_pow,hs3]; exact Nat.floor_le (by positivity)
    change c*r < _
    exact (mul_le_mul_of_nonneg_left hr (by linarith)).trans_lt (by rw [←mul_assoc]; exact mul_lt_of_lt_one_left (by positivity) ((lt_div_iff₀ hs).mp (by simpa only [one_div] using hcs : c < 1/s)))

/--
Is it true that $f(N)\sim N^{1/3}$?

Originally asked to Erdős by Bose.

This is discussed in problem C11 of Guy's collection [Gu04].
-/
theorem erdos_241 :
    (fun N ↦ (f N 3 : ℝ)) ~[atTop] (fun N ↦ (N : ℝ) ^ ((1 : ℝ) / 3)) := by
  sorry

/--
The conjecture that the size of the set $A\subseteq \{1,\ldots,N\}$ is asymptotically $N^{1/r}$.
-/
def BoseChowlaConjecture (r : ℕ) : Prop :=
  (fun N ↦ (f N r : ℝ)) ~[atTop] (fun N ↦ (N : ℝ) ^ ((1 : ℝ) / r))

end Erdos241

theorem Erdos241.erdos_241.disproof : ¬ (type_of% @Erdos241.erdos_241) := sorry
