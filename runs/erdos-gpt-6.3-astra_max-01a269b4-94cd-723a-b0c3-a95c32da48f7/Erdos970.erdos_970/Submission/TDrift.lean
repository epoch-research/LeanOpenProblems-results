import Submission.TDef

/-!
# A joint drift inequality on the sieve tree

We pair the nearly harmonic `lawW` with the rapidly vanishing power weight
from `PowSmall`. When `log z / t` is small the latter contracts. Otherwise
a whole interval of primes is available to the children and gives a gain
in `flow` large enough to pay for a small multiple of the power weight.
-/

set_option autoImplicit false
noncomputable section
namespace E970.Tree
open Real Finset Filter

namespace DriftAux
variable {f g : ℝ → ℝ} {b : Bool} {t : ℝ} {z : ℕ}

private lemma powW_nonneg (k : ℕ) (h : Live b t z) : 0 ≤ powW k b t z :=
  div_nonneg (pow_nonneg (div_nonneg h.log_pos.le h.pos.le) _) (sq_nonneg _)

private lemma powW_le (k : ℕ) (h : Live b t z) : powW k b t z ≤ 1/t^2 :=
  div_le_div_of_nonneg_right
    (pow_le_one₀ (div_nonneg h.log_pos.le h.pos.le) ((div_le_one h.pos).mpr h.hu))
    (sq_nonneg _)

private lemma lawW_nonneg (hl : Harm.Law f g) (h : Live b t z) :
    0 ≤ lawW f g b t z := by
  refine div_nonneg ?_ (sq_nonneg _)
  cases b with
  | false => exact (hl.gpos _ ((one_le_div h.log_pos).mpr h.hu)).le
  | true => exact (hl.fpos _ ((le_div_iff₀ h.log_pos).mpr (h.he rfl))).le

/-- An extra power of decay gives both boundedness by `powW` and smallness
relative to `powW` for small cutoffs. -/
private lemma lawW_decay (hl : Harm.Law f g) (k : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ b t z, Live b t z →
      lawW f g b t z ≤ D * (log z / t) * powW k b t z := by
  obtain ⟨D, hD, hd⟩ := hl.decay (k+1)
  refine ⟨D, hD, ?_⟩
  intro b t z h
  have hs : 1 ≤ t / log z := (one_le_div h.log_pos).mpr h.hu
  have hbound : hg f g b (t / log z) ≤ D / (t / log z)^(k+1) := by
    rcases le_or_gt 2 (t / log z) with hs' | hs'
    · apply le_trans _ (hd _ hs')
      cases b with
      | false => exact le_add_of_nonneg_left (hl.fpos _ hs').le
      | true => exact le_add_of_nonneg_right (hl.gpos _ hs).le
    -- Below 2 only the odd law occurs, and it is constant up to 2.
    have hb : b ≠ true := fun he ↦ hs'.not_ge ((le_div_iff₀ h.log_pos).mpr (h.he he))
    have hs0 := div_pos h.pos h.log_pos
    calc
      hg f g b (t / log z) = g 2 := by
        rw [hg, if_neg hb, hl.g3 _ hs (by linarith), hl.g3 2 (by norm_num) (by norm_num)]
      _ ≤ f 2 + g 2 := le_add_of_nonneg_left (hl.fpos _ le_rfl).le
      _ ≤ D / 2^(k+1) := hd 2 le_rfl
      _ ≤ _ := div_le_div_of_nonneg_left hD.le (pow_pos hs0 _)
        (pow_le_pow_left₀ hs0.le hs'.le _)
  calc
    _ ≤ D / (t / log z)^(k+1) / t^2 := div_le_div_of_nonneg_right hbound (sq_nonneg _)
    _ = _ := by
      rw [div_eq_mul_inv D, ← inv_pow, inv_div, pow_succ]
      unfold powW
      ring

/-- On a fixed range bounded away from `log z / t = 0`, both laws are
bounded below by their values at the right endpoint of the argument range. -/
private lemma lawW_lower (hl : Harm.Law f g) (r : ℝ) (hr : 0 < r) (hr' : 2*r ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ b t z, Live b t z → r*t ≤ log z →
      c / t^2 ≤ lawW f g b t z := by
  have h₂ : 2 ≤ 1/r := (le_div_iff₀ hr).mpr hr'
  have h₁ : 1 ≤ 1/r := by linarith
  refine ⟨min (f (1/r)) (g (1/r)), lt_min (hl.fpos _ h₂) (hl.gpos _ h₁), ?_⟩
  intro b t z h hu
  have hs : t / log z ≤ 1/r := by
    rw [div_le_div_iff₀ h.log_pos hr, one_mul, mul_comm]
    exact hu
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  cases b with
  | false =>
    exact (min_le_right _ _).trans (hl.gmono ((one_le_div h.log_pos).mpr h.hu) h₁ hs)
  | true =>
    exact (min_le_left _ _).trans (hl.fmono ((le_div_iff₀ h.log_pos).mpr (h.he rfl)) h₂ hs)

private lemma flow_term_nonneg (hl : Harm.Law f g) (h : Live b t z)
    {p : ℕ} (hp : p ∈ kids b t z) :
    0 ≤ (log p / t) * (lawW f g (!b) (t - log p) p / p) :=
  mul_nonneg (div_nonneg (h.child hp).log_pos.le h.pos.le)
    (div_nonneg (lawW_nonneg hl (h.child hp)) (Nat.cast_nonneg _))

/-- When the cutoff reaches `a*t`, the band `(a*t/3, a*t/2]` in logarithmic
coordinates is strictly below the cutoff and satisfies the extra restriction
on children even for an odd parent. -/
private lemma band_mem {a : ℝ} (ha : 0 < a) (ha' : a ≤ 0.1)
    (h : Live b t z) (hu : a*t ≤ log z) {p : ℕ}
    (hp : p ∈ pr (exp (a/3*t)) (exp (a/2*t))) :
    p ∈ kids b t z ∧ a/3*t ≤ log p := by
  obtain ⟨hpp, hplo, hphi⟩ := mem_pr.mp hp
  have hp0 : (0:ℝ) < p := Nat.cast_pos.mpr hpp.pos
  have hz0 : (0:ℝ) < z := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) h.hz)
  have hpz : p < z := by
    have hlt : a/2*t < log z :=
      (mul_lt_mul_of_pos_right (by linarith only [ha] : a/2 < a) h.pos).trans_le hu
    exact Nat.cast_lt.mp (hphi.trans_lt ((lt_log_iff_exp_lt hz0).mp hlt))
  have h3 : 3 * log p ≤ t := by
    linarith only [(log_le_iff_le_exp hp0).mpr hphi, mul_le_mul_of_nonneg_right ha' h.pos.le, h.pos]
  exact ⟨mem_kids.mpr ⟨hpz, hpp, Or.inr h3⟩, ((lt_log_iff_exp_lt hp0).mpr hplo).le⟩

/-- The band has a fixed positive reciprocal prime mass. For every prime
there the flow factor is at least `a/3`, and the child still has cutoff ratio
at least `a/3`, giving the lower bound `c / t^2` for its weight. -/
private lemma flow_lower (hl : Harm.Law f g) (hm : PrimeMass)
    {a : ℝ} (ha : 0 < a) (ha' : a ≤ 0.1) :
    ∃ d T : ℝ, 0 < d ∧ ∀ b t z, Live b t z → T ≤ t → a*t ≤ log z →
      d / t^2 ≤ flow (lawW f g) b t z := by
  obtain ⟨c, hc, hw⟩ := lawW_lower hl (a/3) (by positivity) (by linarith)
  obtain ⟨m, hm0, hmass⟩ := hm (a/3) (a/2) (by positivity) (by linarith)
  obtain ⟨T, hT⟩ := eventually_atTop.mp hmass
  refine ⟨a/3*c*m, T, by positivity, ?_⟩
  intro b t z h ht hu
  let s := pr (exp (a/3*t)) (exp (a/2*t))
  have hsub : s ⊆ kids b t z := fun _ hp ↦ (band_mem ha ha' h hu hp).1
  calc
    _ = (a/3 * (c / t^2)) * m := by ring
    _ ≤ (a/3 * (c / t^2)) * ∑ p ∈ s, 1/(p:ℝ) :=
      mul_le_mul_of_nonneg_left (hT t ht) (by positivity)
    _ ≤ ∑ p ∈ s, (log p / t) * (lawW f g (!b) (t - log p) p / p) := by
      rw [mul_sum]
      refine sum_le_sum fun p hp ↦ ?_
      obtain ⟨hk, hp'⟩ := band_mem ha ha' h hu hp
      have hch := h.child hk
      have ht' : t - log p ≤ t := sub_le_self t hch.log_pos.le
      have hu' : a/3 * (t - log p) ≤ log p :=
        (mul_le_mul_of_nonneg_left ht' (by positivity : 0 ≤ a/3)).trans hp'
      have hw' : c / t^2 ≤ lawW f g (!b) (t - log p) p := by
        apply le_trans _ (hw _ _ _ hch hu')
        exact div_le_div_of_nonneg_left hc.le (pow_pos hch.pos _)
          (pow_le_pow_left₀ hch.pos.le ht' _)
      rw [mul_one_div, mul_div_assoc]
      exact mul_le_mul ((le_div_iff₀ h.pos).mpr hp')
        (div_le_div_of_nonneg_right hw' (Nat.cast_nonneg _)) (by positivity)
        (div_nonneg hch.log_pos.le h.pos.le)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun _ hp _ ↦ flow_term_nonneg hl h hp

/-- For small cutoffs, contraction alone suffices. On the complementary
range we choose `δ` so the flow pays for all of `2 * δ * up (powW k)`. -/
private lemma saving (hl : Harm.Law f g) (hp : PowSmall) (hm : PrimeMass) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ δ T : ℝ, 0 < δ ∧ ∀ b t z, Live b t z → T ≤ t →
      δ/2 * powW k b t z ≤ flow (lawW f g) b t z +
        δ * (powW k b t z - 2 * up (powW k) b t z) := by
  obtain ⟨k, hk, a, A, ha, ha', hA, hup⟩ := hp
  obtain ⟨d, T, hd, hflow⟩ := flow_lower hl hm ha ha'
  have hA0 : 0 < A := by linarith
  let δ := d / (2*A)
  have hδ : 0 < δ := by unfold δ; positivity
  have heq : δ * (2*A) = d := div_mul_cancel₀ d (by positivity)
  refine ⟨k, hk, δ, T, hδ, ?_⟩
  intro b t z h ht
  obtain ⟨hglobal, hsmall⟩ := hup b t z h
  rcases le_total (log z) (a*t) with hu | hu
  · have hf : 0 ≤ flow (lawW f g) b t z := sum_nonneg fun _ hp ↦ flow_term_nonneg hl h hp
    linarith only [hf, mul_le_mul_of_nonneg_left (hsmall hu) hδ.le]
  · have hf : δ * (2*A) * powW k b t z ≤ flow (lawW f g) b t z := by
      rw [heq]
      calc
        _ ≤ d * (1/t^2) := mul_le_mul_of_nonneg_left (powW_le k h) hd.le
        _ = d / t^2 := mul_one_div _ _
        _ ≤ _ := hflow b t z h ht hu
    linarith only [hf, mul_le_mul_of_nonneg_left hglobal hδ.le, mul_nonneg hδ.le (powW_nonneg k h)]

end DriftAux
open DriftAux

/-- The harmonic law and power weight give a joint drift, with a single
constant controlling the size, the cutoff ranges and the approximation. -/
theorem drift {f g : ℝ → ℝ} (hl : E970.Harm.Law f g) (ha : Approx f g) (hp : PowSmall)
    (hm : PrimeMass) : ∃ (k : ℕ) (W : Test) (δ K : ℝ), Drift k W δ K := by
  obtain ⟨k, hk, δ, T, hδ, hs⟩ := saving hl hp hm
  obtain ⟨D, hD, hd⟩ := lawW_decay hl k
  obtain ⟨c, hc, hlower⟩ := lawW_lower hl (1/10) (by norm_num) (by norm_num)
  obtain ⟨E, _, he⟩ := ha k hk
  obtain ⟨K, hK, hKD, hKδ, hKc, hKE, hKT⟩ :
      ∃ K : ℝ, 10 ≤ K ∧ D ≤ K ∧ D/(δ/4) ≤ K ∧ 1/c ≤ K ∧ E ≤ K ∧ T ≤ K := by
    refine ⟨max 10 (max D (max (D/(δ/4)) (max (1/c) (max E T)))), ?_⟩
    simp
  have hK0 : 0 < K := by linarith
  refine ⟨k, lawW f g, δ, K, hk, hδ, hK, ?_, ?_, ?_, ?_, ?_⟩
  · intro b t z h
    refine ⟨lawW_nonneg hl h, (hd b t z h).trans ?_⟩
    exact mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_right hD.le ((div_le_one h.pos).mpr h.hu)).trans hKD) (powW_nonneg k h)
  · intro b t z h hu
    apply (hd b t z h).trans
    apply mul_le_mul_of_nonneg_right _ (powW_nonneg k h)
    have hu' : log z / t ≤ 1/K := by
      rw [div_le_div_iff₀ h.pos hK0, one_mul]
      exact (le_div_iff₀ hK0).mp hu
    calc
      _ ≤ D * (1/K) := mul_le_mul_of_nonneg_left hu' hD.le
      _ ≤ _ := by
        rw [mul_one_div, div_le_iff₀ hK0, mul_comm]
        exact (div_le_iff₀ (by positivity : 0 < δ/4)).mp hKδ
  · intro t z h hu
    have h' : 1/K ≤ c := by
      rw [div_le_iff₀ hK0, mul_comm]
      exact (div_le_iff₀ hc).mp hKc
    rw [← div_div]
    exact (div_le_div_of_nonneg_right h' (sq_nonneg t)).trans
      (hlower _ _ _ h (by linarith only [hu]))
  · intro b t z h ht
    apply (he b t z h (by linarith only [hK, ht])).trans
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hKE (powW_nonneg k h)) h.pos.le
  · exact fun b t z h ht ↦ hs b t z h (hKT.trans ht)

end E970.Tree
