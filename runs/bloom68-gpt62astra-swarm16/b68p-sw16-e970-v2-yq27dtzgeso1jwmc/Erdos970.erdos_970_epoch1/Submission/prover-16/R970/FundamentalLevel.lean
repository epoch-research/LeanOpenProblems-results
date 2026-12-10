import Submission.R970.EulerSupport2
import Submission.R970.DensityBridge
import Submission.R970.MertensBand

/-!
# A polynomial level for the optimal Euler–Rosser cutoff

The one-sided prime band bound charges `log p` to the *actual* Euler cost of
`p` in any decreasing list of sieve primes. Its multiplicative loss is bounded
by evaluating the error factor at `2`. Thus a budget `B * a ps` implies a
level `w ^ ⌈B * C⌉₊` for an absolute real `C`, for either root sign. No depth
cutoff or assumption that the sieve set contains all primes up to `w` is used.
-/

namespace Erdos970.FundamentalLevel
open EulerLoss EulerBridge Rosser Finset Real
noncomputable section

/-- Uniform loss when exponentiating the one-sided prime band estimate. -/
def bandFactor (K : ℝ) : ℝ := exp ((K + 3) / log 2)

/-- Multiplicative version of the band estimate, valid also at `p = 2`
when `2` is not a member of `P`. -/
theorem log_le_scaled_log {K : ℝ} (hK : 0 ≤ K) (hband : Support.PrimeBand K)
    {w p : ℕ} {P : Finset ℕ} (hP : ∀ q ∈ P, q.Prime ∧ q ≤ w) (hp : 2 ≤ p) (hpw : p ≤ w) :
    log p ≤ bandFactor K * Support.scale P p * log w := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hpw' : (p : ℝ) ≤ w := by exact_mod_cast hpw
  have hpl : 0 < log p := log_pos (by linarith)
  have hwl : 0 < log w := log_pos (by linarith)
  have h₂ : 0 < log (2 : ℝ) := log_pos (by norm_num)
  have hs := Support.scale_pos (fun q hq => (hP q hq).1.two_le) p
  have h := exp_le_exp.mpr (Support.log_inv_scale_le hband hP hp hpw)
  rw [exp_log (inv_pos.mpr hs), exp_add, exp_log (div_pos hwl hpl)] at h
  have herr : exp ((K + 3) / log p) ≤ bandFactor K :=
    exp_le_exp.mpr (div_le_div_of_nonneg_left (by linarith) h₂ (log_le_log (by norm_num) hp'))
  have h' := h.trans (mul_le_mul_of_nonneg_left herr (div_pos hwl hpl).le)
  calc
    log p = (Support.scale P p * (Support.scale P p)⁻¹) * log p := by simp [hs.ne']
    _ ≤ (Support.scale P p * (log w / log p * bandFactor K)) * log p :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h' hs.le) hpl.le
    _ = _ := by field_simp [hpl.ne']

private lemma density_v_eq (L : List ℕ) : Density.v L = v L := by
  induction L with
  | nil => rfl
  | cons p ps ih => simp only [Density.v, v, ih]

private lemma density_after_eq (L : List ℕ) (q : ℕ) : Density.after L q = after L q := by
  induction L with
  | nil => rfl
  | cons p ps ih => simp only [Density.after, after, ih]

/-- The scale used in the band bound is exactly the normalized sieve cost. -/
theorem scale_eq_cost {L : List ℕ} (hpr : ∀ p ∈ L, p.Prime) (hdec : L.Pairwise (· > ·))
    {p : ℕ} (hp : p ∈ L) : Support.scale L.toFinset p = v L * cost (after L) p := by
  simpa only [Density.cost, cost, a, density_v_eq, density_after_eq] using
    Density.scale_eq hpr hdec p hp

private lemma v_eq_prod (L : List ℕ) (hn : L.Nodup) :
    v L = ∏ q ∈ L.toFinset, (1 - 1 / (q : ℝ)) := by
  induction L with
  | nil => simp [v]
  | cons p ps ih =>
    obtain ⟨hp, ht⟩ := List.nodup_cons.mp hn
    simp [v, ih ht, Finset.prod_insert, hp]

/-- In particular the inverse density of any subset is `O(log w)` with the
same absolute factor, including the empty set. -/
theorem a_sort_le_log {K : ℝ} (hK : 0 ≤ K) (hband : Support.PrimeBand K)
    {w : ℕ} (hw : 2 ≤ w) {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≤ w) :
    a (P.sort (· ≥ ·)) ≤ bandFactor K / log 2 * log w := by
  let L := P.sort (· ≥ ·)
  have hpr : ∀ p ∈ L, p.Prime := fun p hp => (hP p ((mem_sort ..).mp hp)).1
  have hV := (v_bounds L hpr).1
  have h₂ : 0 < log (2 : ℝ) := log_pos (by norm_num)
  have hs : Support.scale P 2 = v L := by
    rw [Support.scale, filter_eq_self.mpr (fun q hq => (hP q hq).1.two_le), v_eq_prod L (sort_nodup ..)]
    simp [L]
  have h := log_le_scaled_log hK hband hP (p := 2) le_rfl hw
  rw [hs] at h
  change 1 / v L ≤ _
  calc
    1 / v L = log 2 / (v L * log 2) := by field_simp
    _ ≤ (bandFactor K * v L * log w) / (v L * log 2) :=
      div_le_div_of_nonneg_right h (mul_pos hV h₂).le
    _ = _ := by field_simp

/-- Each distinct prime factor costs at least one unit of the raw budget. -/
theorem card_le_spent {L : List ℕ} (hn : L.Nodup) (hpr : ∀ p ∈ L, p.Prime)
    {d : ℕ} (hf : ∀ p ∈ d.primeFactors, p ∈ L) :
    (d.primeFactors.card : ℝ) ≤ spent (after L) d := by
  calc
    _ = ∑ _p ∈ d.primeFactors, (1 : ℝ) := by simp
    _ ≤ _ := Finset.sum_le_sum (fun p hp => one_le_cost_after L hn hpr p (hf p hp))

/-- The log of a squarefree supported modulus is bounded by its normalized
expenditure. This bound itself does not need any cutoff hypothesis. -/
theorem log_le_spent {K : ℝ} (hK : 0 ≤ K) (hband : Support.PrimeBand K)
    {w : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≤ w)
    {d : ℕ} (hsq : Squarefree d) (hf : d.primeFactors ⊆ P) :
    let ps := P.sort (· ≥ ·)
    log d ≤ (bandFactor K * log w * v ps) * spent (after ps) d := by
  let ps := P.sort (· ≥ ·)
  have hpr (p : ℕ) (hp : p ∈ ps) := (hP p ((mem_sort ..).mp hp)).1
  have hdec : ps.Pairwise (· > ·) := (sortedGT_sort P).pairwise
  have hscale (p : ℕ) (hp : p ∈ P) : Support.scale P p = v ps * cost (after ps) p := by
    simpa only [ps, sort_toFinset] using scale_eq_cost hpr hdec ((mem_sort ..).mpr hp)
  have hcost (p : ℕ) (hp : p ∈ d.primeFactors) :
      log p ≤ (bandFactor K * log w * v ps) * cost (after ps) p := by
    obtain ⟨hpp, hpw⟩ := hP p (hf hp)
    have h := log_le_scaled_log hK hband hP hpp.two_le hpw
    rw [hscale p (hf hp)] at h
    exact h.trans_eq (by ring)
  have hprod : ∏ p ∈ d.primeFactors, (p : ℝ) = d := by
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsq]
  calc
    log d = ∑ p ∈ d.primeFactors, log p := by
      rw [← hprod]; exact Real.log_prod (fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)
    _ ≤ ∑ p ∈ d.primeFactors, (bandFactor K * log w * v ps) * cost (after ps) p := sum_le_sum hcost
    _ = _ := (Finset.mul_sum ..).symm

/-- Explicit exponent associated to any one-sided prime band constant. -/
theorem mem_level_of_primeBand {K : ℝ} (hK : 0 ≤ K) (hband : Support.PrimeBand K)
    {B : ℝ} (hB : 2 ≤ B) {w : ℕ} (hw : 2 ≤ w) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≤ w) (b : Bool) :
    let ps := P.sort (· ≥ ·)
    ∀ d ∈ moduli (optCut (B * a ps) (after ps)) ps 1 b,
      Squarefree d ∧ d.primeFactors ⊆ P ∧ d ≤ w ^ ⌈B * bandFactor K⌉₊ := by
  let ps := P.sort (· ≥ ·)
  let T := optCut (B * a ps) (after ps)
  have hpr (p : ℕ) (hp : p ∈ ps) := (hP p ((mem_sort ..).mp hp)).1
  have hn : ps.Nodup := sort_nodup ..
  have hV := (v_bounds ps hpr).1
  have hwl : 0 < log w := log_pos (by exact_mod_cast (by omega : 1 < w))
  have ha : 0 < a ps := one_div_pos.mpr hV
  have hS := mul_le_mul_of_nonneg_right hB ha.le
  change ∀ d ∈ moduli T ps 1 b, Squarefree d ∧ d.primeFactors ⊆ P ∧ d ≤ _
  intro d hd
  obtain ⟨hsq, hf⟩ := moduli_support_root T ps hn hpr b d hd
  have hsub : d.primeFactors ⊆ P := fun _ hp => (mem_sort ..).mp (hf _ hp)
  refine ⟨hsq, hsub, ?_⟩
  have hs := optCut_support_root T ps _ hn hpr hS (fun _ _ h => h) b d hd
  have hspent : spent (after ps) d ≤ B * a ps := by linarith
  have hlog := log_le_spent hK hband hP hsq hsub
  have hC : 0 < bandFactor K := exp_pos _
  have hfinal : log d ≤ (⌈B * bandFactor K⌉₊ : ℕ) * log w := calc
    _ ≤ (bandFactor K * log w * v ps) * spent (after ps) d := hlog
    _ ≤ (bandFactor K * log w * v ps) * (B * a ps) :=
      mul_le_mul_of_nonneg_left hspent (mul_pos (mul_pos hC hwl) hV).le
    _ = (B * bandFactor K) * log w := by unfold a; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.le_ceil _) hwl.le
  have hd' : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hsq.ne_zero
  have hw' : (0 : ℝ) < w := by exact_mod_cast (by omega : 0 < w)
  rw [← log_pow] at hfinal
  exact_mod_cast (log_le_log_iff hd' (pow_pos hw' _)).mp hfinal

/-- A prime missing from every remaining factor keeps its parent divisibility
status on every descendant. In particular opposite branches have disjoint
support. This uses the public descent principle, not any private Rosser names. -/
private lemma fixed_dvd {p : ℕ} (hp : p.Prime) (T : Cutoff) (L : List ℕ) (d : ℕ) (b : Bool)
    (hL : ∀ q ∈ L, ¬p ∣ q) : ∀ x ∈ moduli T L d b, p ∣ x ↔ p ∣ d := by
  let ok (qs : List ℕ) (n : ℕ) (_ : Bool) := (p ∣ n ↔ p ∣ d) ∧ ∀ q ∈ qs, ¬p ∣ q
  apply moduli_forall T (ok := ok)
  · exact fun _ _ h => h.1
  · exact fun _ _ _ _ h => ⟨h.1, fun r hr => h.2 r (.tail _ hr)⟩
  · intro q qs n _ h _
    refine ⟨?_, fun r hr => h.2 r (.tail _ hr)⟩
    simpa only [hp.dvd_mul, (h.2 q (.head _)), or_false] using h.1
  · exact ⟨Iff.rfl, hL⟩

private lemma nodup_moduli_aux (T : Cutoff) (L : List ℕ) (d : ℕ) (b : Bool) (hn : L.Nodup)
    (hpr : ∀ p ∈ L, p.Prime ∧ ¬p ∣ d) : (moduli T L d b).Nodup := by
  induction L generalizing d b with
  | nil => simp [moduli]
  | cons p ps ih =>
    have hp := hpr p (.head _)
    have ht := fun q hq => hpr q (.tail _ hq)
    have ht' := tailFacts hn hp.1 ht
    obtain ⟨hnp, hn'⟩ := List.nodup_cons.mp hn
    have hnq (q) (hq : q ∈ ps) : ¬p ∣ q := by
      intro hd
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hp.1 (ht q hq).1).mp hd
      exact hnp hq
    have hsep (i j : Bool) : List.Disjoint (moduli T ps d i) (moduli T ps (d*p) j) := by
      intro x hi hj
      exact hp.2 ((fixed_dvd hp.1 T ps d i hnq x hi).mp
        ((fixed_dvd hp.1 T ps (d*p) j hnq x hj).mpr (dvd_mul_left ..)))
    cases b <;> cases hT : T d p <;>
      simp [moduli, hT, List.nodup_append', ih _ _ hn' ht, ih _ _ hn' ht', hsep]

/-- Level and multiplicity certificate uniform in the sieve set, endpoint, and
root flag. `d ≤ w ^ J` is an inequality in the natural numbers. -/
abbrev AtLevel (B : ℝ) (J : ℕ) : Prop :=
  ∀ (w : ℕ), 2 ≤ w → ∀ (P : Finset ℕ), (∀ p ∈ P, p.Prime ∧ p ≤ w) → ∀ (b : Bool),
    let ps := P.sort (· ≥ ·)
    let ds := moduli (optCut (B * a ps) (after ps)) ps 1 b
    ds.Nodup ∧ ∀ d ∈ ds, Squarefree d ∧ d.primeFactors ⊆ P ∧ d ≤ w ^ J

/-- Level from any one-sided band estimate, for any real budget multiplier `B ≥ 2`. -/
theorem atLevel_of_primeBand {K : ℝ} (hK : 0 ≤ K) (hband : Support.PrimeBand K)
    {B : ℝ} (hB : 2 ≤ B) : AtLevel B ⌈B * bandFactor K⌉₊ := by
  intro w hw P hP b
  let ps := P.sort (· ≥ ·)
  have hpr (p : ℕ) (hp : p ∈ ps) := (hP p ((mem_sort ..).mp hp)).1
  exact ⟨nodup_moduli_aux _ ps 1 b (sort_nodup ..) (fun p hp => ⟨hpr p hp, (hpr p hp).not_dvd_one⟩),
    mem_level_of_primeBand hK hband hB hw hP b⟩

/-- A single absolute `C` works for all budgets and all sieve sets. -/
theorem exists_linear_level : ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 2 ≤ B → AtLevel B ⌈B * C⌉₊ := by
  obtain ⟨K, hK, hband⟩ := Mertens.primeBand_exists
  exact ⟨bandFactor K, exp_pos _, fun _ hB => atLevel_of_primeBand hK.le hband hB⟩

theorem exists_level (B : ℝ) (hB : 2 ≤ B) : ∃ J : ℕ, AtLevel B J := by
  obtain ⟨C, _, hC⟩ := exists_linear_level
  exact ⟨⌈B * C⌉₊, hC B hB⟩

/-- Absolute level for the budget `S = 40 * a ps`, for both root flags. -/
theorem exists_level_40 : ∃ J : ℕ, AtLevel 40 J := exists_level 40 (by norm_num)

end
end Erdos970.FundamentalLevel
