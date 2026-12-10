import Submission.Proof.Mertens10
/-! # Two-sided uniform Mertens transport on bands -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

open scoped ArithmeticFunction BigOperators
namespace Erdos970.Mertens10
private noncomputable def plog (n : ℕ) : ℝ := ∑ m ∈ Finset.Icc 1 n,
  (if m.Prime then Real.log m else 0)/(m:ℝ)

private lemma plog_est : ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 2 ≤ n → |plog n - Real.log n| ≤ K := by
  classical
  obtain ⟨C,hC0,hC⟩ := mertensEstimate
  let g := fun n : ℕ => (if n.Prime then 0 else Λ n) / (n:ℝ)
  have hsum : Summable g := by
    convert ArithmeticFunction.vonMangoldt.summable_residueClass_non_primes_div (0:ZMod 1) using 1
    ext n
    simp [g,ArithmeticFunction.vonMangoldt.residueClass,Subsingleton.elim (n:ZMod 1) 0]
  have hg n : 0 ≤ g n := div_nonneg (by split_ifs <;> positivity [ArithmeticFunction.vonMangoldt_nonneg (n:=n)]) (by positivity)
  refine ⟨C+∑' n, g n, add_pos_of_pos_of_nonneg hC0 (tsum_nonneg hg), ?_⟩
  intro n hn
  have he : mertensPartialSum n = plog n + ∑ d ∈ Finset.Icc 1 n, g d := by
    unfold mertensPartialSum plog
    rw [←Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun d _ => ?_
    dsimp [g]; by_cases hd : d.Prime
    · simp [hd,ArithmeticFunction.vonMangoldt_apply_prime hd]
    · simp [hd]
  have hbd := hsum.sum_le_tsum (Finset.Icc 1 n) fun d _ => hg d
  have hnn := Finset.sum_nonneg (s:=Finset.Icc 1 n) (fun d _ => hg d)
  rw [abs_le] at *
  have hest := abs_le.mp (hC hn)
  rw [he] at hest
  constructor <;> linarith

private lemma plog_succ (n : ℕ) : plog (n+1) = plog n + (if (n+1).Prime then Real.log ((n+1:ℕ):ℝ) else 0)/((n+1:ℕ):ℝ) := by
  simp only [plog, ← Finset.insert_Icc_right_eq_Icc_add_one (by omega : 1 ≤ n + 1)]
  rw [Finset.sum_insert (by simp), add_comm]

private noncomputable def pr (n : ℕ) : ℝ := if n.Prime then (n:ℝ)⁻¹ else 0

private lemma weighted_lower {C : ℝ} (hC : ∀ n : ℕ, 2 ≤ n →
    |plog n - Real.log n| ≤ C) {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
      Real.log (Real.log b) - Real.log (Real.log a) +
      (plog b - Real.log b + C + 1) / Real.log b -
      (plog a - Real.log a + C + 1) / Real.log a ≤ ∑ n ∈ Finset.Ioc a b, pr n := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ n han ih =>
    have hn : 2 ≤ n := ha.trans han
    let l : ℝ := Real.log n
    let L : ℝ := Real.log ((n+1:ℕ):ℝ)
    have hnn : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have hl : 0 < l := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hL : 0 < L := Real.log_pos (by exact_mod_cast (by omega : 1 < n+1))
    have hmono : l ≤ L := Real.log_le_log (by linarith) (by exact_mod_cast n.le_succ)
    have hstep : L-l ≤ 1 := by
      have hlog := Real.log_le_sub_one_of_pos (div_pos (by positivity : 0 < ((n+1:ℕ):ℝ)) (by linarith : 0 < (n:ℝ)))
      rw [Real.log_div (by positivity) (by linarith : (n:ℝ)≠0)] at hlog
      refine hlog.trans ?_; rw [sub_le_iff_le_add,div_le_iff₀ (by linarith : 0<(n:ℝ))]; push_cast; linarith
    have hbase : Real.log L - Real.log l + 1/L - 1/l ≤ (L-l)/L := by
      have hlog := Real.log_le_sub_one_of_pos (div_pos hL hl)
      rw [Real.log_div hL.ne' hl.ne'] at hlog
      grw [hlog]; field_simp; nlinarith [mul_nonneg (sub_nonneg.mpr hmono) (sub_nonneg.mpr hstep)]
    have hEP : 0 ≤ plog n-l+C := by
      have hu := (abs_le.mp (hC n hn)).1
      dsimp only [l]; linarith
    have herr : (plog n-l+C)/L ≤ (plog n-l+C)/l := div_le_div_of_nonneg_left hEP hl hmono
    have hcoeff : pr (n+1) = (plog (n+1)-plog n)/L := by
      rw [plog_succ]; dsimp [pr,L]
      have hhlog : Real.log ((n+1:ℕ):ℝ) ≠ 0 := hL.ne'
      split_ifs <;> simp only [add_sub_cancel_left] <;> field_simp
      simp
    have hstep' : Real.log L - Real.log l + (plog (n+1)-L+C+1)/L - (plog n-l+C+1)/l ≤ pr (n+1) := by
      rw [hcoeff]
      simp only [add_div, sub_div] at hbase herr ⊢
      linarith only [hbase,herr]
    rw [← Finset.insert_Ioc_right_eq_Ioc_add_one han, Finset.sum_insert (by simp)]
    dsimp only [L,l] at hstep'; linarith

/-- Uniform lower Mertens reciprocal-band estimate with natural cutoffs. -/
theorem full_prime_sum_inv_lower : ∃ C : ℝ, 0 < C ∧ ∀ (a b : ℕ), 2 ≤ a → a ≤ b →
    Real.log (Real.log b) - Real.log (Real.log a) - C / Real.log a ≤
      ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, (p:ℝ)⁻¹ := by
  obtain ⟨C,hCpos,hC⟩ := plog_est
  refine ⟨2*C+1, by positivity, ?_⟩
  intro a b ha hab
  have hu := (abs_le.mp (hC a ha)).2
  have hl := (abs_le.mp (hC b (ha.trans hab))).1
  have halog : 0 < Real.log a := Real.log_pos (by exact_mod_cast (by omega : 1 < a))
  have hblog : 0 < Real.log b := Real.log_pos (by exact_mod_cast (by omega : 1 < b))
  have hb' : 0 ≤ (plog b - Real.log b + C+1)/Real.log b := div_nonneg (by linarith) hblog.le
  have ha' : (plog a - Real.log a + C+1)/Real.log a ≤ (2*C+1)/Real.log a := div_le_div_of_nonneg_right (by linarith) halog.le
  rw [Finset.sum_filter]
  exact (by linarith only [hb',ha'] : _ ≤ _ + (plog b - Real.log b + C+1)/Real.log b - (plog a - Real.log a + C+1)/Real.log a).trans (weighted_lower hC ha hab)

/-- Replacing the real cutoff by its floor alters the double logarithm by `O(1/log x)`. -/
private lemma dblLog_floor {x : ℝ} (h : 4 ≤ x) :
    Real.log (Real.log x) - Real.log (Real.log ⌊x⌋₊) ≤ 2*Real.log 2 / Real.log x ∧
    Real.log x ≤ 2*Real.log ⌊x⌋₊ := by
  let n := ⌊x⌋₊
  have hn : 2 ≤ n := Nat.le_floor (by norm_num; linarith)
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have h01 : x ≤ 2*n := by
    have h' := Nat.lt_floor_add_one x; change x < (n:ℝ)+1 at h'; linarith
  have hnx : Real.log x ≤ Real.log 2 + Real.log n := by
    rw [←Real.log_mul (by norm_num) (by linarith : (n:ℝ)≠0)]
    exact Real.log_le_log (by linarith) h01
  have h1x : 0 < Real.log x := Real.log_pos (by linarith)
  have h1n : 0 < Real.log n := Real.log_pos (by linarith)
  have htwo := Real.log_le_log (by norm_num : 0 < (2:ℝ)) hn'
  have hscale : Real.log x ≤ 2*Real.log n := by linarith
  refine ⟨?_,hscale⟩
  change Real.log (Real.log x) - Real.log (Real.log n) ≤ _
  rw [←Real.log_div h1x.ne' h1n.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos h1x h1n)).trans (le_trans (b:=Real.log 2 / Real.log n) ?_ ?_)
  · rw [sub_le_iff_le_add,div_le_iff₀ h1n]; field_simp; linarith
  · rw [div_le_div_iff₀ h1n h1x]; nlinarith [mul_nonneg (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)) (sub_nonneg.mpr hscale)]

/-- Full prime set on a real band `(A,B]`. -/
noncomputable def primeBand (A B : ℝ) := (Finset.Ioc ⌊A⌋₊ ⌊B⌋₊).filter Nat.Prime

lemma mem_primeBand {p : ℕ} {A B : ℝ} (h : 0 ≤ A) (h' : 0 ≤ B) :
    p ∈ primeBand A B ↔ p.Prime ∧ A < (p:ℝ) ∧ (p:ℝ) ≤ B := by
  simp only [primeBand,Finset.mem_filter,Finset.mem_Ioc,Nat.floor_lt h, Nat.le_floor_iff h']
  tauto

/-- Two-sided Mertens reciprocal sum with uniform cutoff error. -/
theorem full_prime_sum_inv_real : ∃ C : ℝ, 0 < C ∧ ∀ {A B : ℝ}, 4 ≤ A → A ≤ B →
    |(∑ p ∈ primeBand A B, (p:ℝ)⁻¹) - (Real.log (Real.log B) - Real.log (Real.log A))| ≤ C / Real.log A := by
  obtain ⟨C,hC0,hC⟩ := full_prime_sum_inv_lower
  obtain ⟨K,hK0,hK⟩ := prime_sum_inv_le_real
  refine ⟨K+2*(C+Real.log 2),by positivity,?_⟩
  intro A B hA hAB
  let a := ⌊A⌋₊
  let b := ⌊B⌋₊
  have ha : 2 ≤ a := Nat.le_floor (by norm_num; linarith)
  have hab : a ≤ b := Nat.floor_mono hAB
  have hpA : 0 < Real.log A := Real.log_pos (by linarith)
  have hpB : 0 < Real.log B := Real.log_pos (by linarith)
  have hpa : 0 < Real.log a := Real.log_pos (by exact_mod_cast (by omega : 1 < a))
  have hpb : 0 < Real.log b := Real.log_pos (by exact_mod_cast (by omega : 1 < b))
  have hupper := hK A B (primeBand A B) hA hAB fun p hp => (mem_primeBand (by linarith) (by linarith)).mp hp
  have hlower := hC a b ha hab
  have huA : Real.log (Real.log a) ≤ Real.log (Real.log A) :=
    Real.log_le_log hpa (Real.log_le_log (by exact_mod_cast (by omega : 0 < a)) (Nat.floor_le (by linarith)))
  have huB := (dblLog_floor (hA.trans hAB)).1
  have hsc : C / Real.log a ≤ (2*C)/Real.log A := by
    rw [div_le_div_iff₀ hpa hpA]; nlinarith [mul_nonneg hC0.le (sub_nonneg.mpr (dblLog_floor hA).2)]
  have htr : 2*Real.log 2/Real.log B ≤ 2*Real.log 2/Real.log A :=
    div_le_div_of_nonneg_left (by positivity) hpA (Real.log_le_log (by linarith) hAB)
  change _ ≤ ∑ p ∈ primeBand A B, (p:ℝ)⁻¹ at hlower
  rw [abs_le,add_div,mul_add,add_div]
  have ha0 : 0 ≤ K/Real.log A := by positivity
  have ha1 : 0 ≤ (2*C)/Real.log A := by positivity
  have ha2 : 0 ≤ (2*Real.log 2)/Real.log A := by positivity
  change Real.log (Real.log B) - Real.log (Real.log b) ≤ _ at huB
  constructor <;> linarith

private lemma log_one_sub_inv_nat {n : ℕ} (hn : 2 ≤ n) :
    0 ≤ -Real.log (1-(n:ℝ)⁻¹) - (n:ℝ)⁻¹ ∧
    -Real.log (1-(n:ℝ)⁻¹) - (n:ℝ)⁻¹ ≤ (((n:ℝ)-1)⁻¹ - (n:ℝ)⁻¹) := by
  have hn' : (1:ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hx : 0 < 1-(n:ℝ)⁻¹ := sub_pos.mpr ((inv_lt_one₀ (by linarith)).mpr hn')
  have hu := Real.log_le_sub_one_of_pos hx
  have hL := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [Real.log_inv] at hL
  constructor
  · linarith
  · have hrat : (1-(n:ℝ)⁻¹)⁻¹ - 1 = ((n:ℝ)-1)⁻¹ := by
      field_simp [hx.ne',sub_ne_zero_of_ne hn'.ne']; ring
    linarith

private lemma telesc {a b : ℕ} (hab : a ≤ b) :
   ∑ p ∈ Finset.Ioc a b, (((p:ℝ)-1)⁻¹ - (p:ℝ)⁻¹) = (a:ℝ)⁻¹ - (b:ℝ)⁻¹ := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ n han ih => rw [← Finset.insert_Ioc_right_eq_Ioc_add_one han, Finset.sum_insert (by simp), ih]; push_cast; ring_nf

/-- Uniform logarithmic Mertens product estimate on every real band: this is the normalized
    sieve volume multiplied by `log B/log A`, tending to 1 uniformly as `A → ∞`. -/
theorem log_volume_band : ∃ C : ℝ, 0 < C ∧ ∀ {A B : ℝ}, 4 ≤ A → A ≤ B →
    |Real.log (∏ p ∈ primeBand A B, (1 - (p:ℝ)⁻¹)) + (Real.log (Real.log B) - Real.log (Real.log A))| ≤
    C / Real.log A := by
  obtain ⟨C,hC0,hC⟩ := full_prime_sum_inv_real
  refine ⟨C+2,by positivity,?_⟩
  intro A B hA hAB
  let P := primeBand A B
  let a := ⌊A⌋₊
  let b := ⌊B⌋₊
  have ha : 2 ≤ a := Nat.le_floor (by norm_num; linarith)
  have hab : a ≤ b := Nat.floor_mono hAB
  have hlogA : 0 < Real.log A := Real.log_pos (by linarith)
  have hp (p : ℕ) (h : p ∈ P) : 2 ≤ p := ((mem_primeBand (by linarith) (by linarith)).mp h).1.two_le
  have hpos (p : ℕ) (h : p ∈ P) : 0 < 1-(p:ℝ)⁻¹ := sub_pos.mpr ((inv_lt_one₀ (by exact_mod_cast (by have := hp p h; omega : 0 < p))).mpr (by exact_mod_cast (by have := hp p h; omega : 1 < p)))
  let D := fun p : ℕ => -Real.log (1-(p:ℝ)⁻¹) - (p:ℝ)⁻¹
  have h0 : 0 ≤ ∑ p ∈ P, D p := Finset.sum_nonneg fun p h => (log_one_sub_inv_nat (hp p h)).1
  have h1 : ∑ p ∈ P, D p ≤ 2 / Real.log A := calc
    _ ≤ ∑ p ∈ P, (((p:ℝ)-1)⁻¹ - (p:ℝ)⁻¹) := Finset.sum_le_sum fun p h => (log_one_sub_inv_nat (hp p h)).2
    _ ≤ ∑ p ∈ Finset.Ioc a b, (((p:ℝ)-1)⁻¹ - (p:ℝ)⁻¹) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..) ?_
      intro p h _; have := (Finset.mem_Ioc.mp h).1
      apply sub_nonneg.mpr; exact inv_anti₀ (sub_pos.mpr (by exact_mod_cast (by omega : 1 < p))) (by linarith)
    _ = _ := telesc hab
    _ ≤ (a:ℝ)⁻¹ := sub_le_self _ (by positivity)
    _ ≤ 2 / Real.log A := by
      have hx := Nat.lt_floor_add_one A; change A < (a:ℝ)+1 at hx
      rw [inv_eq_one_div,div_le_div_iff₀ (by exact_mod_cast (by omega : 0<a)) hlogA]; have hlog := Real.log_le_sub_one_of_pos (by linarith : 0 < A)
      have ha' : (1:ℝ) ≤ a := by exact_mod_cast (by omega : 1 ≤ a)
      linarith
  dsimp only [D] at h0 h1
  simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib] at h0 h1
  have hh := abs_le.mp (hC hA hAB)
  change |Real.log (∏ p ∈ P, (1-(p:ℝ)⁻¹)) + _| ≤ _
  rw [Real.log_prod fun p h => (hpos p h).ne', abs_le, add_div]
  change -(C/Real.log A) ≤ (∑ p ∈ P, (p:ℝ)⁻¹)-_ ∧ _ at hh
  constructor <;> linarith [show (0:ℝ) ≤ 2/Real.log A by positivity]

/-- Sandwich for the normalized sieve volume on an arbitrary full band `(A,B]`. -/
theorem volume_sandwich : ∃ C : ℝ, 0 < C ∧ ∀ {A B : ℝ}, 4 ≤ A → A ≤ B →
    let V := ∏ p ∈ primeBand A B, (1-(p:ℝ)⁻¹)
    Real.exp (-C/Real.log A) ≤ V*Real.log B/Real.log A ∧
      V*Real.log B/Real.log A ≤ Real.exp (C/Real.log A) := by
  obtain ⟨C,hCpos,hC⟩ := log_volume_band
  refine ⟨C,hCpos,?_⟩
  intro A B hA hAB; dsimp only
  let V := ∏ p ∈ primeBand A B, (1-(p:ℝ)⁻¹)
  have hpos : 0 < V := Finset.prod_pos fun p hp => by
    have hpr := ((mem_primeBand (by linarith) (by linarith)).mp hp).1
    exact sub_pos.mpr ((inv_lt_one₀ (by exact_mod_cast hpr.pos)).mpr (by exact_mod_cast hpr.one_lt))
  have ha : 0 < Real.log A := Real.log_pos (by linarith)
  have hb : 0 < Real.log B := Real.log_pos (by linarith)
  have hh := abs_le.mp (hC hA hAB)
  have he : Real.exp (Real.log V + (Real.log (Real.log B) - Real.log (Real.log A))) = V*Real.log B/Real.log A := by
    rw [Real.exp_add,Real.exp_sub,Real.exp_log hpos,Real.exp_log ha,Real.exp_log hb]; ring
  change _ ≤ V*Real.log B/Real.log A ∧ V*Real.log B/Real.log A ≤ _
  rw [←he,neg_div,Real.exp_le_exp,Real.exp_le_exp]
  exact hh

end Erdos970.Mertens10
#print axioms Erdos970.Mertens10.volume_sandwich
