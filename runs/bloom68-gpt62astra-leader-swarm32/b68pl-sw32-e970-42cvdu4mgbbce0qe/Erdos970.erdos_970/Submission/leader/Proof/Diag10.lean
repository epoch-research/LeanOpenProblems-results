import Submission.Proof.ShiftHarm10
import Submission.Proof.RadLower10

/-!
# Shifted lower bound for the actual positive masked Selberg denominator

Natural rough multiples give the lower bound by grouping into radical fibers.
Their harmonic endpoint is evaluated with the full finite Euler derivative;
only the bounded-error Mertens estimate for `Σ Λ(n)/n` is used for the resulting
prime drift. All range and relative-error limits are discharged uniformly.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.Diag10
open scoped ArithmeticFunction
open Finset Filter Topology Erdos970.Third10 Erdos970.Long10

/-- Lower drift in the Euler derivative at every real cutoff. -/
theorem prime_drift : ∃ K > (0:ℝ), ∀ W:ℝ, 4≤W →
    Real.log W - K ≤ ∑ p ∈ ⌊W⌋₊.primesLE, Real.log p / ((p:ℝ)-1) := by
  classical
  obtain ⟨C,hC0,h⟩ := Mertens10.mertensEstimate
  let g (n : ℕ) := (if n.Prime then 0 else Λ n) / (n:ℝ)
  have hsum : Summable g := by
    convert ArithmeticFunction.vonMangoldt.summable_residueClass_non_primes_div (0:ZMod 1) using 1
    ext n
    simp [g,ArithmeticFunction.vonMangoldt.residueClass,Subsingleton.elim (n:ZMod 1) 0]
  have hg n : 0 ≤ g n := div_nonneg (by split_ifs <;> positivity [ArithmeticFunction.vonMangoldt_nonneg (n:=n)]) (by positivity)
  refine ⟨C + (∑' n,g n) + Real.log 2, ?_,?_⟩
  · have ht : 0 ≤ ∑' n,g n := tsum_nonneg hg
    positivity
  intro W hW
  let N := ⌊W⌋₊
  have hN : 2 ≤ N := Nat.le_floor (by norm_num; linarith)
  have hN' : (0:ℝ)<N := by exact_mod_cast (by omega : 0<N)
  have hN1 : 1 ≤ (N:ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hlog : Real.log W ≤ Real.log N + Real.log 2 := by
    rw [←Real.log_mul hN'.ne' (by norm_num)]
    apply Real.log_le_log (by linarith)
    have hfl : W < (N:ℝ)+1 := Nat.lt_floor_add_one W
    linarith
  have hsplit : Mertens10.mertensPartialSum N =
      (∑ p∈(Icc 1 N).filter Nat.Prime, Real.log p/(p:ℝ)) + ∑ n∈Icc 1 N, g n := by
    unfold Mertens10.mertensPartialSum
    rw [sum_filter,←sum_add_distrib]
    refine sum_congr rfl fun n _ ↦ ?_
    by_cases hp : n.Prime
    · simp [g,hp,ArithmeticFunction.vonMangoldt_apply_prime hp]
    · simp [g,hp]
  have hset : (Icc 1 N).filter Nat.Prime = N.primesLE := by
    ext p
    simp only [mem_filter,mem_Icc,Nat.mem_primesLE]
    exact ⟨fun h ↦ ⟨h.1.2,h.2⟩,fun h ↦ ⟨⟨h.2.one_le,h.1⟩,h.2⟩⟩
  rw [hset] at hsplit
  have hle : (∑ p∈N.primesLE, Real.log p/(p:ℝ)) ≤ ∑ p∈N.primesLE, Real.log p/((p:ℝ)-1) := by
    refine sum_le_sum fun p hp ↦ ?_
    have hP := (Nat.mem_primesLE.mp hp).2
    have hP' : (1:ℝ)<p := by exact_mod_cast hP.one_lt
    exact div_le_div_of_nonneg_left (Real.log_natCast_nonneg p) (by linarith) (by linarith)
  have hlog' := (abs_le.mp (h hN)).1
  have hg' := hsum.sum_le_tsum (Icc 1 N) fun n _ ↦ hg n
  change Real.log W - _ ≤ ∑ p∈N.primesLE, _
  linarith

/-- Actual integer support of the squarefree masked diagonal. -/
noncomputable def roughSF (W : ℝ) (R : ℕ) :=
  (Icc 1 R).filter (fun d : ℕ ↦ Squarefree d ∧ ∀ p : ℕ, p ∈ d.primeFactors → W < (p:ℝ))

/-- Normalized weight of the actual squarefree masked diagonal (= `G_W(R)`
in the usual prime-subset basis). -/
noncomputable def diag (W : ℝ) (R : ℕ) := ∑ d ∈ roughSF W R, 1/(d.totient:ℝ)

private theorem avoid_iff {W:ℝ} (hW : 0 ≤ W) {n : ℕ} (hn : 0<n) :
    (∀ p ∈ ⌊W⌋₊.primesLE, ¬ p ∣ n) ↔ ∀ p∈n.primeFactors, W < (p:ℝ) := by
  constructor
  · intro h p hp
    by_contra! hn'
    exact h p (Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff hW).mpr hn', Nat.prime_of_mem_primeFactors hp⟩)
      (Nat.dvd_of_mem_primeFactors hp)
  · intro h p hp hd
    obtain ⟨hle,hP⟩ := Nat.mem_primesLE.mp hp
    exact (not_lt_of_ge ((Nat.le_floor_iff hW).mp hle))
      (h p (Nat.mem_primeFactors.mpr ⟨hP,hd,hn.ne'⟩))

private theorem harmonic_le_diag {W:ℝ} {R : ℕ} (hW : 0≤W) :
    (∑ n∈Icc 1 R with ∀p∈⌊W⌋₊.primesLE, ¬p∣n,(n:ℝ)⁻¹) ≤ diag W R := by
  apply le_trans (le_of_eq ?_) (radical_lower W R hW)
  apply sum_congr _ (fun _ _ ↦ rfl)
  ext n
  simp only [mem_filter]
  constructor <;> (rintro ⟨hn,h⟩; refine ⟨hn,?_⟩)
  · exact (avoid_iff hW (mem_Icc.mp hn).1).mp h
  · exact (avoid_iff hW (mem_Icc.mp hn).1).mpr h

/-- Every normalized lower power range `Wᵉ ≤ log R` has the true shifted
positive diagonal, uniformly for all integer cutoffs. No Rankin hypothesis is
left in the signature. -/
theorem diagonal_lower {e ε : ℝ} (he : 0<e) (hε : 0<ε) :
    ∀ᶠ W : ℝ in atTop, ∀ R : ℕ, W^e ≤ Real.log R →
      Real.log R + (1-ε)*Real.log W ≤ diag W R / fullV ⌊W⌋₊ := by
  let r := Real.exp (-Real.eulerMascheroniConstant)
  have hr : 0 < r := Real.exp_pos _
  obtain ⟨K,hK,hdrift⟩ := prime_drift
  obtain ⟨δ,hδ,hδ1,hbudget⟩ := polylog_level he
  have hVol := real_volume_limit.eventually (lt_mem_nhds (by linarith : r/2 < r))
  have hepow := Real.tendsto_exp_atTop.comp (tendsto_rpow_atTop he)
  have hpow := ((tendsto_rpow_neg_atTop (by positivity : 0<δ/2)).comp hepow).const_mul (5/δ)
  simp only [mul_zero] at hpow
  filter_upwards [hVol,hbudget,(Real.tendsto_log_atTop.eventually_ge_atTop (2*K/ε)),
    hpow.eventually (gt_mem_nhds (mul_pos (div_pos hε zero_lt_two) (div_pos hr zero_lt_two))),
    eventually_ge_atTop (4:ℝ)] with W hV hbudget hK' hE hW
  intro R hR
  have hwp : 0<W := by linarith
  have hRp : 0 < (R:ℝ) := by
    have h : 0 < Real.log R := (Real.rpow_pos_of_pos hwp e).trans_le hR
    exact zero_lt_one.trans ((Real.log_pos_iff (Nat.cast_nonneg R)).mp h)
  have hD := (abs_le.mp (shift_harmonic ⌊W⌋₊.primesLE hRp (by linarith) hδ hδ1
    (fun p hp ↦ ⟨(Nat.mem_primesLE.mp hp).2,(Nat.le_floor_iff hwp.le).mp (Nat.mem_primesLE.mp hp).1⟩))).1
  simp only [Nat.floor_natCast] at hD
  have hV' := fullV_pos ⌊W⌋₊
  have hraw := harmonic_le_diag (R:=R) hwp.le
  have hscale : Real.exp (W^e) ≤ R := by simpa [Real.exp_log hRp] using Real.exp_le_exp.mpr hR
  have hfisc : (5/δ)*(R:ℝ)^(-δ) * Real.exp (W^δ*(1+Real.log W)) ≤ ε/2 * (r/2) := by
    have hs := hbudget.trans (mul_le_mul_of_nonneg_left hR (by positivity))
    have hs' : Real.exp (W^δ*(1+Real.log W)) ≤ (R:ℝ)^(δ/2) := by
      rw [Real.rpow_def_of_pos hRp,mul_comm (Real.log R)]; exact Real.exp_le_exp.mpr hs
    calc
      _ ≤ (5/δ)*(R:ℝ)^(-δ)*(R:ℝ)^(δ/2) := mul_le_mul_of_nonneg_left hs' (by positivity)
      _ = (5/δ)*(R:ℝ)^(-(δ/2)) := by rw [mul_assoc,←Real.rpow_add hRp]; congr 2; ring
      _ ≤ (5/δ)*(Real.exp (W^e))^(-(δ/2)) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) hscale (by linarith)) (by positivity)
      _ ≤ _ := hE.le
  have hadd : K ≤ ε/2*Real.log W := by linarith [(div_le_iff₀ hε).mp hK']
  have hP := hdrift W hW
  have hγ := Real.one_half_lt_eulerMascheroniConstant
  have hm : Real.log R + (1-ε)*Real.log W + ε/2*Real.log W ≤
      Real.log R + Real.eulerMascheroniConstant + ∑ p∈⌊W⌋₊.primesLE, Real.log p/((p:ℝ)-1) := by linarith
  have hhV := mul_le_mul_of_nonneg_left hm hV'.le
  have hpay := mul_le_mul_of_nonneg_left hV.le (by positivity : 0≤ε/2)
  change -(5/δ*(R:ℝ)^(-δ)*Real.exp _) ≤ _ - fullV ⌊W⌋₊ * _ at hD
  rw [le_div_iff₀ hV']
  linarith only [hD,hfisc,hpay,hhV,hraw]

/-- Product map and truncated support written at the literal prime-subset level. -/
abbrev modulus (s : Finset ℕ) := ∏ p∈s,p

noncomputable abbrev basis (P : Finset ℕ) (R : ℕ) :=
  P.powerset.filter (fun s ↦ modulus s ≤ R)

/-- Every actual positive-diagonal integer has a witness in the true prime basis. -/
theorem roughSF_maps {W:ℝ} {R:ℕ} {P:Finset ℕ}
    (hp : ∀p∈R.primesLE, W<(p:ℝ) → p∈P) :
    roughSF W R ⊆ (basis P R).image modulus := by
  intro d hd
  obtain ⟨hdR,hsf,hrough⟩ := mem_filter.mp hd
  have hR := (mem_Icc.mp hdR).2
  have hpos := (mem_Icc.mp hdR).1
  have hd' : modulus d.primeFactors = d := Nat.prod_primeFactors_of_squarefree hsf
  refine mem_image.mpr ⟨d.primeFactors, mem_filter.mpr ⟨mem_powerset.mpr ?_, hd'.le.trans hR⟩,hd'⟩
  intro p h
  exact hp p (Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd hpos (Nat.dvd_of_mem_primeFactors h)).trans hR,
    Nat.prime_of_mem_primeFactors h⟩) (hrough p h)

/-- Usable lower bound on the actual denominator, with basis moduli indexed
by their integer products instead of subsets, including arbitrary enlargements. -/
theorem moduli_lower {e ε:ℝ} (he : 0<e) (hε : 0<ε) :
    ∀ᶠ W:ℝ in atTop, ∀ (R:ℕ) (P D:Finset ℕ), W^e ≤ Real.log R →
      (∀p∈R.primesLE, W<(p:ℝ) → p∈P) → (basis P R).image modulus ⊆ D →
      (Real.log R + (1-ε)*Real.log W)*fullV ⌊W⌋₊ ≤ ∑ d∈D, 1/(d.totient:ℝ) := by
  filter_upwards [diagonal_lower he hε] with W hw
  intro R P D hR hP hD
  exact ((le_div_iff₀ (fullV_pos _)).mp (hw R hR)).trans <|
    sum_le_sum_of_subset_of_nonneg ((roughSF_maps hP).trans hD) (fun _ _ _ ↦ by positivity)

/-- Equivalent lower bound on the literal Selberg prime-subset sum,
with denominator `∏(p-1)` prior to reindexing to totients. No sign hypotheses
on auxiliary weights occur. -/
theorem basis_lower {e ε:ℝ} (he : 0<e) (hε : 0<ε) :
    ∀ᶠ W:ℝ in atTop, ∀ (R:ℕ) (P:Finset ℕ), W^e ≤ Real.log R →
      (∀p∈P,Nat.Prime p) → (∀p∈R.primesLE, W<(p:ℝ) → p∈P) →
      (Real.log R + (1-ε)*Real.log W)*fullV ⌊W⌋₊ ≤
        ∑ s∈basis P R, ∏ p∈s, (1/((p:ℝ)-1)) := by
  filter_upwards [moduli_lower he hε] with W hw
  intro R P hR hp hP
  apply (hw R P _ hR hP (Subset.rfl)).trans (le_of_eq ?_)
  have hs {s : Finset ℕ} (h : s∈basis P R) : ∀ p∈s, Nat.Prime p :=
    fun p hm ↦ hp p (mem_powerset.mp (mem_filter.mp h).1 hm)
  have hf {s} (h : s∈basis P R) : (modulus s).primeFactors = s := Nat.primeFactors_prod (hs h)
  rw [sum_image (fun s h t h' heq ↦ by rw [←hf h,←hf h',heq])]
  refine sum_congr rfl fun s hm ↦ ?_
  have hpos : 0 < modulus s := prod_pos fun p hp ↦ (hs hm p hp).pos
  rw [Nat.totient_eq_div_primeFactors_mul (modulus s),hf hm,
      show modulus s / (∏ p∈s,p) = 1 from Nat.div_self hpos,one_mul,Nat.cast_prod]
  simp only [one_div,prod_inv_distrib]
  congr 1; refine prod_congr rfl fun p h ↦ ?_
  rw [Nat.cast_sub (hs hm p h).one_le,Nat.cast_one]

#print axioms diagonal_lower
#print axioms moduli_lower
#print axioms basis_lower
end Erdos970.Diag10
