import Submission.ChirpDict773Consumer
import Submission.PrimeFamily773

/-!
# Finite native inverse → sequential mixed inverse on rich prime shells

`RawInverse C` is a **finite premise**, not an axiom. It uses the uncentered,
truncated complex form, the actual norm representatives, and one specified
original slot. Its conclusion is a pair of real chirp frequencies, with the
kernel's `1/N` normalization. The power `C` is fixed *before* choosing the shell,
tests, significance, or divisor budget. No structured positivity is used.
-/
namespace ShellInverse773
noncomputable section
open Filter Scales773 Finish773 Erdos773.Native LiftKernel773 P773Kernel
open ChartBridge773 ChirpDict773 ChirpDict773Consumer

/-- Original four roles, before any sorting or symmetry of a chart. -/
def nativeTests {s : ℕ} (f : Role → V s) : Tests :=
  ⟨extC (f .first), extC (f .second), extC (f .third), extC (f .fourth)⟩

theorem get_nativeTests {s : ℕ} (f : Role → V s) (r : Role) :
    r.get (nativeTests f) = extC (f r) := by cases r <;> rfl

def nativeForm (s : ℕ) (f : Role → V s) : ℂ :=
  form (P s) (N s) (S s) true (extC (f .first)) (extC (f .second))
    (extC (f .third)) (extC (f .fourth))

/-- Using the sum of the two windows also covers interfaces that use their maximum. -/
def TauCap (p n K : ℕ) : Prop :=
  ∀ j : ℕ, 0 < j → j ≤ 2*n + 4096*p^6 → j.divisors.card ≤ K

/-- Finite polynomial-loss inverse, specialized only to the actual signed-root tests needed
by the scalar lift. Both shell scarcity and the inverse form amplitude are absorbed in `K`. -/
def RawInverse (C : ℕ) : Prop := ∀ (s K : ℕ), 65536 ≤ K → K^C ≤ P s →
  P s ≤ K * M s → TauCap (P s) (N s) K → ∀ (f : Role → V s),
  (∀ r, Box (f r) 1) → ∀ r : Role, 1 / (K : ℝ) ≤ ‖nativeForm s f‖ →
  ∃ t h : ℝ, 1 / (K : ℝ)^C ≤ ‖nativeCorr (f r) t h‖

/-- The common-budget premise also consumes a finite theorem stated with *separate*
scarcity `Y`, significance denominator `Z`, divisor bound `D`, and any fixed positive
integer prefactor `a`. No eventual or asymptotic assertion is required of that theorem. -/
theorem rawInverse_of_product {a C : ℕ} (ha : 0 < a)
    (inv : ∀ (s Y Z D : ℕ), 4 ≤ Y → 2 ≤ Z → 2 ≤ D → P s ≤ Y*M s → TauCap (P s) (N s) D →
      (a*Y*Z*D)^C ≤ P s → ∀ (f : Role → V s), (∀ r, Box (f r) 1) → ∀ r : Role,
      1 / (Z : ℝ) ≤ ‖nativeForm s f‖ → ∃ t h : ℝ, 1 / ((a*Y*Z*D : ℕ) : ℝ)^C ≤ ‖nativeCorr (f r) t h‖) :
    RawInverse ((a + 3) * C) := by
  intro s K hK hshort hM hD f hf r hs
  have h2 : 1 < K := by omega
  have hb : a*K*K*K ≤ K^(a+3) := calc
    _ ≤ K^a*K*K*K := Nat.mul_le_mul_right K (Nat.mul_le_mul_right K (Nat.mul_le_mul_right K (Nat.lt_pow_self h2).le))
    _ = _ := by rw [pow_add]; ring
  have hpow : (a*K*K*K)^C ≤ K^((a+3)*C) := by rw [pow_mul]; exact Nat.pow_le_pow_left hb C
  obtain ⟨t,h,hit⟩ := inv s K K K (by omega) h2 h2 hM hD (hpow.trans hshort) f hf r hs
  have hpos : 0 < ((a*K*K*K : ℕ) : ℝ)^C := by positivity
  exact ⟨t,h,(one_div_le_one_div_of_le hpos (by exact_mod_cast hpow)).trans hit⟩

/- One integer budget on the original ultrafilter. -/

/-- `L` is any additional subpower requirement, e.g. the reciprocal amplitude of a
non-Tiny form. Finite maxima or products of further subpower requirements are allowed. -/
def budget (s : ℕ) (L : ℝ) : ℕ :=
  max (max 65536 (Degree773.divisorCap (N s))) (max ⌈(P s : ℝ) / M s⌉₊ ⌈L⌉₊)

theorem threshold_le_budget (s : ℕ) (L : ℝ) : 65536 ≤ budget s L :=
  (le_max_left ..).trans (le_max_left ..)

theorem divisorCap_le_budget (s : ℕ) (L : ℝ) : Degree773.divisorCap (N s) ≤ budget s L :=
  (le_max_right ..).trans (le_max_left ..)

theorem le_budget (s : ℕ) (L : ℝ) : L ≤ (budget s L : ℝ) :=
  (Nat.le_ceil L).trans (Nat.cast_le.mpr ((le_max_right ..).trans (le_max_right ..)))

theorem shell_le_budget_mul {s : ℕ} (hm : 0 < M s) (L : ℝ) : P s ≤ budget s L * M s := by
  have h : (P s : ℝ) / M s ≤ (budget s L : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_left ..).trans (le_max_right ..)))
  exact_mod_cast (div_le_iff₀ (Nat.cast_pos.mpr hm)).mp h

/-- The existing `Degree773.divisorCap` covers the whole required window, not just `2*N`.
The numeric restriction on `N` is harmless eventually and does not use a divisor estimate. -/
theorem tauCap_of_divisorCap {s K : ℕ} (hn : 4098 ≤ N s) (hd : Degree773.divisorCap (N s) ≤ K) :
    TauCap (P s) (N s) K := by
  have h6 : P s ^ 6 ≤ N s := Nat.pow_le_pow_right (Nat.pow_pos (by decide)) (by decide : 6 ≤ 32)
  have hm : 4098 * N s ≤ N s ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ hn
  intro j _ hj
  exact (Degree773.card_divisors_le_cap (N := N s) (by omega)).trans hd

private theorem subpow_ceil {α : Type*} {U : Ultrafilter α} {X F : α → ℝ}
    (hX : Tendsto X U atTop) (hF : Subpow U X F) :
    Subpow U X (fun i => (⌈F i⌉₊ : ℝ)) := by
  apply (hF.abs.add (Subpow.const hX 1) hX).of_eventually_le
  refine Eventually.of_forall fun i => ?_
  rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (show 0 ≤ |F i| + 1 by positivity)]
  exact (Nat.cast_le.mpr (Nat.ceil_mono (le_abs_self _))).trans (Nat.ceil_lt_add_one (abs_nonneg _)).le

variable {U : Ultrafilter ℕ} {k : ℕ → ℕ}

private theorem tendsto_N (hU : (U : Filter ℕ) ≤ atTop) (hk : StrictMono k) :
    Tendsto (fun i => N (k i)) U atTop := tendsto_shellN (hk.tendsto_atTop.mono_left hU)

private theorem rich_card (hU : (U : Filter ℕ) ≤ atTop) (hr : RichShells k) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ i in U, (P (k i) : ℝ) ^ (1 - δ) ≤ M (k i) := by
  simpa only [M, S, PrimeShell773.card_normReps] using (hr δ hδ).filter_mono hU

/-- One budget, independent of the exponent with which it will be used. -/
theorem subpow_budget (hU : (U : Filter ℕ) ≤ atTop) (hk : StrictMono k) (hr : RichShells k)
    {L : ℕ → ℝ} (hL : Subpow U (X k) L) :
    Subpow U (X k) (fun i => (budget (k i) (L i) : ℝ)) := by
  have hN := tendsto_N hU hk
  have hX : Tendsto (X k) U atTop := tendsto_natCast_atTop_atTop.comp hN
  have hρ : Subpow U (X k) (fun i => (P (k i) : ℝ) / M (k i)) := by
    apply Degree773.subpow_shellRatio (N := fun i => N (k i)) _ (rich_card hU hr)
    exact Eventually.of_forall fun i => ⟨Nat.pow_pos (by decide), Nat.le_self_pow (by decide : 32 ≠ 0) _⟩
  have hD : Subpow U (X k) (fun i => (Degree773.divisorCap (N (k i)) : ℝ)) := by
    simpa only [one_mul] using Degree773.subpow_mul_divisorCap hN 1
  simpa only [budget, Nat.cast_max, Nat.cast_ofNat] using
    (((Subpow.const hX 65536).max hD).max ((subpow_ceil hX hρ).max (subpow_ceil hX hL)))

/-- A subpower integer is smaller than the shell radius at **every fixed power**.
Use its `(32*C)`th power at exponent one and cancel the 32nd power; no diagonal subsequence. -/
theorem eventually_pow_le_P {J : ℕ → ℕ} (hN : Tendsto (fun i => N (k i)) U atTop)
    (hJ : Subpow U (X k) (fun i => (J i : ℝ))) (C : ℕ) :
    ∀ᶠ i in U, J i ^ C ≤ P (k i) := by
  have hX : Tendsto (X k) U atTop := tendsto_natCast_atTop_atTop.comp hN
  filter_upwards [(hJ.pow (C * 32) hX) 1 one_pos] with i hi
  rw [abs_of_nonneg (pow_nonneg (Nat.cast_nonneg _) _), Real.rpow_one] at hi
  have h : J i ^ (C * 32) ≤ N (k i) := by exact_mod_cast hi
  exact (Nat.pow_le_pow_iff_left (by decide : 32 ≠ 0)).mp (by rwa [← pow_mul])

/-- All finite inverse hypotheses at once, eventually for each *fixed* power of this
same budget. Rich shells supply `M>0`; the quotient `P/0=0` cannot fake that input. -/
theorem eventually_budget (hU : (U : Filter ℕ) ≤ atTop) (hk : StrictMono k) (hr : RichShells k)
    {L : ℕ → ℝ} (hL : Subpow U (X k) L) (C : ℕ) : ∀ᶠ i in U,
    let s := k i
    let K := budget s (L i)
    65536 ≤ K ∧ K^C ≤ P s ∧ P s ≤ K*M s ∧ TauCap (P s) (N s) K ∧ L i ≤ (K : ℝ) := by
  have hN := tendsto_N hU hk
  filter_upwards [hN.eventually_ge_atTop 4098, rich_card hU hr 1 one_pos,
    eventually_pow_le_P hN (subpow_budget hU hk hr hL) C] with i hn hm hshort
  simp only [sub_self, Real.rpow_zero] at hm
  have hm' : 1 ≤ M (k i) := by exact_mod_cast hm
  exact ⟨threshold_le_budget .., hshort, shell_le_budget_mul hm' _,
    tauCap_of_divisorCap hn (divisorCap_le_budget ..), le_budget ..⟩

/- The ultrafilter contradiction and the exact dictionary consumer. -/

/-- Every *particular* complex chirp is bounded by the native supremum. The range is
bounded even when `n=0`; we do not maximize over frequencies or exchange any suprema. -/
theorem norm_nativeCorr_le_nativeGamma {n : ℕ} (f : I n → ℝ) (t h : ℝ) :
    ‖nativeCorr f t h‖ ≤ nativeGamma f := by
  apply le_csSup (s := Set.range (fun p : ℝ × ℝ => ‖nativeCorr f p.1 p.2‖))
  · refine ⟨nativeScale n * Gamma f, ?_⟩
    rintro _ ⟨p, rfl⟩
    change ‖nativeCorr f p.1 p.2‖ ≤ _
    rw [norm_nativeCorr_eq]
    exact mul_le_mul_of_nonneg_left (norm_corr_le_Gamma ..) (by unfold nativeScale; positivity)
  · exact ⟨(t,h), rfl⟩

/-- A Tiny native bias in **any** chosen original slot forces even the complex norm to
be Tiny. The four unit tests and the designated role may all vary with the shell. -/
theorem tiny_norm_nativeForm {C : ℕ} (inv : RawInverse C) (hU : (U : Filter ℕ) ≤ atTop)
    (hk : StrictMono k) (hr : RichShells k) (f : (i : ℕ) → Role → V (k i))
    (hf : ∀ i r, Box (f i r) 1) (r : ℕ → Role)
    (ht : Tiny U (X k) (fun i => nativeGamma (f i (r i)))) :
    Tiny U (X k) (fun i => ‖nativeForm (k i) (f i)‖) := by
  let A (i : ℕ) := ‖nativeForm (k i) (f i)‖
  have hX : Tendsto (X k) U atTop := tendsto_natCast_atTop_atTop.comp (tendsto_N hU hk)
  by_contra hbad
  obtain ⟨hpos, hL⟩ := pos_inv_of_not_tiny (F := A) hX (Eventually.of_forall fun i => norm_nonneg _) hbad
  let J (i : ℕ) := budget (k i) (1 / A i)
  have hJ : Subpow U (X k) (fun i => (J i : ℝ)) := subpow_budget hU hk hr hL
  have hone : ∀ᶠ i in U, 1 ≤ nativeGamma (f i (r i)) * (J i : ℝ)^C := by
    filter_upwards [eventually_budget hU hk hr hL C, hpos] with i hi ha
    obtain ⟨hbig,hshort,hM,hD,hamp⟩ := hi
    have hj : 0 < (J i : ℝ) := Nat.cast_pos.mpr ((by decide : 0 < 65536).trans_le hbig)
    have hs : 1 / (J i : ℝ) ≤ A i := by
      apply (div_le_iff₀ hj).mpr
      simpa only [mul_comm] using (div_le_iff₀ ha).mp hamp
    obtain ⟨t,h,hw⟩ := inv (k i) (J i) hbig hshort hM hD (f i) (hf i) (r i) hs
    exact (div_le_iff₀ (pow_pos hj _)).mp (hw.trans (norm_nativeCorr_le_nativeGamma ..))
  apply not_tiny_one hX
  apply (ht.mul_subpow (hJ.pow C hX) hX).of_eventually_le
  exact hone.mono fun i hi => abs_one.trans_le (hi.trans (le_abs_self _))

/-- In particular, the exact real part of the trunc=true form required by the lift. -/
theorem tiny_re_nativeForm {C : ℕ} (inv : RawInverse C) (hU : (U : Filter ℕ) ≤ atTop)
    (hk : StrictMono k) (hr : RichShells k) (f : (i : ℕ) → Role → V (k i))
    (hf : ∀ i r, Box (f i r) 1) (r : ℕ → Role)
    (ht : Tiny U (X k) (fun i => nativeGamma (f i (r i)))) :
    Tiny U (X k) (fun i => (nativeForm (k i) (f i)).re) := by
  apply (tiny_norm_nativeForm inv hU hk hr f hf r ht).of_eventually_le
  exact Eventually.of_forall fun i => (Complex.abs_re_le_norm _).trans (le_abs_self _)

private def four {α : Type*} (x a g w : α) : Role → α
  | .first => x | .second => a | .third => g | .fourth => w

/-- This has literally the `inv` argument type of `ChirpDict773Consumer.mixed_of_nativeGamma`.
In its second conjunct it is the SECOND slot, not the first, whose bias is known. -/
theorem mixed_input_of_rawInverse {C : ℕ} (inv : RawInverse C) (hU : (U : Filter ℕ) ≤ atTop)
    (hk : StrictMono k) (hr : RichShells k) (y g z : (i : ℕ) → V (k i))
    (hy : ∀ i, Box (y i) 1) (hg : ∀ i, Box (g i) 1) (hz : ∀ i, Box (z i) 1)
    (ht : Tiny U (X k) (fun i => nativeGamma (y i))) :
    Tiny U (X k) (fun i => B (k i) (y i) (z i) (g i) (z i)) ∧
    Tiny U (X k) (fun i => B (k i) (z i) (y i) (z i) (g i)) := by
  constructor
  · exact tiny_re_nativeForm inv hU hk hr (fun i => four (y i) (z i) (g i) (z i))
      (by intro i r; cases r <;> first | exact hy i | exact hg i | exact hz i) (fun _ => .first) ht
  · exact tiny_re_nativeForm inv hU hk hr (fun i => four (z i) (y i) (z i) (g i))
      (by intro i r; cases r <;> first | exact hy i | exact hg i | exact hz i) (fun _ => .second) ht

/-- Only the finite inverse is an analytic premise here. The output is the actual
sequential mixed inverse for the chirp dictionary and the two native centered slices. -/
theorem sequentialMixedInv_of_rawInverse {C : ℕ} (inv : RawInverse C) {U : Ultrafilter ℕ}
    (hU : (U : Filter ℕ) ≤ atTop) {k : ℕ → ℕ} (hk : StrictMono k) (hr : RichShells k) :
    SequentialMixedInv U (X k) (fun i => slices (k i)) (HD k) :=
  mixed_of_nativeGamma (tendsto_N hU hk) (mixed_input_of_rawInverse inv hU hk hr)

/- Optional finite entry point, starting at the extracted prime family. -/

/-- The finite label extractor's `Shell` hypothesis holds for the *actual* representatives,
including its injectivity assertion. No prime-count or nonempty-shell hypothesis here. -/
theorem shell_normReps (s : ℕ) : P773KernelBounds.Shell (P s) (S s) := by
  have hn {q : ℕ} (hq : q ∈ PrimeShell773.splitPrimes s) : num (PrimeShell773.beta q) = q := by
    rw [num, PrimeShell773.norm_beta_of_mem hq, Int.natAbs_natCast]
  have data (π) (hπ : π ∈ S s) : (num π).Prime ∧ P s ≤ num π ∧ num π < 4 * P s ∧ num π % 4 = 1 := by
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hπ
    rw [hn hq]
    obtain ⟨⟨hl,hu⟩,hp,hm⟩ := PrimeShell773.mem_splitPrimes.mp hq
    exact ⟨hp,hl,by simpa only [P,shellP,pow_succ,Nat.mul_comm 4] using hu,hm⟩
  refine ⟨fun π hπ => (data π hπ).1, fun π hπ => (data π hπ).2.1,
    fun π hπ => (data π hπ).2.2.1, fun π hπ => (data π hπ).2.2.2, ?_⟩
  intro π hπ τ hτ he
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hπ
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hτ
  exact congrArg PrimeShell773.beta ((hn hp).symm.trans (he.trans (hn hq)))

theorem nativeTests_bounded {s : ℕ} {f : Role → V s} (hf : ∀ r, Box (f r) 1) :
    (nativeTests f).BoundedOn (N s) := by
  intro r u _
  rw [get_nativeTests]
  exact extC_bound zero_le_one (hf r) u

/-- Literal unnormalized sum with the negative phase from the native query/dechirping API
(`P773EndpointArith.HasChirp`). Defined here to keep this consumer independent of that producer. -/
def HasNegChirp (n : ℕ) (v : SFn) (H : ℝ) : Prop :=
  ∃ t h : ℝ, (n : ℝ) ≤ H * ‖∑ u ∈ MidpointCombGram773.box n,
    v u * MidpointCombGram773.e (-(t*(u:ℝ)^2+h*u))‖

/-- Reversing BOTH frequencies converts the native negative phase to the dictionary's
plus phase. The denominator is exactly `n`, not the cardinality `2*n+1`. -/
theorem nativeCorr_of_negChirp {n : ℕ} {v : I n → ℝ} {H : ℝ} (hn : 0 < n) (hH : 0 < H)
    (hh : HasNegChirp n (extC v) H) : ∃ t h : ℝ, 1 / H ≤ ‖nativeCorr v t h‖ := by
  obtain ⟨t,h,hit⟩ := hh
  have ph (u : ℤ) : MidpointCombGram773.e (-(t*(u:ℝ)^2+h*u)) = chirp (-t) (-h) u := by
    unfold MidpointCombGram773.e chirp P773Osc1D.e
    rw [show -(t*(u:ℝ)^2+h*u) = (-t)*(u:ℝ)^2+(-h)*u by ring, mul_comm _ Complex.I]
  simp_rw [ph] at hit
  refine ⟨-t,-h,?_⟩
  rw [nativeCorr, mu, norm_div, Complex.norm_natCast, div_le_div_iff₀ hH (Nat.cast_pos.mpr hn), one_mul]
  simpa only [box_eq_rootI, mul_comm H, extC, extend] using hit

/-- Alternative finite **premise** after the proved prime extraction. `b` is the loss of
the unpruned family, `K` the possibly larger divisor-inclusive base to pass to angle pruning.
The sum concerns the first test of that *same* branch; it is not a freely chosen slot. -/
def LabelInverse (C : ℕ) : Prop :=
  ∀ {p n b K : ℕ} {S₀ : Finset G} {F : Tests} {r : Role} {d : Branch} {E : Finset (ℕ × ℕ)},
  n = p^32 → 65536 ≤ K → b ≤ K → K^64 ≤ p → K^C ≤ p →
  (∀ j : ℕ, 0 < j → j ≤ max (4096*p^6) (2*n) → j.divisors.card ≤ K) →
  PrimeFamily773.Family p n b S₀ F r d E → HasNegChirp n (d.forRole r (F.cropped n)).first ((K : ℝ)^C)

/-- Assemble the finite raw premise using the *proved* `PrimeFamily773.extract`.
We use `Y=Z=K`, then `L=K^24` dominates both `(10000*Y*Z)^8` and the divisor budget.
The separation `L^64 ≤ P` is explicitly provided, as required by angle pruning. -/
theorem rawInverse_of_labelInverse {C : ℕ} (labels : LabelInverse C) : RawInverse (24 * max 64 C) := by
  intro s K hK hshort hM hD f hf r hs
  let L := K^24
  have hk : 0 < K := by omega
  have hkL : K ≤ L := Nat.le_self_pow (by decide : 24 ≠ 0) K
  have hL : 0 < L := hk.trans_le hkL
  have hprime : PrimeFamily773.K K K ≤ L := by
    have ht : 10000 * K * K ≤ K ^ 3 := calc
      _ ≤ K * K * K := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega : 10000 ≤ K))
      _ = K^3 := by ring
    exact (Nat.pow_le_pow_left ht 8).trans_eq (pow_mul K 3 8).symm
  have hpowers (a : ℕ) (ha : a ≤ max 64 C) : L^a ≤ P s :=
    (Nat.pow_le_pow_right hL ha).trans (by simpa only [L, ← pow_mul] using hshort)
  have h64 := hpowers 64 (le_max_left ..)
  have hp : 2 ≤ P s := (by omega : 2 ≤ L).trans ((Nat.le_self_pow (by decide : 64 ≠ 0) L).trans h64)
  have hlarge := (Nat.pow_le_pow_left hprime 4).trans (hpowers 4 ((by decide : 4 ≤ 64).trans (le_max_left ..)))
  obtain ⟨d,E,D⟩ := PrimeFamily773.extract (N := N s) hp rfl (shell_normReps s) (by omega : 4 ≤ K) hM
    (by omega : 2 ≤ K) hlarge (nativeTests f) (nativeTests_bounded hf) r hs
  have hit := labels (n := N s) (K := L) rfl (hK.trans hkL) hprime h64 (hpowers C (le_max_right ..))
    (fun j hj hwin => (hD j hj (hwin.trans (max_le (Nat.le_add_left ..) (Nat.le_add_right ..)))).trans hkL) D
  rw [D.first_eq, get_nativeTests, show crop (N s) (extC (f r)) = extC (f r) from funext (crop_extC _)] at hit
  obtain ⟨t,h,hh⟩ := nativeCorr_of_negChirp (N_pos s) (pow_pos (Nat.cast_pos.mpr hL) C) hit
  have hend : L^C ≤ K^(24 * max 64 C) := by rw [pow_mul]; exact Nat.pow_le_pow_right hL (le_max_right ..)
  exact ⟨t,h,(one_div_le_one_div_of_le (pow_pos (Nat.cast_pos.mpr hL) C) (by exact_mod_cast hend)).trans hh⟩

/-- A label-to-chirp theorem with one uniform finite loss exponent suffices on *every*
strictly increasing rich shell sequence, for every ultrafilter refining `atTop`. -/
theorem sequentialMixedInv_of_labelInverse {C : ℕ} (labels : LabelInverse C)
    (hU : (U : Filter ℕ) ≤ atTop) (hk : StrictMono k) (hr : RichShells k) :
    SequentialMixedInv U (X k) (fun i => slices (k i)) (HD k) :=
  sequentialMixedInv_of_rawInverse (rawInverse_of_labelInverse labels) hU hk hr

end
end ShellInverse773
