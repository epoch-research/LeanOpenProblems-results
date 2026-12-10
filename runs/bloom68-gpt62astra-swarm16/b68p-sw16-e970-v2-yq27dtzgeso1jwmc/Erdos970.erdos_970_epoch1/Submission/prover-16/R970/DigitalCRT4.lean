import Mathlib

/-!
# Exact digital CRT trials

All identities below are pointwise in the selected axis vertices and their physical
residue labels. No uniformity of those labels, independence, or equidistribution in
an interval is assumed. Frequencies are signed integers.
-/

namespace Erdos970.DigitalCRT4

open scoped BigOperators Function

noncomputable section

variable {ι : Type*}

/-- The active axes, each carrying one nonzero modulus. Only active moduli have
any hypotheses. This includes the empty product and composite coprime moduli. -/
structure Axes (ι : Type*) where
  s : Finset ι
  p : ι → ℕ
  nz : ∀ i ∈ s, p i ≠ 0
  cop : Set.Pairwise (↑s : Set ι) (Nat.Coprime on p)

namespace Axes

variable (A : Axes ι)

/-- Product of the active axis moduli. -/
def M : ℕ := ∏ i ∈ A.s, A.p i

instance : NeZero A.M := ⟨Finset.prod_ne_zero_iff.mpr A.nz⟩

/-- Instantiate all axes at a selected vertex of each of any finite number of
prime axes. Disjoint cells, for example, imply injectivity of `p`. -/
def ofPrimes [Fintype ι] (p : ι → ℕ) (hp : ∀ i, (p i).Prime) (hi : Function.Injective p) :
    Axes ι where
  s := Finset.univ
  p := p
  nz i _ := (hp i).ne_zero
  cop := fun i _ j _ hij ↦ (Nat.coprime_primes (hp i) (hp j)).mpr (hi.ne hij)

theorem coprime_M_of_lt {r : ℕ} (hr : r.Prime) (hlt : ∀ i ∈ A.s, A.p i < r) :
    r.Coprime A.M :=
  Nat.coprime_prod_right_iff.mpr fun i hi ↦ Nat.coprime_of_lt_prime (A.nz i hi) (hlt i hi) hr

/-- The canonical bounded integer determined by the actual labels on the active axes. -/
def rep (c : ∀ i, ZMod (A.p i)) : ℕ :=
  Nat.chineseRemainderOfFinset (fun i ↦ (c i).val) A.p A.s A.nz A.cop

theorem rep_lt (c : ∀ i, ZMod (A.p i)) : A.rep c < A.M :=
  Nat.chineseRemainderOfFinset_lt_prod _ _ _ _

theorem rep_modEq (c : ∀ i, ZMod (A.p i)) {i : ι} (hi : i ∈ A.s) :
    A.rep c ≡ (c i).val [MOD A.p i] :=
  (Nat.chineseRemainderOfFinset (fun j ↦ (c j).val) A.p A.s A.nz A.cop).property i hi

theorem rep_cast (c : ∀ i, ZMod (A.p i)) {i : ι} (hi : i ∈ A.s) :
    (A.rep c : ZMod (A.p i)) = c i := by
  let : NeZero (A.p i) := ⟨A.nz i hi⟩
  exact ((ZMod.natCast_eq_natCast_iff ..).mpr (A.rep_modEq c hi)).trans (ZMod.natCast_zmod_val _)

theorem modEq_M_iff {x y : ℕ} : x ≡ y [MOD A.M] ↔ ∀ i ∈ A.s, x ≡ y [MOD A.p i] := by
  have h := A.s.nodup_toList.pairwise_of_forall_ne (r := Nat.Coprime on A.p)
    (fun _ hi _ hj hij ↦ A.cop (Finset.mem_toList.mp hi) (Finset.mem_toList.mp hj) hij)
  simpa [M] using (Nat.modEq_list_map_prod_iff (a := x) (b := y) h)

/-- Physical projections characterize the combined residue even for an unbounded lift. -/
theorem natCast_eq_rep_iff (c : ∀ i, ZMod (A.p i)) (x : ℕ) :
    (x : ZMod A.M) = A.rep c ↔ ∀ i ∈ A.s, (x : ZMod (A.p i)) = c i := by
  rw [ZMod.natCast_eq_natCast_iff, A.modEq_M_iff]
  constructor <;> intro h i hi
  · exact ((ZMod.natCast_eq_natCast_iff ..).mpr (h i hi)).trans (A.rep_cast c hi)
  · exact (ZMod.natCast_eq_natCast_iff ..).mp ((h i hi).trans (A.rep_cast c hi).symm)

theorem existsUnique_rep (c : ∀ i, ZMod (A.p i)) :
    ∃! x : ℕ, x < A.M ∧ ∀ i ∈ A.s, (x : ZMod (A.p i)) = c i := by
  refine ⟨A.rep c, ⟨A.rep_lt c, fun _ hi ↦ A.rep_cast c hi⟩, fun x hx ↦ ?_⟩
  exact ((ZMod.natCast_eq_natCast_iff ..).mp ((A.natCast_eq_rep_iff c x).mpr hx.2)).eq_of_lt_of_lt
    hx.1 (A.rep_lt c)

end Axes

/-- List formulation: the bounded representative is Mathlib's `chineseRemainderOfList`.
The labels are residues at the moduli, not abstract colors. -/
theorem existsUnique_list_rep (l : List ι) (p : ι → ℕ) (c : ∀ i, ZMod (p i))
    (hn : ∀ i ∈ l, p i ≠ 0) (hc : l.Pairwise (Nat.Coprime on p)) :
    ∃! x : ℕ, x < (l.map p).prod ∧ ∀ i ∈ l, (x : ZMod (p i)) = c i := by
  let z := Nat.chineseRemainderOfList (fun i ↦ (c i).val) p l hc
  have hz : z.val < (l.map p).prod := Nat.chineseRemainderOfList_lt_prod _ _ _ _ hn
  refine ⟨z.val, ⟨hz, ?_⟩, ?_⟩
  · intro i hi
    let : NeZero (p i) := ⟨hn i hi⟩
    exact ((ZMod.natCast_eq_natCast_iff ..).mpr (z.prop i hi)).trans (ZMod.natCast_zmod_val _)
  · intro x hx
    apply Nat.ModEq.eq_of_lt_of_lt _ hx.1 hz
    apply Nat.chineseRemainderOfList_modEq_unique
    intro i hi
    let : NeZero (p i) := ⟨hn i hi⟩
    exact (ZMod.natCast_eq_natCast_iff ..).mp ((hx.2 i hi).trans (ZMod.natCast_zmod_val _).symm)

/-! ## The two-block CRT and its character -/

variable {r M : ℕ}

/-- `C_t` when the other coordinates have already been combined to `a mod M`. -/
def trialResidue (h : r.Coprime M) (a : ZMod M) (t : ZMod r) : ZMod (r * M) :=
  (ZMod.chineseRemainder h).symm (t, a)

@[simp] theorem crt_trialResidue (h : r.Coprime M) (a : ZMod M) (t : ZMod r) :
    ZMod.chineseRemainder h (trialResidue h a t) = (t, a) :=
  (ZMod.chineseRemainder h).apply_symm_apply _

theorem natCast_eq_trialResidue_iff (h : r.Coprime M) (a : ZMod M) (t : ZMod r) (x : ℕ) :
    (x : ZMod (r * M)) = trialResidue h a t ↔ (x : ZMod r) = t ∧ (x : ZMod M) = a := by
  rw [← (ZMod.chineseRemainder h).injective.eq_iff, crt_trialResidue, map_natCast, Prod.ext_iff]
  rfl

/-- The composite index difference is a multiple of `M`. Its quotient modulo `r`
is forced by the trial coordinates. This formulation also works for composite `r`. -/
theorem trial_index_sub (h : r.Coprime M) [NeZero r] (a : ZMod M) (k : ℤ) (t u : ZMod r) :
    (k : ZMod (r * M)) * (trialResidue h a t - trialResidue h a u) =
      ((M * ((k : ZMod r) * (t - u) * (M : ZMod r)⁻¹).val : ℕ) : ZMod (r * M)) := by
  apply (ZMod.chineseRemainder h).injective
  rw [map_mul, map_intCast, map_sub, crt_trialResidue, crt_trialResidue, map_natCast, Nat.cast_mul]
  apply Prod.ext
  · change (k : ZMod r) * (t - u) = (M : ZMod r) * _
    rw [Prod.fst_natCast, ZMod.natCast_zmod_val]
    linear_combination - (k : ZMod r) * (t - u) * (ZMod.coe_mul_inv_eq_one M h.symm)
  · change (k : ZMod M) * (a - a) = (M : ZMod M) * _
    simp

/-- Cancelling a factor from the numerator *and the conductor* of the character. -/
theorem stdAddChar_dilate [NeZero r] [NeZero M] (j : ℕ) :
    ZMod.stdAddChar ((M * j : ℕ) : ZMod (r * M)) = ZMod.stdAddChar (j : ZMod r) := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_natCast, ZMod.stdAddChar_apply, ZMod.toCircle_natCast]
  congr 1
  push_cast
  field_simp [show (M : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr (NeZero.ne M),
    show (r : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr (NeZero.ne r)]

/-- Positive, period-one exponential, definitionally `Erdos970.Endpoint8.E` in
`EndpointFejer8`. Defined locally so this file has no project dependencies. -/
def phase (x : ℝ) : ℂ := Complex.exp (Complex.I * ((2 * Real.pi * x : ℝ) : ℂ))

theorem stdAddChar_mul_exp {n : ℕ} [NeZero n] (k : ℤ) (a : ZMod n) :
    ZMod.stdAddChar ((k : ZMod n) * a) =
      Complex.exp (2 * Real.pi * Complex.I * k * a.val / n) := by
  simpa only [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val, mul_assoc] using
    ZMod.stdAddChar_coe (N := n) (k * a.val)

theorem stdAddChar_mul_phase {n : ℕ} [NeZero n] (k : ℤ) (a : ZMod n) :
    ZMod.stdAddChar ((k : ZMod n) * a) = phase ((k : ℝ) * a.val / n) := by
  rw [stdAddChar_mul_exp, phase]
  congr 1
  push_cast
  ring

/-- The normalized complex trial character for the two-block CRT. -/
def trialKernel [NeZero r] [NeZero M] (h : r.Coprime M) (a : ZMod M) (k : ℤ) (t : ZMod r) : ℂ :=
  ZMod.stdAddChar ((k : ZMod (r * M)) * trialResidue h a t)

@[simp] theorem norm_trialKernel [NeZero r] [NeZero M] (h : r.Coprime M) (a : ZMod M)
    (k : ℤ) (t : ZMod r) : ‖trialKernel h a k t‖ = 1 := Circle.norm_coe _

theorem trialKernel_exp [NeZero r] [NeZero M] (h : r.Coprime M) (a : ZMod M) (k : ℤ)
    (t : ZMod r) : trialKernel h a k t =
      Complex.exp (2 * Real.pi * Complex.I * k * (trialResidue h a t).val / (r * M : ℕ)) :=
  stdAddChar_mul_exp ..

/-- Pointwise trial pairing, with multiplication by a unit inverse so primality
of `r` is not needed. The other labels cancel without being averaged. -/
theorem trialKernel_mul_star_inv [NeZero r] [NeZero M] (h : r.Coprime M) (a : ZMod M)
    (k : ℤ) (t u : ZMod r) : trialKernel h a k t * star (trialKernel h a k u) =
      ZMod.stdAddChar ((k : ZMod r) * (t - u) * (M : ZMod r)⁻¹) := by
  have hs (x : ZMod (r * M)) : star (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
    rw [Complex.star_def, ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv,
      Circle.coe_inv_eq_conj]
  rw [trialKernel, trialKernel, hs, ← AddChar.map_add_eq_mul, ← sub_eq_add_neg, ← mul_sub,
    trial_index_sub h a k t u, stdAddChar_dilate, ZMod.natCast_zmod_val]

theorem trialKernel_mul_star [Fact r.Prime] [NeZero M] (h : r.Coprime M) (a : ZMod M)
    (k : ℤ) (t u : ZMod r) : trialKernel h a k t * star (trialKernel h a k u) =
      ZMod.stdAddChar ((k : ZMod r) * (t - u) / (M : ZMod r)) := by
  simpa only [div_eq_mul_inv] using trialKernel_mul_star_inv h a k t u

namespace Axes

variable (A : Axes ι)

/-- Trial CRT residue from the sampled physical labels. -/
def trial (h : r.Coprime A.M) (c : ∀ i, ZMod (A.p i)) (t : ZMod r) : ZMod (r * A.M) :=
  trialResidue h (A.rep c) t

/-- A proposed physical integer gives exactly this trial iff it matches every
sampled residue and the trial digit, regardless of how the integer was obtained. -/
theorem natCast_eq_trial_iff (h : r.Coprime A.M) (c : ∀ i, ZMod (A.p i)) (t : ZMod r) (x : ℕ) :
    (x : ZMod (r * A.M)) = A.trial h c t ↔
      (x : ZMod r) = t ∧ ∀ i ∈ A.s, (x : ZMod (A.p i)) = c i := by
  rw [trial, natCast_eq_trialResidue_iff, A.natCast_eq_rep_iff]

theorem trial_val_match [NeZero r] (h : r.Coprime A.M) (c : ∀ i, ZMod (A.p i)) (t : ZMod r) :
    ((A.trial h c t).val : ZMod r) = t ∧
      ∀ i ∈ A.s, ((A.trial h c t).val : ZMod (A.p i)) = c i :=
  (A.natCast_eq_trial_iff h c t _).mp (ZMod.natCast_zmod_val _)

/-- Complex column entry, before any averaging over vertices. -/
def kernel [NeZero r] (h : r.Coprime A.M) (c : ∀ i, ZMod (A.p i)) (k : ℤ) (t : ZMod r) : ℂ :=
  trialKernel h (A.rep c) k t

@[simp] theorem norm_kernel [NeZero r] (h : r.Coprime A.M) (c : ∀ i, ZMod (A.p i))
    (k : ℤ) (t : ZMod r) : ‖A.kernel h c k t‖ = 1 := norm_trialKernel ..

theorem kernel_eq_of_match [NeZero r] (h : r.Coprime A.M) (c : ∀ i, ZMod (A.p i))
    (k : ℤ) (t : ZMod r) (x : ℕ) (ht : (x : ZMod r) = t)
    (hc : ∀ i ∈ A.s, (x : ZMod (A.p i)) = c i) :
    A.kernel h c k t = ZMod.stdAddChar ((k : ZMod (r * A.M)) * (x : ZMod (r * A.M))) := by
  change ZMod.stdAddChar (_ * A.trial h c t) = _
  rw [(A.natCast_eq_trial_iff h c t x).mpr ⟨ht, hc⟩]

theorem kernel_phase [NeZero r] (h : r.Coprime A.M) (c : ∀ i, ZMod (A.p i))
    (k : ℤ) (t : ZMod r) : A.kernel h c k t = phase ((k : ℝ) * (A.trial h c t).val / (r * A.M : ℕ)) :=
  stdAddChar_mul_phase ..

/-- Exact character difference. `Nat.cast_prod` puts the denominator into the
product of vertex labels used by `MesoBilinear.pair_mean_inv_cell`. -/
theorem kernel_mul_star [Fact r.Prime] (h : r.Coprime A.M) (c : ∀ i, ZMod (A.p i))
    (k : ℤ) (t u : ZMod r) : A.kernel h c k t * star (A.kernel h c k u) =
      ZMod.stdAddChar ((k : ZMod r) * (t - u) / ∏ i ∈ A.s, (A.p i : ZMod r)) := by
  simpa only [kernel, M, Nat.cast_prod] using trialKernel_mul_star h (A.rep c) k t u

end Axes

/-- Specialization to distinct prime vertices below `r`: no CRT side conditions
left for the caller. Choose `ι = Fin s` for `s` axes. -/
def primeKernel {ι : Type*} [Fintype ι] [Fact r.Prime] (p : ι → ℕ)
    (hp : ∀ i, (p i).Prime) (hi : Function.Injective p) (hlt : ∀ i, p i < r)
    (c : ∀ i, ZMod (p i)) (k : ℤ) (t : ZMod r) : ℂ :=
  let A := Axes.ofPrimes p hp hi
  A.kernel (A.coprime_M_of_lt Fact.out (fun i _ ↦ hlt i)) c k t

theorem primeKernel_mul_star [Fintype ι] [Fact r.Prime] (p : ι → ℕ)
    (hp : ∀ i, (p i).Prime) (hi : Function.Injective p) (hlt : ∀ i, p i < r)
    (c : ∀ i, ZMod (p i)) (k : ℤ) (t u : ZMod r) :
    primeKernel p hp hi hlt c k t * star (primeKernel p hp hi hlt c k u) =
      ZMod.stdAddChar ((k : ZMod r) * (t - u) / ∏ i, (p i : ZMod r)) :=
  (Axes.ofPrimes p hp hi).kernel_mul_star _ c k t u

/-! ## Switching a physical endpoint to the digital coordinate -/

variable {v P g q : ℕ}

/-- `(a - off)/base` modulo `q`; multiplication by the modular inverse also
makes sense when `q` is composite and `base` is a unit. -/
def switchDigit (base off : ℕ) (a : ZMod q) : ZMod q := (a - off) * (base : ZMod q)⁻¹

theorem switchDigit_spec {base : ℕ} (h : base.Coprime q) (off : ℕ) (a : ZMod q) :
    (off : ZMod q) + base * switchDigit base off a = a := by
  unfold switchDigit
  linear_combination (a - (off : ZMod q)) * (ZMod.coe_mul_inv_eq_one base h)

/-- First `b = (a - rv)/v`, then `c = (b - tP)/P`, both at the physical modulus. -/
def switchedDigit (v P rv tP : ℕ) (a : ZMod q) : ZMod q :=
  switchDigit P tP (switchDigit v rv a)

theorem switchedDigit_spec (hv : v.Coprime q) (hP : P.Coprime q) (rv tP : ℕ) (a : ZMod q) :
    (rv : ZMod q) + v * tP + (v * P : ℕ) * switchedDigit v P rv tP a = a := by
  calc
    _ = (rv : ZMod q) + v * ((tP : ZMod q) + P * switchedDigit v P rv tP a) := by push_cast; ring
    _ = a := by rw [switchedDigit, switchDigit_spec hP, switchDigit_spec hv]

/-- Mixed-radix representative; `.val` is taken at each digit's *own* modulus. -/
def mixedRep (rv : ZMod v) (tP : ZMod P) (C : ZMod g) : ℕ :=
  rv.val + v * tP.val + v * P * C.val

private theorem radix_lt {x b y n : ℕ} (hx : x < b) (hy : y < n) : x + b * y < b * n :=
  calc x + b * y < b + b * y := Nat.add_lt_add_right hx _
       _ = b * (y + 1) := by ring
       _ ≤ b * n := Nat.mul_le_mul_left b hy

theorem mixedRep_lt [NeZero v] [NeZero P] [NeZero g] (rv : ZMod v) (tP : ZMod P) (C : ZMod g) :
    mixedRep rv tP C < v * P * g := radix_lt (radix_lt rv.val_lt tP.val_lt) C.val_lt

namespace Axes

variable (A : Axes ι)

/-- The residue from *unswitched* physical data at `v`, `P`, `r`, and every axis. -/
def physicalResidue (h : r.Coprime A.M) (hvP : v.Coprime P) (hG : (v * P).Coprime (r * A.M))
    (rv : ZMod v) (aP : ZMod P) (a : ∀ i, ZMod (A.p i)) (ar : ZMod r) :
    ZMod (v * P * (r * A.M)) :=
  trialResidue hG (A.trial h a ar) (trialResidue hvP aP rv)

theorem natCast_eq_physicalResidue_iff (h : r.Coprime A.M) (hvP : v.Coprime P)
    (hG : (v * P).Coprime (r * A.M)) (rv : ZMod v) (aP : ZMod P) (a : ∀ i, ZMod (A.p i))
    (ar : ZMod r) (x : ℕ) : (x : ZMod (v * P * (r * A.M))) = A.physicalResidue h hvP hG rv aP a ar ↔
      ((x : ZMod v) = rv ∧ (x : ZMod P) = aP) ∧ (x : ZMod r) = ar ∧
      ∀ i ∈ A.s, (x : ZMod (A.p i)) = a i := by
  rw [physicalResidue, natCast_eq_trialResidue_iff, natCast_eq_trialResidue_iff, A.natCast_eq_trial_iff]

/-- Exact natural equality (not just a congruence): reconstruct the canonical
physical representative from its first two digits and the switched digital CRT. -/
theorem physicalResidue_val [NeZero v] [NeZero P] [NeZero r] (h : r.Coprime A.M)
    (hvP : v.Coprime P) (hG : (v * P).Coprime (r * A.M)) (rv : ZMod v) (aP : ZMod P)
    (a : ∀ i, ZMod (A.p i)) (ar : ZMod r) :
    let tP := switchDigit v rv.val aP
    let C := A.trial h (fun i ↦ switchedDigit v P rv.val tP.val (a i)) (switchedDigit v P rv.val tP.val ar)
    (A.physicalResidue h hvP hG rv aP a ar).val = rv.val + v * tP.val + v * P * C.val := by
  let tP := switchDigit v rv.val aP
  let C := A.trial h (fun i ↦ switchedDigit v P rv.val tP.val (a i)) (switchedDigit v P rv.val tP.val ar)
  change _ = mixedRep rv tP C
  have loc {q : ℕ} (hq : q ∣ r * A.M) (aq : ZMod q)
      (hd : (C.val : ZMod q) = switchedDigit v P rv.val tP.val aq) :
      (mixedRep rv tP C : ZMod q) = aq := by
    have hh := Nat.coprime_mul_iff_left.mp (hG.of_dvd_right hq)
    simpa only [mixedRep, Nat.cast_add, Nat.cast_mul, hd] using
      (switchedDigit_spec hh.1 hh.2 rv.val tP.val aq)
  have hC := A.trial_val_match h (fun i ↦ switchedDigit v P rv.val tP.val (a i))
    (switchedDigit v P rv.val tP.val ar)
  have hm := (A.natCast_eq_physicalResidue_iff h hvP hG rv aP a ar (mixedRep rv tP C)).mpr
    ⟨⟨by simp [mixedRep], by
      simpa [mixedRep, ZMod.natCast_self, tP] using switchDigit_spec hvP rv.val aP⟩,
      loc (dvd_mul_right ..) ar hC.1, fun i hi ↦
        loc ((Finset.dvd_prod_of_mem A.p hi).trans (dvd_mul_left A.M r)) (a i) (hC.2 i hi)⟩
  simpa only [ZMod.val_natCast_of_lt (mixedRep_lt ..)] using (congrArg ZMod.val hm).symm

end Axes

@[simp] theorem norm_phase (x : ℝ) : ‖phase x‖ = 1 := Complex.norm_exp_I_mul_ofReal _

theorem phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  simp only [phase, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The external endpoint phase times the digital character. No error term. -/
theorem phase_mixedRep [NeZero v] [NeZero P] [NeZero g] (rv : ZMod v) (tP : ZMod P) (C : ZMod g)
    (k : ℤ) (x₀ : ℝ) : phase ((k : ℝ) * ((mixedRep rv tP C : ℝ) - x₀) / (v * P * g : ℕ)) =
      phase ((k : ℝ) * (((rv.val + v * tP.val : ℕ) : ℝ) - x₀) / (v * P * g : ℕ)) *
        ZMod.stdAddChar ((k : ZMod g) * C) := by
  rw [stdAddChar_mul_phase, ← phase_add]
  congr 1
  simp only [mixedRep, Nat.cast_add, Nat.cast_mul]
  field_simp [show (v : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr (NeZero.ne v),
    show (P : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr (NeZero.ne P),
    show (g : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr (NeZero.ne g)]
  ring

/-- The f167 endpoint split for arbitrary true physical data, not an assumed
formula for `a_dh`. Here `g = r * A.M` and `dh = v * P * g`. -/
theorem Axes.physical_phase_split (A : Axes ι) [NeZero v] [NeZero P] [NeZero r]
    (h : r.Coprime A.M) (hvP : v.Coprime P) (hG : (v * P).Coprime (r * A.M))
    (rv : ZMod v) (aP : ZMod P) (a : ∀ i, ZMod (A.p i)) (ar : ZMod r) (k : ℤ) (x₀ : ℝ) :
    let tP := switchDigit v rv.val aP
    let d := v * P * (r * A.M)
    phase ((k : ℝ) * (((A.physicalResidue h hvP hG rv aP a ar).val : ℝ) - x₀) / d) =
      phase ((k : ℝ) * (((rv.val + v * tP.val : ℕ) : ℝ) - x₀) / d) *
        A.kernel h (fun i ↦ switchedDigit v P rv.val tP.val (a i)) k (switchedDigit v P rv.val tP.val ar) := by
  dsimp only
  rw [A.physicalResidue_val h hvP hG]
  apply phase_mixedRep

/-! ## Freezing the external phase across a short radial cell -/

theorem norm_phase_sub_le (x y : ℝ) : ‖phase x - phase y‖ ≤ 2 * Real.pi * |x - y| := by
  have he : phase x - phase y = (phase (x - y) - 1) * phase y := by
    rw [sub_mul, one_mul, ← phase_add, sub_add_cancel]
  rw [he, norm_mul, norm_phase, mul_one]
  simpa only [phase, Real.norm_eq_abs, abs_mul, abs_of_nonneg (show 0 ≤ 2 * Real.pi by positivity)]
    using Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * (x - y))

/-- External argument when the last, radial factor is `G`. It is independent
of all the digital residues modulo `g` (but still depends on the radius). -/
def externalArg (rv : ZMod v) (tP : ZMod P) (k : ℤ) (x₀ G : ℝ) : ℝ :=
  (k : ℝ) * (((rv.val + v * tP.val : ℕ) : ℝ) - x₀) / (((v * P : ℕ) : ℝ) * G)

/-- Quantitative pointwise error on replacing the external phase by its value at
`G₀`. The relative-width factor is `|G₀/g - 1|`, not a width in residue space. -/
theorem phase_mixedRep_freeze_le [NeZero v] [NeZero P] [NeZero g] (rv : ZMod v) (tP : ZMod P)
    (C : ZMod g) (k : ℤ) (x₀ : ℝ) {G₀ : ℝ} (h₀ : 0 < G₀) :
    ‖phase ((k : ℝ) * ((mixedRep rv tP C : ℝ) - x₀) / (v * P * g : ℕ)) -
      phase (externalArg rv tP k x₀ G₀) * ZMod.stdAddChar ((k : ZMod g) * C)‖ ≤
      2 * Real.pi * |externalArg rv tP k x₀ G₀| * |G₀ / g - 1| := by
  let α := externalArg rv tP k x₀ G₀
  have he : (k : ℝ) * (((rv.val + v * tP.val : ℕ) : ℝ) - x₀) / (v * P * g : ℕ) =
      α * (G₀ / g) := by
    dsimp only [α, externalArg]
    rw [Nat.cast_mul (v * P) g, ← div_div, ← div_div, ← mul_div_assoc, div_mul_cancel₀ _ h₀.ne']
  rw [phase_mixedRep, he, ← sub_mul, norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe, mul_one]
  refine (norm_phase_sub_le _ _).trans_eq ?_
  change 2 * Real.pi * |α * (G₀ / g) - α| = _
  rw [show α * (G₀ / g) - α = α * (G₀ / g - 1) by ring, abs_mul, ← mul_assoc]

/-- Normalized endpoint and digital means differ in magnitude by at most the
stated radial error. In particular, a physical bias `δ` gives digital bias at
least `δ/2` whenever this explicit error is at most `δ/2`. -/
theorem mixedRep_mean_perturbation [Fintype ι] [Nonempty ι] {g : ι → ℕ} [∀ i, NeZero (g i)]
    [NeZero v] [NeZero P] (rv : ZMod v) (tP : ZMod P) (C : ∀ i, ZMod (g i))
    (k : ℤ) (x₀ : ℝ) {G₀ η : ℝ} (h₀ : 0 < G₀) (hrad : ∀ i, |G₀ / g i - 1| ≤ η) :
    |‖𝔼 i, phase ((k : ℝ) * ((mixedRep rv tP (C i) : ℝ) - x₀) / (v * P * g i : ℕ))‖ -
      ‖𝔼 i, ZMod.stdAddChar ((k : ZMod (g i)) * C i)‖| ≤
      2 * Real.pi * |externalArg rv tP k x₀ G₀| * η := by
  let F (i : ι) := phase ((k : ℝ) * ((mixedRep rv tP (C i) : ℝ) - x₀) / (v * P * g i : ℕ))
  let K (i : ι) := ZMod.stdAddChar ((k : ZMod (g i)) * C i)
  let α := externalArg rv tP k x₀ G₀
  have hpt (i : ι) : ‖F i - phase α * K i‖ ≤ 2 * Real.pi * |α| * η :=
    (phase_mixedRep_freeze_le rv tP (C i) k x₀ h₀).trans (mul_le_mul_of_nonneg_left (hrad i) (by positivity))
  have hmean : ‖(𝔼 i, F i) - phase α * (𝔼 i, K i)‖ ≤ 2 * Real.pi * |α| * η := by
    rw [Finset.mul_expect, ← Finset.expect_sub_distrib]
    exact (RCLike.norm_expect_le (K := ℂ)).trans (Finset.expect_le Finset.univ_nonempty (fun i _ ↦ hpt i))
  have hh := (abs_norm_sub_norm_le (𝔼 i, F i) (phase α * (𝔼 i, K i))).trans hmean
  simpa only [norm_mul, norm_phase, one_mul] using hh

end

end Erdos970.DigitalCRT4
