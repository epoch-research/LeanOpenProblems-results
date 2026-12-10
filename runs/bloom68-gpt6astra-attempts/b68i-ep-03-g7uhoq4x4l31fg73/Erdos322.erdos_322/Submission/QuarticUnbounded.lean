import Submission.QuarticRoots
import Mathlib.Combinatorics.Pigeonhole

/-!
# Unbounded counts of sums of four positive fourth powers

This file proves the weaker, elementary fact that the ordered positive quartic
representation counts are unbounded. It does **not** prove a polynomial lower
bound in the represented integer and does not import `Submission.Spec`.

Root API used from `Submission.QuarticRoots`:
`Erdos322.exists_quartic_root_nat_int h hh A hA`, where `hh : 1 ≤ h` and
`hA : A ≡ 1 [ZMOD 3]`. No uniqueness of the chosen root is needed.

For `Q = 3^(4*t)`, shell `j < t` has three free parameters modulo
`3^(4*t-j-1)` and one lift parameter modulo `3^(3*j)`. The second coordinate
has exact 3-adic valuation `j`, so the shells are disjoint. Each shell contains
`3^(3*(4*t-1))` tuples in `(1..Q)^4` whose sum of fourth powers is divisible
by `Q`. There are at most `4*Q^3` possible positive multiples of `Q` among
these sums. The resulting constant is `108`.
-/

namespace Erdos322

/-- The raw ordered positive quartic count, definitionally the quartic instance
of the count in `Spec`, but independent of that file. -/
def quarticRepresentationCount (n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin 4 → Fin (n + 1))).filter
    (fun a => (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n)).card

/-- Complete three freely chosen coordinates by a fourth root in the class `1 mod 3`.
The fourth coordinate is written `3*(u₂+1)` to use positive representatives. -/
theorem exists_quartic_completion (h : ℕ) (hh : 1 ≤ h) (u : Fin 3 → ℕ) :
    ∃ x : ℕ, x < 3 ^ h ∧ x % 3 = 1 ∧
      3 ^ h ∣ x ^ 4 + (3 * u 0 + 1) ^ 4 + (3 * u 1 + 1) ^ 4 +
        (3 * (u 2 + 1)) ^ 4 := by
  let b : ℤ := 3 * (u 0 : ℤ) + 1
  let c : ℤ := 3 * (u 1 : ℤ) + 1
  let d : ℤ := 3 * ((u 2 : ℤ) + 1)
  have hb : b ≡ 1 [ZMOD 3] := by simp [b, Int.ModEq]
  have hc : c ≡ 1 [ZMOD 3] := by simp [c, Int.ModEq]
  have hd : d ≡ 0 [ZMOD 3] := by simp [d, Int.ModEq]
  have hA : -(b ^ 4 + c ^ 4 + d ^ 4) ≡ 1 [ZMOD 3] :=
    (((hb.pow 4).add (hc.pow 4)).add (hd.pow 4)).neg.trans (by decide)
  obtain ⟨x, hxb, hx3, hxA⟩ := exists_quartic_root_nat_int h hh
    (-(b ^ 4 + c ^ 4 + d ^ 4)) hA
  refine ⟨x, hxb, hx3, ?_⟩
  have hz : (x : ℤ) ^ 4 + b ^ 4 + c ^ 4 + d ^ 4 ≡ 0 [ZMOD (3 : ℤ) ^ h] := by
    convert hxA.add_right (b ^ 4 + c ^ 4 + d ^ 4) using 1 <;> ring
  have hz' := Int.modEq_zero_iff_dvd.mp hz
  dsimp [b, c, d] at hz'
  exact_mod_cast hz'

/-- A chosen completion; only the three properties in `quarticCompletion_spec` are used. -/
noncomputable def quarticCompletion (h : ℕ) (hh : 1 ≤ h) (u : Fin 3 → ℕ) : ℕ :=
  Classical.choose (exists_quartic_completion h hh u)

theorem quarticCompletion_spec (h : ℕ) (hh : 1 ≤ h) (u : Fin 3 → ℕ) :
    quarticCompletion h hh u < 3 ^ h ∧ quarticCompletion h hh u % 3 = 1 ∧
      3 ^ h ∣ (quarticCompletion h hh u) ^ 4 + (3 * u 0 + 1) ^ 4 +
        (3 * u 1 + 1) ^ 4 + (3 * (u 2 + 1)) ^ 4 :=
  Classical.choose_spec (exists_quartic_completion h hh u)

/-- Parameters in one valuation shell. -/
abbrev QuarticShellParams (t : ℕ) (j : Fin t) :=
  (Fin 3 → Fin (3 ^ (4 * t - j.val - 1))) × Fin (3 ^ (3 * j.val))

/-- The disjoint union of the valuation shells `0 ≤ j < t`. -/
abbrev QuarticShellIndex (t : ℕ) := Σ j : Fin t, QuarticShellParams t j

/-- Four positive bases in shell `j`, before imposing an exact target sum. -/
noncomputable def quarticShellBases (t : ℕ) (j : Fin t) (p : QuarticShellParams t j) :
    Fin 4 → ℕ :=
  let x := quarticCompletion (4 * (t - j.val)) (by have := j.isLt; omega)
    (fun i => (p.1 i : ℕ))
  ![3 ^ j.val * (x + 3 ^ (4 * (t - j.val)) * p.2.val),
    3 ^ j.val * (3 * (p.1 0).val + 1),
    3 ^ j.val * (3 * (p.1 1).val + 1),
    3 ^ j.val * (3 * ((p.1 2).val + 1))]

/-- The complete finite family used in the pigeonhole argument. -/
noncomputable def quarticShellTuple (t : ℕ) (s : QuarticShellIndex t) : Fin 4 → ℕ :=
  quarticShellBases t s.1 s.2

/-- Every shell has exactly the same cardinality. -/
theorem quarticShellParams_card (t : ℕ) (j : Fin t) :
    Fintype.card (QuarticShellParams t j) = 3 ^ (3 * (4 * t - 1)) := by
  simp only [QuarticShellParams, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    ← pow_mul, ← pow_add]
  congr 1
  have := j.isLt
  omega

/-- Total number of parameters; the all-divisible shell is not needed. -/
theorem quarticShellIndex_card (t : ℕ) :
    Fintype.card (QuarticShellIndex t) = t * 3 ^ (3 * (4 * t - 1)) := by
  rw [Fintype.card_sigma]
  calc
    ∑ j : Fin t, Fintype.card (QuarticShellParams t j) =
        ∑ _j : Fin t, 3 ^ (3 * (4 * t - 1)) :=
      Finset.sum_congr rfl (fun j _ => quarticShellParams_card t j)
    _ = _ := by simp

/-- All four coordinates are positive. -/
theorem quarticShellBases_pos (t : ℕ) (j : Fin t) (p : QuarticShellParams t j)
    (i : Fin 4) : 0 < quarticShellBases t j p i := by
  have hs := quarticCompletion_spec (4 * (t - j.val)) (by have := j.isLt; omega)
    (fun k => (p.1 k : ℕ))
  have hx : 0 < quarticCompletion (4 * (t - j.val)) (by have := j.isLt; omega)
      (fun k => (p.1 k : ℕ)) := by omega
  fin_cases i <;> dsimp [quarticShellBases] <;> positivity

/-- All four coordinates lie in the complete positive residue interval `1..3^(4*t)`. -/
theorem quarticShellBases_le (t : ℕ) (j : Fin t) (p : QuarticShellParams t j)
    (i : Fin 4) : quarticShellBases t j p i ≤ 3 ^ (4 * t) := by
  have hj := j.isLt
  let x := quarticCompletion (4 * (t - j.val)) (by omega) (fun k => (p.1 k : ℕ))
  have hx : x < 3 ^ (4 * (t - j.val)) :=
    (quarticCompletion_spec _ _ _).1
  have heq : 3 ^ j.val * (3 * 3 ^ (4 * t - j.val - 1)) = 3 ^ (4 * t) := by
    rw [← pow_succ', ← pow_add]
    congr 1
    omega
  have heq' : 3 ^ j.val * (3 ^ (4 * (t - j.val)) * 3 ^ (3 * j.val)) =
      3 ^ (4 * t) := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  have hv : x + 3 ^ (4 * (t - j.val)) * p.2.val ≤
      3 ^ (4 * (t - j.val)) * 3 ^ (3 * j.val) := by
    have hv := Nat.mul_le_mul_left (3 ^ (4 * (t - j.val)))
      (Nat.succ_le_of_lt p.2.isLt)
    nlinarith
  have hu (k : Fin 3) := (p.1 k).isLt
  fin_cases i
  · change 3 ^ j.val * (x + 3 ^ (4 * (t - j.val)) * p.2.val) ≤ _
    exact heq' ▸ Nat.mul_le_mul_left _ hv
  · change 3 ^ j.val * (3 * (p.1 0).val + 1) ≤ _
    rw [← heq]
    exact Nat.mul_le_mul_left _ (by have := hu 0; omega)
  · change 3 ^ j.val * (3 * (p.1 1).val + 1) ≤ _
    rw [← heq]
    exact Nat.mul_le_mul_left _ (by have := hu 1; omega)
  · change 3 ^ j.val * (3 * ((p.1 2).val + 1)) ≤ _
    rw [← heq]
    exact Nat.mul_le_mul_left _ (by have := hu 2; omega)

/-- Every shell tuple has sum divisible by `Q = 3^(4*t)`. -/
theorem quarticShellBases_dvd (t : ℕ) (j : Fin t) (p : QuarticShellParams t j) :
    3 ^ (4 * t) ∣ ∑ i, (quarticShellBases t j p i) ^ 4 := by
  have hj := j.isLt
  let x := quarticCompletion (4 * (t - j.val)) (by omega) (fun k => (p.1 k : ℕ))
  have hx := (quarticCompletion_spec (4 * (t - j.val)) (by omega)
    (fun k => (p.1 k : ℕ))).2.2
  have hm : x + 3 ^ (4 * (t - j.val)) * p.2.val ≡ x [MOD 3 ^ (4 * (t - j.val))] := by
    simp [Nat.ModEq]
  have hd : 3 ^ (4 * (t - j.val)) ∣
      (x + 3 ^ (4 * (t - j.val)) * p.2.val) ^ 4 +
        (3 * (p.1 0).val + 1) ^ 4 + (3 * (p.1 1).val + 1) ^ 4 +
          (3 * ((p.1 2).val + 1)) ^ 4 := by
    apply Nat.modEq_zero_iff_dvd.mp
    exact (((hm.pow 4).add_right _).add_right _).add_right _ |>.trans
      (Nat.modEq_zero_iff_dvd.mpr hx)
  have hmul := mul_dvd_mul_left ((3 ^ j.val) ^ 4) hd
  have heq : (3 ^ j.val) ^ 4 * 3 ^ (4 * (t - j.val)) = 3 ^ (4 * t) := by
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  rw [heq] at hmul
  convert hmul using 2
  · rfl
  simp only [Fin.sum_univ_four, quarticShellBases, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  dsimp [x]
  ring

private theorem three_shell_exponent_unique (j k u v : ℕ)
    (h : 3 ^ j * (3 * u + 1) = 3 ^ k * (3 * v + 1)) : j = k := by
  wlog hjk : j ≤ k generalizing j k u v
  · exact (this k j v u h.symm (by omega)).symm
  by_contra hne
  have hjk' : j + 1 ≤ k := by omega
  have hd : 3 ^ j * 3 ∣ 3 ^ j * (3 * u + 1) := by
    rw [← pow_succ, h]
    exact dvd_mul_of_dvd_left (pow_dvd_pow 3 hjk') _
  have hd' : 3 ∣ 3 * u + 1 := (Nat.mul_dvd_mul_iff_left (by positivity)).mp hd
  have := Nat.mod_eq_zero_of_dvd hd'
  omega

/-- Within a fixed shell the three free coordinates and then the lift digit
can be recovered from the tuple. -/
theorem quarticShellBases_injective (t : ℕ) (j : Fin t) :
    Function.Injective (quarticShellBases t j) := by
  rintro ⟨u, v⟩ ⟨u', v'⟩ h
  have hp : 0 < 3 ^ j.val := by positivity
  have hu : u = u' := by
    funext i
    apply Fin.ext
    fin_cases i
    · have h1 := congrFun h 1
      change 3 ^ j.val * (3 * (u 0).val + 1) = 3 ^ j.val * (3 * (u' 0).val + 1) at h1
      have := Nat.mul_left_cancel hp h1
      change (u 0).val = (u' 0).val
      omega
    · have h2 := congrFun h 2
      change 3 ^ j.val * (3 * (u 1).val + 1) = 3 ^ j.val * (3 * (u' 1).val + 1) at h2
      have := Nat.mul_left_cancel hp h2
      change (u 1).val = (u' 1).val
      omega
    · have h3 := congrFun h 3
      change 3 ^ j.val * (3 * ((u 2).val + 1)) = 3 ^ j.val * (3 * ((u' 2).val + 1)) at h3
      have := Nat.mul_left_cancel hp h3
      change (u 2).val = (u' 2).val
      omega
  subst u'
  have h0 := congrFun h 0
  dsimp [quarticShellBases] at h0
  have h0' := Nat.add_left_cancel (Nat.mul_left_cancel hp h0)
  have hv : v = v' := Fin.ext (Nat.mul_left_cancel (by positivity) h0')
  exact Prod.ext rfl hv

/-- The second coordinate has exact valuation `j`, so different shells are disjoint. -/
theorem quarticShellTuple_injective (t : ℕ) : Function.Injective (quarticShellTuple t) := by
  rintro ⟨j, p⟩ ⟨k, q⟩ h
  have h1 := congrFun h 1
  change 3 ^ j.val * (3 * (p.1 0).val + 1) = 3 ^ k.val * (3 * (q.1 0).val + 1) at h1
  have hj : j = k := Fin.ext (three_shell_exponent_unique _ _ _ _ h1)
  subst k
  have hp : p = q := quarticShellBases_injective t j h
  subst q
  rfl

/-- Shell tuples as elements of the exact finite box used for residue counting. -/
noncomputable def quarticCongruenceTuple (t : ℕ) (s : QuarticShellIndex t) :
    Fin 4 → Fin (3 ^ (4 * t) + 1) :=
  fun i => ⟨quarticShellTuple t s i,
    Nat.lt_succ_of_le (quarticShellBases_le t s.1 s.2 i)⟩

/-- Explicit local count: at least `t*3^(3*(4*t-1))` positive complete residue
tuples solve the quartic congruence modulo `3^(4*t)`. -/
theorem quartic_congruence_count_lower_bound (t : ℕ) :
    t * 3 ^ (3 * (4 * t - 1)) ≤
      ((Finset.univ : Finset (Fin 4 → Fin (3 ^ (4 * t) + 1))).filter
        (fun a => (∀ i, 0 < (a i : ℕ)) ∧ 3 ^ (4 * t) ∣ ∑ i, (a i : ℕ) ^ 4)).card := by
  classical
  have hinj : Function.Injective (quarticCongruenceTuple t) := by
    intro a b h
    apply quarticShellTuple_injective t
    funext i
    exact congrArg (fun v => (v i : ℕ)) h
  have h := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (QuarticShellIndex t)))
    (t := (Finset.univ : Finset (Fin 4 → Fin (3 ^ (4 * t) + 1))).filter
      (fun a => (∀ i, 0 < (a i : ℕ)) ∧ 3 ^ (4 * t) ∣ ∑ i, (a i : ℕ) ^ 4))
    (quarticCongruenceTuple t)
    (by
      intro s _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        quarticShellBases_pos t s.1 s.2, quarticShellBases_dvd t s.1 s.2⟩)
    hinj.injOn
  simpa only [Finset.card_univ, quarticShellIndex_card] using h

/-- Any injective finite family of positive representations gives a lower
bound for the raw count. -/
theorem quartic_count_of_injective_family {α : Type*} [Fintype α] (n : ℕ)
    (f : α → Fin 4 → ℕ) (hinj : Function.Injective f)
    (hpos : ∀ a i, 0 < f a i) (hsum : ∀ a, ∑ i, (f a i) ^ 4 = n) :
    Fintype.card α ≤ quarticRepresentationCount n := by
  classical
  have hle (a : α) (i : Fin 4) : f a i ≤ n := by
    calc
      f a i ≤ (f a i) ^ 4 := Nat.le_self_pow (by decide) _
      _ ≤ ∑ k, (f a k) ^ 4 :=
        Finset.single_le_sum (f := fun k : Fin 4 => (f a k) ^ 4)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      _ = n := hsum a
  let g : α → Fin 4 → Fin (n + 1) :=
    fun a i => ⟨f a i, Nat.lt_succ_of_le (hle a i)⟩
  have hg : Function.Injective g := by
    intro a b h
    apply hinj
    funext i
    exact congrArg (fun v => (v i : ℕ)) h
  have h := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset α))
    (t := (Finset.univ : Finset (Fin 4 → Fin (n + 1))).filter
      (fun a => (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n)) g
    (by
      intro a _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos a, hsum a⟩)
    hg.injOn
  exact h

private theorem quartic_sum_target (Q : ℕ) (hQ : 0 < Q) (a : Fin 4 → ℕ)
    (hpos : ∀ i, 0 < a i) (hle : ∀ i, a i ≤ Q) (hdvd : Q ∣ ∑ i, (a i) ^ 4) :
    ∃ k : Fin (4 * Q ^ 3), ∑ i, (a i) ^ 4 = Q * (k.val + 1) := by
  let S := ∑ i, (a i) ^ 4
  have hSpos : 0 < S :=
    Finset.sum_pos (fun i _ => pow_pos (hpos i) 4) Finset.univ_nonempty
  have hSle : S ≤ 4 * Q ^ 4 := by
    calc
      S ≤ ∑ _i : Fin 4, Q ^ 4 :=
        Finset.sum_le_sum (fun i _ => Nat.pow_le_pow_left (hle i) 4)
      _ = 4 * Q ^ 4 := by simp
  have hkpos : 1 ≤ S / Q := (Nat.le_div_iff_mul_le hQ).mpr (by
    simpa using Nat.le_of_dvd hSpos hdvd)
  have hkle : S / Q ≤ 4 * Q ^ 3 := Nat.div_le_of_le_mul (by
    calc S ≤ 4 * Q ^ 4 := hSle
         _ = Q * (4 * Q ^ 3) := by ring)
  refine ⟨⟨S / Q - 1, by omega⟩, ?_⟩
  change S = Q * (S / Q - 1 + 1)
  rw [Nat.sub_add_cancel hkpos]
  exact (Nat.mul_comm _ _).trans (Nat.div_mul_cancel hdvd) |>.symm

/-- Pigeonhole for a finite injective family of positive quartic tuples in
`1..Q` with sum divisible by `Q`. There are only `4*Q^3` possible sums.
The represented integer is retained in the range `Q..4*Q^4`. -/
theorem quartic_pigeonhole {α : Type*} [Fintype α] (Q M : ℕ) (hQ : 0 < Q)
    (f : α → Fin 4 → ℕ) (hinj : Function.Injective f)
    (hpos : ∀ a i, 0 < f a i) (hle : ∀ a i, f a i ≤ Q)
    (hdvd : ∀ a, Q ∣ ∑ i, (f a i) ^ 4)
    (hcard : 4 * Q ^ 3 * M < Fintype.card α) :
    ∃ n : ℕ, Q ≤ n ∧ n ≤ 4 * Q ^ 4 ∧ Q ∣ n ∧ M < quarticRepresentationCount n := by
  classical
  choose g hg using fun a => quartic_sum_target Q hQ (f a) (hpos a) (hle a) (hdvd a)
  obtain ⟨k, hk⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card g (by simpa using hcard)
  refine ⟨Q * (k.val + 1), Nat.le_mul_of_pos_right Q (by omega), ?_, dvd_mul_right Q _, ?_⟩
  · calc
      Q * (k.val + 1) ≤ Q * (4 * Q ^ 3) :=
        Nat.mul_le_mul_left Q (Nat.succ_le_of_lt k.isLt)
      _ = 4 * Q ^ 4 := by ring
  · have hcount := quartic_count_of_injective_family (Q * (k.val + 1))
      (fun a : {a // g a = k} => f a.val)
      (hinj.comp Subtype.val_injective)
      (fun a => hpos a.val)
      (fun a => by rw [hg a.val, a.property])
    rw [Fintype.card_subtype] at hcount
    exact lt_of_lt_of_le hk hcount

/-- The numerical shell count exceeds `M` times the number of possible sums
as soon as `108*M < t`. -/
theorem quartic_shell_pigeonhole_inequality (t M : ℕ) (ht : 108 * M < t) :
    4 * (3 ^ (4 * t)) ^ 3 * M < Fintype.card (QuarticShellIndex t) := by
  have ht0 : 0 < t := by omega
  have hp : 27 * 3 ^ (3 * (4 * t - 1)) = (3 ^ (4 * t)) ^ 3 := by
    change (3 : ℕ) ^ 3 * 3 ^ (3 * (4 * t - 1)) = _
    rw [← pow_add, ← pow_mul]
    congr 1
    omega
  rw [quarticShellIndex_card, ← hp]
  have h := Nat.mul_lt_mul_of_pos_right ht (by positivity : 0 < 3 ^ (3 * (4 * t - 1)))
  nlinarith

/-- Quantitative unboundedness at any scale `t > 108*M`, with both an upper
and a lower bound on the represented integer. -/
theorem quartic_count_large_of_parameter (t M : ℕ) (ht : 108 * M < t) :
    ∃ n : ℕ, 3 ^ (4 * t) ≤ n ∧ n ≤ 4 * (3 ^ (4 * t)) ^ 4 ∧
      3 ^ (4 * t) ∣ n ∧ M < quarticRepresentationCount n := by
  exact quartic_pigeonhole (3 ^ (4 * t)) M (by positivity)
    (quarticShellTuple t) (quarticShellTuple_injective t)
    (fun s => quarticShellBases_pos t s.1 s.2)
    (fun s => quarticShellBases_le t s.1 s.2)
    (fun s => quarticShellBases_dvd t s.1 s.2)
    (quartic_shell_pigeonhole_inequality t M ht)

/-- Division-free statement of the mean lower bound: some count is at least
`t/108` as a rational inequality. -/
theorem quartic_count_mean_bound (t : ℕ) (ht : 0 < t) :
    ∃ n : ℕ, 3 ^ (4 * t) ≤ n ∧ n ≤ 4 * (3 ^ (4 * t)) ^ 4 ∧
      3 ^ (4 * t) ∣ n ∧ t ≤ 108 * quarticRepresentationCount n := by
  obtain ⟨n, hn, hnu, hnd, hcount⟩ :=
    quartic_count_large_of_parameter t ((t - 1) / 108) (by omega)
  refine ⟨n, hn, hnu, hnd, ?_⟩
  omega

/-- Explicit witnesses for arbitrary count threshold, obtained with
`t = 108*(M+1)`. The size bounds are exponential in `M`, not polynomial
representation growth in `n`. -/
theorem quartic_unbounded_explicit (M : ℕ) :
    ∃ n : ℕ, 3 ^ (432 * (M + 1)) ≤ n ∧ n ≤ 4 * 3 ^ (1728 * (M + 1)) ∧
      3 ^ (432 * (M + 1)) ∣ n ∧ M < quarticRepresentationCount n := by
  have he : 4 * (108 * (M + 1)) = 432 * (M + 1) := by ring
  have hp : ((3 : ℕ) ^ (432 * (M + 1))) ^ 4 = 3 ^ (1728 * (M + 1)) := by
    rw [← pow_mul]
    exact congrArg (fun e : ℕ => (3 : ℕ) ^ e) (by ring : 432 * (M + 1) * 4 = 1728 * (M + 1))
  simpa only [he, hp] using
    quartic_count_large_of_parameter (108 * (M + 1)) M (by omega)

/-- The ordered positive quartic counts are unbounded. The raw count is
written literally so this theorem can be reused without importing `Spec`. -/
theorem quartic_unbounded (M : ℕ) :
    ∃ n : ℕ, M < ((Finset.univ : Finset (Fin 4 → Fin (n + 1))).filter
      (fun a => (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n)).card := by
  obtain ⟨n, _, _, _, hn⟩ := quartic_unbounded_explicit M
  exact ⟨n, hn⟩

/-- Both the representation threshold and the size threshold can be prescribed. -/
theorem quartic_unbounded_above (M B : ℕ) :
    ∃ n : ℕ, B < n ∧ M < quarticRepresentationCount n := by
  let t := 108 * (M + B + 1)
  obtain ⟨n, hn, _, _, hcount⟩ := quartic_count_large_of_parameter t M (by dsimp [t]; omega)
  have hB : B < 4 * t := by dsimp [t]; omega
  have hp : 4 * t < 3 ^ (4 * t) := Nat.lt_pow_self (by decide)
  exact ⟨n, lt_of_lt_of_le (lt_trans hB hp) hn, hcount⟩

/-- For every fixed threshold there are infinitely many integers exceeding
that quartic representation count. This is strictly weaker than exceeding
`n^c` for any fixed positive `c`. -/
theorem quartic_infinitely_many (M : ℕ) :
    {n : ℕ | M < ((Finset.univ : Finset (Fin 4 → Fin (n + 1))).filter
      (fun a => (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ 4 = n)).card}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨n, hn, hcount⟩ := quartic_unbounded_above M B
  exact ⟨n, hcount, hn⟩

end Erdos322
