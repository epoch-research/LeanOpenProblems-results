import Submission.P773Kernel
import Submission.LiftCore773
import Submission.Degree773
import Submission.Finish773

/-!
# The real form on the signed root interval

`B` is the real part of the literal truncated complex form. `B_eq_records` reindexes
its two representatives by their rational norms, keeping the original multiplier and
weight, and removes only zero summands. The weights are normalized by **all** `M²`
ordered pairs. The scalar used in `D` is the native `1/N` mean, not a probability mean.
-/
namespace LiftKernel773
noncomputable section
open Finset Finish773 Erdos773.Native
open scoped ComplexConjugate

abbrev P := shellP
abbrev N := shellN
abbrev S := PrimeShell773.normReps
abbrev M (k : ℕ) := (S k).card
abbrev V (k : ℕ) := I (N k) → ℝ

lemma N_pos (k : ℕ) : 0 < N k := by dsimp [N, shellN, shellP]; positivity

/-- Zero extension of a real finite test, followed by the real-to-complex embedding. -/
def extC {n : ℕ} (f : I n → ℝ) : P773Kernel.SFn := fun a => (eval f a : ℂ)

def mean {n : ℕ} (f : I n → ℝ) : ℝ := (∑ i, f i) / n

def stretch (n : ℕ) : ℝ := (2 * (n : ℝ) + 1) / n

theorem mean_eq_av {n : ℕ} (f : I n → ℝ) : mean f = stretch n * av f := by
  change mean f = stretch n * avg f
  rw [avg_eq_sum_div, mean, stretch, div_mul_div_comm, mul_comm (2 * (n : ℝ) + 1),
    mul_div_mul_right _ _ (by positivity : 2 * (n : ℝ) + 1 ≠ 0)]

lemma stretch_bounds {n : ℕ} (hn : 0 < n) : 1 ≤ stretch n ∧ stretch n ≤ 3 := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  rw [stretch, le_div_iff₀ hn', div_le_iff₀ hn']; constructor <;> linarith

lemma mem_rootI_iff {n : ℕ} {u : ℤ} : u ∈ P773Kernel.rootI n ↔ u ∈ Set.Icc (-(n : ℤ)) n := mem_Icc

lemma mem_interval_iff {n : ℕ} {u : ℤ} : u ∈ Set.Icc (-(n : ℤ)) n ↔ u.natAbs ≤ n := by
  rw [← Nat.cast_le (α := ℤ), Int.natCast_natAbs, abs_le]; rfl

@[simp] theorem crop_extC {n : ℕ} (f : I n → ℝ) (u : ℤ) : P773Kernel.crop n (extC f) u = extC f u := by
  by_cases h : u ∈ Set.Icc (-(n : ℤ)) n <;> simp [P773Kernel.crop, mem_rootI_iff, extC, eval, h]

theorem extC_bound {n : ℕ} {f : I n → ℝ} {Z : ℝ} (hZ : 0 ≤ Z) (hf : Box f Z) (u : ℤ) :
    ‖extC f u‖ ≤ Z := by
  unfold extC eval
  split <;> simp_all only [Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_zero, norm_zero]
  exact hf _

theorem mu_extC {n : ℕ} (f : I n → ℝ) : P773Kernel.mu n (extC f) = (mean f : ℂ) := by
  have hs : ∑ u ∈ P773Kernel.rootI n, eval f u = ∑ i, f i := by
    rw [sum_subtype _ (fun _ => mem_rootI_iff)]
    refine Fintype.sum_equiv (coordEquiv n).symm _ _ fun u => ?_
    simp [eval, u.property]
  simp only [P773Kernel.mu, extC, ← Complex.ofReal_sum, hs, mean, Complex.ofReal_div, Complex.ofReal_natCast]

@[simp] theorem extC_coord {n : ℕ} (f : I n → ℝ) (i : I n) : extC f (coord i) = (f i : ℂ) := by
  simp [extC]

theorem extC_zero {n : ℕ} (f : I n → ℝ) {u : ℤ} (hu : u ∉ P773Kernel.rootI n) : extC f u = 0 := by
  simp [extC, eval, mt mem_rootI_iff.mpr hu]

/-- Loss in comparing the native scalar mean to a probability-normalized probe. -/
theorem abs_mean_le {n : ℕ} (hn : 0 < n) {f : I n → ℝ} {t : ℝ} (hf : |av f| ≤ t) :
    |mean f| ≤ 3 * t := by
  rw [mean_eq_av, abs_mul, abs_of_nonneg (zero_le_one.trans (stretch_bounds hn).1)]
  exact mul_le_mul (stretch_bounds hn).2 hf (abs_nonneg _) (by norm_num)

theorem abs_mean_le_of_box {n : ℕ} (hn : 0 < n) {f : I n → ℝ} {Z : ℝ} (hf : Box f Z) : |mean f| ≤ 3 * Z :=
  abs_mean_le hn ((abs_av f).trans (L1_le_of_box hf))

theorem abs_mean_le_of_bias {n : ℕ} (hn : 0 < n) {H : Set (I n → ℝ)} (h1 : (1 : I n → ℝ) ∈ H)
    {f : I n → ℝ} {t : ℝ} (hf : BiasLe H f t) : |mean f| ≤ 3 * t :=
  abs_mean_le hn (by simpa [ip] using hf 1 h1)

/-- Uncentered; exactly the real part of the `trunc=true` form. -/
def B (k : ℕ) (x z y w : V k) : ℝ :=
  (P773Kernel.form (P k) (N k) (S k) true (extC x) (extC z) (extC y) (extC w)).re

def c : ℝ := 1 / 25
lemma c_pos : 0 < c := by norm_num [c]

def D (k : ℕ) (x z y w : V k) : ℝ := B k x z y w - c * mean x * mean z * mean y * mean w

def count (k : ℕ) (f : V k) : ℝ := B k f f f f

/- ## Hermitian symmetry, before reindexing -/

theorem fourGood_comm (z w : GaussianInt) : P773Kernel.fourGood z w ↔ P773Kernel.fourGood w z := by
  have h := List.perm_append_comm (l₁ := [z.re.natAbs, z.im.natAbs]) (l₂ := [w.re.natAbs, w.im.natAbs])
  exact and_congr (not_congr h.mem_iff) h.nodup_iff

private theorem conj_raw (p n : ℕ) (t : Bool) (b : GaussianInt) (F H : P773Kernel.PFn) :
    conj (P773Kernel.raw p n t b F H) = P773Kernel.raw p n t (star b) H F := by
  classical
  simp only [P773Kernel.raw, map_mul, map_div₀, map_natCast, map_pow, map_sum, star_star, P773Kernel.num,
    show (star b).norm = b.norm by simp]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  rw [fourGood_comm (a * star b)]
  split <;> simp [mul_comm]

/-- Swapping the two representatives interchanges the endpoints, including after the gate. -/
theorem conj_law (p n : ℕ) (T : Finset GaussianInt) (t : Bool) (F H : P773Kernel.PFn) :
    conj (P773Kernel.law p n T t F H) = P773Kernel.law p n T t H F := by
  classical
  simp only [P773Kernel.law, map_div₀, map_pow, map_natCast, map_sum, P773Kernel.beta, ← filter_ne', sum_filter]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  by_cases h : u = v
  · subst v; simp
  · simp [h, Ne.symm h, conj_raw, mul_comm]

theorem B_swap (k : ℕ) (x z y w : V k) : B k x z y w = B k y w x z := by
  simpa only [B, P773Kernel.form, Complex.conj_re] using congrArg Complex.re
    (conj_law (P k) (N k) (S k) true (P773Kernel.tensor (N k) (extC x) (extC z))
      (P773Kernel.tensor (N k) (extC y) (extC w)))

theorem D_swap (k : ℕ) (x z y w : V k) : D k x z y w = D k y w x z := by
  rw [D, B_swap, D]; ring

/- ## The exact real record model -/

abbrev rep := PrimeShell773.beta
abbrev primes := PrimeShell773.splitPrimes
abbrev Rec := Degree773.Record
abbrev ep := Degree773.endpoint rep
abbrev rt := Degree773.root rep

theorem num_rep {k p : ℕ} (hp : p ∈ primes k) : P773Kernel.num (rep p) = p := by
  simp [P773Kernel.num, rep, PrimeShell773.norm_beta_of_mem hp]

theorem mem_S_iff {k : ℕ} {π : GaussianInt} : π ∈ S k ↔
    P773Kernel.num π ∈ primes k ∧ rep (P773Kernel.num π) = π := by
  constructor
  · rintro h
    obtain ⟨p, hp, rfl⟩ := mem_image.mp h
    rw [num_rep hp]; exact ⟨hp,rfl⟩
  · rintro ⟨hp, hπ⟩
    exact mem_image.mpr ⟨_,hp,hπ⟩

theorem num_spec {k : ℕ} {π : GaussianInt} (hπ : π ∈ S k) :
    (P k ≤ P773Kernel.num π ∧ P773Kernel.num π < 4 * P k) ∧ (P773Kernel.num π).Prime ∧ P773Kernel.num π % 4 = 1 := by
  simpa only [P, shellP, pow_succ'] using PrimeShell773.mem_splitPrimes.mp (mem_S_iff.mp hπ).1

theorem num_injOn (k : ℕ) : Set.InjOn P773Kernel.num (S k : Set GaussianInt) := by
  intro π hp τ ht he
  exact (mem_S_iff.mp hp).2.symm.trans ((congrArg rep he).trans (mem_S_iff.mp ht).2)

private def toRec : (ℕ × ℕ × GaussianInt) ↪ Rec where
  toFun v := ⟨v.1, v.2.1, v.2.2⟩
  inj' := by rintro ⟨p,q,a⟩ ⟨p',q',a'⟩ h; cases h; rfl

def inBoxes (n : ℕ) (r : Rec) : Prop := Degree773.InBox n (ep false r) ∧ Degree773.InBox n (ep true r)

def keep (n : ℕ) (r : Rec) : Prop :=
  r.q ≠ r.p ∧ P773Kernel.fourGood (ep false r) (ep true r) ∧ inBoxes n r

/-- Full ordered double-prime records (not an image of their endpoints). -/
def records (k : ℕ) : Finset Rec := by
  classical
  exact ((primes k ×ˢ (primes k ×ˢ P773Kernel.alphaBox (P k) (N k))).map toRec).filter (keep (N k))

theorem mem_records {k : ℕ} {r : Rec} : r ∈ records k ↔
    (r.p ∈ primes k ∧ r.q ∈ primes k ∧ r.α ∈ P773Kernel.alphaBox (P k) (N k)) ∧ keep (N k) r := by
  classical
  rw [records, mem_filter, mem_map]
  apply and_congr_left
  intro _
  constructor
  · rintro ⟨⟨p,q,a⟩, ht, rfl⟩
    change p ∈ primes k ∧ q ∈ primes k ∧ a ∈ _
    simpa only [mem_product] using ht
  · intro ht
    exact ⟨(r.p, r.q, r.α), by simpa only [mem_product] using ht, rfl⟩

private theorem goodPrime {k p : ℕ} (hp : p ∈ primes k) : Degree773.GoodPrime (N k) rep p :=
  Degree773.goodPrime_of_shell (PrimeShell773.mem_splitPrimes.mp hp).2.1
    (PrimeShell773.mem_splitPrimes.mp hp).1.1 (PrimeShell773.norm_beta_of_mem hp)

theorem native_of_mem {k : ℕ} {r : Rec} (hr : r ∈ records k) : Degree773.Native (N k) rep r := by
  obtain ⟨⟨hp,hq,_⟩, _, hg, hbox⟩ := mem_records.mp hr
  apply Degree773.native_of_nodup (goodPrime hp) (goodPrime hq) _ (List.nodup_cons.mpr hg)
  intro b; cases b; exacts [hbox.1, hbox.2]

theorem hi_of_mem {k : ℕ} {r : Rec} (hr : r ∈ records k) : r.p ≤ 4 * P k ∧ r.q ≤ 4 * P k := by
  have hi (p : ℕ) (hp : p ∈ primes k) := (PrimeShell773.mem_splitPrimes.mp hp).1.2.le
  simpa only [P, shellP, pow_succ', Nat.mul_comm 4] using
    And.intro (hi r.p (mem_records.mp hr).1.1) (hi r.q (mem_records.mp hr).1.2.1)

/-- The norm identity is unconditional on the coordinates; the gate supplies distinctness. -/
theorem collision_of_mem {k : ℕ} {r : Rec} (hr : r ∈ records k) :
    IntCollision (rt (false,false) r) (rt (false,true) r) (rt (true,false) r) (rt (true,true) r) := by
  refine ⟨?_, (mem_records.mp hr).2.2.1.2⟩
  have hn : (ep false r).norm = (ep true r).norm := by simp only [ep, Degree773.norm_endpoint]
  exact (Degree773.norm_coords false (ep false r)).symm.trans (hn.trans (Degree773.norm_coords false (ep true r)))

def mon {n : ℕ} (x z y w : I n → ℝ) (r : Rec) : ℝ :=
  eval x (rt (false,false) r) * eval z (rt (false,true) r) *
  eval y (rt (true,false) r) * eval w (rt (true,true) r)

private theorem mon_out {n : ℕ} (x z y w : I n → ℝ) {r : Rec} (hr : ¬inBoxes n r) : mon x z y w r = 0 := by
  have ez {f : I n → ℝ} {u : ℤ} (hu : ¬u.natAbs ≤ n) : eval f u = 0 := by
    rw [eval, dif_neg (mt mem_interval_iff.mp hu)]
  change ¬((_ ∧ _) ∧ (_ ∧ _)) at hr
  simp only [not_and_or] at hr
  change eval x (ep false r).re * eval z (ep false r).im * eval y (ep true r).re * eval w (ep true r).im = 0
  rcases hr with (h|h)|(h|h)
  · simp only [ez (f := x) h, zero_mul]
  · simp only [ez (f := z) h, mul_zero, zero_mul]
  · simp only [ez (f := y) h, mul_zero, zero_mul]
  · simp only [ez (f := w) h, mul_zero]

open Classical in
private theorem sum_records {A : Type*} [AddCommMonoid A] (k : ℕ) (F : Rec → A) :
    ∑ r ∈ records k, F r = ∑ p ∈ primes k, ∑ q ∈ primes k, ∑ a ∈ P773Kernel.alphaBox (P k) (N k),
      if keep (N k) ⟨p,q,a⟩ then F ⟨p,q,a⟩ else 0 := by
  classical
  simp only [records, sum_filter, sum_map, sum_product]
  rfl

private theorem sum_reps {A : Type*} [AddCommMonoid A] (k : ℕ) (F : GaussianInt → GaussianInt → A) :
    ∑ π ∈ S k, ∑ τ ∈ (S k).erase π, F π τ =
      ∑ p ∈ primes k, ∑ q ∈ primes k, if q ≠ p then F (rep p) (rep q) else 0 := by
  classical
  have hinj : Set.InjOn rep (primes k : Set ℕ) := by
    intro p hp q hq he
    have h := congrArg (fun u : GaussianInt => u.norm.natAbs) he
    simpa only [rep, PrimeShell773.norm_beta_of_mem hp, PrimeShell773.norm_beta_of_mem hq, Int.natAbs_natCast] using h
  simp only [← filter_ne', sum_filter, S, PrimeShell773.normReps, sum_image hinj]
  refine sum_congr rfl fun p hp => sum_congr rfl fun q hq => ?_
  by_cases he : q = p
  · simp [he]
  · simp [he, show rep q ≠ rep p from mt (hinj hq hp) he]

private theorem num_prod {k p q : ℕ} (hp : p ∈ primes k) (hq : q ∈ primes k) :
    P773Kernel.num (P773Kernel.beta (rep p) (rep q)) = p * q := by
  simp [P773Kernel.num, P773Kernel.beta, rep, PrimeShell773.norm_beta_of_mem hp, PrimeShell773.norm_beta_of_mem hq,
    Int.natAbs_mul]

private theorem tensor_mon {n : ℕ} (x z y w : I n → ℝ) (r : Rec) :
    P773Kernel.tensor n (extC x) (extC z) (ep false r) * conj (P773Kernel.tensor n (extC y) (extC w) (ep true r)) =
    (mon x z y w r : ℂ) := by
  simp only [P773Kernel.tensor, crop_extC, extC, map_mul, Complex.conj_ofReal, mon, Complex.ofReal_mul]
  rw [← mul_assoc]
  rfl

/-- Reindex by prime norms and apply the box restrictions *before* invoking the degree cap.
Works even when `M=0` (Lean's total division convention). -/
theorem form_eq_records (k : ℕ) (x z y w : V k) :
    P773Kernel.form (P k) (N k) (S k) true (extC x) (extC z) (extC y) (extC w) =
    (((∑ r ∈ records k, (r.p : ℝ) * r.q * mon x z y w r) / ((N k : ℝ)^2 * (M k : ℝ)^2) : ℝ) : ℂ) := by
  classical
  simp only [P773Kernel.form, P773Kernel.law, sum_reps, Complex.ofReal_div, Complex.ofReal_sum,
    Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_pow, ← div_div]
  apply congrArg (fun v : ℂ => v / (M k : ℂ)^2)
  rw [sum_records]
  simp only [sum_div]
  refine sum_congr rfl fun p hp => sum_congr rfl fun q hq => ?_
  by_cases h : q ≠ p
  · simp only [if_pos h, P773Kernel.raw, true_and, num_prod hp hq, Nat.cast_mul, div_mul_eq_mul_div, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    let r : Rec := ⟨p,q,a⟩
    have hL : a * P773Kernel.beta (rep p) (rep q) = ep false r := rfl
    have hR : a * star (P773Kernel.beta (rep p) (rep q)) = ep true r := by
      simp [P773Kernel.beta, r, ep, Degree773.endpoint, Degree773.multiplier, mul_comm]
    rw [hL, hR, tensor_mon]
    apply congrArg (fun v : ℂ => v / (N k : ℂ)^2)
    change _ = if keep (N k) r then (p : ℂ) * q * (mon x z y w r : ℂ) else 0
    by_cases hg : P773Kernel.fourGood (ep false r) (ep true r)
    · by_cases hb : inBoxes (N k) r
      · simp [hg, show keep (N k) r from ⟨h,hg,hb⟩]
      · simp [hg, show ¬keep (N k) r from fun e => hb e.2.2, mon_out x z y w hb]
    · simp [hg, show ¬keep (N k) r from fun e => hg e.2.1]
  · simp [h, keep]

theorem B_eq_records (k : ℕ) (x z y w : V k) : B k x z y w =
    (∑ r ∈ records k, (r.p : ℝ) * r.q * mon x z y w r) / ((N k : ℝ)^2 * (M k : ℝ)^2) := by
  rw [B, form_eq_records, Complex.ofReal_re]

/-- There is no lost imaginary part when all four slots are real extensions. -/
theorem form_extC (k : ℕ) (x z y w : V k) :
    P773Kernel.form (P k) (N k) (S k) true (extC x) (extC z) (extC y) (extC w) = (B k x z y w : ℂ) := by
  rw [form_eq_records, B_eq_records]

theorem norm_form_extC (k : ℕ) (x z y w : V k) :
    ‖P773Kernel.form (P k) (N k) (S k) true (extC x) (extC z) (extC y) (extC w)‖ = |B k x z y w| := by
  rw [form_extC, Complex.norm_real, Real.norm_eq_abs]

/-- Exact signed, mixed comparison with complex means; no absolute value in a linear slot. -/
theorem ofReal_D (k : ℕ) (x z y w : V k) : (D k x z y w : ℂ) =
    P773Kernel.form (P k) (N k) (S k) true (extC x) (extC z) (extC y) (extC w) -
    (c : ℂ) * (P773Kernel.mu (N k) (extC x) * P773Kernel.mu (N k) (extC z)) *
      conj (P773Kernel.mu (N k) (extC y) * P773Kernel.mu (N k) (extC w)) := by
  simp only [D, Complex.ofReal_sub, Complex.ofReal_mul, form_extC, mu_extC, map_mul, Complex.conj_ofReal]; ring

theorem D_pair (k : ℕ) (p q : V k) : D k p q p q = B k p q p q -
    c * ‖P773Kernel.mu (N k) (extC p) * P773Kernel.mu (N k) (extC q)‖^2 := by
  simp only [D, mu_extC, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring

theorem countsCollisions (k : ℕ) : CountsCollisions (count k) := by
  have hs := countsCollisions_sum_int (N k) (records k) (fun r => (r.p : ℝ) * r.q)
    (rt (false,false)) (rt (false,true)) (rt (true,false)) (rt (true,true)) (fun _ => collision_of_mem)
  intro f hf
  rw [count, B_eq_records]
  exact (congrArg (fun v : ℝ => v / _) (hs f hf)).trans (zero_div _)

end
end LiftKernel773
