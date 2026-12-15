import Mathlib
import Submission.Erdos3.Equivalence

/-!
# Reciprocal 3-AP gap counterexample

There exists a set of positive integers with divergent reciprocal sum whose
positive 3-AP gap set has convergent reciprocal sum.  The blocks consist of
ternary 3-free low digits and long periodic progressions, positioned in
separated shells.  `A` also includes one singleton block at index 0; this
has no effect on the reciprocal or 3-AP-gap conclusions.  This file does not
import the conjecture specification.

The elementary paper proof, including the exact gap set and an independent
obstruction to lifting progressions from gaps, is in
`/workspace/erdos3_gap_reciprocal_counterexample.md`.
-/

open scoped BigOperators
open Filter

namespace Erdos3GapCounterexample

/-- Integers using only ternary digits 0 and 1. -/
def ternaryCantor : Set ℕ := {n | ∀ j : ℕ, (n / 3 ^ j) % 3 ≠ 2}

theorem ternary_div {n : ℕ} (hn : n ∈ ternaryCantor) : n / 3 ∈ ternaryCantor := by
  intro j
  have h := hn (j + 1)
  simpa [ternaryCantor, Nat.div_div_eq_div_mul, pow_succ, Nat.mul_comm] using h

theorem ternary_no_triple (a d : ℕ) (hd : 0 < d)
    (h0 : a ∈ ternaryCantor) (h1 : a + d ∈ ternaryCantor)
    (h2 : a + 2 * d ∈ ternaryCantor) : False := by
  induction d using Nat.strong_induction_on generalizing a with
  | h d ih =>
    have hmod : d % 3 = 0 := by
      have h0' : a % 3 ≠ 2 := by simpa [ternaryCantor] using h0 0
      have h1' : (a + d) % 3 ≠ 2 := by simpa [ternaryCantor] using h1 0
      have h2' : (a + 2 * d) % 3 ≠ 2 := by simpa [ternaryCantor] using h2 0
      have ha : a % 3 = 0 ∨ a % 3 = 1 := by
        have hb := Nat.mod_lt a (by decide : 0 < 3)
        omega
      have hd' : d % 3 = 0 ∨ d % 3 = 1 ∨ d % 3 = 2 := by
        have hb := Nat.mod_lt d (by decide : 0 < 3)
        omega
      rcases ha with ha | ha <;> rcases hd' with hd' | hd' | hd' <;>
        simp_all [Nat.add_mod, Nat.mul_mod]
    obtain ⟨e, rfl⟩ := Nat.dvd_of_mod_eq_zero hmod
    have he : 0 < e := by omega
    have heless : e < 3 * e := by omega
    apply ih e heless (a / 3) he (ternary_div h0)
    · have hh := ternary_div h1
      simpa [Nat.add_mul_div_left] using hh
    · have hh := ternary_div h2
      have hdiv : (a + 2 * (3 * e)) / 3 = a / 3 + 2 * e := by
        have heq : 2 * (3 * e) = 3 * (2 * e) := by ring
        rw [heq, Nat.add_mul_div_left a (2 * e) (by decide : 0 < 3)]
      rwa [hdiv] at hh

theorem ternary_zero : 0 ∈ ternaryCantor := by
  intro j
  simp

/-- Prefixing an allowed least-significant digit preserves the Cantor set. -/
theorem ternary_cons {n r : ℕ} (hn : n ∈ ternaryCantor) (hr : r < 2) :
    3 * n + r ∈ ternaryCantor := by
  intro j
  have hdiv : (3 * n + r) / 3 = n := by
    rw [Nat.add_comm, Nat.add_mul_div_left r n (by decide : 0 < 3)]
    have hr' : r / 3 = 0 := Nat.div_eq_of_lt (by omega)
    omega
  cases j with
  | zero =>
    simp only [pow_zero, Nat.div_one]
    have hr' : r % 3 = r := Nat.mod_eq_of_lt (by omega)
    simp [Nat.add_mod, hr']
    omega
  | succ j =>
    have heq : (3 * n + r) / 3 ^ (j + 1) = n / 3 ^ j := by
      rw [pow_succ, Nat.mul_comm (3 ^ j) 3, ← Nat.div_div_eq_div_mul, hdiv]
    simpa [heq] using hn j

def words : ℕ → List ℕ
  | 0 => [0]
  | n+1 => (words n).map (fun x => 3*x) ++ (words n).map (fun x => 3*x+1)

theorem words_cantor (n : ℕ) {x : ℕ} (hx : x ∈ words n) : x ∈ ternaryCantor := by
  induction n generalizing x with
  | zero =>
    simp [words] at hx
    subst x
    exact ternary_zero
  | succ n ih =>
    simp only [words, List.mem_append, List.mem_map] at hx
    rcases hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
    · simpa using ternary_cons (ih hy) (r := 0) (by decide)
    · exact ternary_cons (ih hy) (r := 1) (by decide)

theorem words_bound (n : ℕ) {x : ℕ} (hx : x ∈ words n) : 2*x+1 ≤ 3^n := by
  induction n generalizing x with
  | zero =>
    simp [words] at hx
    subst x
    norm_num
  | succ n ih =>
    simp only [words, List.mem_append, List.mem_map] at hx
    rcases hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
    · have hh := ih hy
      rw [pow_succ]
      omega
    · have hh := ih hy
      rw [pow_succ]
      omega

theorem words_nodup (n : ℕ) : (words n).Nodup := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    simp only [words, List.nodup_append]
    refine ⟨ih.map ?_, ih.map ?_, ?_⟩
    · intro x y he
      change 3*x = 3*y at he
      omega
    · intro x y he
      change 3*x+1 = 3*y+1 at he
      omega
    · intro a ha b hb
      simp only [List.mem_map] at ha hb
      obtain ⟨x, hx, rfl⟩ := ha
      obtain ⟨y, hy, rfl⟩ := hb
      omega

/-- A 3-free set in a sufficiently short interval is strongly 3-free cyclically. -/
theorem small_cantor_modfree (b M : ℕ) (hb : 2*M < b) {D : Finset ℕ}
    (hsub : ∀ x ∈ D, x ∈ ternaryCantor) (hbound : ∀ x ∈ D, x ≤ M) :
    ∀ a d : ℕ, d % b ≠ 0 →
      ¬ (a % b ∈ D ∧ (a+d) % b ∈ D ∧ (a+2*d) % b ∈ D) := by
  intro a d hd h
  let x := a % b
  let y := (a+d) % b
  let z := (a+2*d) % b
  have hx : x ∈ D := h.1
  have hy : y ∈ D := h.2.1
  have hz : z ∈ D := h.2.2
  have hcon : (x+z) % b = (2*y) % b := by
    dsimp [x, y, z]
    calc
      (a % b + (a+2*d) % b) % b = (a+(a+2*d)) % b := by
        symm
        exact Nat.add_mod a (a+2*d) b
      _ = (2*(a+d)) % b := by congr 1; omega
      _ = (2*((a+d) % b)) % b := by simp [Nat.mul_mod]
  have hsum : x+z = 2*y := by
    have hxz : x+z < b := by have := hbound x hx; have := hbound z hz; omega
    have hy2 : 2*y < b := by have := hbound y hy; omega
    simpa [Nat.mod_eq_of_lt hxz, Nat.mod_eq_of_lt hy2] using hcon
  have hne : x ≠ y := by
    intro heq
    have hmod : Nat.ModEq b (a+d) a := by
      change (a+d) % b = a % b
      exact heq.symm
    exact hd (Nat.mod_eq_zero_of_dvd (Nat.add_modEq_left_iff.mp hmod))
  rcases lt_or_gt_of_ne hne with hxy | hyx
  · apply ternary_no_triple x (y-x) (by omega) (hsub x hx)
    · have he : x+(y-x)=y := by omega
      simpa [he] using hsub y hy
    · have he : x+2*(y-x)=z := by omega
      simpa [he] using hsub z hz
  · apply ternary_no_triple z (y-z) (by omega) (hsub z hz)
    · have he : z+(y-z)=y := by omega
      simpa [he] using hsub y hy
    · have he : z+2*(y-z)=x := by omega
      simpa [he] using hsub x hx

theorem words_zero (n : ℕ) : 0 ∈ words n := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    simp only [words, List.mem_append, List.mem_map]
    left
    exact ⟨0, ih, by simp⟩

/-- Ternary digit words, as a finite set. -/
def digits (m : ℕ) : Finset ℕ := (words m).toFinset

lemma words_length (m : ℕ) : (words m).length = 2^m := by
  induction m with
  | zero => simp [words]
  | succ m ih =>
    simp only [words, List.length_append, List.length_map, ih, pow_succ]
    omega

lemma digits_card (m : ℕ) : (digits m).card = 2^m := by
  rw [digits, List.toFinset_card_of_nodup (words_nodup m), words_length]

lemma digits_cantor {m b : ℕ} (hb : b ∈ digits m) : b ∈ ternaryCantor := by
  apply words_cantor m
  exact List.mem_toFinset.mp hb

lemma digits_small {m b : ℕ} (hb : b ∈ digits m) : 2*b+1 ≤ 3^m := by
  apply words_bound m
  exact List.mem_toFinset.mp hb

lemma digits_lt {m b : ℕ} (hb : b ∈ digits m) : b < 3^m := by
  have hh := digits_small hb
  omega

lemma digits_zero (m : ℕ) : 0 ∈ digits m := by
  exact List.mem_toFinset.mpr (words_zero m)

/-- Three points with digit residues can only have a step divisible by `3^m`. -/
theorem digits_mod_gap (m a d : ℕ)
    (h0 : a % (3^m) ∈ digits m)
    (h1 : (a+d) % (3^m) ∈ digits m)
    (h2 : (a+2*d) % (3^m) ∈ digits m) :
    (3^m) ∣ d := by
  have hp : 0 < (3:ℕ)^m := by positivity
  have hbound : ∀ x ∈ digits m, x ≤ (3^m-1)/2 := by
    intro x hx
    have hh := digits_small hx
    omega
  have hshort : 2*((3^m-1)/2) < 3^m := by omega
  by_contra hd
  have hmod : d % (3^m) ≠ 0 := by
    intro hz
    exact hd (Nat.dvd_of_mod_eq_zero hz)
  exact (small_cantor_modfree (3^m) ((3^m-1)/2) hshort
    (fun x hx => digits_cantor hx) hbound a d hmod) ⟨h0,h1,h2⟩

/-- A separated ambient shell. -/
def window (j : ℕ) : Set ℕ := {x | 3*3^j ≤ x ∧ x < 4*3^j}

lemma window_prev {i j x : ℕ} (hij : i < j) (hx : x ∈ window i) :
    3*x < 4*3^j := by
  have hp : 3*3^i ≤ 3^j := by
    have h := Nat.pow_le_pow_right (by decide : 0 < 3) (show i+1 ≤ j by omega)
    simpa [pow_succ, Nat.mul_comm] using h
  change 3*3^i ≤ x ∧ x < 4*3^i at hx
  omega

lemma window_order {i j x y : ℕ} (hx : x ∈ window i) (hy : y ∈ window j)
    (hxy : x < y) : i ≤ j := by
  by_contra hh
  have hh' : j < i := by omega
  have hb := window_prev hh' hy
  change 3*3^i ≤ x ∧ x < 4*3^i at hx
  omega

/-- Any positive-step 3-AP in the union of the separated windows is internal
    to one window. -/
theorem window_three_internal {i j k a d : ℕ} (hd : 0 < d)
    (h0 : a ∈ window i) (h1 : a+d ∈ window j)
    (h2 : a+2*d ∈ window k) : i = k ∧ j = k := by
  have hik : i ≤ k := window_order h0 h2 (by omega)
  have hjk : j ≤ k := window_order h1 h2 (by omega)
  have hi : i = k := by
    by_contra hne
    have hlt : i < k := by omega
    have hlo := window_prev hlt h0
    change 3*3^k ≤ a+2*d ∧ a+2*d < 4*3^k at h2
    by_cases hj : j = k
    · subst j
      change 3*3^k ≤ a+d ∧ a+d < 4*3^k at h1
      omega
    · have hjlt : j < k := by omega
      have hm := window_prev hjlt h1
      omega
  have hj : j = k := by
    by_contra hne
    have hlt : j < k := by omega
    have hm := window_prev hlt h1
    subst i
    change 3*3^k ≤ a ∧ a < 4*3^k at h0
    omega
  exact ⟨hi,hj⟩

/-- The length parameter in one shell. -/
def shellLen (j : ℕ) : ℕ := 3^(j - Nat.log 2 j)

theorem scale_eq (j : ℕ) : 3^(Nat.log 2 j) * shellLen j = 3^j := by
  unfold shellLen
  rw [← pow_add, Nat.add_sub_of_le (Nat.log_le_self 2 j)]

/-- The counterexample shell, including an inconsequential singleton at j=0. -/
def block (j : ℕ) : Finset ℕ :=
  ((Finset.range (shellLen j)).product (digits (Nat.log 2 j))).image
    (fun p : ℕ × ℕ => 3*3^j + 3^(Nat.log 2 j)*p.1 + p.2)

def A : Set ℕ := ⋃ j : ℕ, (block j : Set ℕ)

def D3 (S : Set ℕ) : Set ℕ := {d | 0 < d ∧ ∃ a, a ∈ S ∧ a+d ∈ S ∧ a+2*d ∈ S}

lemma block_window {j x : ℕ} (hx : x ∈ block j) : x ∈ window j := by
  obtain ⟨⟨t,b⟩, htb, rfl⟩ := Finset.mem_image.mp hx
  have ht := (Finset.mem_product.mp htb).1
  have hb := (Finset.mem_product.mp htb).2
  have ht' : t < shellLen j := Finset.mem_range.mp ht
  have hb' := digits_lt hb
  have hmul := Nat.mul_le_mul_left (3^(Nat.log 2 j)) (show t+1 ≤ shellLen j by omega)
  rw [scale_eq] at hmul
  change 3*3^j ≤ 3*3^j + 3^(Nat.log 2 j)*t+b ∧
    3*3^j + 3^(Nat.log 2 j)*t+b < 4*3^j
  constructor
  · omega
  · simp only [Nat.mul_add, Nat.mul_one] at hmul
    omega

lemma block_residue {j x : ℕ} (hx : x ∈ block j) :
    x % (3^(Nat.log 2 j)) ∈ digits (Nat.log 2 j) := by
  obtain ⟨⟨t,b⟩, htb, rfl⟩ := Finset.mem_image.mp hx
  have hb := (Finset.mem_product.mp htb).2
  have hb' := digits_lt hb
  have hscale := scale_eq j
  have hmod : (3*3^j + 3^(Nat.log 2 j)*t+b) % (3^(Nat.log 2 j)) = b := by
    rw [← hscale]
    simp [Nat.add_mod, Nat.mul_mod, Nat.mod_eq_of_lt hb']
  simpa only [hmod] using hb

/-- No mixed APs in the example, and every gap has its shell's prescribed
    3-power divisor. -/
theorem gap_localized {d : ℕ} (hd : d ∈ D3 A) :
    ∃ j : ℕ, 3^(Nat.log 2 j) ∣ d ∧ d ≤ 3^j := by
  obtain ⟨hpos,a,ha,hb,hc⟩ := hd
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp ha
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hb
  obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hc
  have hij := window_three_internal hpos (block_window hi) (block_window hj) (block_window hk)
  rcases hij with ⟨hik,hjk⟩
  subst i
  subst j
  have hdiv := digits_mod_gap (Nat.log 2 k) a d (block_residue hi)
    (block_residue hj) (block_residue hk)
  have hlo := block_window hi
  have hhi := block_window hk
  change 3*3^k ≤ a ∧ a < 4*3^k at hlo
  change 3*3^k ≤ a+2*d ∧ a+2*d < 4*3^k at hhi
  exact ⟨k,hdiv,by omega⟩

/-- Exact cardinality: every index/digit representation is unique. -/
theorem block_card (j : ℕ) :
    (block j).card = shellLen j * 2^(Nat.log 2 j) := by
  have hinj : Set.InjOn
      (fun p : ℕ × ℕ => 3*3^j + 3^(Nat.log 2 j)*p.1 + p.2)
      (((Finset.range (shellLen j)).product (digits (Nat.log 2 j))) : Set (ℕ × ℕ)) := by
    rintro ⟨t,b⟩ htb ⟨u,c⟩ huc he
    change 3*3^j + 3^(Nat.log 2 j)*t+b =
      3*3^j + 3^(Nat.log 2 j)*u+c at he
    have hb := (Finset.mem_product.mp htb).2
    have hc := (Finset.mem_product.mp huc).2
    have hb' := digits_lt hb
    have hc' := digits_lt hc
    have hmod := congrArg (fun n : ℕ => n % (3^(Nat.log 2 j))) he
    have hs := scale_eq j
    rw [← hs] at hmod
    have hbc : b = c := by
      simpa [Nat.add_mod, Nat.mul_mod, Nat.mod_eq_of_lt hb', Nat.mod_eq_of_lt hc']
        using hmod
    have hmul : 3^(Nat.log 2 j)*t = 3^(Nat.log 2 j)*u := by omega
    have htu : t = u := by
      exact Nat.eq_of_mul_eq_mul_left (by positivity) hmul
    exact Prod.ext htu hbc
  unfold block
  rw [Finset.card_image_of_injOn hinj]
  change ((Finset.range (shellLen j)) ×ˢ (digits (Nat.log 2 j))).card = _
  rw [Finset.card_product, Finset.card_range, digits_card]

/-- The construction's blocks are pairwise disjoint. -/
theorem block_disjoint (i j : ℕ) (hij : i ≠ j) : Disjoint (block i) (block j) := by
  apply Finset.disjoint_left.mpr
  intro x hi hj
  have hi' := block_window hi
  have hj' := block_window hj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hb := window_prev hlt hi'
    change 3*3^j ≤ x ∧ x < 4*3^j at hj'
    omega
  · have hb := window_prev hgt hj'
    change 3*3^i ≤ x ∧ x < 4*3^i at hi'
    omega

/-- A shell's normalized cardinality is the expected ternary digit density. -/
theorem block_density (j : ℕ) :
    ((block j).card : ℝ) / (3^j : ℕ) = (2/3 : ℝ)^(Nat.log 2 j) := by
  rw [block_card]
  push_cast
  have hscale : (3 : ℝ)^(Nat.log 2 j) * (shellLen j : ℝ) = (3 : ℝ)^j := by
    exact_mod_cast scale_eq j
  rw [← hscale]
  rw [div_pow]
  have hp : (3 : ℝ)^(Nat.log 2 j) ≠ 0 := by positivity
  have hl : (shellLen j : ℝ) ≠ 0 := by
    unfold shellLen
    positivity
  field_simp

/-- The sequence of shell densities is not summable: its Cauchy condensation
    is geometric of ratio `4/3`. -/
theorem shell_density_not_summable :
    ¬ Summable (fun j : ℕ => (2/3 : ℝ)^(Nat.log 2 j)) := by
  intro hs
  have hc := (summable_condensed_iff_of_nonneg
    (fun j => by positivity : ∀ j : ℕ, 0 ≤ (2/3 : ℝ)^(Nat.log 2 j))
    (fun {i j} _hpos hij =>
      pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 2/3) (by norm_num)
        (Nat.log_mono_right hij))).mpr hs
  have hg : Summable (fun m : ℕ => (4/3 : ℝ)^m) := by
    convert hc using 1
    funext m
    rw [Nat.log_pow (by decide : 1 < 2), ← mul_pow]
    norm_num
  have hbad := (summable_geometric_iff_norm_lt_one (ξ := (4/3 : ℝ))).mp hg
  norm_num at hbad

/-- The example has a divergent reciprocal sum. -/
theorem A_not_summable : ¬ Summable (fun a : A => 1 / (a : ℝ)) := by
  intro hs
  have hs' : Summable (fun a : Erdos3Reduction.blocksUnion block => 1 / (a : ℝ)) := by
    simpa [A, Erdos3Reduction.blocksUnion] using hs
  have hsum := Erdos3Reduction.summable_density_of_disjoint_blocks
    block block (fun j => 3^j) 4 (by decide)
    (fun j => by positivity) (fun j => rfl)
    (fun j n hn => by
      have hw := block_window hn
      change 3*3^j ≤ n ∧ n < 4*3^j at hw
      have hp : 0 < (3:ℕ)^j := by positivity
      omega)
    block_disjoint hs'
  apply shell_density_not_summable
  simpa only [block_density] using hsum

/-- A coarse, but summably weighted, cover of all gaps. -/
def gapIndex (m : ℕ) : ℕ := 3^(2^(m+1))
def gapEval (p : Σ m : ℕ, Fin (gapIndex m)) : ℕ :=
  3^p.1 * ((p.2 : ℕ)+1)

theorem gap_covered {d : ℕ} (hd : d ∈ D3 A) :
    ∃ p : Σ m : ℕ, Fin (gapIndex m), gapEval p = d := by
  have hpos : 0 < d := hd.1
  obtain ⟨j,hdiv,hbound⟩ := gap_localized hd
  obtain ⟨s,hs⟩ := hdiv
  have hs' : d = 3^(Nat.log 2 j)*s := hs
  have hq : 1 ≤ 3^(Nat.log 2 j) := Nat.one_le_pow _ 3 (by decide)
  have hspos : 0 < s := by
    rw [hs'] at hpos
    exact Nat.pos_of_mul_pos_left hpos
  have hsmul : s ≤ 3^(Nat.log 2 j)*s := by nlinarith
  have hj : j < 2^(Nat.log 2 j + 1) :=
    Nat.lt_pow_succ_log_self (by decide : 1 < 2) j
  have hpow : 3^j ≤ 3^(2^(Nat.log 2 j + 1)) :=
    Nat.pow_le_pow_right (by decide : 0 < 3) (by omega)
  have hsbound : s ≤ gapIndex (Nat.log 2 j) := by
    unfold gapIndex
    omega
  refine ⟨⟨Nat.log 2 j, ⟨s-1, by omega⟩⟩, ?_⟩
  unfold gapEval
  simp only
  rw [hs']
  congr 1
  omega

/-- Each gap-cover layer has precisely a scaled finite harmonic mass. -/
theorem gap_fiber_sum (m : ℕ) :
    (∑' i : Fin (gapIndex m), 1 / (gapEval ⟨m,i⟩ : ℝ)) =
      (1 / (3:ℝ)^m) * (harmonic (gapIndex m) : ℝ) := by
  have hh : (∑ i : Fin (gapIndex m), 1 / ((i : ℝ)+1)) =
      (harmonic (gapIndex m) : ℝ) := by
    calc
      _ = ∑ i ∈ Finset.range (gapIndex m), 1 / ((i : ℝ)+1) :=
        Fin.sum_univ_eq_sum_range (fun i : ℕ => 1 / ((i : ℝ)+1)) _
      _ = _ := by simp [harmonic, Rat.cast_sum, Rat.cast_inv, one_div]
  calc
    _ = ∑ i : Fin (gapIndex m), (1/(3:ℝ)^m) * (1/((i:ℝ)+1)) := by
      rw [tsum_fintype]
      apply Finset.sum_congr rfl
      intro i hi
      simp [gapEval, Nat.cast_mul, Nat.cast_pow, Nat.cast_add,
        one_div, mul_inv_rev, mul_comm]
    _ = _ := by rw [← Finset.mul_sum, hh]

/-- The layer masses are bounded by two convergent geometric sequences. -/
theorem gap_fiber_bound (m : ℕ) :
    (∑' i : Fin (gapIndex m), 1 / (gapEval ⟨m,i⟩ : ℝ)) ≤
      (1/3 : ℝ)^m + (2 * Real.log 3) * (2/3 : ℝ)^m := by
  rw [gap_fiber_sum]
  have hh : (harmonic (gapIndex m) : ℝ) ≤
      1 + (2:ℝ)^(m+1)*Real.log 3 := by
    have h := harmonic_le_one_add_log (gapIndex m)
    simpa [gapIndex, Nat.cast_pow, Real.log_pow] using h
  calc
    _ ≤ (1/(3:ℝ)^m) * (1+(2:ℝ)^(m+1)*Real.log 3) :=
      mul_le_mul_of_nonneg_left hh (by positivity)
    _ = _ := by
      rw [div_pow, div_pow]
      simp only [one_pow, pow_succ]
      ring

/-- The entire sigma-indexed gap cover has a convergent reciprocal sum. -/
theorem gap_cover_summable :
    Summable (fun p : Σ m : ℕ, Fin (gapIndex m) => 1/(gapEval p : ℝ)) := by
  have hm : Summable (fun m : ℕ =>
      (1/3 : ℝ)^m + (2 * Real.log 3) * (2/3 : ℝ)^m) := by
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).add
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)
  have hfib : Summable (fun m : ℕ =>
      ∑' i : Fin (gapIndex m), 1/(gapEval ⟨m,i⟩ : ℝ)) := by
    apply Summable.of_nonneg_of_le (fun m => tsum_nonneg (fun i => by positivity))
      gap_fiber_bound hm
  exact (summable_sigma_of_nonneg (fun p => by positivity)).2
    ⟨fun m => Summable.of_finite, hfib⟩

/-- The actual set of gaps has a convergent reciprocal sum. -/
theorem D3_A_summable : Summable (fun d : D3 A => 1 / (d : ℝ)) := by
  let pick : D3 A → (Σ m : ℕ, Fin (gapIndex m)) :=
    fun d => Classical.choose (gap_covered d.property)
  have hpick (d : D3 A) : gapEval (pick d) = (d : ℕ) :=
    Classical.choose_spec (gap_covered d.property)
  have hinj : Function.Injective pick := by
    intro d e hde
    apply Subtype.ext
    rw [← hpick d, ← hpick e, hde]
  have hs := gap_cover_summable.comp_injective hinj
  simpa only [Function.comp_def, hpick] using hs

/-- A shell whose index has base-two logarithm exactly `m`, and which has a
    very long interval of allowed indices in its periodic progression. -/
def longShell (m : ℕ) : ℕ := 2^m+m

lemma log_longShell (m : ℕ) : Nat.log 2 (longShell m) = m := by
  apply Nat.log_eq_of_pow_le_of_lt_pow
  · dsimp [longShell]
    omega
  · dsimp [longShell]
    rw [pow_succ]
    have hh := Nat.lt_two_pow_self (n := m)
    omega

lemma length_longShell (m : ℕ) : shellLen (longShell m) = 3^(2^m) := by
  unfold shellLen
  rw [log_longShell]
  simp [longShell]

/-- Holding the ternary digit equal to zero produces a long progression. -/
lemma longShell_member (m t : ℕ) (ht : t < 3^(2^m)) :
    3*3^(longShell m) + 3^m*t ∈ A := by
  apply Set.mem_iUnion.mpr
  refine ⟨longShell m, ?_⟩
  change 3*3^(longShell m) + 3^m*t ∈ block (longShell m)
  unfold block
  apply Finset.mem_image.mpr
  refine ⟨(t,0), ?_, ?_⟩
  · apply Finset.mem_product.mpr
    constructor
    · apply Finset.mem_range.mpr
      simpa [length_longShell] using ht
    · simpa [log_longShell] using digits_zero m
  · simp [log_longShell]

/-- The counterexample does have progressions of every length: it is not a
    counterexample to the original Erdős conjecture. -/
theorem A_has_all_progressions (k : ℕ) : Erdos3Reduction.standardAP A k := by
  have hk : k ≤ 3^(2^k) := by
    have h1 := (Nat.lt_two_pow_self (n := k)).le
    have h2 := (Nat.lt_two_pow_self (n := 2^k)).le
    have h3 := Nat.pow_le_pow_left (by decide : 2 ≤ 3) (2^k)
    omega
  refine ⟨3*3^(longShell k), 3^k, by positivity, ?_⟩
  intro t ht
  have ht' : t < 3^(2^k) := lt_of_lt_of_le ht hk
  simpa [Nat.mul_comm] using longShell_member k t ht'

/-- The summable gap set nevertheless meets every set of multiples
    unboundedly. -/
theorem A_gaps_meet_multiples_unbounded (h T : ℕ) (hh : 0 < h) :
    ∃ d : ℕ, d ∈ D3 A ∧ h ∣ d ∧ T ≤ d := by
  let m := T+2*h
  let d := 3^m*h
  have hlt1 : m < 2^m := Nat.lt_two_pow_self (n := m)
  have hlt2 : 2^m < 3^(2^m) := by
    have h1 := Nat.lt_two_pow_self (n := 2^m)
    have h2 := Nat.pow_le_pow_left (by decide : 2 ≤ 3) (2^m)
    omega
  have hsmall : 2*h < 3^(2^m) := by dsimp [m] at *; omega
  have hpos : 0 < d := by dsimp [d]; positivity
  have h0 := longShell_member m 0 (by omega)
  have h1 := longShell_member m h (by omega)
  have h2 := longShell_member m (2*h) hsmall
  refine ⟨d, ⟨hpos, 3*3^(longShell m), ?_, ?_, ?_⟩, ?_, ?_⟩
  · simpa using h0
  · simpa [d] using h1
  · simpa [d, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h2
  · dsimp [d]
    exact ⟨3^m, by ring⟩
  · have hpow : 2^m ≤ 3^m := Nat.pow_le_pow_left (by decide : 2 ≤ 3) m
    have hmul : 3^m ≤ 3^m*h := Nat.le_mul_of_pos_right (3^m) hh
    dsimp [m,d] at *
    omega

/-- The proposed reciprocal-gap necessity is false. -/
theorem counterexample : ∃ S : Set ℕ,
    (¬ Summable (fun a : S => 1/(a : ℝ))) ∧
      Summable (fun d : D3 S => 1/(d : ℝ)) :=
  ⟨A, A_not_summable, D3_A_summable⟩

/-- The proposed implication from summable 3-AP gaps to a summable original
    set is false. -/
theorem reciprocal_gap_implication_false :
    ¬ ∀ S : Set ℕ, Summable (fun d : D3 S => 1/(d : ℝ)) →
      Summable (fun a : S => 1/(a : ℝ)) := by
  intro h
  exact A_not_summable (h A D3_A_summable)

/-- Equivalently, divergence need not pass from a set to its 3-AP gaps. -/
theorem reciprocal_gap_divergence_necessity_false :
    ¬ ∀ S : Set ℕ, (¬ Summable (fun a : S => 1/(a : ℝ))) →
      ¬ Summable (fun d : D3 S => 1/(d : ℝ)) := by
  intro h
  exact (h A A_not_summable) D3_A_summable

end Erdos3GapCounterexample
