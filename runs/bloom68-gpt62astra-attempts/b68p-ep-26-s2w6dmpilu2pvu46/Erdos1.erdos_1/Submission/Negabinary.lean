import Mathlib

/-!
# Counterexamples to the distinct subset sums conjecture

For an even exponent `e`, use the modulus `m = 2^e + 1` and the `e+1` weights
`w_j = (2m - (-2)^j)/3`. Each is positive and at most `5m/6`. The key is
`block_height`: whenever a signed sum (coefficients `-1, 0, 1`) of these
weights equals `k*m`, its height `k` is itself `-1`, `0` or `1`, and height
zero occurs only for the trivial sum. This follows by analyzing signed
base `-2` expansions of `0`, `1` and `-1`.

Given a row of weights `a_i` with distinct subset sums, expand each entry
using a block with its own modulus `m_i`. For `M` their product, scale the
weights of block `i` by `a_i * (M/m_i)`. By choosing the `m_i` to be
sufficiently late, consecutive Fermat numbers, reduction modulo `m_i`
forces each block in a signed zero relation to have an integral height.
These heights now form a ternary zero relation on the old row. It follows
that the expanded row still has distinct subset sums (`diss_glue`).

The product of all the ratios `m_i/2^(e_i)` is at most `16/15` by
telescoping. Thus each expansion multiplies the normalized maximum
`max(a_i)/2^(number of entries)` by at most `(5/6)*(16/15) = 8/9`.
Iterating gives counterexamples to every positive constant (`examples`).
-/
namespace Erdos1.Negabinary
open Fintype Finset

abbrev Tern {ι : Type*} (v : ι → ℤ) := ∀ i, -1 ≤ v i ∧ v i ≤ 1

def ev {n : ℕ} (v : Fin n → ℤ) : ℤ := ∑ j, v j * (-2 : ℤ)^j.val

private lemma ev_next {n : ℕ} (v : Fin (n+1) → ℤ) :
    ev v = v 0 - 2 * ev (fun j : Fin n => v j.succ) := by
  unfold ev
  rw [Fin.sum_univ_succ, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  ring

private lemma ev_zero {n : ℕ} {v : Fin n → ℤ} (hv : Tern v) (h : ev v = 0) :
    ∀ j, v j = 0 := by
  induction n with
  | zero => exact fun j => j.elim0
  | succ n ih =>
    rw [ev_next] at h
    have := hv 0
    have h0 : v 0 = 0 := by omega
    have ht : ev (fun j : Fin n => v j.succ) = 0 := by omega
    exact Fin.cases h0 (ih (fun j => hv j.succ) ht)

/-- The ordinary digit sum of a signed base `-2` expansion of `1` is `1` or `-2`. -/
private lemma ev_one {n : ℕ} {v : Fin n → ℤ} (hv : Tern v) :
    (ev v = 1 → (∑ j, v j) = 1 ∨ (∑ j, v j) = -2) ∧
    (ev v = -1 → (∑ j, v j) = -1 ∨ (∑ j, v j) = 2) := by
  induction n with
  | zero => simp [ev]
  | succ n ih =>
    let u := fun j : Fin n => v j.succ
    have hu : Tern u := fun j => hv j.succ
    have hh : ev v = v 0 - 2 * ev u := ev_next _
    have h0 := hv 0
    have hs : (∑ j, v j) = v 0 + ∑ j, u j := Fin.sum_univ_succ _
    have iz (hs0 : ev u = 0) : (∑ j, u j) = 0 := by simp [ev_zero hu hs0]
    obtain ⟨ip, im⟩ := ih hu
    constructor <;> intro h
    · by_cases h' : ev u = 0
      · have := iz h'; omega
      · have := im (by omega); omega
    · by_cases h' : ev u = 0
      · have := iz h'; omega
      · have := ip (by omega); omega

private lemma ev_bounds {n : ℕ} {v : Fin n → ℤ} (hv : Tern v) :
    -(2 : ℤ)^n < ev v ∧ ev v < 2^n := by
  induction n with
  | zero => simp [ev]
  | succ n ih =>
    have := ih (v := fun j : Fin n => v j.succ) (fun j => hv j.succ)
    have := hv 0
    rw [ev_next, pow_succ]
    omega

private lemma big_spin {e : ℕ} (he : Even e) {v : Fin (e+1) → ℤ} (hv : Tern v) :
    (ev v = 2^e + 1 → (∑ j, v j) = 2 ∨ (∑ j, v j) = -1) ∧
    (ev v = -(2^e + 1) → (∑ j, v j) = -2 ∨ (∑ j, v j) = 1) := by
  let u := fun j : Fin e => v j.castSucc
  have hu : Tern u := fun j => hv j.castSucc
  have h := ev_bounds hu
  have hlast := hv (Fin.last e)
  have hvv : ev v = ev u + v (Fin.last e) * 2^e := by
    unfold ev
    rw [Fin.sum_univ_castSucc]
    simp [u, he.neg_pow (2:ℤ)]
  have hss : (∑ j, v j) = (∑ j, u j) + v (Fin.last e) := Fin.sum_univ_castSucc _
  have hp : (0 : ℤ) < 2^e := by positivity
  constructor <;> intro h1
  · have hl : v (Fin.last e) = 1 := by
      by_contra! hn
      have hh := mul_nonpos_of_nonpos_of_nonneg (show v (Fin.last e) ≤ 0 by omega) hp.le
      omega
    rw [hl, one_mul] at hvv
    have := (ev_one hu).1 (by omega)
    omega
  · have hl : v (Fin.last e) = -1 := by
      by_contra! hn
      have hh := mul_nonneg (show 0 ≤ v (Fin.last e) by omega) hp.le
      omega
    rw [hl, neg_one_mul] at hvv
    have := (ev_one hu).2 (by omega)
    omega

def m (e : ℕ) : ℕ := 2^e + 1

def w (e j : ℕ) : ℤ := (2*(m e : ℤ)-(-2:ℤ)^j)/3

private lemma pow_mod (j : ℕ) : (-2:ℤ)^j % 3 = 1 := by
  induction j with
  | zero => decide
  | succ j ih => rw [pow_succ, Int.mul_emod, ih]; decide

lemma triple {e : ℕ} (he : Even e) (j : ℕ) : 3 * w e j = 2 * (m e : ℤ) - (-2:ℤ)^j := by
  have h := pow_mod e
  rw [he.neg_pow (2:ℤ)] at h
  have := pow_mod j
  unfold w m
  push_cast
  omega

lemma w_bounds {e : ℕ} (he : Even e) (j : Fin (e+1)) :
    0 < w e j.val ∧ 6 * w e j.val ≤ 5 * (m e : ℤ) := by
  have hh := triple he j.val
  have hp : (0:ℤ) < 2^e := by positivity
  have hb : |(-2:ℤ)^j.val| = 2^j.val := by rw [abs_pow]; norm_num
  have hab := abs_le.mp hb.le
  have hj := j.isLt
  have hpow := pow_le_pow_right₀ (a := (2:ℤ)) (by norm_num) (show j.val ≤ e by omega)
  unfold m at *; push_cast at *
  by_cases hje : j.val = e
  · rw [hje, he.neg_pow (2:ℤ)] at hh
    rw [hje]
    omega
  · have hpow' := pow_le_pow_right₀ (a := (2:ℤ)) (by norm_num) (show j.val+1 ≤ e by omega)
    rw [pow_succ] at hpow'
    omega

/-- Every signed multiple of m has height -1, 0 or 1; only the zero relation has height 0. -/
theorem block_height {e : ℕ} (he : Even e) (v : Fin (e+1) → ℤ) (hv : Tern v)
    (k : ℤ) (hk : (∑ j, v j * w e j.val) = (m e : ℤ) * k) :
    (-1 ≤ k ∧ k ≤ 1) ∧ (k = 0 → ∀ j, v j = 0) := by
  have eqn : (m e : ℤ) * (2 * (∑ j, v j) - 3*k) = ev v := by
    have hsum : 3 * (∑ j, v j * w e j.val) =
        2 * (m e : ℤ) * (∑ j, v j) - ev v := by
      rw [ev, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      linear_combination v j * (triple he j.val)
    rw [hk] at hsum
    linear_combination -hsum
  have hb := ev_bounds hv
  rw [pow_succ] at hb
  have hm : (m e : ℤ) = 2^e + 1 := by simp [m]
  have hp : 0 < (m e : ℤ) := by rw [hm]; positivity
  let u := 2 * (∑ j, v j) - 3*k
  change (m e : ℤ) * u = ev v at eqn
  have hu : -1 ≤ u ∧ u ≤ 1 := by
    constructor
    · by_contra! h
      have := mul_le_mul_of_nonneg_left (show u ≤ -2 by omega) hp.le
      omega
    · by_contra! h
      have := mul_le_mul_of_nonneg_left (show 2 ≤ u by omega) hp.le
      omega
  rcases (show u = -1 ∨ u = 0 ∨ u = 1 by omega) with hh|hh|hh
  · rw [hh, mul_neg_one, hm] at eqn
    have := (big_spin he hv).2 eqn.symm
    dsimp only [u] at hh
    constructor <;> omega
  · rw [hh, mul_zero] at eqn
    have h0 := ev_zero hv eqn.symm
    have : (∑ j, v j) = 0 := by simp [h0]
    dsimp only [u] at hh
    exact ⟨by omega, fun _ => h0⟩
  · rw [hh, mul_one, hm] at eqn
    have := (big_spin he hv).1 eqn.symm
    dsimp only [u] at hh
    constructor <;> omega

/-- Trivial ternary kernel for a labeled row of positive natural weights (positivity
    is imposed separately). -/
def Diss {ι : Type*} [Fintype ι] (a : ι → ℕ) : Prop :=
  ∀ v : ι → ℤ, Tern v → (∑ i, v i * (a i : ℤ)) = 0 → ∀ i, v i = 0

def cof {ι : Type*} [Fintype ι] [DecidableEq ι] (b : ι → ℕ) (i : ι) : ℕ :=
  ∏ j ∈ univ.erase i, b j

private lemma cof_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (b : ι → ℕ) (i : ι) :
    cof b i * b i = ∏ j, b j := Finset.prod_erase_mul _ _ (mem_univ i)

def newWeight {ι : Type*} [Fintype ι] [DecidableEq ι] (a e : ι → ℕ)
    (x : (i : ι) × Fin (e i + 1)) : ℕ :=
  a x.1 * cof (fun i => m (e i)) x.1 * (w (e x.1) x.2.val).toNat

/-- CRT rectangle substitution: local exact multiples are height-one carries. -/
theorem diss_glue {ι : Type*} [Fintype ι] [DecidableEq ι] {a : ι → ℕ} (ha : Diss a)
    (e : ι → ℕ) (he : ∀ i, Even (e i))
    (hco : ∀ i, (m (e i)).Coprime (a i * cof (fun j => m (e j)) i)) :
    Diss (newWeight a e) := by
  let b := fun i => m (e i)
  let M := ∏ i, b i
  have hM : 0 < M := Finset.prod_pos (fun i _ => by simp [b,m])
  intro z hz hzero
  let U := fun i => ∑ j : Fin (e i + 1), z ⟨i,j⟩ * w (e i) j.val
  let V := fun i => ((a i : ℤ) * (cof b i : ℤ)) * U i
  have hsum : (∑ i, V i) = 0 := by
    rw [← hzero, Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [V,U]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [newWeight,Nat.cast_mul,Int.toNat_of_nonneg (w_bounds (he i) j).1.le]
    ring
  have divU (i : ι) : (b i : ℤ) ∣ U i := by
    have hc : IsCoprime (b i : ℤ) ((a i : ℤ) * (cof b i : ℤ)) := by
      simpa [b, Nat.cast_mul] using (hco i).isCoprime
    apply hc.dvd_of_dvd_mul_left
    change (b i : ℤ) ∣ V i
    have hrest : (b i : ℤ) ∣ ∑ j ∈ univ.erase i, V j := by
      apply Finset.dvd_sum
      intro j hj
      have hne := (Finset.mem_erase.mp hj).1
      have hn : b i ∣ cof b j := Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨hne.symm,mem_univ i⟩)
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hn) _) _
    have hpair := Finset.sum_erase_add univ V (mem_univ i)
    have hsub : V i = -(∑ j ∈ univ.erase i, V j) := by omega
    exact hsub ▸ dvd_neg.mpr hrest
  choose k hk using divU
  have hlocal (i : ι) := block_height (he i) (fun j => z ⟨i,j⟩) (fun j => hz ⟨i,j⟩) (k i) (hk i)
  have hfactor : (∑ i, V i) = (M : ℤ) * (∑ i, k i * (a i : ℤ)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [V]
    rw [hk, show M = cof b i * b i from (cof_mul b i).symm, Nat.cast_mul]
    ring
  have h0 : (M : ℤ) ≠ 0 := by exact_mod_cast hM.ne'
  have hks := ha k (fun i => (hlocal i).1) ((mul_eq_zero.mp (hfactor.symm.trans hsum)).resolve_left h0)
  exact fun x => (hlocal x.1).2 (hks _) x.2

private def P (d : ℕ) : ℝ := 2^(2^d : ℕ)

private lemma P_succ (d : ℕ) : P (d+1) = P d * P d := by
  simp [P, pow_succ, pow_mul]

private lemma budgets (D n : ℕ) :
    P D * (∏ i : Fin n, P (D + i.val)) = P (D+n) ∧
    (P D - 1) * (∏ i : Fin n, (P (D + i.val) + 1)) = P (D+n) - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨h₁,h₂⟩ := ih
    constructor <;> rw [Fin.prod_univ_castSucc, ← mul_assoc]
    · simp [h₁,P_succ,← Nat.add_assoc]
    · simp only [Fin.val_castSucc, Fin.val_last, h₂, ← Nat.add_assoc, P_succ]
      ring

private lemma budget_le {D : ℕ} (hD : 2 ≤ D) (n : ℕ) :
    15 * (∏ i : Fin n, (P (D+i.val) + 1)) ≤ 16 * (∏ i : Fin n, P (D+i.val)) := by
  obtain ⟨h₁,h₂⟩ := budgets D n
  have hp : (16:ℝ) ≤ P D := by
    rw [show (16:ℝ) = (2:ℝ)^(2^2:ℕ) by norm_num]
    exact pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_right (by decide) hD)
  have hq : 0 ≤ ∏ i : Fin n, P (D+i.val) := Finset.prod_nonneg (fun _ _ => by simp [P])
  by_contra! hg
  nlinarith [mul_pos (show 0 < P D-1 by linarith) (sub_pos.mpr hg), mul_nonneg (sub_nonneg.mpr hp) hq]

private lemma coprime_small {d a : ℕ} (hd : 2 ≤ d) (ha : 0 < a) (hle : a ≤ d) :
    (Nat.fermatNumber d).Coprime a := by
  by_contra hn
  obtain ⟨p,hp,hpf,hpa⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
  obtain ⟨k,hk⟩ := Nat.fermat_primeFactors_one_lt d p (by omega) hp hpf
  have hle' := Nat.le_of_dvd ha hpa
  have hp' := hp.two_le
  have kpos : 1 ≤ k := by
    by_contra! hh
    have : k = 0 := by omega
    simp [this] at hk
    omega
  have := Nat.mul_le_mul_right (2^(d+2)) kpos
  have := Nat.lt_two_pow_self (n := d+2)
  omega

/-- A family with a specified upper bound on every normalized input weight. -/
def Small (c : ℝ) : Prop := ∃ (ι : Type) (h : Fintype ι) (_ : Nonempty ι) (a : ι → ℕ),
  @Diss ι h a ∧ ∀ i, 0 < a i ∧ (a i : ℝ) ≤ c * 2 ^ (@Fintype.card ι h)

private theorem small_start : Small 1 := by
  refine ⟨Fin 1, inferInstance, inferInstance, fun _ => 1, ?_, ?_⟩
  · intro v hv h j
    have h' : v 0 = 0 := by simpa [Fin.sum_univ_one] using h
    simpa only [Subsingleton.elim j 0] using h'
  · intro j; simp

/-- An actual contraction independent of the size or weights of the starting row. -/
theorem small_step {c : ℝ} (hc : 0 ≤ c) (h : Small c) : Small ((8/9)*c) := by
  classical
  obtain ⟨ι,fi,ni,a,ha,hcap⟩ := h
  let := fi
  let := ni
  let E := Fintype.equivFin ι
  let D := 2 + ∑ i, a i
  let d := fun i => D + (E i).val
  let e := fun i => 2 ^ (d i)
  let b := fun i => m (e i)
  let M := ∏ i, b i
  have hD : 2 ≤ D := by dsimp [D]; omega
  have hd (i : ι) : 2 ≤ d i := le_trans hD (Nat.le_add_right ..)
  have hb (i : ι) : b i = Nat.fermatNumber (d i) := rfl
  have hdiv (i : ι) : (b i).Coprime (a i * cof b i) := by
    apply Nat.Coprime.mul_right
    · rw [hb]
      apply coprime_small (hd i) (hcap i).1
      have hle := Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (mem_univ i)
      dsimp [d,D]; omega
    · apply Nat.coprime_prod_right_iff.mpr
      intro j hj
      rw [hb,hb]
      apply Nat.coprime_fermatNumber_fermatNumber
      intro hij
      have hE : (E i).val = (E j).val := Nat.add_left_cancel hij
      exact (Finset.mem_erase.mp hj).1 (E.injective (Fin.ext hE)).symm
  have he (i : ι) : Even (e i) := even_two.pow_of_ne_zero (by have := hd i; omega)
  have hB (i : ι) : (b i : ℝ) = P (d i) + 1 := by simp [b,m,e,P]
  have hM : (M : ℝ) ≤ (16/15) * (∏ i, (2:ℝ)^(e i)) := by
    have hbudget := budget_le hD (Fintype.card ι)
    rw [← E.prod_comp (fun i => P (D+i.val)+1), ← E.prod_comp (fun i => P (D+i.val))] at hbudget
    have hM' : (M : ℝ) = ∏ i, (P (d i)+1) := by simp [M,hB]
    rw [hM']
    change (∏ i, (P (D+(E i).val)+1)) ≤ 16/15 * ∏ i, P (D+(E i).val)
    linarith
  let β := (i : ι) × Fin (e i+1)
  let : Nonempty β := ⟨⟨Classical.choice ni,0⟩⟩
  refine ⟨β, inferInstance, inferInstance, newWeight a e, diss_glue ha e he hdiv, ?_⟩
  have hpow : (2 : ℝ)^Fintype.card β = 2^(Fintype.card ι) * ∏ i, (2:ℝ)^e i := by
    rw [show Fintype.card β = ∑ i, (e i+1) by simp [β,Fintype.card_sigma],
      Finset.sum_add_distrib, pow_add]
    simp [Finset.prod_pow_eq_pow_sum, mul_comm]
  intro x
  let i := x.1
  let j := x.2
  have wx := w_bounds (he i) j
  have hcn : 0 < cof b i := Finset.prod_pos (fun j _ => by dsimp only [b,m]; positivity)
  have hmul : (cof b i : ℝ) * (b i : ℝ) = (M : ℝ) := by exact_mod_cast cof_mul b i
  have hwe : (w (e i) j.val : ℝ) ≤ (5/6)*(b i : ℝ) := by
    have hx : 6 * (w (e i) j.val : ℝ) ≤ 5 * (b i : ℝ) := by exact_mod_cast wx.2
    linarith
  have ha0 : 0 ≤ (a i : ℝ) := by positivity
  have hco0 : 0 ≤ (cof b i : ℝ) := by positivity
  have hM0 : 0 ≤ (M : ℝ) := by positivity
  constructor
  · change 0 < a i * cof b i * (w (e i) j.val).toNat
    exact Nat.mul_pos (Nat.mul_pos (hcap i).1 hcn) (by omega)
  · change ((a i * cof b i * (w (e i) j.val).toNat : ℕ) : ℝ) ≤ _
    push_cast
    rw [← Int.cast_natCast (R := ℝ) (w (e i) j.val).toNat, Int.toNat_of_nonneg wx.1.le]
    calc
      _ ≤ (a i : ℝ) * cof b i * ((5/6)*(b i : ℝ)) := mul_le_mul_of_nonneg_left hwe (mul_nonneg ha0 hco0)
      _ = (5/6)*(a i : ℝ)*M := by rw [←hmul]; ring
      _ ≤ (5/6)*(c * 2^Fintype.card ι)*((16/15) * (∏ i, (2:ℝ)^e i)) := by
        apply mul_le_mul _ hM hM0 (by positivity)
        exact mul_le_mul_of_nonneg_left (hcap i).2 (by norm_num)
      _ = _ := by rw [hpow]; ring

abbrev Good (A : Finset ℕ) (N : ℕ) : Prop :=
  A ⊆ Finset.Icc 1 N ∧ (fun (⟨S, _⟩ : A.powerset) => S.sum id).Injective

private lemma subset_inj {ι : Type*} [Fintype ι] {a : ι → ℕ} (ha : Diss a) :
    Function.Injective (fun S : Finset ι => S.sum a) := by
  classical
  intro S T he
  let v := fun i => (if i ∈ S then (1:ℤ) else 0) - (if i ∈ T then (1:ℤ) else 0)
  have hv : Tern v := by intro i; dsimp [v]; split_ifs <;> norm_num
  have hs (B : Finset ι) : (∑ i : ι, (if i ∈ B then (1:ℤ) else 0) * (a i : ℤ)) =
      ((B.sum a : ℕ) : ℤ) := by simp [ite_mul, Finset.sum_ite_mem]
  have hsum : (∑ i, v i * (a i : ℤ)) = 0 := by simp only [v,sub_mul,Finset.sum_sub_distrib,hs,he,sub_self]
  have h0 := ha v hv hsum
  ext i
  have hi0 := h0 i
  by_cases hi : i ∈ S <;> by_cases hj : i ∈ T <;> simp [v,hi,hj] at hi0 ⊢

private theorem small_example {c : ℝ} (h : Small c) :
    ∃ (N : ℕ) (A : Finset ℕ), Good A N ∧ N ≠ 0 ∧ (N : ℝ) ≤ c * 2^A.card := by
  classical
  obtain ⟨ι,fi,ni,a,ha,hcap⟩ := h
  let := fi
  let := ni
  have hi := subset_inj ha
  have hai : Function.Injective a := by
    intro i j hij
    have hh : ({i} : Finset ι).sum a = ({j} : Finset ι).sum a := by simpa using hij
    simpa using hi hh
  let f : ι ↪ ℕ := ⟨a,hai⟩
  let A := Finset.univ.map f
  have hA : A.Nonempty := by simp [A]
  let N := A.max' hA
  have hn : N ∈ A := Finset.max'_mem _ _
  obtain ⟨i,_,hiN⟩ := Finset.mem_map.mp hn
  have hcard : A.card = Fintype.card ι := by simp [A]
  have hN : 0 < N := hiN ▸ (hcap i).1
  refine ⟨N,A,⟨?_,?_⟩,hN.ne',?_⟩
  · intro x hx
    obtain ⟨j,_,hxj⟩ := Finset.mem_map.mp hx
    exact Finset.mem_Icc.mpr ⟨hxj ▸ (hcap j).1, Finset.le_max' _ _ hx⟩
  · rintro ⟨S,hS⟩ ⟨T,hT⟩ he
    apply Subtype.ext
    obtain ⟨B,hB,rfl⟩ := Finset.subset_map_iff.mp (Finset.mem_powerset.mp hS)
    obtain ⟨C,hC,rfl⟩ := Finset.subset_map_iff.mp (Finset.mem_powerset.mp hT)
    exact congrArg (Finset.map f) (hi (by simpa [Finset.sum_map, f] using he))
  · rw [hcard, ← hiN]
    exact (hcap i).2

/-- For every t, a positive integer DSS example has normalized maximum at most (8/9)^t. -/
theorem examples (t : ℕ) : ∃ (N : ℕ) (A : Finset ℕ), Good A N ∧ N ≠ 0 ∧
    (N : ℝ) ≤ (8/9 : ℝ)^t * 2^A.card := by
  apply small_example
  induction t with
  | zero => simpa using small_start
  | succ t ih => simpa [pow_succ'] using small_step (by positivity : 0 ≤ (8/9:ℝ)^t) ih

end Erdos1.Negabinary
