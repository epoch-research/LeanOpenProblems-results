import Mathlib

/-!
# From triangular relation matrices to sum-distinct integers

The integer rows of a triangular matrix are dilated and perturbed by a unit
shift. This makes the lifted rows the full kernel of an integral normal.
Large binary digits of the normal then encode an injective subset-sum map.
The final `matrix_lift` packages the quantitative bounds entirely over the
integers. The first few lemmas give a counting bound used for the tree blocks.
-/

set_option autoImplicit true

namespace ClearanceAudit

open Finset

/-- One integer split propagates a weak sign (in particular a zero total forces both zero). -/
theorem split_sign {l r : ℤ} (h : |l - r| ≤ 1) :
    (0 ≤ l+r → 0 ≤ l ∧ 0 ≤ r) ∧ (l+r ≤ 0 → l ≤ 0 ∧ r ≤ 0) := by
  rw [abs_le] at h
  omega

/-- No logs or asymptotics in the walk estimate. -/
theorem central_sq (r : ℕ) : (r+1) * r.centralBinom ^ 2 ≤ 16 ^ r := by
  induction r with
  | zero => norm_num
  | succ r ih =>
    have h₁ : (r+2) * (2 * (2*r+1))^2 ≤ 16 * (r+1)^3 := by nlinarith
    have h₂ : (r+1)^2 * ((r+2) * (r+1).centralBinom^2) ≤ (r+1)^2 * 16^(r+1) := calc
      _ = (r+2) * ((r+1) * (r+1).centralBinom)^2 := by ring
      _ = ((r+2) * (2 * (2*r+1))^2) * r.centralBinom^2 := by
        rw [Nat.succ_mul_centralBinom_succ]; ring
      _ ≤ (16 * (r+1)^3) * r.centralBinom^2 := Nat.mul_le_mul_right _ h₁
      _ = ((r+1)^2 * 16) * ((r+1)*r.centralBinom^2) := by ring
      _ ≤ ((r+1)^2 * 16) * 16^r := Nat.mul_le_mul_left _ ih
      _ = _ := by rw [pow_succ (16 : ℕ)]; ring
    exact Nat.le_of_mul_le_mul_left h₂ (by positivity)

/-- Count bad full-depth leaves by their subset of minus-step positions. -/
def bad (r T : ℕ) : Finset (Finset (Fin (2*r))) :=
  ((univ : Finset (Fin (2*r))).powerset).filter (fun s => |(1:ℤ) + 2*(r:ℤ) - 2*s.card| < T)

theorem bad_le (r T : ℕ) : (bad r T).card ≤ T * r.centralBinom := by
  let s := Finset.Ico (r+1 - T/2) (r+1 + T/2)
  let u : Finset (Fin (2*r)) := univ
  have hs : s.card ≤ T := by simp only [s, Nat.card_Ico]; omega
  have hsub : bad r T ⊆ s.biUnion (fun k => u.powersetCard k) := by
    intro a ha
    have h := (Finset.mem_filter.mp ha).2
    rw [abs_lt] at h
    apply Finset.mem_biUnion.mpr
    refine ⟨a.card, Finset.mem_Ico.mpr ⟨?_, ?_⟩, Finset.mem_powersetCard.mpr ⟨a.subset_univ, rfl⟩⟩ <;> omega
  calc (bad r T).card ≤ _ := Finset.card_le_card hsub
       _ ≤ ∑ k ∈ s, (u.powersetCard k).card := Finset.card_biUnion_le
       _ ≤ ∑ _k ∈ s, r.centralBinom := Finset.sum_le_sum (fun k _ => by
              simpa [u, Finset.card_powersetCard] using Nat.choose_le_centralBinom k r)
       _ = s.card * r.centralBinom := by simp
       _ ≤ T * r.centralBinom := Nat.mul_le_mul_right _ hs

/-- At depth `8*T^2`, fewer than half the leaves have a small absolute imbalance. -/
theorem bad_strict (T : ℕ) : 2 * (bad (4*T^2) T).card < 2^(2*(4*T^2)) := by
  let r := 4*T^2
  have hb := bad_le r T
  have hc := central_sq r
  have hp := Nat.centralBinom_pos r
  have heq : ((2:ℕ)^(2*r))^2 = 16^r := by
    rw [pow_mul, ← pow_mul, mul_comm r 2, pow_mul]; norm_num
  have hsmall : ((2*T) * r.centralBinom)^2 < 16^r := calc
    _ = r * r.centralBinom^2 := by dsimp [r]; ring
    _ < (r+1) * r.centralBinom^2 := by gcongr; exact Nat.lt_succ_self _
    _ ≤ _ := hc
  change 2*(bad r T).card < 2^(2*r)
  by_contra! hf
  have h' : (2:ℕ)^(2*r) ≤ (2*T)*r.centralBinom := by nlinarith
  have := Nat.pow_le_pow_left h' 2
  omega

/-- Fixed-object finite slack instead of a polynomial limit. -/
theorem binom_slack (x L : ℕ) (hL : L ≤ x) (n : ℕ) :
    x * (x+L)^n ≤ x^n * (x + 3^n * L) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : 1 ≤ (3:ℕ)^n := Nat.succ_le_of_lt (pow_pos (by decide) _)
    have h : (x+3^n*L)*(x+L) ≤ x*(x+3^(n+1)*L) := by
      rw [pow_succ]
      nlinarith only [Nat.mul_le_mul_left (3^n*L) hL, Nat.mul_le_mul_right (x*L) hn]
    calc x * (x+L)^(n+1) = (x * (x+L)^n) * (x+L) := by rw [pow_succ]; ring
         _ ≤ (x^n * (x+3^n*L)) * (x+L) := Nat.mul_le_mul_right _ ih
         _ = x^n * ((x+3^n*L)*(x+L)) := by ring
         _ ≤ x^n * (x*(x+3^(n+1)*L)) := Nat.mul_le_mul_left _ h
         _ = _ := by rw [pow_succ x]; ring

theorem finite_slack {x L d : ℕ} (hx : 0 < x) (hL : L ≤ x) (h : 3^d * L ≤ x) :
    (x+L)^d ≤ 2*x^d := by
  refine Nat.le_of_mul_le_mul_left (c := x) ?_ hx
  calc x * (x+L)^d ≤ x^d * (x+3^d*L) := binom_slack x L hL d
       _ ≤ x^d * (x+x) := Nat.mul_le_mul_left _ (Nat.add_le_add_left h x)
       _ = _ := by ring

/-- A step appends a raw row `(b,1)` after extending all earlier rows by zero. -/
inductive Steps : ℕ → Type
  | nil : Steps 0
  | snoc {n : ℕ} (P : Steps n) (b : Fin (n+1) → ℤ) : Steps (n+1)

namespace Steps

def normal : {n : ℕ} → Steps n → Fin (n+1) → ℤ
  | _, .nil => fun _ => 1
  | _, .snoc P b => Fin.snoc (normal P) (-∑ i, b i * normal P i)

def rows : {n : ℕ} → Steps n → (Fin n → ℤ) → Fin (n+1) → ℤ
  | _, .nil, _ => 0
  | n+1, .snoc P b, z => Fin.snoc
      (fun i => rows P (fun j => z j.castSucc) i + z (Fin.last n) * b i) (z (Fin.last n))

/-- Eliminate the last coordinate without division. -/
theorem peel {n} (P : Steps n) (b : Fin (n+1) → ℤ) (y : Fin (n+2) → ℤ) :
    (∑ i, y i * (P.snoc b).normal i) =
      ∑ i, (y i.castSucc - y (Fin.last _) * b i) * P.normal i := by
  rw [Fin.sum_univ_castSucc]
  simp only [normal, Fin.snoc_castSucc, Fin.snoc_last, sub_mul, Finset.sum_sub_distrib,
    mul_assoc, ← Finset.mul_sum]
  ring

/-- For arbitrary prefixes `b`, this is the entire integer kernel, not merely a sublattice. -/
theorem kernel {n} (P : Steps n) (y : Fin (n+1) → ℤ) :
    (∑ i, y i * P.normal i) = 0 ↔ ∃ z : Fin n → ℤ, P.rows z = y := by
  induction P with
  | nil =>
    change (∑ i : Fin 1, y i * (1 : ℤ)) = 0 ↔ ∃ _ : Fin 0 → ℤ, (0 : Fin 1 → ℤ) = y
    simp only [Fin.sum_univ_one, mul_one]
    constructor
    · intro hy
      refine ⟨0, funext fun i => ?_⟩
      fin_cases i; exact hy.symm
    · rintro ⟨z, hz⟩
      exact (congrFun hz 0).symm
  | @snoc n P b ih =>
    rw [peel]
    let k := y (Fin.last (n+1))
    constructor
    · intro hy
      obtain ⟨z, hz⟩ := (ih (fun i => y i.castSucc - k*b i)).mp hy
      refine ⟨Fin.snoc z k, funext (Fin.lastCases ?_ (fun i => ?_))⟩
      · simp [rows, k]
      · simp [rows, hz]
    · rintro ⟨z, rfl⟩
      apply (ih _).mpr
      refine ⟨fun i => z i.castSucc, funext fun i => ?_⟩
      simp [rows]

end Steps

/-- Unimodular last-coordinate shear, expressed without matrices. -/
def shear {d} (x : Fin (d+1) → ℤ) : Fin (d+1) → ℤ :=
  Fin.snoc (fun i => x i.castSucc) (x (Fin.last d) - ∑ i : Fin d, x i.castSucc)

def unshear {d} (y : Fin (d+1) → ℤ) : Fin (d+1) → ℤ :=
  Fin.snoc (fun i => y i.castSucc) (y (Fin.last d) + ∑ i : Fin d, y i.castSucc)

def lifted {d} (u : Fin (d+1) → ℤ) : Fin (d+1) → ℤ :=
  Fin.snoc (fun i => u i.castSucc + u (Fin.last d)) (u (Fin.last d))

@[simp] theorem shear_unshear {d} (y : Fin (d+1) → ℤ) : shear (unshear y) = y := by
  ext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [shear, unshear]

@[simp] theorem unshear_shear {d} (x : Fin (d+1) → ℤ) : unshear (shear x) = x := by
  ext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [shear, unshear]

theorem shear_pairing {d} (x u : Fin (d+1) → ℤ) :
    (∑ i, shear x i * lifted u i) = ∑ i, x i * u i := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc (fun i => x i*u i)]
  simp only [shear, lifted, Fin.snoc_castSucc, Fin.snoc_last, mul_add, Finset.sum_add_distrib,
    ← Finset.sum_mul]
  ring

theorem lifted_kernel {d} (P : Steps d) (y : Fin (d+1) → ℤ) :
    (∑ i, y i * lifted P.normal i) = 0 ↔ ∃ z, shear (P.rows z) = y := by
  rw [← shear_unshear y, shear_pairing, P.kernel]
  constructor
  · rintro ⟨z, hz⟩; exact ⟨z, congrArg shear hz⟩
  · rintro ⟨z, hz⟩; exact ⟨z, by simpa using congrArg unshear hz⟩

section Digits

variable {I : Type*} [Fintype I]

/-- Reflect signs coordinatewise (even at a hypothetical zero coordinate). -/
theorem separate_digits {Q : ℕ} {g : I → ℤ}
    (hk : ∀ e : I → ℤ, (∀ i, |e i| < (Q : ℤ)) → (∑ i, e i * g i) = 0 → ∀ i, e i = 0)
    {u v : I → ℕ} (hu : ∀ i, u i < Q) (hv : ∀ i, v i < Q)
    (heq : (∑ i, u i * (g i).natAbs) = ∑ i, v i * (g i).natAbs) : u = v := by
  let c (i : I) : ℤ := if g i < 0 then (v i : ℤ) - u i else (u i : ℤ) - v i
  have hc (i) : |c i| < (Q : ℤ) := by
    have h₁ := hu i; have h₂ := hv i
    rw [abs_lt]; dsimp [c]; split <;> omega
  have hm (i) : c i * g i = ((u i : ℤ) - v i) * ↑(g i).natAbs := by
    dsimp [c]; rw [Int.natCast_natAbs]; split <;> rename_i h
    · rw [abs_of_neg h]; ring
    · rw [abs_of_nonneg (le_of_not_gt h)]
  have hz : (∑ i, c i * g i) = 0 := calc
    _ = ∑ i, ((u i : ℤ) - v i) * ↑(g i).natAbs := Finset.sum_congr rfl (fun i _ => hm i)
    _ = (∑ i, (u i : ℤ) * ↑(g i).natAbs) - ∑ i, (v i : ℤ) * ↑(g i).natAbs := by
      simp only [sub_mul, Finset.sum_sub_distrib]
    _ = 0 := sub_eq_zero.mpr (by exact_mod_cast heq)
  funext i; have h := hk c hc hz i; dsimp [c] at h; split at h <;> omega

variable [DecidableEq I] {r : ℕ}

def places (s : Finset (I × Fin r)) (i : I) : Finset ℕ :=
  (univ.filter (fun j : Fin r => (i,j) ∈ s)).map Fin.valEmbedding

def digit (s : Finset (I × Fin r)) (i : I) : ℕ := ∑ k ∈ places s i, 2^k

omit [Fintype I] in
theorem digit_lt (s : Finset (I × Fin r)) (i : I) : digit s i < 2^r := by
  apply Nat.geomSum_lt (by decide : 2 ≤ 2)
  intro k hk; obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hk; exact j.isLt

theorem sum_digits (w : I → ℕ) (s : Finset (I × Fin r)) :
    (∑ p ∈ s, 2^p.2.val * w p.1) = ∑ i, digit s i * w i := by
  calc _ = ∑ p : I × Fin r, if p ∈ s then 2^p.2.val * w p.1 else 0 := by
             simp [Finset.sum_ite_mem]
       _ = ∑ i, ∑ j : Fin r, if (i,j) ∈ s then 2^j.val * w i else 0 :=
             Fintype.sum_prod_type _
       _ = _ := by simp [digit, places, Finset.sum_map, Finset.sum_mul, Finset.sum_filter]

omit [Fintype I] in
theorem digit_injective : Function.Injective (digit (I := I) (r := r)) := by
  intro s t h
  ext ⟨i,j⟩
  have h₁ : places s i = places t i := Finset.geomSum_injective (by decide : 2 ≤ 2) (congrFun h i)
  have h₂ := Finset.map_inj.mp h₁
  simpa using Finset.ext_iff.mp h₂ j

/-- Actual injection of subset sums of the *indexed*, expanded binary generators. -/
theorem binary_split {g : I → ℤ}
    (hk : ∀ e : I → ℤ, (∀ i, |e i| < ((2:ℕ)^r:ℕ)) → (∑ i, e i * g i) = 0 → ∀ i, e i = 0) :
    Function.Injective (fun s : Finset (I × Fin r) => ∑ p ∈ s, 2^p.2.val * (g p.1).natAbs) := by
  intro s t heq
  dsimp only at heq
  rw [sum_digits (fun i => (g i).natAbs) s, sum_digits (fun i => (g i).natAbs) t] at heq
  exact digit_injective (separate_digits hk (digit_lt s) (digit_lt t) heq)

end Digits

/-- Move from indexed subset-sum injection to precisely the finite-set predicate. -/
theorem package {I : Type*} [Fintype I] (w : I → ℕ) (N : ℕ) (hN : ∀ i, w i ≤ N)
    (hi : Function.Injective (fun s : Finset I => ∑ i ∈ s, w i)) :
    ∃ A : Finset ℕ, A.card = Fintype.card I ∧ A ⊆ Finset.Icc 1 N ∧
      (fun (p : A.powerset) => p.val.sum id).Injective := by
  classical
  have hw : Function.Injective w := by
    intro i j h; have h' : ({i}:Finset I) = {j} := hi (by simpa using h); simpa using h'
  have hp (i) : 1 ≤ w i := by
    by_contra! h; have hz : w i = 0 := by omega
    have h' : ({i}:Finset I) = ∅ := hi (by simpa using hz); simp at h'
  let f : I ↪ ℕ := ⟨w, hw⟩
  refine ⟨univ.map f, by simp, ?_, ?_⟩
  · intro j hj; obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hj
    exact Finset.mem_Icc.mpr ⟨hp i, hN i⟩
  · rintro ⟨S,hS⟩ ⟨T,hT⟩ heq
    apply Subtype.ext
    obtain ⟨U, _, rfl⟩ := Finset.subset_map_iff.mp (Finset.mem_powerset.mp hS)
    obtain ⟨V, _, rfl⟩ := Finset.subset_map_iff.mp (Finset.mem_powerset.mp hT)
    apply congrArg (Finset.map f); apply hi
    simpa [Finset.sum_map, f] using heq

namespace Steps

/-- Interpret exactly the prefix entries as an ordinary lower triangular square matrix. -/
def lower : {n : ℕ} → Steps n → (Fin n → ℤ) → Fin n → ℤ
  | _, .nil, _ => 0
  | n+1, .snoc P b, z => Fin.snoc
      (fun i => lower P (fun j => z j.castSucc) i + z (Fin.last n) * b i.castSucc)
      (z (Fin.last n) * b (Fin.last n))

def dilate (t : ℤ) : {n : ℕ} → Steps n → Steps n
  | _, .nil => .nil
  | _, .snoc P b => .snoc (dilate t P) (fun i => t*b i)

def Good (h : ℤ) : {n : ℕ} → Steps n → Prop
  | _, .nil => True
  | n+1, .snoc P b => Good h P ∧ 1 ≤ b (Fin.last n) ∧ ∀ i, |b i| ≤ h

def vol : {n : ℕ} → Steps n → ℤ
  | _, .nil => 1
  | n+1, .snoc P b => vol P * b (Fin.last n)

def budget (h : ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => (1+h)*budget h n+1

theorem budget_nonneg {h : ℤ} (hh : 1 ≤ h) (n : ℕ) : 0 ≤ budget h n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [budget]; positivity

theorem lower_inv {n} (P : Steps n) {h : ℤ} (_hh : 1 ≤ h) (hg : P.Good h)
    (z : Fin n → ℤ) (M : ℤ) (hm : ∀ i, |P.lower z i| ≤ M) :
    ∑ i, |z i| ≤ budget h n*M := by
  induction P generalizing M with
  | nil => simp [budget]
  | @snoc n P b ih =>
    obtain ⟨hp, hd, hb⟩ := hg
    let k := z (Fin.last n)
    have hk : |k| ≤ M := calc
      |k| ≤ |k| * |b (Fin.last n)| := by rw [abs_of_nonneg (by omega : 0 ≤ b (Fin.last n))]; nlinarith [abs_nonneg k, mul_nonneg (abs_nonneg k) (by omega : 0 ≤ b (Fin.last n)-1)]
      _ ≤ M := by simpa [lower, abs_mul, k] using hm (Fin.last n)
    have hz (i : Fin n) : |P.lower (fun j => z j.castSucc) i| ≤ (1+h)*M := by
      let a := P.lower (fun j => z j.castSucc) i
      have h₁ : |a + k * b i.castSucc| ≤ M := by simpa [a, k, lower] using hm i.castSucc
      have h₂ : |a| ≤ |a+k*b i.castSucc| + |k*b i.castSucc| := by
        simpa using abs_add_le (a+k*b i.castSucc) (-(k*b i.castSucc))
      have h₃ : |k*b i.castSucc| ≤ M*h := by
        rw [abs_mul]; exact mul_le_mul hk (hb _) (abs_nonneg _) ((abs_nonneg k).trans hk)
      change |a| ≤ _
      nlinarith only [h₁, h₂, h₃]
    have ht := ih hp (fun j => z j.castSucc) ((1+h)*M) hz
    rw [Fin.sum_univ_castSucc, budget]
    change _ + |k| ≤ _
    nlinarith only [ht,hk]

/-- Coordinate-wise equality `raw = t*(zH,0)+(0,z)`. -/
theorem raw_formula {n} (P : Steps n) (z : Fin n → ℤ) (t : ℤ) (i : Fin (n+1)) :
    (P.dilate t).rows z i = t * (Fin.snoc (P.lower z) 0 : Fin (n+1) → ℤ) i + (Fin.cons 0 z : Fin (n+1) → ℤ) i := by
  induction P with
  | nil => fin_cases i; simp [dilate, rows, lower, Fin.snoc_zero]
  | @snoc n P b ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [dilate, rows]
    · simp only [dilate, rows, Fin.snoc_castSucc]
      rw [ih]
      have hs : (Fin.cons 0 (fun k => z k.castSucc) : Fin (n+1) → ℤ) j = (Fin.cons 0 z : Fin (n+2) → ℤ) j.castSucc := by
        refine Fin.cases ?_ (fun k => ?_) j <;> simp
      rw [hs]
      refine Fin.lastCases ?_ (fun l => ?_) j <;> simp [lower] <;> ring

theorem rows_zero {n} (P : Steps n) : P.rows 0 = 0 := by
  induction P with
  | nil => rfl
  | @snoc n P b ih =>
    funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [rows, show (fun _ : Fin n => (0:ℤ)) = 0 from rfl, ih]

end Steps


def graph {d} (v : Fin d → ℤ) : Fin (d+1) → ℤ := shear (Fin.snoc v 0)

@[simp] theorem shear_zero (d : ℕ) : shear (0 : Fin (d+1) → ℤ) = 0 := by
  funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [shear]

theorem shear_linear {d} (x e : Fin (d+1) → ℤ) (t : ℤ) :
    shear (fun j => t*x j + e j) = fun j => t*shear x j + shear e j := by
  funext j; refine Fin.lastCases ?_ (fun j => ?_) j <;>
    simp [shear, Finset.sum_add_distrib, ← Finset.mul_sum]; ring

theorem shear_le_l1 {d} (v : Fin (d+1) → ℤ) (i : Fin (d+1)) : |shear v i| ≤ ∑ j, |v j| := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [shear, Fin.snoc_last]
    rw [Fin.sum_univ_castSucc (fun j => |v j|)]
    have h₁ := abs_sub (v (Fin.last d)) (∑ j : Fin d, v j.castSucc)
    have h₂ := Finset.abs_sum_le_sum_abs (fun j : Fin d => v j.castSucc) univ
    linarith
  · simp only [shear, Fin.snoc_castSucc]
    exact Finset.single_le_sum (fun j _ => abs_nonneg (v j)) (mem_univ j.castSucc)

namespace Steps

def Clear {d} (P : Steps d) : Prop :=
  ∀ z : Fin d → ℤ, z ≠ 0 → ∃ i, 2 ≤ |graph (P.lower z) i|

def normalAt {d} (P : Steps d) (h x : ℤ) : Fin (d+1) → ℤ :=
  lifted (P.dilate (x+budget h d)).normal

/-- Short vectors in the *entire* new integer kernel are excluded. -/
theorem normalAt_clear {d} (P : Steps d) {h x : ℤ} (hh : 1 ≤ h) (hx : 0 < x)
    (hg : P.Good h) (hc : P.Clear) (y : Fin (d+1) → ℤ) (hs : ∀ j, |y j| < 2*x)
    (hy : (∑ j, y j * P.normalAt h x j) = 0) : ∀ j, y j = 0 := by
  let t := x+budget h d
  change (∑ j, y j * lifted (P.dilate t).normal j) = 0 at hy
  obtain ⟨z,hz⟩ := (lifted_kernel (P.dilate t) y).mp hy
  by_cases hzero : z = 0
  · subst z; rw [rows_zero, shear_zero] at hz; subst y; simp
  exfalso
  let W := graph (P.lower z)
  let E := shear (Fin.cons 0 z)
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image (univ : Finset (Fin (d+1))) (fun j => |W j|) univ_nonempty
  obtain ⟨j, hj⟩ := hc z hzero
  have hm : 2 ≤ |W i| := hj.trans (hi j (mem_univ _))
  have hm' (l : Fin d) : |P.lower z l| ≤ |W i| := by
    exact (show |W l.castSucc| = _ by simp [W,graph,shear]).symm.trans_le (hi _ (mem_univ _))
  have hinv := P.lower_inv hh hg z _ hm'
  have he : |E i| ≤ budget h d * |W i| := by
    refine le_trans ?_ hinv
    simpa [E,Fin.sum_univ_succ (fun j => |(Fin.cons 0 z : Fin (d+1) → ℤ) j|)] using
      shear_le_l1 (Fin.cons 0 z) i
  have hr : y i = t*W i+E i := by
    rw [← hz, funext (P.raw_formula z t), shear_linear]; rfl
  have ht : 0 ≤ t := by dsimp [t]; linarith [budget_nonneg hh d]
  have ht' : t * |W i| ≤ |y i| + |E i| := calc
    t * |W i| = |t*W i| := by rw [abs_mul, abs_of_nonneg ht]
    _ = |y i-E i| := by rw [hr]; simp
    _ ≤ _ := abs_sub _ _
  dsimp only [t] at ht'
  nlinarith only [ht', he, hs i, mul_nonneg hx.le (sub_nonneg.mpr hm)]

end Steps


def load {d} (h : ℤ) (u : Fin (d+1) → ℤ) : ℤ := |u (Fin.last d)| + h * ∑ j : Fin d, |u j.castSucc|

theorem load_nonneg {d} {h : ℤ} (hh : 1 ≤ h) (u : Fin (d+1) → ℤ) : 0 ≤ load h u := by
  unfold load; positivity

theorem l1_le_load {d} {h : ℤ} (hh : 1 ≤ h) (u : Fin (d+1) → ℤ) : ∑ j, |u j| ≤ load h u := by
  rw [Fin.sum_univ_castSucc, load]
  nlinarith only [mul_nonneg (by omega : 0 ≤ h-1) (Finset.sum_nonneg (s := univ) (fun (i : Fin d) _ => abs_nonneg (u i.castSucc)))]

theorem lifted_le_load {d} {h : ℤ} (hh : 1 ≤ h) (u : Fin (d+1) → ℤ) (j : Fin (d+1)) :
    |lifted u j| ≤ load h u := by
  refine Fin.lastCases ?_ (fun k => ?_) j
  · simp only [lifted, Fin.snoc_last, load]; have : 0 ≤ h * ∑ i : Fin d, |u i.castSucc| := by positivity
    linarith
  · simp only [lifted, Fin.snoc_castSucc]
    apply (abs_add_le _ _).trans
    apply le_trans _ (l1_le_load hh u)
    rw [Fin.sum_univ_castSucc]
    exact add_le_add_left (Finset.single_le_sum (fun i _ => abs_nonneg (u i.castSucc)) (mem_univ k)) _

namespace Steps

theorem vol_pos {n} (P : Steps n) {h} (hg : P.Good h) : 0 < P.vol := by
  induction P with
  | nil => exact zero_lt_one
  | @snoc n P b ih => exact mul_pos (ih hg.1) (by have := hg.2.1; omega)

theorem sum_prefix_le {n} {h : ℤ} (hh : 1 ≤ h) (b u : Fin (n+1) → ℤ)
    (hd : 1 ≤ b (Fin.last n)) (hb : ∀ j, |b j| ≤ h) :
    |∑ j, b j*u j| ≤ b (Fin.last n) * load h u := by
  apply (Finset.abs_sum_le_sum_abs _ univ).trans
  rw [Fin.sum_univ_castSucc, load, abs_mul, abs_of_nonneg (by omega : 0 ≤ b (Fin.last n))]
  have hs : ∑ j : Fin n, |b j.castSucc*u j.castSucc| ≤ h * ∑ j : Fin n, |u j.castSucc| := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum (fun j _ => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hb _) (abs_nonneg _))
  have hnn : 0 ≤ h * ∑ j : Fin n, |u j.castSucc| := by positivity
  nlinarith only [hs, mul_nonneg (by omega : 0 ≤ b (Fin.last n) - 1) hnn]

/-- The mixed recurrence has size at most `vol * (t+h)^d` already at a finite `t`. -/
theorem normal_load {d} (P : Steps d) {h t : ℤ} (hh : 1 ≤ h) (ht : 0 ≤ t) (hg : P.Good h) :
    load h (P.dilate t).normal ≤ P.vol * (t+h)^d := by
  induction P with
  | nil => simp [load, normal, vol, dilate]
  | @snoc n P b ih =>
    obtain ⟨hp, hd, hb⟩ := hg
    let u := (P.dilate t).normal
    let g := b (Fin.last n)
    have hg' : 1 ≤ g := hd
    have h₁ := mul_le_mul_of_nonneg_left (sum_prefix_le hh b u hd hb) ht
    have h₂ := mul_le_mul_of_nonneg_left (l1_le_load hh u) (by omega : 0 ≤ h)
    have h₃ := mul_nonneg (mul_nonneg (by omega : 0 ≤ h) (by omega : 0 ≤ g-1)) (load_nonneg hh u)
    have h₄ := ih hp
    change load h u ≤ P.vol*(t+h)^n at h₄
    have hl : load h ((P.snoc b).dilate t).normal = t * |∑ j, b j * u j| + h * ∑ j, |u j| := by
      simp [load, dilate, normal, u, mul_assoc, ← Finset.mul_sum, abs_mul, abs_of_nonneg ht]
    rw [hl, vol]
    calc _ ≤ ((t+h)*g) * load h u := by dsimp only [g] at *; nlinarith only [h₁, h₂, h₃]
         _ ≤ ((t+h)*g) * (P.vol*(t+h)^n) := mul_le_mul_of_nonneg_left h₄ (by positivity)
         _ = _ := by rw [pow_succ]; dsimp [g]; ring

theorem normalAt_le {d} (P : Steps d) {h x : ℤ} (hh : 1 ≤ h) (hx : 0 ≤ x) (hg : P.Good h) (j) :
    |P.normalAt h x j| ≤ P.vol * (x+budget h d+h)^d :=
  (lifted_le_load hh _ j).trans (P.normal_load hh (add_nonneg hx (budget_nonneg hh d)) hg)

end Steps

namespace Steps

/-- Conditional, all-integer lift and exact packaging. `N` is a convenient upper bound,
not necessarily the largest member of `A`. There are no determinant, normed-space,
normal-form or limit hypotheses. To apply it, supply a triangular block product
with `Good` (entry and diagonal bounds), `Clear` and small `vol / 2^d`. -/
theorem integer_lift {d : ℕ} (P : Steps d) (h : ℕ) (hh : 1 ≤ h) (hg : P.Good h) (hc : P.Clear) :
    ∃ (r N : ℕ) (A : Finset ℕ), 0 < r ∧ 0 < N ∧ A.card = (d+1)*r ∧ A ⊆ Icc 1 N ∧
      (fun (p : A.powerset) => p.val.sum id).Injective ∧ N*2^d = P.vol.toNat * 2^A.card := by
  have hh' : 1 ≤ (h : ℤ) := by exact_mod_cast hh
  let K := budget (h : ℤ) d
  have hK : 0 ≤ K := budget_nonneg hh' _
  let L := K.toNat + h
  let s := 3^d * L
  let x := 2^s
  let J := P.vol.toNat
  have hJ : (J:ℤ) = P.vol := Int.toNat_of_nonneg (P.vol_pos hg).le
  have hJp : 0 < J := by have := P.vol_pos hg; omega
  have hx : 0 < x := by dsimp [x]; positivity
  have hx' : 0 < (x : ℤ) := by exact_mod_cast hx
  have hs : 3^d * L ≤ x := Nat.lt_two_pow_self.le
  have hL : L ≤ x := by
    apply le_trans _ hs
    have := Nat.mul_le_mul_right L (Nat.succ_le_of_lt (pow_pos (by decide : 0 < (3:ℕ)) d))
    simpa using this
  have hsl := finite_slack hx hL hs
  have hL' : ((x+L : ℕ):ℤ) = (x:ℤ)+budget (h:ℤ) d+h := by
    simp [L, Int.toNat_of_nonneg hK, K, add_assoc]
  let a := P.normalAt h x
  have ha (j) : (a j).natAbs ≤ 2*J*x^d := by
    apply (Nat.cast_le (α := ℤ)).mp
    rw [Int.natCast_natAbs, Nat.cast_mul, Nat.cast_mul, hJ, Nat.cast_pow, Nat.cast_ofNat]
    have h₁ := P.normalAt_le hh' hx'.le hg j
    rw [← hL'] at h₁
    have h₂ : ((x+L : ℕ):ℤ)^d ≤ 2*(x:ℤ)^d := by exact_mod_cast hsl
    change |P.normalAt h x j| ≤ _
    nlinarith only [h₁, mul_le_mul_of_nonneg_left h₂ (P.vol_pos hg).le]
  let w (p : Fin (d+1) × Fin (s+1)) := 2^p.2.val * (a p.1).natAbs
  let N := x * (2*J*x^d)
  have hw (p) : w p ≤ N := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by have := p.2.isLt; omega : p.2.val ≤ s)) (ha _)
  have hQ : (((2:ℕ)^(s+1):ℕ):ℤ) = 2*(x:ℤ) := by simp [x, pow_succ, mul_comm]
  have hi : Function.Injective (fun u : Finset (Fin (d+1) × Fin (s+1)) => ∑ p ∈ u, w p) := by
    apply binary_split (g := a)
    intro e he heq
    rw [hQ] at he
    exact P.normalAt_clear hh' hx' hg hc e he heq
  obtain ⟨A, hcard, hsubset, hinj⟩ := package w N hw hi
  have hcA : A.card = (d+1)*(s+1) := by simpa using hcard
  refine ⟨s+1, N, A, Nat.succ_pos _, by dsimp [N]; positivity, hcA, hsubset, hinj, ?_⟩
  have hpow : (2:ℕ)^((d+1)*(s+1)) = (2*x)^(d+1) := by
    rw [Nat.mul_comm (d+1) (s+1), pow_mul]; congr 1; simp [x, pow_succ, mul_comm]
  rw [hcA, hpow, mul_pow, pow_succ 2, pow_succ x]
  dsimp [N,J]; ring

end Steps

namespace Steps

/-- Adapter to Mathlib matrices: successive leading principal submatrices. -/
def fromMatrix : {d : ℕ} → Matrix (Fin d) (Fin d) ℤ → Steps d
  | 0, _ => .nil
  | d+1, M => .snoc (fromMatrix (M.submatrix Fin.castSucc Fin.castSucc)) (M (Fin.last d))

theorem fromMatrix_good {d} (M : Matrix (Fin d) (Fin d) ℤ) {h : ℤ}
    (hd : ∀ i, 1 ≤ M i i) (hb : ∀ i j, |M i j| ≤ h) : (fromMatrix M).Good h := by
  induction d with
  | zero => trivial
  | succ d ih => exact ⟨ih _ (fun i => hd i.castSucc) (fun i j => hb i.castSucc j.castSucc), hd _, hb _⟩

theorem fromMatrix_vol {d} (M : Matrix (Fin d) (Fin d) ℤ) : (fromMatrix M).vol = ∏ i, M i i := by
  induction d with
  | zero => simp [fromMatrix, vol]
  | succ d ih => rw [fromMatrix, vol, ih, Fin.prod_univ_castSucc (fun i => M i i)]; rfl

theorem fromMatrix_lower {d} (M : Matrix (Fin d) (Fin d) ℤ) (ht : M.IsLowerTriangular) (z : Fin d → ℤ) :
    (fromMatrix M).lower z = Matrix.vecMul z M := by
  induction d with
  | zero => exact Subsingleton.elim _ _
  | succ d ih =>
    have hsub : (M.submatrix Fin.castSucc Fin.castSucc).IsLowerTriangular :=
      fun i j h => ht (i := i.castSucc) (j := j.castSucc) h
    funext i; refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [fromMatrix, lower, Fin.snoc_last, Matrix.vecMul, dotProduct]
      have hz (k : Fin d) : M k.castSucc (Fin.last d) = 0 := ht (Fin.castSucc_lt_last k)
      rw [Fin.sum_univ_castSucc]; simp [hz]
    · simp only [fromMatrix, lower, Fin.snoc_castSucc, ih _ hsub]
      change (∑ l : Fin d, z l.castSucc * M l.castSucc j.castSucc) + _ = ∑ l, z l*M l j.castSucc
      exact (Fin.sum_univ_castSucc (fun l => z l * M l j.castSucc)).symm

end Steps

/-- A triangular graph of minimum at least two yields actual sum-distinct sets. -/
theorem matrix_lift {d : ℕ} (M : Matrix (Fin d) (Fin d) ℤ) (ht : M.IsLowerTriangular)
    (hd : ∀ i, 1 ≤ M i i) (h : ℕ) (hh : 1 ≤ h) (hb : ∀ i j, |M i j| ≤ h)
    (hc : ∀ z : Fin d → ℤ, z ≠ 0 → ∃ i, 2 ≤ |graph (Matrix.vecMul z M) i|) :
    ∃ (r N : ℕ) (A : Finset ℕ), 0 < r ∧ 0 < N ∧ A.card = (d+1)*r ∧ A ⊆ Icc 1 N ∧
      (fun (p : A.powerset) => p.val.sum id).Injective ∧ N*2^d = M.det.toNat * 2^A.card := by
  have hclear : (Steps.fromMatrix M).Clear := by
    intro z hz; rw [Steps.fromMatrix_lower M ht z]; exact hc z hz
  simpa only [Steps.fromMatrix_vol, Matrix.det_of_isLowerTriangular M ht] using
    (Steps.fromMatrix M).integer_lift h hh (Steps.fromMatrix_good M hd hb) hclear

end ClearanceAudit
