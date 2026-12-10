import Submission.BridgeDigits

/-! # Compressing symmetric pairs by small-digit lifts

A bounded integer lattice section transfers symmetric pairs on a prime field to
symmetric pairs in a box of digits, compatibly with a finite set of small
multiplication operators. The latter can be counted using a second finite
field and a coloring of its vector space.
-/

namespace Erdos66.Bridge

open Finset

noncomputable section

abbrev Word (r : ℕ) := Fin r → ℤ

/-- Polynomial evaluation with coefficients in a lattice, with the coordinate
index placed last. -/
def evalWord {r m : ℕ} (B : ℤ) (d : Fin m → Word r) : Word r :=
  fun j => evalDigits B (fun t => d t j)

@[simp] lemma evalWord_sub {r m : ℕ} (B : ℤ) (d w : Fin m → Word r) :
    evalWord B (d - w) = evalWord B d - evalWord B w := by
  funext j
  exact evalDigits_sub B _ _

lemma evalWord_as_sum {r m : ℕ} (B : ℤ) (d : Fin m → Word r) :
    evalWord B d = ∑ t : Fin m, B ^ (t:ℕ) • d t := by
  ext j
  simp [evalWord, evalDigits, Finset.sum_apply]

lemma map_evalWord {r m : ℕ} (U : Word r →+ Word r) (B : ℤ) (d : Fin m → Word r) :
    U (evalWord B d) = evalWord B (fun i => U (d i)) := by
  simp only [evalWord_as_sum, map_sum, map_zsmul]

lemma independent_word_digits {r m : ℕ} {B : ℤ} (hB : 0 < B) (f : Fin m → Word r)
    (hf : ∀ i j, |f i j| < B) (he : evalWord B f = 0) : ∀ i, f i = 0 := by
  intro i
  funext j
  exact evalDigits_eq_zero hB (fun k => hf k j) (congrFun he j) i

/-- Digit ranges and bounded lattice section. -/
structure DigitData (P : Type*) [Field P] (r m : ℕ) where
  B : ℤ
  S : ℤ
  A : ℤ
  R : ℤ
  rho : ℤ
  K : ℕ
  hB : 2 ≤ B
  hS : 0 < S
  hA : 0 ≤ A
  hbin : B ≤ K * S
  hcarry : 2 * A * S < B
  hlarge : 2 * A * (S * (B^m-1) / (B-1)) ≤ rho
  pi : Word r →+ P
  Y : P → Word r
  hsec : ∀ x, pi (Y x) = x
  hker : ∀ z : Word r, pi z = 0 → (∀ k, |z k| ≤ rho) → z = 0
  hrep : ∀ x k, |Y x k| ≤ R
  hrange : 2*R < B^m
  hmid : ∀ x y : P, ∀ z : Word r, Y x + Y y = z + z → Y (pi z) = z

namespace DigitData

variable {P : Type*} [Field P] {r m : ℕ} (D : DigitData P r m)

private theorem exdigits (x : P) (j : Fin r) :
    ∃ v : Fin m → ℤ, (∀ i, 0 ≤ v i ∧ v i < D.B) ∧ evalDigits D.B v = D.Y x j + D.R := by
  have h := abs_le.mp (D.hrep x j)
  exact exists_evalDigits D.hB (by omega) (by linarith [D.hrange])

def digits (x : P) : Fin m → Word r := fun i j => (D.exdigits x j).choose i

@[simp] lemma digit_range (x : P) (t : Fin m) (j : Fin r) :
    0 ≤ D.digits x t j ∧ D.digits x t j < D.B := (D.exdigits x j).choose_spec.1 t

lemma eval_digits (x : P) (j : Fin r) :
    evalDigits D.B (fun i => D.digits x i j) = D.Y x j + D.R :=
  (D.exdigits x j).choose_spec.2

lemma eval_sub_digits (x y : P) :
    evalWord D.B (D.digits x - D.digits y) = D.Y x - D.Y y := by
  rw [evalWord_sub]
  funext j
  change evalDigits _ _ - evalDigits _ _ = _
  rw [D.eval_digits, D.eval_digits]
  simp

def bin (x : P) (t : Fin m) (j : Fin r) : Fin D.K := by
  let v := D.digits x t j / D.S
  have h0 : 0 ≤ v := Int.ediv_nonneg (D.digit_range x t j).1 D.hS.le
  have h1 : v < (D.K : ℤ) := (Int.ediv_lt_iff_lt_mul D.hS).2
    ((D.digit_range x t j).2.trans_le D.hbin)
  exact ⟨v.toNat, by omega⟩

lemma bin_close {a b : P} {t : Fin m} {j : Fin r} (h : D.bin a t j = D.bin b t j) :
    |D.digits a t j - D.digits b t j| ≤ D.S := by
  have ha := (D.digit_range a t j).1
  have hb := (D.digit_range b t j).1
  have h' := congrArg Fin.val h
  dsimp only [bin] at h'
  have hpos := D.hS
  have h0 := Int.ediv_nonneg ha hpos.le
  have h1 := Int.ediv_nonneg hb hpos.le
  have he : D.digits a t j / D.S = D.digits b t j / D.S := by omega
  have ea := Int.emod_add_mul_ediv (D.digits a t j) D.S
  have eb := Int.emod_add_mul_ediv (D.digits b t j) D.S
  rw [he] at ea
  have := Int.emod_lt_of_pos (D.digits a t j) hpos
  have := Int.emod_lt_of_pos (D.digits b t j) hpos
  have := Int.emod_nonneg (D.digits a t j) hpos.ne'
  have := Int.emod_nonneg (D.digits b t j) hpos.ne'
  rw [abs_le]
  omega

abbrev Palette (Q : Type*) := (Fin r → Bool) × (Fin m → Fin r → Fin D.K × Bool) × Q

lemma card_palette (Q : Type*) [Fintype Q] :
    Fintype.card (D.Palette Q) = 2^r * ((D.K*2)^(r*m) * Fintype.card Q) := by
  simp only [Palette, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
    pow_mul]

def color {Q : Type*} [Field Q] (π : Word r →+ Q) (h : (Fin m → Q) → Q) (x : P) :
    D.Palette Q :=
  (fun j => decide (Even (D.Y x j)),
   fun t j => (D.bin x t j, decide (Even (D.digits x t j))),
   h (fun t => π (D.digits x t)))

private lemma even_add_of_decide {z w : ℤ} (h : decide (Even z) = decide (Even w)) : Even (z+w) := by
  have he : Even z ↔ Even w := by simpa using h
  rw [Int.even_iff, Int.even_iff] at he
  rw [Int.even_iff]
  omega

private lemma bin_close_of_color {Q : Type*} [Field Q] {π : Word r →+ Q}
    {h : (Fin m → Q) → Q} {a b : P} (hab : D.color π h a = D.color π h b)
    (t : Fin m) (j : Fin r) : |D.digits a t j - D.digits b t j| ≤ D.S := by
  exact D.bin_close (congrArg (fun c : D.Palette Q => (c.2.1 t j).1) hab)

lemma collision_mid {Q : Type*} [Field Q] (h2p : (2 : P) ≠ 0) {π : Word r →+ Q}
    {h : (Fin m → Q) → Q} {a b c : P} (hab : D.color π h a = D.color π h b)
    (hcen : a+b=c+c) (t : Fin m) : D.digits a t + D.digits b t = D.digits c t + D.digits c t := by
  let Z : Word r := fun j => (D.Y a j + D.Y b j) / 2
  have hl : D.Y a + D.Y b = Z + Z := by
    funext j
    have he := even_add_of_decide (congrArg (fun q : D.Palette Q => q.1 j) hab)
    change Even (D.Y a j + D.Y b j) at he
    have hz := Int.mul_ediv_cancel' he.two_dvd
    change D.Y a j + D.Y b j = _ + _
    dsimp only [Z]
    omega
  have hp : D.pi Z = c := by
    have he := congrArg D.pi hl
    rw [map_add, map_add, D.hsec, D.hsec, hcen, ← two_mul, ← two_mul] at he
    exact mul_left_cancel₀ h2p he.symm
  have hmid := D.hmid a b Z hl
  rw [hp] at hmid
  rw [← hmid] at hl
  funext j
  have ej := congrFun hl j
  have ev : ∀ i, Even (D.digits a i j + D.digits b i j) := fun i =>
    even_add_of_decide (congrArg (fun q : D.Palette Q => (q.2.1 i j).2) hab)
  have es := evalDigits_midpoint (fun i => D.digit_range a i j) (fun i => D.digit_range b i j)
    (fun i => D.digit_range c i j) ev (by
      rw [D.eval_digits, D.eval_digits, D.eval_digits]
      change D.Y a j + D.Y b j = D.Y c j + D.Y c j at ej
      linarith) t
  simpa only [Pi.add_apply, two_mul] using es

/-- A sup-norm bound on a fixed operator (all operators in one curvature family
will share one bound, independent of the magnitude of the prime). -/
def SmallOp (U : Word r →+ Word r) : Prop :=
  ∀ (L : ℤ) (v : Word r), (∀ j, |v j| ≤ L) → ∀ j, |U v j| ≤ D.A * L

private lemma collision_lift_bound {Q : Type*} [Field Q] {π : Word r →+ Q}
    {h : (Fin m → Q) → Q} {a b : P} (hab : D.color π h a = D.color π h b) (j : Fin r) :
    |(D.Y a - D.Y b) j| ≤ D.S * (D.B^m - 1) / (D.B - 1) := by
  rw [← D.eval_sub_digits]
  exact abs_evalDigits_le D.hB (fun t => D.bin_close_of_color hab t j)

/-- Two bounded operators comparing differences of monochromatic pairs give
an exact equality on every digit if their results agree modulo the large prime. -/
lemma collision_relation {Q : Type*} [Field Q] {π : Word r →+ Q}
    {h : (Fin m → Q) → Q} {a b c d : P} (U V : Word r →+ Word r)
    (hU : D.SmallOp U) (hV : D.SmallOp V)
    (hab : D.color π h a = D.color π h b) (hcd : D.color π h c = D.color π h d)
    (hspan : D.pi (U (D.Y a - D.Y b)) = D.pi (V (D.Y c - D.Y d))) (t : Fin m) :
    U (D.digits a t - D.digits b t) = V (D.digits c t - D.digits d t) := by
  let y := U (D.Y a - D.Y b) - V (D.Y c - D.Y d)
  have hy : y = 0 := by
    apply D.hker
    · exact (map_sub D.pi ..).trans (sub_eq_zero.mpr hspan)
    intro j
    calc
      |y j| ≤ |U (D.Y a-D.Y b) j| + |V (D.Y c-D.Y d) j| := abs_sub ..
      _ ≤ _ := (add_le_add (hU _ _ (D.collision_lift_bound hab) j)
                            (hV _ _ (D.collision_lift_bound hcd) j)).trans (by linarith [D.hlarge])
  let w : Fin m → Word r := fun i => U (D.digits a i - D.digits b i) - V (D.digits c i - D.digits d i)
  have hw (i j) : |w i j| < D.B := by
    calc
      |w i j| ≤ |U (D.digits a i - D.digits b i) j| + |V (D.digits c i - D.digits d i) j| := abs_sub ..
      _ < _ := (add_le_add (hU _ _ (fun k => D.bin_close_of_color hab i k) j)
                            (hV _ _ (fun k => D.bin_close_of_color hcd i k) j)).trans_lt (by linarith [D.hcarry])
  have hwz : evalWord D.B w = 0 := by
    change evalWord D.B ((fun i => U ((D.digits a - D.digits b) i)) -
                         (fun i => V ((D.digits c - D.digits d) i))) = 0
    rw [evalWord_sub, ← map_evalWord, ← map_evalWord, D.eval_sub_digits, D.eval_sub_digits]
    exact hy
  exact sub_eq_zero.mp (independent_word_digits (by linarith [D.hB]) w hw hwz t)


lemma digits_injective : Function.Injective D.digits := by
  intro x y h
  have hy : D.Y x = D.Y y := by
    funext j
    have h' := congrArg (fun f : Fin m → Word r => evalDigits D.B (fun i => f i j)) h
    rw [D.eval_digits, D.eval_digits] at h'
    omega
  exact (D.hsec x).symm.trans ((congrArg D.pi hy).trans (D.hsec y))

open scoped Classical in
/-- The prime bridge: every family of different nonzero multipliers with the
specified two reductions inherits the symmetric-collision estimate. -/
theorem card_collisions {Q : Type*} [Field Q] [Fintype Q]
    (h2p : (2 : P) ≠ 0) (h2q : (2 : Q) ≠ 0) (π : Word r →+ Q)
    (hπ : ∀ z : Word r, π z = 0 → (∀ k, |z k| ≤ D.S) → z = 0)
    {H : (Fin m → Q) → Q} {lim : ℕ}
    (hH : ∀ C E : Fin m → Q, E ≠ 0 →
      (univ.filter (fun t : Q => H (C + t • E) = H (C - t • E))).card ≤ lim)
    {ι : Type*} (s : Finset ι) (β : ι → P) (γ : ι → Q) (U : ι → Word r →+ Word r)
    (hβ : ∀ i ∈ s, β i ≠ 0) (hγ : ∀ i ∈ s, γ i ≠ 0) (hinj : Set.InjOn γ s)
    (hop : ∀ i ∈ s, D.SmallOp (U i))
    (hredP : ∀ i ∈ s, ∀ v, D.pi (U i v) = β i * D.pi v)
    (hredQ : ∀ i ∈ s, ∀ v, π (U i v) = γ i * π v)
    (c e : P) (he : e ≠ 0) :
    (s.filter (fun i => D.color π H (c + β i * e) = D.color π H (c - β i * e))).card ≤ lim := by
  classical
  let a (i : ι) := c + β i * e
  let b (i : ι) := c - β i * e
  let bad := s.filter (fun i => D.color π H (a i) = D.color π H (b i))
  change bad.card ≤ lim
  by_cases hb : bad.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp hb, card_empty]
    exact Nat.zero_le _
  obtain ⟨o, ho⟩ := hb
  have info {i} (hi : i ∈ bad) : i ∈ s ∧ D.color π H (a i) = D.color π H (b i) :=
    mem_filter.mp hi
  let d (x : P) : Fin m → Q := fun t => π (D.digits x t)
  have hg := hγ o (info ho).1
  let C := d c
  let E : Fin m → Q := fun t => (d (a o) t - d (b o) t) / (2 * γ o)
  have hden : 2 * γ o ≠ 0 := mul_ne_zero h2q hg
  have hE : E ≠ 0 := by
    intro hz
    have hd : D.digits (a o) = D.digits (b o) := by
      funext t
      apply sub_eq_zero.mp
      apply hπ
      · rw [map_sub]
        have hzt := congrFun hz t
        change (π _ - π _) / (2*γ o) = 0 at hzt
        exact (div_eq_zero_iff.mp hzt).resolve_right hden
      exact D.bin_close_of_color (info ho).2 t
    have hdiff : a o - b o = 2 * β o * e := by dsimp only [a,b]; ring
    exact (mul_ne_zero (mul_ne_zero h2p (hβ o (info ho).1)) he)
      (hdiff.symm.trans (sub_eq_zero.mpr (D.digits_injective hd)))
  have hm (i) (hi : i ∈ bad) (t) : d (a i) t + d (b i) t = d c t + d c t := by
    have hmid := D.collision_mid h2p (info hi).2
      (c := c) (show a i + b i = c + c by dsimp only [a,b]; ring) t
    simpa only [map_add] using congrArg π hmid
  have hr (i) (hi : i ∈ bad) (t) :
      γ o * (d (a i) t - d (b i) t) = γ i * (d (a o) t - d (b o) t) := by
    have hcmp : D.pi (U o (D.Y (a i) - D.Y (b i))) = D.pi (U i (D.Y (a o) - D.Y (b o))) := by
      rw [hredP _ (info ho).1, hredP _ (info hi).1, map_sub, map_sub]
      simp only [D.hsec, a, b]
      ring
    have hrel := D.collision_relation (U o) (U i) (hop _ (info ho).1) (hop _ (info hi).1)
      (info hi).2 (info ho).2 hcmp t
    simpa only [d, hredQ _ (info ho).1, hredQ _ (info hi).1, map_sub, mul_sub] using congrArg π hrel
  apply LE.le.trans _ (hH C E hE)
  apply card_le_card_of_injOn γ _ (hinj.mono (filter_subset ..))
  intro i hi
  have ha : d (a i) = C + γ i • E := by
    funext t
    change d (a i) t = d c t + γ i * ((d (a o) t - d (b o) t) / (2 * γ o))
    field_simp [hden]
    linear_combination hr i hi t + γ o * hm i hi t
  have hb' : d (b i) = C - γ i • E := by
    funext t
    change d (b i) t = d c t - γ i * ((d (a o) t - d (b o) t) / (2 * γ o))
    field_simp [hden]
    linear_combination γ o * hm i hi t - hr i hi t
  apply mem_filter.mpr
  refine ⟨mem_univ _, ?_⟩
  rw [← ha, ← hb']
  exact congrArg (fun q : D.Palette Q => q.2.2) (info hi).2


end DigitData

end

end Erdos66.Bridge
