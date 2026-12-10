import FormalConjecturesUtil

/-!
# Rational generation by anchored transformations

The maps `β ↦ 1 / (k + 1 - β)`, for natural `k ≥ 1`, generate every rational
in `[0,1)` from zero. The proof uses strong induction on a positive natural
denominator. For `0 < p < q`, put `c = (q + p - 1) / p`; the predecessor
`(c*p-q)/p` has numerator in `[0,p)` and the denominator drops from `q` to `p`.
The zero endpoint is a separate base case, never a division by zero.

Main interfaces:
* `induction_on` / `closure`: an arbitrary property preserved by all steps holds
  for every rational in the interval.
* `exists_word_fraction`: a reduced `p/q` has a finite word whose count updates
  from `(1,1)` give exactly `(q-p,q)`.
* `word` / `word_spec`: a computable such word, with length less than `β.den`.

Words are in application order (left to right). The count update is
`(a,b) ↦ (a+(k-1)*b, a+k*b)`; `countStep_gcd` proves its gcd invariance,
and `countStep_exponent` proves its compatibility with the exponent map.

This module contains only arithmetic; it does not assume a graph construction
or an extremal theorem.
-/

namespace RationalGeneration

/-- The exponent transformation associated to an anchored operation. -/
def step (k : ℕ) (β : ℚ) : ℚ := 1 / ((k : ℚ) + 1 - β)

/-- An admissible step has a strictly positive denominator (in fact, greater than one). -/
theorem one_lt_step_denominator {k : ℕ} (hk : 1 ≤ k) {β : ℚ} (hβ : β < 1) :
    1 < (k : ℚ) + 1 - β := by
  have hk' : (1 : ℚ) ≤ k := by exact_mod_cast hk
  linarith

/-- Every admissible step sends `[0,1)` into `(0,1)`. -/
theorem step_mem_Ioo {k : ℕ} (hk : 1 ≤ k) {β : ℚ} (hβ : β < 1) :
    0 < step k β ∧ step k β < 1 := by
  have hd := one_lt_step_denominator hk hβ
  constructor
  · exact one_div_pos.mpr (by linarith)
  · exact (div_lt_one (by linarith : (0 : ℚ) < k + 1 - β)).mpr hd

/-- Natural division implements `ceil(q/p)` without a rational ceiling. -/
theorem ceilDiv_spec {p q : ℕ} (hp : 0 < p) (hpq : p < q) :
    let c := (q + p - 1) / p
    2 ≤ c ∧ q ≤ c * p ∧ c * p < q + p := by
  dsimp
  have hc : 2 ≤ (q + p - 1) / p :=
    (Nat.le_div_iff_mul_le hp).mpr (by omega)
  have hlo : q + p - 1 < (q + p - 1) / p * p + p := by
    simpa [Nat.mul_add, Nat.mul_comm] using Nat.lt_mul_div_succ (q + p - 1) hp
  have hhi := Nat.div_mul_le_self (q + p - 1) p
  exact ⟨hc, by omega, by omega⟩

/-- The positive-fraction predecessor, with a strictly smaller natural denominator. -/
theorem predecessor_spec {p q : ℕ} (hp : 0 < p) (hpq : p < q) :
    let c := (q + p - 1) / p
    let m := c * p - q
    1 ≤ c - 1 ∧ m < p ∧
      (p : ℚ) / q = step (c - 1) ((m : ℚ) / p) := by
  dsimp
  obtain ⟨hc, hq, hlt⟩ := ceilDiv_spec hp hpq
  let c := (q + p - 1) / p
  change 2 ≤ c at hc
  change q ≤ c * p at hq
  change c * p < q + p at hlt
  change 1 ≤ c - 1 ∧ c * p - q < p ∧ _
  refine ⟨by omega, by omega, ?_⟩
  change (p : ℚ) / q = step (c - 1) (((c * p - q : ℕ) : ℚ) / p)
  have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  have hc' : (1 : ℕ) ≤ c := by omega
  rw [step, Nat.cast_sub hq, Nat.cast_mul, Nat.cast_sub hc', Nat.cast_one]
  have hden : (c : ℚ) - 1 + 1 - ((c : ℚ) * p - q) / p = (q : ℚ) / p := by
    field_simp
    ring
  rw [hden, one_div_div]

/-- Denominator induction for natural fractions; no reducedness assumption is needed. -/
theorem fraction_induction (P : ℚ → Prop) (hzero : P 0)
    (hstep : ∀ (β : ℚ), 0 ≤ β → β < 1 →
      ∀ k : ℕ, 1 ≤ k → P β → P (1 / ((k : ℚ) + 1 - β))) :
    ∀ (q p : ℕ), p < q → P ((p : ℚ) / q) := by
  intro q
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro p hpq
    by_cases hp0 : p = 0
    · simpa [hp0] using hzero
    have hp : 0 < p := Nat.pos_of_ne_zero hp0
    let c := (q + p - 1) / p
    let m := c * p - q
    obtain ⟨hk, hm, heq⟩ := predecessor_spec hp hpq
    change 1 ≤ c - 1 at hk
    change m < p at hm
    change (p : ℚ) / q = step (c - 1) ((m : ℚ) / p) at heq
    rw [heq]
    apply hstep ((m : ℚ) / p)
    · positivity
    · exact (div_lt_one (by exact_mod_cast hp)).mpr (by exact_mod_cast hm)
    · exact hk
    · exact ih p hpq m hm

/-- For a nonnegative rational, the natural numerator is its integer numerator. -/
theorem natNumerator_cast {β : ℚ} (hβ : 0 ≤ β) :
    ((β.num.toNat : ℕ) : ℚ) = (β.num : ℚ) := by
  exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hβ)

/-- The natural numerator/denominator representation, including zero. -/
theorem natNumerator_div_den {β : ℚ} (hβ : 0 ≤ β) :
    (β.num.toNat : ℚ) / β.den = β := by
  rw [natNumerator_cast hβ, Rat.num_div_den]

/-- In `[0,1)`, the natural numerator is strictly smaller than the positive denominator. -/
theorem natNumerator_lt_den {β : ℚ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    β.num.toNat < β.den := by
  have h : (β.num.toNat : ℚ) < β.den :=
    (div_lt_one (by exact_mod_cast β.den_pos)).mp (by
      rwa [natNumerator_div_den hβ0])
  exact_mod_cast h

/-- General induction principle for rational anchored constructions.

Any property holding at zero and preserved by all admissible anchored steps
holds for every rational in `[0,1)`. -/
theorem induction_on (P : ℚ → Prop) (hzero : P 0)
    (hstep : ∀ (β : ℚ), 0 ≤ β → β < 1 →
      ∀ k : ℕ, 1 ≤ k → P β → P (1 / ((k : ℚ) + 1 - β)))
    (β : ℚ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) : P β := by
  have h := fraction_induction P hzero hstep β.den β.num.toNat
    (natNumerator_lt_den hβ0 hβ1)
  rwa [natNumerator_div_den hβ0] at h

/-- Set-membership version of the general closure theorem. -/
theorem closure (P : ℚ → Prop) (hzero : P 0)
    (hstep : ∀ β ∈ Set.Ico (0 : ℚ) 1, ∀ k : ℕ, 1 ≤ k → P β → P (step k β)) :
    ∀ β ∈ Set.Ico (0 : ℚ) 1, P β := by
  intro β hβ
  exact induction_on P hzero (fun γ hγ0 hγ1 k hk hP => hstep γ ⟨hγ0, hγ1⟩ k hk hP)
    β hβ.1 hβ.2

/-- Reduction cannot increase a positive natural denominator. -/
theorem fraction_den_le {p q : ℕ} (hq : 0 < q) : ((p : ℚ) / q).den ≤ q := by
  have hd := Rat.den_dvd (p : ℤ) (q : ℤ)
  rw [Rat.divInt_eq_div] at hd
  simp only [Int.cast_natCast, Int.natCast_dvd_natCast] at hd
  exact Nat.le_of_dvd hq hd

/-- Every nonzero target has a predecessor with strictly smaller reduced denominator. -/
theorem exists_predecessor (β : ℚ) (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ (k : ℕ) (γ : ℚ), 1 ≤ k ∧ 0 ≤ γ ∧ γ < 1 ∧ γ.den < β.den ∧ β = step k γ := by
  let p := β.num.toNat
  let q := β.den
  have hpq : p < q := natNumerator_lt_den hβ0.le hβ1
  have hp : 0 < p := by
    have hn : (p : ℚ) > 0 := by
      rw [natNumerator_cast hβ0.le]
      exact_mod_cast Rat.num_pos.mpr hβ0
    exact_mod_cast hn
  let c := (q + p - 1) / p
  let m := c * p - q
  obtain ⟨hk, hm, heq⟩ := predecessor_spec hp hpq
  change 1 ≤ c - 1 at hk
  change m < p at hm
  change (p : ℚ) / q = step (c - 1) ((m : ℚ) / p) at heq
  refine ⟨c - 1, (m : ℚ) / p, hk, by positivity, ?_, ?_, ?_⟩
  · exact (div_lt_one (by exact_mod_cast hp)).mpr (by exact_mod_cast hm)
  · exact lt_of_le_of_lt (fraction_den_le hp) hpq
  · rw [natNumerator_div_den hβ0.le] at heq
    exact heq

/- ## Finite words and exact counts -/

/-- All letters of a word are positive natural operation lengths. -/
def Admissible (ks : List ℕ) : Prop := ∀ k ∈ ks, 1 ≤ k

/-- Apply letters from left to right, starting at exponent zero. -/
def eval (ks : List ℕ) : ℚ := ks.foldl (fun β k => step k β) 0

/-- One anchored count transformation: nonroots first, edges second. -/
def countStep (k : ℕ) (ab : ℕ × ℕ) : ℕ × ℕ :=
  (ab.1 + (k - 1) * ab.2, ab.1 + k * ab.2)

/-- Apply the same word to the rooted-edge seed counts `(1,1)`. -/
def counts (ks : List ℕ) : ℕ × ℕ := ks.foldl (fun ab k => countStep k ab) (1, 1)

@[simp] theorem admissible_nil : Admissible [] := by simp [Admissible]

@[simp] theorem admissible_append (ks ls : List ℕ) :
    Admissible (ks ++ ls) ↔ Admissible ks ∧ Admissible ls := by
  simp only [Admissible, List.mem_append, or_imp, forall_and]

@[simp] theorem admissible_singleton (k : ℕ) : Admissible [k] ↔ 1 ≤ k := by
  simp [Admissible]

@[simp] theorem eval_nil : eval [] = 0 := rfl

@[simp] theorem eval_append_singleton (ks : List ℕ) (k : ℕ) :
    eval (ks ++ [k]) = step k (eval ks) := by
  simp [eval, List.foldl_append]

@[simp] theorem counts_nil : counts [] = (1, 1) := rfl

@[simp] theorem counts_append_singleton (ks : List ℕ) (k : ℕ) :
    counts (ks ++ [k]) = countStep k (counts ks) := by
  simp [counts, List.foldl_append]

/-- Every rational in the interval is the value of an admissible finite word. -/
theorem exists_word (β : ℚ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ∃ ks : List ℕ, Admissible ks ∧ eval ks = β := by
  apply induction_on (fun γ => ∃ ks : List ℕ, Admissible ks ∧ eval ks = γ)
    ?_ ?_ β hβ0 hβ1
  · exact ⟨[], admissible_nil, eval_nil⟩
  · intro γ _ _ k hk hγ
    obtain ⟨ks, hks, rfl⟩ := hγ
    exact ⟨ks ++ [k], by simpa using And.intro hks hk, eval_append_singleton ks k⟩

/-- The new edge count exceeds the new nonroot count by the old edge count. -/
theorem countStep_snd_eq {k : ℕ} (hk : 1 ≤ k) (ab : ℕ × ℕ) :
    (countStep k ab).2 = (countStep k ab).1 + ab.2 := by
  have hmul := congrArg (fun n : ℕ => n * ab.2) (Nat.sub_add_cancel hk)
  simp only [Nat.add_mul, Nat.one_mul] at hmul
  dsimp [countStep]
  omega

/-- The count matrix has determinant one: the gcd is preserved exactly. -/
theorem countStep_gcd {k : ℕ} (hk : 1 ≤ k) (ab : ℕ × ℕ) :
    Nat.gcd (countStep k ab).1 (countStep k ab).2 = Nat.gcd ab.1 ab.2 := by
  rw [countStep_snd_eq hk]
  simp [countStep, Nat.gcd_self_add_right]

/-- Generated counts are positive, ordered, and relatively prime. -/
theorem counts_invariants {ks : List ℕ} (hks : Admissible ks) :
    0 < (counts ks).1 ∧ (counts ks).1 ≤ (counts ks).2 ∧
      Nat.Coprime (counts ks).1 (counts ks).2 := by
  induction ks using List.reverseRecOn with
  | nil => simp [counts]
  | append_singleton ks k ih =>
    obtain ⟨hks, hk⟩ := (by simpa using hks : Admissible ks ∧ 1 ≤ k)
    obtain ⟨ha, hab, hcop⟩ := ih hks
    rw [counts_append_singleton]
    refine ⟨?_, ?_, ?_⟩
    · exact lt_of_lt_of_le ha (Nat.le_add_right _ _)
    · rw [countStep_snd_eq hk]
      exact Nat.le_add_right _ _
    · change Nat.gcd _ _ = 1
      rw [countStep_gcd hk]
      exact hcop

/-- Positive old counts give the same exponent update as the anchored map. -/
theorem countStep_exponent {k : ℕ} (hk : 1 ≤ k) (ab : ℕ × ℕ)
    (ha : 0 < ab.1) (hb : 0 < ab.2) :
    1 - ((countStep k ab).1 : ℚ) / (countStep k ab).2 =
      step k (1 - (ab.1 : ℚ) / ab.2) := by
  have hb' : (ab.2 : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
  have hd : (ab.1 : ℚ) + k * ab.2 ≠ 0 := by positivity
  simp only [countStep, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hk, Nat.cast_one, step]
  have he : (k : ℚ) + 1 - (1 - (ab.1 : ℚ) / ab.2) =
      ((ab.1 : ℚ) + k * ab.2) / ab.2 := by
    field_simp
    ring
  rw [he, one_div_div]
  field_simp
  ring

/-- The exponent encoded by a word is `1 - nonroots/edges`. -/
theorem eval_eq_exponent {ks : List ℕ} (hks : Admissible ks) :
    eval ks = 1 - ((counts ks).1 : ℚ) / (counts ks).2 := by
  induction ks using List.reverseRecOn with
  | nil => norm_num [eval, counts]
  | append_singleton ks k ih =>
    obtain ⟨hks, hk⟩ := (by simpa using hks : Admissible ks ∧ 1 ≤ k)
    obtain ⟨ha, hab, _⟩ := counts_invariants hks
    rw [eval_append_singleton, counts_append_singleton, ih hks]
    exact (countStep_exponent hk (counts ks) ha (lt_of_lt_of_le ha hab)).symm

/-- A nonnegative natural fraction representation of the word's exponent. -/
theorem eval_eq_fraction {ks : List ℕ} (hks : Admissible ks) :
    eval ks = (((counts ks).2 - (counts ks).1 : ℕ) : ℚ) / (counts ks).2 := by
  obtain ⟨ha, hab, _⟩ := counts_invariants hks
  have hb : ((counts ks).2 : ℚ) ≠ 0 := by
    exact_mod_cast (lt_of_lt_of_le ha hab).ne'
  rw [Nat.cast_sub hab, sub_div, div_self hb]
  exact eval_eq_exponent hks

/-- An admissible finite word always has value in `[0,1)`. -/
theorem eval_mem_Ico {ks : List ℕ} (hks : Admissible ks) :
    eval ks ∈ Set.Ico (0 : ℚ) 1 := by
  obtain ⟨ha, hab, _⟩ := counts_invariants hks
  have hb : 0 < (counts ks).2 := lt_of_lt_of_le ha hab
  constructor
  · rw [eval_eq_fraction hks]
    positivity
  · rw [eval_eq_exponent hks]
    have hpos : (0 : ℚ) < ((counts ks).1 : ℚ) / (counts ks).2 := by positivity
    linarith

/-- Characterization of the generated rational interval. -/
theorem mem_Ico_iff_exists_word (β : ℚ) :
    β ∈ Set.Ico (0 : ℚ) 1 ↔ ∃ ks : List ℕ, Admissible ks ∧ eval ks = β := by
  constructor
  · intro hβ
    exact exists_word β hβ.1 hβ.2
  · rintro ⟨ks, hks, rfl⟩
    exact eval_mem_Ico hks

/-- The actual `Rat.num` and `Rat.den` of a reduced natural fraction. -/
theorem fraction_num_den {p q : ℕ} (hq : 0 < q) (hcop : Nat.Coprime p q) :
    ((p : ℚ) / q).num = (p : ℤ) ∧ ((p : ℚ) / q).den = q := by
  have hq' : (0 : ℤ) < q := by exact_mod_cast hq
  have hc : Nat.Coprime (p : ℤ).natAbs (q : ℤ).natAbs := by simpa using hcop
  constructor
  · simpa only [Int.cast_natCast] using Rat.num_div_eq_of_coprime hq' hc
  · have h := Rat.den_div_eq_of_coprime hq' hc
    simp only [Int.cast_natCast] at h
    exact_mod_cast h

/-- Count coprimality ensures that the exponent fraction is already reduced. -/
theorem eval_num_den {ks : List ℕ} (hks : Admissible ks) :
    (eval ks).num = (((counts ks).2 - (counts ks).1 : ℕ) : ℤ) ∧
      (eval ks).den = (counts ks).2 := by
  obtain ⟨ha, hab, hcop⟩ := counts_invariants hks
  rw [eval_eq_fraction hks]
  exact fraction_num_den (lt_of_lt_of_le ha hab) ((Nat.coprime_self_sub_left hab).mpr hcop)

/-- Exact canonical counts, not just a proportional pair. -/
theorem counts_eq {ks : List ℕ} (hks : Admissible ks) :
    counts ks = ((eval ks).den - (eval ks).num.toNat, (eval ks).den) := by
  obtain ⟨_, hab, _⟩ := counts_invariants hks
  obtain ⟨hn, hd⟩ := eval_num_den hks
  rw [hn, hd, Int.toNat_natCast]
  apply Prod.ext
  · dsimp
    omega
  · rfl

/-- Every rational in `[0,1)` has a finite word with its exact canonical counts. -/
theorem exists_word_counts (β : ℚ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ∃ ks : List ℕ, Admissible ks ∧ eval ks = β ∧
      counts ks = (β.den - β.num.toNat, β.den) := by
  obtain ⟨ks, hks, heq⟩ := exists_word β hβ0 hβ1
  exact ⟨ks, hks, heq, by simpa only [heq] using counts_eq hks⟩

/-- Any word for the reduced fraction `p/q` has counts exactly `(q-p,q)`. -/
theorem counts_of_eval_eq {ks : List ℕ} (hks : Admissible ks)
    {p q : ℕ} (hpq : p < q) (hcop : Nat.Coprime p q)
    (heq : eval ks = (p : ℚ) / q) : counts ks = (q - p, q) := by
  obtain ⟨hn, hd⟩ := fraction_num_den (lt_of_le_of_lt (Nat.zero_le p) hpq) hcop
  rw [counts_eq hks, heq, hn, hd, Int.toNat_natCast]

/-- A reduced `p/q ∈ [0,1)` is generated with exactly `q-p` nonroots and `q` edges.
The case `p = 0` is included; reducedness then forces `q = 1`. -/
theorem exists_word_fraction {p q : ℕ} (hpq : p < q) (hcop : Nat.Coprime p q) :
    ∃ ks : List ℕ, Admissible ks ∧ eval ks = (p : ℚ) / q ∧ counts ks = (q - p, q) := by
  have hq : (0 : ℚ) < q := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le p) hpq)
  have hlt : (p : ℚ) / q < 1 := (div_lt_one hq).mpr (by exact_mod_cast hpq)
  obtain ⟨ks, hks, heq⟩ := exists_word ((p : ℚ) / q) (by positivity) hlt
  exact ⟨ks, hks, heq, counts_of_eval_eq hks hpq hcop heq⟩

/- ## Computable certificates -/

/-- A computable Euclidean word, in application order. Invalid inputs return `[]`.
Correctness is guaranteed by `generate_spec` when `p < q`. -/
def generate (p q : ℕ) : List ℕ :=
  if _h : 0 < p ∧ p < q then
    let c := (q + p - 1) / p
    generate (c * p - q) p ++ [c - 1]
  else []
termination_by q
decreasing_by exact _h.2

/-- The explicit algorithm is admissible, evaluates correctly, and uses fewer than `q` steps. -/
theorem generate_spec : ∀ (q p : ℕ), p < q →
    Admissible (generate p q) ∧ eval (generate p q) = (p : ℚ) / q ∧
      (generate p q).length < q := by
  intro q
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro p hpq
    by_cases hp0 : p = 0
    · subst p
      simpa [generate] using hpq
    have hp : 0 < p := Nat.pos_of_ne_zero hp0
    let c := (q + p - 1) / p
    let m := c * p - q
    obtain ⟨hk, hm, heq⟩ := predecessor_spec hp hpq
    change 1 ≤ c - 1 at hk
    change m < p at hm
    change (p : ℚ) / q = step (c - 1) ((m : ℚ) / p) at heq
    obtain ⟨hword, hval, hlen⟩ := ih p hpq m hm
    rw [generate, dif_pos ⟨hp, hpq⟩]
    change Admissible (generate m p ++ [c - 1]) ∧
      eval (generate m p ++ [c - 1]) = (p : ℚ) / q ∧
        (generate m p ++ [c - 1]).length < q
    refine ⟨by simpa using And.intro hword hk, ?_, ?_⟩
    · rw [eval_append_singleton, hval]
      exact heq.symm
    · simp only [List.length_append, List.length_singleton]
      omega

/-- The explicit algorithm also gives the exact count pair for reduced inputs. -/
theorem generate_counts {p q : ℕ} (hpq : p < q) (hcop : Nat.Coprime p q) :
    counts (generate p q) = (q - p, q) := by
  obtain ⟨hword, hval, _⟩ := generate_spec q p hpq
  exact counts_of_eval_eq hword hpq hcop hval

/-- A computable word for a rational target, using its canonical numerator and denominator. -/
def word (β : ℚ) : List ℕ := generate β.num.toNat β.den

/-- Full certificate for the computable rational word, including exact counts and a length bound. -/
theorem word_spec (β : ℚ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    Admissible (word β) ∧ eval (word β) = β ∧
      counts (word β) = (β.den - β.num.toNat, β.den) ∧ (word β).length < β.den := by
  obtain ⟨hword, hval, hlen⟩ := generate_spec β.den β.num.toNat
    (natNumerator_lt_den hβ0 hβ1)
  change Admissible (word β) at hword
  change eval (word β) = (β.num.toNat : ℚ) / β.den at hval
  rw [natNumerator_div_den hβ0] at hval
  exact ⟨hword, hval, by simpa only [hval] using counts_eq hword, hlen⟩

@[simp] theorem generate_zero (q : ℕ) : generate 0 q = [] := by
  simp [generate]

/-- Zero is represented by the empty word and hence by the seed, without a recursive division. -/
@[simp] theorem word_zero : word 0 = [] := by
  simp [word]

end RationalGeneration
