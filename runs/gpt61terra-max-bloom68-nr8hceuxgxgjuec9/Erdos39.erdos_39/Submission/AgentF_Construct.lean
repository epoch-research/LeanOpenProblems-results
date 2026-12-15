import Submission.AgentF_Stage

/-!
# A coherent infinite prime-stage Sidon set

Starting with `t₀=2`, choose a prime `pₖ` with `tₖ < pₖ ≤ 2tₖ`, set
`Mₖ=4tₖ` and `tₖ₊₁=4pₖtₖ`.  At stage `k` insert the complete block
`Mₖ(2i+1)+(i² mod pₖ)`, `0 ≤ i < pₖ`.  The representation is finite, and
all the blocks are compatible by the odd-quotient separator lemma.

This file is independent of `Submission.Spec`: it does not claim the
near-square-root lower bound.  The formal all-scale bound below is cubic-root.
-/

open Set

namespace AgentF

noncomputable def pickedPrime (t : ℕ) : ℕ :=
  Nat.find (Nat.exists_prime_lt_and_le_two_mul (max 2 t) (by omega))

lemma pickedPrime_spec (t : ℕ) (ht : 2 ≤ t) :
    (pickedPrime t).Prime ∧ t < pickedPrime t ∧ pickedPrime t ≤ 2 * t := by
  have h := Nat.find_spec (Nat.exists_prime_lt_and_le_two_mul (max 2 t) (by omega))
  simpa [pickedPrime, max_eq_right ht] using h

noncomputable def parameter : ℕ → ℕ
  | 0 => 2
  | k + 1 => 4 * pickedPrime (parameter k) * parameter k

noncomputable def separator (k : ℕ) : ℕ := 4 * parameter k
noncomputable def stagePrime (k : ℕ) : ℕ := pickedPrime (parameter k)

lemma parameter_ge_two (k : ℕ) : 2 ≤ parameter k := by
  induction k with
  | zero => simp [parameter]
  | succ k ih =>
    have h := (pickedPrime_spec (parameter k) ih).2.1
    simp only [parameter]
    nlinarith

lemma stagePrime_spec (k : ℕ) :
    (stagePrime k).Prime ∧ parameter k < stagePrime k ∧
      stagePrime k ≤ 2 * parameter k :=
  pickedPrime_spec (parameter k) (parameter_ge_two k)

lemma separator_pos (k : ℕ) : 0 < separator k := by
  have h := parameter_ge_two k
  dsimp [separator]
  omega

lemma separator_ge_eight (k : ℕ) : 8 ≤ separator k := by
  have h := parameter_ge_two k
  dsimp [separator]
  omega

lemma prime_odd (k : ℕ) : 2 < stagePrime k := by
  have h := (stagePrime_spec k).2.1
  have ht := parameter_ge_two k
  omega

lemma prime_half (k : ℕ) : 2 * stagePrime k ≤ separator k := by
  have h := (stagePrime_spec k).2.2
  dsimp [separator]
  omega

lemma separator_step (k : ℕ) :
    separator (k + 1) = 4 * stagePrime k * separator k := by
  simp only [separator, parameter, stagePrime]
  ring

lemma separator_square_growth (k : ℕ) :
    separator k ^ 2 < separator (k + 1) ∧
      separator (k + 1) ≤ 2 * separator k ^ 2 := by
  have ht := parameter_ge_two k
  have hs := stagePrime_spec k
  rw [separator_step]
  dsimp [separator]
  constructor <;> nlinarith

lemma separator_step_strict (k : ℕ) : separator k < separator (k + 1) := by
  have hp := separator_ge_eight k
  have hs := (separator_square_growth k).1
  nlinarith

lemma separator_strictMono : StrictMono separator :=
  strictMono_nat_of_lt_succ separator_step_strict

lemma index_le_separator (k : ℕ) : k + 8 ≤ separator k := by
  induction k with
  | zero => simp [separator, parameter]
  | succ k ih =>
    have h := separator_step_strict k
    omega

noncomputable def stageBlock (k : ℕ) : Finset ℕ :=
  primeStage (separator k) (stagePrime k)

lemma stageBlock_card (k : ℕ) : (stageBlock k).card = stagePrime k := by
  have hp := (stagePrime_spec k).1.pos
  have hpm : stagePrime k ≤ separator k := by have := prime_half k; omega
  exact primeStage_card hp hpm

lemma stageBlock_low (k : ℕ) {x : ℕ} (hx : x ∈ stageBlock k) : separator k ≤ x := by
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
  have hi' : 1 ≤ 2 * i + 1 := by omega
  have hmul : separator k ≤ separator k * (2 * i + 1) := by
    simpa using Nat.mul_le_mul_left (separator k) hi'
  dsimp [stageCode]
  exact hmul.trans (Nat.le_add_right _ _)

lemma stageBlock_high (k : ℕ) {x : ℕ} (hx : x ∈ stageBlock k) :
    2 * x < separator (k + 1) := by
  have hp := (stagePrime_spec k).1.pos
  have hpm : stagePrime k ≤ separator k := by have := prime_half k; omega
  have hbound := primeStage_upper hp hpm hx
  rw [separator_step]
  nlinarith

noncomputable def stagePrefix : ℕ → Finset ℕ
  | 0 => ∅
  | k + 1 => stagePrefix k ∪ stageBlock k

lemma stagePrefix_step_subset (k : ℕ) : stagePrefix k ⊆ stagePrefix (k + 1) := by
  simp only [stagePrefix]
  exact Finset.subset_union_left

lemma stagePrefix_mono : Monotone stagePrefix :=
  monotone_nat_of_le_succ stagePrefix_step_subset

lemma stagePrefix_bound (k : ℕ) :
    ∀ x ∈ stagePrefix k, 2 * x < separator k := by
  induction k with
  | zero => simp [stagePrefix]
  | succ k ih =>
    intro x hx
    simp only [stagePrefix, Finset.mem_union] at hx
    rcases hx with hx | hx
    · have h := ih x hx
      have hsep := separator_step_strict k
      omega
    · exact stageBlock_high k hx

lemma stagePrefix_sidon (k : ℕ) : IsSidon (stagePrefix k : Set ℕ) := by
  induction k with
  | zero => simp [stagePrefix, IsSidon]
  | succ k ih =>
    change IsSidon (((stagePrefix k ∪ stageBlock k : Finset ℕ) : Set ℕ))
    rw [Finset.coe_union]
    apply primeStage_extension ih (stagePrime_spec k).1 (prime_odd k) (prime_half k)
    exact stagePrefix_bound k

/-- The global set consists only of finitely represented natural numbers. -/
noncomputable def primeStageSet : Set ℕ := ⋃ k, (stagePrefix k : Set ℕ)

lemma stagePrefix_subset_set (k : ℕ) : (stagePrefix k : Set ℕ) ⊆ primeStageSet :=
  Set.subset_iUnion (fun n => (stagePrefix n : Set ℕ)) k

lemma stageBlock_subset_set (k : ℕ) : (stageBlock k : Set ℕ) ⊆ primeStageSet := by
  intro x hx
  apply stagePrefix_subset_set (k + 1)
  change x ∈ stagePrefix (k + 1)
  simp only [stagePrefix, Finset.mem_union]
  exact Or.inr hx

/-- All four elements of a putative collision lie in one finite prefix. -/
theorem primeStageSet_isSidon : IsSidon primeStageSet := by
  intro a ha b hb c hc d hd heq
  obtain ⟨i, hai⟩ := Set.mem_iUnion.mp ha
  obtain ⟨j, hbj⟩ := Set.mem_iUnion.mp hb
  obtain ⟨k, hck⟩ := Set.mem_iUnion.mp hc
  obtain ⟨l, hdl⟩ := Set.mem_iUnion.mp hd
  let r := i + j + k + l
  have hia : a ∈ stagePrefix r := stagePrefix_mono (by dsimp [r]; omega) hai
  have hjb : b ∈ stagePrefix r := stagePrefix_mono (by dsimp [r]; omega) hbj
  have hkc : c ∈ stagePrefix r := stagePrefix_mono (by dsimp [r]; omega) hck
  have hld : d ∈ stagePrefix r := stagePrefix_mono (by dsimp [r]; omega) hdl
  exact stagePrefix_sidon r a hia b hjb c hkc d hld heq

lemma separator_mem_set (k : ℕ) : separator k ∈ primeStageSet := by
  apply stageBlock_subset_set k
  have hp := (stagePrime_spec k).1.pos
  have h0 : 0 ∈ Finset.range (stagePrime k) := Finset.mem_range.mpr hp
  have h : stageCode (separator k) (stagePrime k) 0 ∈
      primeStage (separator k) (stagePrime k) := Finset.mem_image.mpr ⟨0, h0, rfl⟩
  simpa [stageBlock, stageCode] using h

theorem primeStageSet_infinite : primeStageSet.Infinite := by
  apply Set.Infinite.mono ?_ (Set.infinite_range_of_injective separator_strictMono.injective)
  rintro x ⟨k, rfl⟩
  exact separator_mem_set k

noncomputable def stageTally (N : ℕ) : ℕ := ((Set.Icc 1 N) ∩ primeStageSet).ncard

noncomputable def partialBlock (k s : ℕ) : Finset ℕ :=
  (Finset.range s).image (stageCode (separator k) (stagePrime k))

lemma partialBlock_card (k s : ℕ) : (partialBlock k s).card = s := by
  have hp := (stagePrime_spec k).1.pos
  have hpm : stagePrime k ≤ separator k := by have := prime_half k; omega
  simp [partialBlock, Finset.card_image_of_injective _ (stageCode_injective hp hpm)]

lemma partialBlock_subset (k s : ℕ) (hs : s ≤ stagePrime k) :
    partialBlock k s ⊆ stageBlock k := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
  apply Finset.mem_image.mpr
  refine ⟨i, Finset.mem_range.mpr ?_, rfl⟩
  exact (Finset.mem_range.mp hi).trans_le hs

/-- The first `s` parameters of the new stage have entered by `2*m*s`. -/
lemma partialBlock_le (k s N : ℕ) (hs : s ≤ N / (2 * separator k)) :
    ∀ x ∈ partialBlock k s, x ≤ N := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
  have hi' : i + 1 ≤ N / (2 * separator k) := by
    have hh := Finset.mem_range.mp hi
    omega
  have hm : 0 < separator k := separator_pos k
  have hp := (stagePrime_spec k).1.pos
  have hpm : stagePrime k ≤ separator k := by have := prime_half k; omega
  have hr : i * i % stagePrime k < separator k :=
    lt_of_lt_of_le (Nat.mod_lt _ hp) hpm
  have hsmall : stageCode (separator k) (stagePrime k) i < (2 * i + 2) * separator k := by
    calc
      _ = separator k * (2 * i + 1) + i * i % stagePrime k := rfl
      _ < separator k * (2 * i + 1) + separator k := Nat.add_lt_add_left hr _
      _ = (2 * i + 2) * separator k := by ring
  have hmul := Nat.mul_le_mul_right (2 * separator k) hi'
  have hdiv := Nat.div_mul_le_self N (2 * separator k)
  have hbound : (2 * i + 2) * separator k ≤ N := by
    calc
      _ = (i + 1) * (2 * separator k) := by ring
      _ ≤ (N / (2 * separator k)) * (2 * separator k) := hmul
      _ ≤ N := hdiv
  exact hsmall.le.trans hbound

/-- The prior block and the available part of the new block are disjoint,
and both are counted by the global set. -/
lemma two_stage_tally (k s N : ℕ)
    (hN : separator (k + 1) ≤ N)
    (hsP : s ≤ stagePrime (k + 1))
    (hsN : s ≤ N / (2 * separator (k + 1))) :
    stagePrime k + s ≤ stageTally N := by
  let F := stageBlock k ∪ partialBlock (k + 1) s
  have hdis : Disjoint (stageBlock k) (partialBlock (k + 1) s) := by
    apply Finset.disjoint_left.mpr
    intro x hxold hxnew
    have h1 := stageBlock_high k hxold
    have h2 := stageBlock_low (k + 1) (partialBlock_subset (k + 1) s hsP hxnew)
    omega
  have hcard : F.card = stagePrime k + s := by
    dsimp [F]
    rw [Finset.card_union_of_disjoint hdis, stageBlock_card, partialBlock_card]
  have hsub : (F : Set ℕ) ⊆ Set.Icc 1 N ∩ primeStageSet := by
    intro x hx
    have hx' : x ∈ F := hx
    rcases Finset.mem_union.mp hx' with hxold | hxnew
    · have hlo := stageBlock_low k hxold
      have hsep := separator_ge_eight k
      have hhi := stageBlock_high k hxold
      refine ⟨⟨by omega, by omega⟩, stageBlock_subset_set k hxold⟩
    · have hst := partialBlock_subset (k + 1) s hsP hxnew
      have hlo := stageBlock_low (k + 1) hst
      have hsep := separator_ge_eight (k + 1)
      have hhi := partialBlock_le (k + 1) s N hsN x hxnew
      exact ⟨⟨by omega, hhi⟩, stageBlock_subset_set (k + 1) hst⟩
  have hfin : (Set.Icc 1 N ∩ primeStageSet).Finite :=
    (Set.finite_Icc 1 N).inter_of_left primeStageSet
  have hc := Set.ncard_le_ncard hsub hfin
  simpa only [Set.ncard_coe_finset, hcard, stageTally] using hc

/-- The next separator is at most 16 times the square of the previous block size. -/
lemma separator_le_sixteen_prime_sq (k : ℕ) :
    separator (k + 1) ≤ 16 * stagePrime k ^ 2 := by
  have ht : parameter k ≤ stagePrime k := (stagePrime_spec k).2.1.le
  have hmul : stagePrime k * parameter k ≤ stagePrime k * stagePrime k :=
    Nat.mul_le_mul_left _ ht
  rw [separator_step]
  dsimp [separator]
  nlinarith

/-- The old full block and the new partial block give a cubic estimate at
 every scale between two consecutive separators. -/
theorem cubic_on_stage (k N : ℕ)
    (hN : separator (k + 1) ≤ N) (hnext : N < separator (k + 2)) :
    N ≤ 64 * (stageTally N) ^ 3 := by
  let m := separator (k + 1)
  let p := stagePrime (k + 1)
  let s := min p (N / (2 * m))
  have hm : 0 < m := separator_pos (k + 1)
  have hsP : s ≤ stagePrime (k + 1) := min_le_left _ _
  have hsN : s ≤ N / (2 * separator (k + 1)) := min_le_right _ _
  have hcount : stagePrime k + s ≤ stageTally N := two_stage_tally k s N hN hsP hsN
  have hprime : 1 ≤ stagePrime k := (stagePrime_spec k).1.pos
  have hs1 : s + 1 ≤ stageTally N := by omega
  have hr : stagePrime k ≤ stageTally N := (Nat.le_add_right _ _).trans hcount
  have hsep : m ≤ 16 * stagePrime k ^ 2 := separator_le_sixteen_prime_sq k
  have hstep : separator (k + 2) = 4 * p * m := by
    dsimp [p, m]
    simpa [Nat.add_assoc] using separator_step (k + 1)
  have hupper : N < 4 * p * m := by rwa [hstep] at hnext
  have hcover : N ≤ 4 * m * (s + 1) := by
    by_cases hp : p ≤ N / (2 * m)
    · have hseq : s = p := min_eq_left hp
      rw [hseq]
      nlinarith
    · have hseq : s = N / (2 * m) := min_eq_right (by omega)
      have hdiv : N < (N / (2 * m) + 1) * (2 * m) := by
        apply (Nat.div_lt_iff_lt_mul (by omega : 0 < 2 * m)).1
        exact Nat.lt_succ_self _
      rw [hseq]
      nlinarith
  calc
    N ≤ 4 * m * (s + 1) := hcover
    _ ≤ 4 * m * stageTally N := Nat.mul_le_mul_left (4 * m) hs1
    _ ≤ (4 * (16 * stagePrime k ^ 2)) * stageTally N :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hsep)
    _ ≤ (4 * (16 * (stageTally N) ^ 2)) * stageTally N :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4
        (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hr 2)))
    _ = 64 * (stageTally N) ^ 3 := by ring

/-- The stage interpolation is global: the cubic lower bound holds for every
sufficiently large `N`, not just at the stage endpoints. -/
theorem primeStageSet_cubic (N : ℕ) (hN : separator 1 ≤ N) :
    N ≤ 64 * (stageTally N) ^ 3 := by
  have hex : ∃ j : ℕ, N < separator j := by
    refine ⟨N + 1, ?_⟩
    have h := index_le_separator (N + 1)
    omega
  let n := Nat.find hex
  have hn : N < separator n := Nat.find_spec hex
  have hn2 : 2 ≤ n := by
    by_contra! h
    have hle : separator n ≤ separator 1 := separator_strictMono.monotone (by omega)
    omega
  let k := n - 2
  have hk : k + 2 = n := by dsimp [k]; omega
  have hlt : k + 1 < Nat.find hex := by dsimp [k, n]; omega
  have hstart : separator (k + 1) ≤ N := le_of_not_gt (Nat.find_min hex hlt)
  have hstop : N < separator (k + 2) := by rw [hk]; exact hn
  exact cubic_on_stage k N hstart hstop

/-- The cubic estimate implies the usual real-power asymptotic notation at
all sufficiently large scales, with an explicit constant `4`. -/
theorem primeStageSet_cubic_isBigO :
    (fun N : ℕ => (N : ℝ) ^ ((1 : ℝ) / 3)) =O[Filter.atTop]
      (fun N => (stageTally N : ℝ)) := by
  apply Asymptotics.isBigO_iff.mpr
  refine ⟨4, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (separator 1)] with N hN
  have hnum : N ≤ (4 * stageTally N) ^ 3 := by
    calc
      N ≤ 64 * (stageTally N) ^ 3 := primeStageSet_cubic N hN
      _ = (4 * stageTally N) ^ 3 := by ring
  have hreal : (N : ℝ) ≤ ((4 * stageTally N : ℕ) : ℝ) ^ 3 := by
    exact_mod_cast hnum
  have hroot := Real.rpow_le_rpow (Nat.cast_nonneg N) hreal (by norm_num : (0 : ℝ) ≤ 1 / 3)
  have heq : (((4 * stageTally N : ℕ) : ℝ) ^ 3) ^ ((1 : ℝ) / 3) =
      ((4 * stageTally N : ℕ) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  rw [heq] at hroot
  simpa only [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _),
    Real.norm_of_nonneg (Nat.cast_nonneg _), Nat.cast_mul, Nat.cast_ofNat] using hroot

#print axioms primeStageSet_isSidon
#print axioms primeStageSet_infinite
#print axioms primeStageSet_cubic_isBigO
#print axioms two_stage_tally
#print axioms primeStageSet_cubic

end AgentF
