import FormalConjecturesUtil

/-!
# Two finite random coloring tables

Only keys that occur in the input traces are sampled. The probability of an event
is its cardinality divided by the number of tables on these keys. The coarse
estimate uses a product weight on independent fair bits; the repair estimate
counts symbol assignments subject to one-coordinate constraints.
-/

namespace E138

open Finset
open scoped BigOperators

/-- The finite set of keys read by a family of traces. -/
private def seen {W I K : Type*} [Fintype I] [DecidableEq K]
    (A : Finset W) (key : W → I → K) : Finset K :=
  A.biUnion fun w => univ.image (key w)

private lemma mem_seen {W I K : Type*} [Fintype I] [DecidableEq K]
    {A : Finset W} (key : W → I → K) {w : W} (hw : w ∈ A) (i : I) :
    key w i ∈ seen A key :=
  mem_biUnion.mpr ⟨w, hw, mem_image_of_mem _ (mem_univ i)⟩

private def readTable {K V : Type*} [DecidableEq K] (D : Finset K) (d : V)
    (t : D → V) (x : K) : V := if h : x ∈ D then t ⟨x, h⟩ else d

/-- Fraction of a finite sample space occupied by an event. -/
private noncomputable def mass {Ω : Type*} [Fintype Ω] (B : Finset Ω) : ℝ :=
  (B.card : ℝ) / Fintype.card Ω

private lemma mass_mono {Ω : Type*} [Fintype Ω] {B C : Finset Ω} (h : B ⊆ C) :
    mass B ≤ mass C :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card h)) (Nat.cast_nonneg _)

private lemma mass_union_le {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (B C : Finset Ω) :
    mass (B ∪ C) ≤ mass B + mass C := by
  simp only [mass, ← add_div, ← Nat.cast_add]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_union_le B C)) (Nat.cast_nonneg _)

private lemma outside_of_mass_lt_one {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {B : Finset Ω} (h : mass B < 1) : ∃ t : Ω, t ∉ B := by
  by_contra! hall
  simp [eq_univ_of_forall hall, mass, Fintype.card_ne_zero] at h

private def failures {W Ω : Type*} [DecidableEq Ω] (A : Finset W)
    (bad : W → Bool → Finset Ω) : Finset Ω :=
  A.biUnion fun w => bad w false ∪ bad w true

private lemma mem_failures {W Ω : Type*} [DecidableEq Ω] {A : Finset W}
    {bad : W → Bool → Finset Ω} {w : W} (hw : w ∈ A) {c : Bool} {t : Ω}
    (ht : t ∈ bad w c) : t ∈ failures A bad := by
  apply mem_biUnion.mpr
  exact ⟨w, hw, by cases c <;> simp [ht]⟩

private lemma mass_failures_le {W Ω : Type*} [Fintype Ω] [DecidableEq Ω] (A : Finset W)
    (bad : W → Bool → Finset Ω) {p : ℝ} (hb : ∀ w ∈ A, ∀ c, mass (bad w c) ≤ p) :
    mass (failures A bad) ≤ 2 * A.card * p := by
  calc
    mass (failures A bad) ≤ ∑ w ∈ A, mass (bad w false ∪ bad w true) := by
      simp only [failures, mass, ← Finset.sum_div, ← Nat.cast_sum]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr card_biUnion_le) (Nat.cast_nonneg _)
    _ ≤ ∑ _w ∈ A, (p + p) := sum_le_sum fun w hw =>
      (mass_union_le ..).trans (add_le_add (hb w hw false) (hb w hw true))
    _ = _ := by simp; ring

private lemma mass_le_expect {Ω : Type*} [Fintype Ω] (B : Finset Ω) (cost : Ω → ℝ)
    (h₀ : ∀ t, 0 ≤ cost t) (h₁ : ∀ t ∈ B, 1 ≤ cost t) : mass B ≤ 𝔼 t, cost t := by
  classical
  calc
    mass B = 𝔼 t, if t ∈ B then (1 : ℝ) else 0 := by
      simp [mass, Fintype.expect_eq_sum_div_card]
    _ ≤ _ := expect_le_expect fun t _ => by by_cases h : t ∈ B <;> simp [h, h₀, h₁]

/-- Mean of a product over a subset of the keys of a uniform symbol table. -/
private lemma mean_prod_keys {K V : Type*} [Fintype K] [DecidableEq K] [Fintype V] [Nonempty V]
    (L : Finset K) (g : V → ℝ) :
    (𝔼 t : K → V, ∏ x ∈ L, g (t x)) = (𝔼 a, g a) ^ L.card := by
  classical
  let G (x : K) (a : V) := if x ∈ L then g a else 1
  have fac : (𝔼 t : K → V, ∏ x, G x (t x)) = ∏ x, 𝔼 a, G x a := by
    simp only [Fintype.expect_eq_sum_div_card, ← Fintype.prod_sum, prod_div_distrib,
      prod_const, card_univ, Fintype.card_fun, Nat.cast_pow]
  have marg (x : K) : (𝔼 a, G x a) = if x ∈ L then 𝔼 a, g a else 1 := by
    by_cases h : x ∈ L <;> simp [G, h]
  simpa only [G, Fintype.prod_ite_mem, marg, prod_const] using fac

/-- On an injective trace the product of match weights `1/2` has mean `(3/4)^s`.
A trace with fewer than `s/16` matches contributes at least `2^(-(s/16))`. -/
private lemma coarse_bad_bound {K : Type*} [Fintype K] [DecidableEq K] {s : ℕ}
    (key : Fin s → K) (hinj : Function.Injective key) (c : Bool) (B : Finset (K → Bool))
    (hB : ∀ t ∈ B, 16 * (univ.filter fun i => t (key i) = c).card < s) :
    mass B ≤ (2 : ℝ) ^ (s / 16) * (3 / 4 : ℝ) ^ s := by
  classical
  let L := univ.image key
  let g (a : Bool) : ℝ := if a = c then 1 / 2 else 1
  have hg (a : Bool) : 0 ≤ g a := by dsimp [g]; split <;> norm_num
  have hmean : (𝔼 a, g a) = 3 / 4 := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.sum_bool, Fintype.card_bool]
    cases c <;> norm_num [g]
  have hL : L.card = s := by simp [L, card_image_of_injective _ hinj]
  calc
    mass B ≤ 𝔼 t : K → Bool, (2 : ℝ) ^ (s / 16) * ∏ x ∈ L, g (t x) := by
      apply mass_le_expect
      · intro t
        exact mul_nonneg (by positivity) (prod_nonneg fun x _ => hg (t x))
      · intro t ht
        have hn := hB t ht
        have hprod : (∏ x ∈ L, g (t x)) =
            (1 / 2 : ℝ) ^ (univ.filter fun i => t (key i) = c).card := by
          rw [show L = univ.image key from rfl, prod_image hinj.injOn]
          simp [g, prod_ite]
        rw [hprod, one_div_pow, mul_one_div, le_div_iff₀ (by positivity), one_mul]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
    _ = _ := by rw [← mul_expect, mean_prod_keys, hmean, hL]

private lemma coarse_budget {s n : ℕ} (hs : 128 ≤ s) (hn : n ≤ 2 ^ (s / 128)) :
    2 * (n : ℝ) * ((2 : ℝ) ^ (s / 16) * (3 / 4 : ℝ) ^ s) < 1 := by
  have h₁ : (3 / 4 : ℝ) ^ s ≤ (1 / 2 : ℝ) ^ (s / 4) := calc
    _ ≤ (3 / 4 : ℝ) ^ (4 * (s / 4)) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    _ = ((3 / 4 : ℝ) ^ 4) ^ (s / 4) := pow_mul ..
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have h₂ : (n : ℝ) ≤ (2 : ℝ) ^ (s / 128) := by exact_mod_cast hn
  calc
    _ ≤ 2 * (2 : ℝ) ^ (s / 128) * ((2 : ℝ) ^ (s / 16) * (1 / 2 : ℝ) ^ (s / 4)) := by
      gcongr
    _ = (2 : ℝ) ^ (s / 128 + s / 16 + 1) / 2 ^ (s / 4) := by
      rw [one_div_pow, pow_succ, pow_add]; ring
    _ < 1 := (div_lt_one (by positivity)).mpr (pow_lt_pow_right₀ (by norm_num) (by omega))

/-- One Boolean table balances every injective trace in a small family, even if the
ambient key type is infinite. The exponent in the size hypothesis is natural division. -/
theorem coarse_table {α : Type*} [DecidableEq α] {s : ℕ} (hs : 128 ≤ s)
    (A : Finset (Fin s → α)) (hA : A.card ≤ 2 ^ (s / 128)) :
    ∃ b : α → Bool, ∀ w ∈ A, Function.Injective w → ∀ c : Bool,
      s ≤ 16 * ((univ : Finset (Fin s)).filter fun i => b (w i) = c).card := by
  classical
  let D := seen A (id : (Fin s → α) → (Fin s → α))
  let T := A.filter Function.Injective
  let bad (w : Fin s → α) (c : Bool) := univ.filter fun t : D → Bool =>
    16 * (univ.filter fun i => readTable D false t (w i) = c).card < s
  have hbad (w : Fin s → α) (hw : w ∈ T) (c : Bool) :
      mass (bad w c) ≤ (2 : ℝ) ^ (s / 16) * (3 / 4 : ℝ) ^ s := by
    obtain ⟨hwA, hi⟩ := mem_filter.mp hw
    have hm (i : Fin s) : w i ∈ D :=
      mem_seen (A := A) (w := w) (id : (Fin s → α) → (Fin s → α)) hwA i
    let key (i : Fin s) : D := ⟨w i, hm i⟩
    apply coarse_bad_bound key (fun _ _ h => hi (congrArg Subtype.val h)) c
    intro t ht
    simpa [bad, readTable, hm, key] using (mem_filter.mp ht).2
  obtain ⟨t, ht⟩ := outside_of_mass_lt_one ((mass_failures_le T bad hbad).trans_lt
    (coarse_budget hs ((card_filter_le ..).trans hA)))
  refine ⟨readTable D false t, fun w hw hi c => ?_⟩
  by_contra! h
  exact ht (mem_failures (bad := bad) (mem_filter.mpr ⟨hw, hi⟩) (c := c)
    (mem_filter.mpr ⟨mem_univ _, h⟩))

/-- Each occurrence in `J` imposes a constraint on the symbol of its key. For a
repeated key we intersect the constraints, charging only one factor of `p`. -/
private lemma prescription_bound {I K V : Type*} [Fintype K] [DecidableEq K]
    [Fintype V] [Nonempty V] (key : I → K) (J : Finset I) (C : I → Finset V)
    (B : Finset (K → V)) {p : ℝ} (forced : ∀ t ∈ B, ∀ i ∈ J, t (key i) ∈ C i)
    (small : ∀ i ∈ J, mass (C i) ≤ p) : mass B ≤ p ^ (J.image key).card := by
  classical
  let allowed (x : K) := univ.filter fun a : V => ∀ i ∈ J, key i = x → a ∈ C i
  have box : B ⊆ Fintype.piFinset allowed := by
    intro t ht
    refine Fintype.mem_piFinset.mpr fun x => mem_filter.mpr ⟨mem_univ _, ?_⟩
    rintro i hi rfl
    exact forced t ht i hi
  calc
    mass B ≤ mass (Fintype.piFinset allowed) := mass_mono box
    _ = ∏ x, mass (allowed x) := by
      simp only [mass, Fintype.card_piFinset, Nat.cast_prod, prod_div_distrib,
        Fintype.card_fun, Nat.cast_pow, prod_const, card_univ]
    _ ≤ ∏ x, if x ∈ J.image key then p else 1 := by
      apply prod_le_prod
      · intro x _; exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      · intro x _
        split_ifs with hx
        · obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
          apply (mass_mono ?_).trans (small i hi)
          exact fun a ha => (mem_filter.mp ha).2 i hi rfl
        · calc mass (allowed x) ≤ mass (univ : Finset V) := mass_mono (subset_univ _)
               _ = 1 := by simp [mass, Fintype.card_ne_zero]
    _ = _ := by rw [Fintype.prod_ite_mem, prod_const]

private lemma card_le_twice_keys {I K : Type*} [Fintype I] [DecidableEq K] (key : I → K)
    (J : Finset I) (hcap : ∀ x, (univ.filter fun i => key i = x).card ≤ 2) :
    J.card ≤ 2 * (J.image key).card := by
  calc
    J.card = ∑ x ∈ J.image key, (J.filter fun i => key i = x).card := card_eq_sum_card_image ..
    _ ≤ ∑ _x ∈ J.image key, 2 := sum_le_sum fun x _ =>
      (card_le_card (filter_subset_filter _ (subset_univ J))).trans (hcap x)
    _ = _ := by simp [Nat.mul_comm]

/-- A flip is exactly symbol zero, so a prescribed XOR output allows either a
singleton or the complement of that singleton. -/
private def compatible {q : ℕ} [NeZero q] (a c : Bool) : Finset (Fin q) :=
  if a = c then univ.erase 0 else {0}

private lemma mem_compatible {q : ℕ} [NeZero q] {a c : Bool} {z : Fin q}
    (h : Bool.xor a (decide (z = 0)) = c) : z ∈ compatible a c := by
  cases a <;> cases c <;> by_cases hz : z = 0 <;> simp_all [compatible]

private lemma mass_zero_symbol {q : ℕ} [NeZero q] :
    mass ({0} : Finset (Fin q)) = 1 / (q : ℝ) := by simp [mass]

private lemma mass_compatible {q : ℕ} [NeZero q] (hq : 2 ≤ q) (a c : Bool) :
    mass (compatible (q := q) a c) ≤ 1 - 1 / (q : ℝ) := by
  have h₂ : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have h₀ : (0 : ℝ) < q := by linarith
  by_cases h : a = c
  · rw [compatible, if_pos h, mass, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin,
      Nat.cast_sub (by omega), Nat.cast_one, sub_div, div_self h₀.ne']
  · rw [compatible, if_neg h, mass_zero_symbol]
    have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) h₂
    linarith

/-- A single sparse flip table eliminates monochromatic XOR outputs for both
families. Robust traces force many zero symbols. On the other traces each read
key has at most `q-1` compatible symbols. The bounds use natural exponents. -/
theorem repair_table {κ : Type*} [DecidableEq κ] {k : ℕ} (_hk : 0 < k)
    (R S : Finset (Fin k → Bool × κ))
    (hcap : ∀ w ∈ R ∪ S, ∀ x : κ,
      ((univ : Finset (Fin k)).filter fun i => (w i).2 = x).card ≤ 2)
    (hbal : ∀ w ∈ R, ∀ c : Bool,
      k ≤ 64 * ((univ : Finset (Fin k)).filter fun i => (w i).1 = c).card)
    (q : ℕ) (hq : 2 ≤ q)
    (hbudget : 2 * (R.card : ℝ) * (1 / (q : ℝ)) ^ (k / 128) +
      2 * (S.card : ℝ) * (1 - 1 / (q : ℝ)) ^ (k / 2) < 1) :
    ∃ f : κ → Bool, ∀ w ∈ R ∪ S, ∀ c : Bool,
      ¬ ∀ i, Bool.xor (w i).1 (f (w i).2) = c := by
  classical
  let : NeZero q := ⟨by omega⟩
  let p : ℝ := 1 / (q : ℝ)
  have hp₀ : 0 ≤ p := by dsimp [p]; positivity
  have hp₁ : p ≤ 1 := by
    have h₂ : (2 : ℝ) ≤ q := by exact_mod_cast hq
    exact (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) h₂).trans (by norm_num)
  let raw (w : Fin k → Bool × κ) (i : Fin k) := (w i).2
  let D := seen (R ∪ S) raw
  have hm (w : Fin k → Bool × κ) (hw : w ∈ R ∪ S) (i : Fin k) : raw w i ∈ D :=
    mem_seen (A := R ∪ S) (w := w) raw hw i
  let key (w : Fin k → Bool × κ) (hw : w ∈ R ∪ S) (i : Fin k) : D := ⟨raw w i, hm w hw i⟩
  let flip (t : D → Fin q) (x : κ) := decide (readTable D 0 t x = 0)
  let bad (w : Fin k → Bool × κ) (c : Bool) := univ.filter fun t : D → Fin q =>
    ∀ i, Bool.xor (w i).1 (flip t (w i).2) = c
  have cap (w : Fin k → Bool × κ) (hw : w ∈ R ∪ S) (x : D) :
      (univ.filter fun i => key w hw i = x).card ≤ 2 := by
    simpa only [key, Subtype.ext_iff, raw] using hcap w hw x.val
  have bound (w : Fin k → Bool × κ) (hw : w ∈ R ∪ S) (c : Bool) (J : Finset (Fin k)) {u : ℝ}
      (h : ∀ i ∈ J, mass (compatible (q := q) (w i).1 c) ≤ u) :
      mass (bad w c) ≤ u ^ (J.image (key w hw)).card := by
    apply prescription_bound (key w hw) J (fun i => compatible (q := q) (w i).1 c) _ _ h
    intro t ht i _
    apply mem_compatible
    have he : Bool.xor (w i).1 (flip t (raw w i)) = c := (mem_filter.mp ht).2 i
    simpa only [flip, readTable, dif_pos (hm w hw i), key] using he
  have robust (w : Fin k → Bool × κ) (hw : w ∈ R) (c : Bool) :
      mass (bad w c) ≤ p ^ (k / 128) := by
    have hw' := mem_union_left S hw
    let J := univ.filter fun i => (w i).1 = !c
    have hrare (i : Fin k) (hi : i ∈ J) : mass (compatible (q := q) (w i).1 c) ≤ p := by
      have hbit : (w i).1 = !c := (mem_filter.mp hi).2
      have hne : (w i).1 ≠ c := by rw [hbit]; cases c <;> decide
      rw [compatible, if_neg hne, mass_zero_symbol]
    have hbits : k ≤ 64 * J.card := hbal w hw (!c)
    have hkeys := card_le_twice_keys (key w hw') J (cap w hw')
    exact (bound w hw' c J hrare).trans (pow_le_pow_of_le_one hp₀ hp₁ (by omega))
  have other (w : Fin k → Bool × κ) (hw : w ∈ S) (c : Bool) :
      mass (bad w c) ≤ (1 - p) ^ (k / 2) := by
    have hw' := mem_union_right R hw
    have hkeys := card_le_twice_keys (key w hw') univ (cap w hw')
    simp only [card_univ, Fintype.card_fin] at hkeys
    exact (bound w hw' c univ (fun i _ => mass_compatible hq (w i).1 c)).trans
      (pow_le_pow_of_le_one (sub_nonneg.mpr hp₁) (sub_le_self 1 hp₀) (by omega))
  have hu := (mass_union_le (failures R bad) (failures S bad)).trans
    (add_le_add (mass_failures_le R bad robust) (mass_failures_le S bad other))
  obtain ⟨t, ht⟩ := outside_of_mass_lt_one (hu.trans_lt hbudget)
  refine ⟨flip t, fun w hw c hall => ?_⟩
  have he : t ∈ bad w c := mem_filter.mpr ⟨mem_univ _, hall⟩
  rcases mem_union.mp hw with hr | hs
  · exact ht (mem_union_left _ (mem_failures hr he))
  · exact ht (mem_union_right _ (mem_failures hs he))

end E138
