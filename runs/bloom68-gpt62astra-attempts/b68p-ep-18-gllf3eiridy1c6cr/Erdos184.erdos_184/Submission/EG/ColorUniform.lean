import Mathlib

/-!
# Uniform finite colorings: counting, independence, and collisions

In `EG.Color`, `prob P` is the fraction of the finite type of outcomes satisfying `P`.
The outcome type for a coloring is just `V → K`. Take `V := ↥U` for a finite ground
set `U`, and `K := Fin M` for `M` colors. All expectations are mathlib's finite `𝔼`.

`expect_prod_of_disjoint` and `prob_all_of_disjoint` apply to arbitrary tests on
disjoint coordinate sets. In contrast, `expect_collisions` does **not** require pairs
to be disjoint, nor even different from other indexed pairs.
-/

namespace EG.Color
noncomputable section
open Finset
open scoped BigOperators

variable {Ω V K ι : Type*}

section Counting
variable [Fintype Ω]

/-- Fraction of the uniform outcome space satisfying `P`. -/
def prob (P : Ω → Prop) : ℝ := open scoped Classical in 𝔼 x, if P x then (1 : ℝ) else 0

theorem prob_eq_card_div (P : Ω → Prop) [DecidablePred P] :
    prob P = ((univ.filter P).card : ℝ) / Fintype.card Ω := by
  rw [prob, Fintype.expect_eq_sum_div_card, natCast_card_filter]
  congr!

/-- Convert any probability bound in this API to a bound on the number of outcomes. -/
theorem card_le_of_prob_le [Nonempty Ω] {P : Ω → Prop} [DecidablePred P] {u : ℝ} (h : prob P ≤ u) :
    ((univ.filter P).card : ℝ) ≤ (Fintype.card Ω : ℝ) * u := by
  rw [prob_eq_card_div, div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)] at h
  simpa only [mul_comm] using h

theorem prob_congr {P Q : Ω → Prop} (h : ∀ x, P x ↔ Q x) : prob P = prob Q :=
  congrArg prob (funext fun x => propext (h x))

theorem prob_mono {P Q : Ω → Prop} (h : ∀ x, P x → Q x) : prob P ≤ prob Q := by
  apply expect_le_expect
  intro x _
  by_cases hx : P x <;> simp [hx, h x, apply_ite]

theorem prob_nonneg (P : Ω → Prop) : 0 ≤ prob P :=
  expect_nonneg fun _ _ => by positivity

theorem prob_le_one [Nonempty Ω] (P : Ω → Prop) : prob P ≤ 1 :=
  Finset.expect_le univ_nonempty fun _ _ => by split_ifs <;> norm_num

theorem exists_not_of_prob_lt_one [Nonempty Ω] {P : Ω → Prop} (h : prob P < 1) : ∃ x, ¬ P x := by
  by_contra! hall
  simp [prob, hall] at h

theorem prob_or_le (P Q : Ω → Prop) : prob (fun x => P x ∨ Q x) ≤ prob P + prob Q := by
  unfold prob
  rw [← expect_add_distrib]
  apply expect_le_expect
  intro x _
  by_cases hp : P x <;> by_cases hq : Q x <;> norm_num [hp, hq]

/-- Union bound with arbitrary finite test indices; tests may coincide or overlap. -/
theorem prob_exists_le_sum (I : Finset ι) (P : ι → Ω → Prop) :
    prob (fun x => ∃ i ∈ I, P i x) ≤ ∑ i ∈ I, prob (P i) := by
  classical
  unfold prob
  rw [← expect_sum_comm]
  apply expect_le_expect
  intro x _
  rw [sum_boole]
  split_ifs with h
  · obtain ⟨i, hi, hip⟩ := h
    exact_mod_cast card_pos.mpr ⟨i, mem_filter.mpr ⟨hi, hip⟩⟩
  · positivity

/-- Uniform per-test error budget. -/
theorem prob_exists_le_card_mul (I : Finset ι) (P : ι → Ω → Prop) {u : ℝ}
    (hu : ∀ i ∈ I, prob (P i) ≤ u) : prob (fun x => ∃ i ∈ I, P i x) ≤ I.card * u :=
  (prob_exists_le_sum I P).trans ((sum_le_sum hu).trans_eq (by simp))

open scoped Classical in
/-- Direct outcome-count version of the indexed union bound. -/
theorem card_exists_le [Nonempty Ω] (I : Finset ι) (P : ι → Ω → Prop) {u : ι → ℝ}
    (hu : ∀ i ∈ I, prob (P i) ≤ u i) :
    ((univ.filter fun x => ∃ i ∈ I, P i x).card : ℝ) ≤
      (Fintype.card Ω : ℝ) * ∑ i ∈ I, u i :=
  card_le_of_prob_le (P := fun x => ∃ i ∈ I, P i x) ((prob_exists_le_sum I P).trans (sum_le_sum hu))

/-- First-moment method in existence form. -/
theorem exists_avoid [Nonempty Ω] (I : Finset ι) (P : ι → Ω → Prop) {u : ι → ℝ}
    (hu : ∀ i ∈ I, prob (P i) ≤ u i) (h : ∑ i ∈ I, u i < 1) :
    ∃ x, ∀ i ∈ I, ¬ P i x := by
  obtain ⟨x, hx⟩ := exists_not_of_prob_lt_one ((prob_exists_le_sum I P).trans_lt
    ((sum_le_sum hu).trans_lt h))
  exact ⟨x, fun i hi hip => hx ⟨i, hi, hip⟩⟩

/-- Markov for an event on which `X ≥ t`. Useful also for exponential moments. -/
theorem prob_le_expect_div {P : Ω → Prop} (X : Ω → ℝ) (hX : ∀ x, 0 ≤ X x)
    {t : ℝ} (ht : 0 < t) (h : ∀ x, P x → t ≤ X x) : prob P ≤ (𝔼 x, X x) / t := by
  rw [le_div_iff₀ ht, prob, Finset.expect_mul]
  apply expect_le_expect
  intro x _
  by_cases hx : P x <;> simp [hx, h x, hX x]

/-- Number of passed tests, retaining multiplicity through the test index. -/
def hits (I : Finset ι) (P : ι → Ω → Prop) (x : Ω) : ℕ :=
  open scoped Classical in (I.filter fun i => P i x).card

omit [Fintype Ω] in
/-- Unpack `hits` using any chosen decision procedure for the test. -/
theorem hits_eq_card_filter (I : Finset ι) (P : ι → Ω → Prop) (x : Ω)
    [DecidablePred (fun i => P i x)] : hits I P x = (I.filter fun i => P i x).card := by
  unfold hits
  congr!

theorem expect_hits (I : Finset ι) (P : ι → Ω → Prop) :
    (𝔼 x, (hits I P x : ℝ)) = ∑ i ∈ I, prob (P i) := by
  simp only [hits, natCast_card_filter, prob, expect_sum_comm]

end Counting

section Independence
variable [Fintype V] [DecidableEq V] [Fintype K] [Nonempty K]

omit [Nonempty K] in
open scoped Classical in
/-- Expectation over all colorings splits into independent averages on `S` and its complement. -/
theorem expect_split (S : Set V) (F : (S → K) → (↥(Sᶜ : Set V) → K) → ℝ) :
    (𝔼 c : V → K, F (fun x => c x) (fun y => c y)) = 𝔼 a, 𝔼 b, F a b := by
  let e := Equiv.piEquivPiSubtypeProd (· ∈ S) (fun _ => K)
  exact (Fintype.expect_equiv e _ (fun p => F p.1 p.2) fun _ => rfl).trans
    (Finset.expect_product' univ univ F)

open scoped Classical in
private theorem expect_split_mul (S : Set V) (a : (S → K) → ℝ) (b : (↥(Sᶜ : Set V) → K) → ℝ) :
    (𝔼 c : V → K, a (fun x => c x) * b (fun y => c y)) =
      (𝔼 c : V → K, a (fun x => c x)) * 𝔼 c : V → K, b (fun y => c y) := by
  rw [expect_split S (fun x y => a x * b y), ← Fintype.expect_mul_expect,
    expect_split S (fun x _ => a x), expect_split S (fun _ y => b y)]
  simp only [Fintype.expect_const]

/-- Independence of arbitrary real statistics on two disjoint supports. -/
theorem expect_mul_of_disjoint {S T : Finset V} {f g : (V → K) → ℝ}
    (hd : Disjoint S T) (hf : DependsOn f S) (hg : DependsOn g T) :
    (𝔼 c, f c * g c) = (𝔼 c, f c) * 𝔼 c, g c := by
  have hg' : DependsOn g (S : Set V)ᶜ := hg.mono fun _ ht hs => disjoint_left.mp hd hs ht
  obtain ⟨a, rfl⟩ := dependsOn_iff_exists_comp.mp hf
  obtain ⟨b, rfl⟩ := dependsOn_iff_exists_comp.mp hg'
  exact expect_split_mul (S : Set V) a b

/-- Product rule for any finite family of statistics on pairwise disjoint supports. -/
theorem expect_prod_of_disjoint (I : Finset ι) (D : ι → Finset V) (f : ι → (V → K) → ℝ)
    (hd : (I : Set ι).PairwiseDisjoint D) (hf : ∀ i ∈ I, DependsOn (f i) (D i)) :
    (𝔼 c, ∏ i ∈ I, f i c) = ∏ i ∈ I, 𝔼 c, f i c := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    rw [coe_insert, Set.pairwiseDisjoint_insert_of_notMem hi] at hd
    have hf' : ∀ j ∈ I, DependsOn (f j) (D j) := fun j hj => hf j (mem_insert_of_mem hj)
    have hdep : DependsOn (fun c => ∏ j ∈ I, f j c) (I.biUnion D : Finset V) := by
      intro x y hxy
      exact prod_congr rfl fun j hj => hf' j hj fun v hv => hxy v (mem_biUnion.mpr ⟨j,hj,hv⟩)
    have hdis : Disjoint (D i) (I.biUnion D) := (disjoint_biUnion_right ..).mpr hd.2
    simp only [prod_insert hi]
    rw [expect_mul_of_disjoint hdis (hf i (mem_insert_self ..)) hdep, ih hd.1 hf']

theorem prob_and_of_disjoint {S T : Finset V} {P Q : (V → K) → Prop}
    (hd : Disjoint S T) (hP : DependsOn P S) (hQ : DependsOn Q T) :
    prob (fun c => P c ∧ Q c) = prob P * prob Q := by
  classical
  unfold prob
  rw [← expect_mul_of_disjoint hd (fun _ _ h => if_congr (hP h).to_iff rfl rfl)
    (fun _ _ h => if_congr (hQ h).to_iff rfl rfl)]
  apply expect_congr rfl
  intro c _
  by_cases hp : P c <;> by_cases hq : Q c <;> simp [hp, hq]

theorem prob_all_of_disjoint (I : Finset ι) (D : ι → Finset V) (P : ι → (V → K) → Prop)
    (hd : (I : Set ι).PairwiseDisjoint D) (hP : ∀ i ∈ I, DependsOn (P i) (D i)) :
    prob (fun c => ∀ i ∈ I, P i c) = ∏ i ∈ I, prob (P i) := by
  classical
  unfold prob
  rw [← expect_prod_of_disjoint I D _ hd
    (fun i hi _ _ h => if_congr (hP i hi h).to_iff rfl rfl)]
  apply expect_congr rfl
  intro c _
  by_cases h : ∀ i ∈ I, P i c
  · exact (if_pos h).trans (Finset.prod_eq_one fun i hi => if_pos (h i hi)).symm
  · rw [if_neg h]
    push Not at h
    obtain ⟨i, hi, hip⟩ := h
    exact (Finset.prod_eq_zero hi (if_neg hip)).symm

/-- The value at any one coordinate is uniform on the palette. -/
theorem expect_eval (v : V) (f : K → ℝ) : (𝔼 c : V → K, f (c v)) = 𝔼 a, f a := by
  let e := Equiv.funSplitAt v K
  calc
    _ = 𝔼 p : K × ({w // w ≠ v} → K), f p.1 := Fintype.expect_equiv e _ _ fun _ => rfl
    _ = _ := by
      simpa only [univ_product_univ, Fintype.expect_const] using
        (Finset.expect_product' univ univ (fun a (_ : {w // w ≠ v} → K) => f a))

omit [Fintype V] [DecidableEq V] [Fintype K] [Nonempty K] in
/-- Evaluation tests, including equality and palette membership, use one coordinate. -/
theorem dependsOn_eval {β : Type*} (v : V) (f : K → β) :
    DependsOn (fun c : V → K => f (c v)) ({v} : Finset V) :=
  fun _ _ h => congrArg f (h v (mem_singleton_self v))

theorem prob_eval (v : V) (P : K → Prop) : prob (fun c : V → K => P (c v)) = prob P := by
  classical
  exact expect_eval v (fun a => if P a then 1 else 0)

/-- The sampling rate for a group of palette entries; any rational `r/M ∈ [0,1]`
can be obtained with `r` entries in `Fin M`, `M > 0`. -/
def rate (A : Finset K) : ℝ := (A.card : ℝ) / Fintype.card K

/-- Realize an arbitrary prescribed rational sampling density by grouping colors. -/
theorem exists_palette {r M : ℕ} (hr : r ≤ M) :
    ∃ A : Finset (Fin M), A.card = r ∧ rate A = (r : ℝ) / M := by
  obtain ⟨A, _, hA⟩ := Finset.exists_subset_card_eq (s := (univ : Finset (Fin M))) (by simpa using hr)
  exact ⟨A, hA, by simp [rate, hA]⟩

theorem prob_mem (v : V) (A : Finset K) : prob (fun c : V → K => c v ∈ A) = rate A := by
  classical
  rw [prob_eval v (· ∈ A), prob_eq_card_div]; simp [rate]

theorem prob_eq_color (v : V) (a : K) :
    prob (fun c : V → K => c v = a) = 1 / (Fintype.card K : ℝ) := by
  simpa [rate] using prob_mem v ({a} : Finset K)

/-- Sum over the color at `v` without losing a factor `#K`: each outside test is
independent of that coordinate. -/
theorem prob_at_color (v : V) {S : Finset V} (hv : v ∉ S) (P : K → (V → K) → Prop)
    (hP : ∀ a, DependsOn (P a) S) :
    prob (fun c => P (c v) c) = ∑ a, (1 / (Fintype.card K : ℝ)) * prob (P a) := by
  classical
  have hd : Disjoint ({v} : Finset V) S := by simpa using hv
  have he (a : K) := prob_and_of_disjoint hd (dependsOn_eval v (· = a)) (hP a)
  simp only [prob_eq_color] at he
  simp_rw [← he]
  unfold prob
  rw [← expect_sum_comm]
  apply expect_congr rfl
  intro c _
  rw [Finset.sum_eq_single (c v)]
  · simp
  · intro a _ ha
    simp [Ne.symm ha]
  · simp

theorem prob_same_color {v w : V} (h : v ≠ w) :
    prob (fun c : V → K => c w = c v) = 1 / (Fintype.card K : ℝ) := by
  have he := prob_at_color (K := K) v (S := {w}) (by simpa using h)
    (fun a c => c w = a) (fun a => dependsOn_eval w (· = a))
  rw [he]; simp only [prob_eq_color, sum_const, card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp

/-- Expected number of indexed same-color pairs. Only the two ends of *each* pair
must differ. Different indices may share endpoints, or specify the same pair. -/
theorem expect_collisions (I : Finset ι) (x y : ι → V) (hne : ∀ i ∈ I, x i ≠ y i) :
    (𝔼 c : V → K, (hits I (fun i c => c (x i) = c (y i)) c : ℝ)) =
      (I.card : ℝ) / Fintype.card K := by
  rw [expect_hits]
  calc
    _ = ∑ _i ∈ I, 1 / (Fintype.card K : ℝ) := sum_congr rfl fun i hi =>
      prob_same_color (hne i hi).symm
    _ = _ := by simp [div_eq_mul_inv]

/-- Markov bound for the number of same-color pairs. -/
theorem prob_many_collisions (I : Finset ι) (x y : ι → V) (hne : ∀ i ∈ I, x i ≠ y i)
    {B : ℝ} (hB : 0 < B) :
    prob (fun c : V → K => B ≤ (hits I (fun i c => c (x i) = c (y i)) c : ℝ)) ≤
      (I.card : ℝ) / Fintype.card K / B := by
  rw [← expect_collisions (K := K) I x y hne]
  exact prob_le_expect_div _ (fun _ => Nat.cast_nonneg _) hB (fun _ h => h)

/-- Survival probability of an edge: adjacent edges must not be treated as independent. -/
theorem prob_both_mem (A : Finset K) {v w : V} (h : v ≠ w) :
    prob (fun c : V → K => c v ∈ A ∧ c w ∈ A) = rate A ^ 2 := by
  rw [prob_and_of_disjoint (S := {v}) (T := {w}) (by simpa using h)
    (dependsOn_eval v (· ∈ A)) (dependsOn_eval w (· ∈ A)), prob_mem, prob_mem, sq]

/-- All indicated endpoints of a fixed matching survive independently in pairs. -/
theorem prob_matching (I : Finset ι) (x y : ι → V) (A : Finset K)
    (hne : ∀ i ∈ I, x i ≠ y i)
    (hd : (I : Set ι).PairwiseDisjoint fun i => ({x i, y i} : Finset V)) :
    prob (fun c : V → K => ∀ i ∈ I, c (x i) ∈ A ∧ c (y i) ∈ A) = (rate A ^ 2) ^ I.card := by
  rw [prob_all_of_disjoint I _ _ hd (fun i _ _ _ h => by
    rw [h (x i) (by simp), h (y i) (by simp)])]
  exact (prod_congr rfl fun i hi => prob_both_mem A (hne i hi)).trans (prod_const _)

end Independence
end
end EG.Color
