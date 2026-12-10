import Submission.Basic

/-! # Finite uniform probability and random labels

`prob` is a ratio of cardinalities, and `avg` is a normalized finite sum. In particular
all event arguments below are just predicates on the *same* finite type of outcomes. -/

namespace EG.Random
noncomputable section
open Finset
open scoped BigOperators

variable {Ω I : Type*} [Fintype Ω]

open Classical in
/-- Uniform probability, as a real-valued proportion. -/
def prob (P : Ω → Prop) : ℝ := ((univ.filter P).card : ℝ) / Fintype.card Ω

/-- Expectation under the uniform weights `1 / Fintype.card Ω`. -/
def avg (f : Ω → ℝ) : ℝ := (∑ x, f x) / Fintype.card Ω

open Classical in
theorem prob_eq_avg (P : Ω → Prop) : prob P = avg (fun x => if P x then 1 else 0) := by
  simp [prob, avg]

theorem prob_nonneg (P : Ω → Prop) : 0 ≤ prob P := by unfold prob; positivity

theorem prob_mono {P Q : Ω → Prop} (h : ∀ x, P x → Q x) : prob P ≤ prob Q := by
  classical
  unfold prob; apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr (card_le_card ?_)
  intro x hx; exact mem_filter.mpr ⟨mem_univ _, h x (mem_filter.mp hx).2⟩

theorem prob_congr {P Q : Ω → Prop} (h : ∀ x, P x ↔ Q x) : prob P = prob Q :=
  congrArg prob (funext fun x => propext (h x))

@[simp] theorem prob_false : prob (fun _ : Ω => False) = 0 := by simp [prob]

@[simp] theorem prob_true [Nonempty Ω] : prob (fun _ : Ω => True) = 1 := by
  simp [prob, Fintype.card_ne_zero]

theorem prob_not [Nonempty Ω] (P : Ω → Prop) : prob (fun x => ¬ P x) = 1 - prob P := by
  classical
  rw [prob_eq_avg, prob_eq_avg]; unfold avg
  calc _ = (∑ x, (1 - if P x then (1:ℝ) else 0)) / Fintype.card Ω := by
             congr 1; apply sum_congr rfl; intro x _; by_cases hx : P x <;> simp [hx]
       _ = _ := by simp [sum_sub_distrib, sub_div, Fintype.card_ne_zero]

theorem prob_or_le (P Q : Ω → Prop) : prob (fun x => P x ∨ Q x) ≤ prob P + prob Q := by
  simp only [prob_eq_avg, avg, ← add_div, ← sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply sum_le_sum; intro x _; by_cases hp : P x <;> by_cases hq : Q x <;> simp [hp,hq]

/-- Finite union bound. Events can have arbitrary dependencies. -/
theorem prob_exists_le_sum (s : Finset I) (P : I → Ω → Prop) :
    prob (fun x => ∃ i ∈ s, P i x) ≤ ∑ i ∈ s, prob (P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [exists_mem_insert, sum_insert hi]
    exact (prob_or_le _ _).trans (add_le_add (le_refl _) ih)

/-- Existence once the union of all failures has proportion strictly less than one. -/
theorem exists_of_prob_not_lt_one [Nonempty Ω] {P : Ω → Prop}
    (h : prob (fun x => ¬ P x) < 1) : ∃ x, P x := by
  by_contra! hn
  rw [prob_congr (Q := fun _ => True) (fun x => iff_true_intro (hn x)), prob_true] at h
  exact lt_irrefl _ h

/-- Failure of a simultaneous specification, stated as the complement of a conjunction. -/
theorem prob_not_all_le_sum (s : Finset I) (P : I → Ω → Prop) {b : I → ℝ}
    (h : ∀ i ∈ s, prob (fun x => ¬ P i x) ≤ b i) :
    prob (fun x => ¬ ∀ i ∈ s, P i x) ≤ ∑ i ∈ s, b i := by
  calc _ = prob (fun x => ∃ i ∈ s, ¬ P i x) := prob_congr fun x => by push Not; rfl
       _ ≤ _ := prob_exists_le_sum s _
       _ ≤ _ := sum_le_sum h

theorem prob_good_of_bad_le [Nonempty Ω] {P : Ω → Prop} {b : ℝ} (h : prob (fun x => ¬ P x) ≤ b) :
    1-b ≤ prob P := by rw [prob_not] at h; linarith

theorem prob_all_ge [Nonempty Ω] (s : Finset I) (P : I → Ω → Prop) {b : ℝ}
    (h : ∀ i ∈ s, prob (fun x => ¬ P i x) ≤ b) : 1-s.card*b ≤ prob (fun x => ∀ i ∈ s, P i x) :=
  prob_good_of_bad_le (by simpa using prob_not_all_le_sum s P h)

theorem exists_all_of_sum_lt_one [Nonempty Ω] (s : Finset I) (P : I → Ω → Prop)
    {b : I → ℝ} (h : ∀ i ∈ s, prob (fun x => ¬ P i x) ≤ b i) (hs : ∑ i ∈ s, b i < 1) :
    ∃ x, ∀ i ∈ s, P i x := exists_of_prob_not_lt_one ((prob_not_all_le_sum s P h).trans_lt hs)

theorem avg_const_mul (k : ℝ) (f : Ω → ℝ) : avg (fun x => k * f x) = k * avg f := by
  simp only [avg, ← mul_sum, mul_div_assoc]

theorem avg_sum (s : Finset I) (f : I → Ω → ℝ) :
    avg (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, avg (f i) := by
  unfold avg; rw [sum_comm, sum_div]

theorem avg_mono {f g : Ω → ℝ} (h : ∀ x, f x ≤ g x) : avg f ≤ avg g := by
  unfold avg; gcongr with x; exact h x

/-- Finite Markov inequality, with a weak inequality in the failure event. -/
theorem prob_markov (f : Ω → ℝ) (hf : ∀ x, 0 ≤ f x) {a : ℝ} (ha : 0 < a) :
    prob (fun x => a ≤ f x) ≤ avg f / a := by
  apply (le_div_iff₀ ha).2; rw [mul_comm, prob_eq_avg, ← avg_const_mul]
  apply avg_mono; intro x; split_ifs with h
  · simpa using h
  · simpa using hf x

/-- Impose arbitrary tests *and* a cost bound by Markov and the union bound. In particular
`avg f` is the unconditioned mean on the very same finite outcome space. -/
theorem exists_all_and_cost [Nonempty Ω] (s : Finset I) (P : I → Ω → Prop) {b : I → ℝ}
    (h : ∀ i ∈ s, prob (fun x => ¬ P i x) ≤ b i) (f : Ω → ℝ) (hf : ∀ x, 0 ≤ f x) {a : ℝ}
    (ha : 0 < a) (hs : (∑ i ∈ s, b i) + avg f / a < 1) : ∃ x, (∀ i ∈ s, P i x) ∧ f x < a := by
  apply exists_of_prob_not_lt_one
  calc _ ≤ prob (fun x => (¬ ∀ i ∈ s, P i x) ∨ a ≤ f x) := by
            apply prob_mono; intro x hx; by_cases htst : ∀ i ∈ s, P i x
            · exact Or.inr (le_of_not_gt fun hlt => hx ⟨htst,hlt⟩)
            · exact Or.inl htst
       _ ≤ _ := prob_or_le _ _
       _ ≤ _ := add_le_add (prob_not_all_le_sum s P h) (prob_markov f hf ha)
       _ < _ := hs

variable {V : Type*} {m : ℕ}

/-- The sample in `S` whose labels are in `c`. Other tests on the labeling may use different
clusters and different (even overlapping) sets of labels. -/
def sample (S : Finset V) (c : Finset (Fin m)) (ω : V → Fin m) : Finset V :=
  S.filter fun x => ω x ∈ c

def density (c : Finset (Fin m)) : ℝ := (c.card : ℝ) / (m : ℝ)

theorem density_nonneg (c : Finset (Fin m)) : 0 ≤ density c := by unfold density; positivity

theorem density_le_one [NeZero m] (c : Finset (Fin m)) : density c ≤ 1 := by
  have hm : (0:ℝ) < m := by exact_mod_cast NeZero.pos m
  apply (div_le_iff₀ hm).2
  simpa using (Nat.cast_le (α := ℝ)).mpr (c.card_le_univ.trans_eq (Fintype.card_fin m))

@[simp] theorem density_singleton (i : Fin m) : density {i} = 1 / (m:ℝ) := by simp [density]

@[simp] theorem mem_sample {S : Finset V} {c : Finset (Fin m)} {ω : V → Fin m} {x : V} :
    x ∈ sample S c ω ↔ x ∈ S ∧ ω x ∈ c := mem_filter

theorem sample_subset (S : Finset V) (c : Finset (Fin m)) (ω : V → Fin m) : sample S c ω ⊆ S :=
  filter_subset _ _

theorem inter_sample [DecidableEq V] {Z S : Finset V} (h : Z ⊆ S) (c : Finset (Fin m))
    (ω : V → Fin m) : Z ∩ sample S c ω = sample Z c ω := by
  ext x; simp only [mem_inter, mem_sample]; exact ⟨fun q => ⟨q.1,q.2.2⟩,fun q => ⟨q.1,h q.1,q.2⟩⟩

variable [Fintype V] [DecidableEq V]

open Classical in
/-- The common denominator for all events of the full coloring (`m^|V|` equally weighted outcomes). -/
theorem prob_coloring (P : (V → Fin m) → Prop) :
    prob P = ((univ.filter P).card : ℝ) / (m:ℝ)^(Fintype.card V) := by
  simp [prob]

/-- Independence/product formula by expanding a product of finite sums. -/
theorem avg_prod_color (f : V → Fin m → ℝ) :
    avg (fun ω : V → Fin m => ∏ x, f x (ω x)) = ∏ x, avg (f x) := by
  classical
  simp only [avg, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, ← Fintype.prod_sum,
    prod_div_distrib, prod_const, card_univ]

/-- Exact uniform probability remains unchanged when observing only labels on a cluster.
The unused labels are averaged out (no conditioning). -/
theorem prob_restrict [NeZero m] (S : Finset V) (P : (S → Fin m) → Prop) :
    prob (fun ω : V → Fin m => P (fun x : S => ω x)) = prob P := by
  classical
  let e := Equiv.piEquivPiSubtypeProd (fun x => x ∈ S) (fun _ : V => Fin m)
  let B := {x : V // ¬ x ∈ S} → Fin m
  have he : (∑ ω : V → Fin m, if P (fun x : S => ω x) then (1:ℝ) else 0) =
      ∑ q : (S → Fin m) × B, if P q.1 then 1 else 0 :=
    e.sum_comp (fun q => if P q.1 then (1:ℝ) else 0)
  classical
  rw [prob_eq_avg, prob_eq_avg]; unfold avg
  rw [he, Fintype.sum_prod_type, Fintype.card_congr e, Fintype.card_prod]
  change (∑ x : S → Fin m, ∑ _y : B, if P x then (1:ℝ) else 0) / _ = _
  simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum, Nat.cast_mul]
  field_simp [B, Fintype.card_ne_zero]
  exact mul_comm _ _

end
end EG.Random
