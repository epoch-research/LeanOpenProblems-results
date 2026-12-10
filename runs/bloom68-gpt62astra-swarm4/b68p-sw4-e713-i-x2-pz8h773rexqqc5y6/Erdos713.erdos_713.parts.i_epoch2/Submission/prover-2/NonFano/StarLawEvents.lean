import Submission.NonFano.StarLawBase

/-! # Event calculus for the iid star law

A finite observable can be integrated by its fibers. For observables of two
or three *different* groups, the fibers are rectangles; thus arbitrary tests
on the observed values can be computed using the individual star marginals.
-/
namespace NonFano.StarTest
open Finset

section FiniteMass
variable {X Y I J : Type*} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]

open scoped Classical in
theorem mass_map (w : X → ℝ) (f : X → Y) (P : Y → Prop) :
    mass w (fun x => P (f x)) = ∑ y with P y, mass w (fun x => f x = y) := by
  classical
  unfold mass
  simp_rw [sum_filter (p := fun x => f x = _)]
  rw [sum_comm]; simp [sum_filter]

theorem mass_pos_iff (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (P : X → Prop) :
    0 < mass w P ↔ ∃ x, P x ∧ 0 < w x := by
  classical
  refine ⟨exists_of_mass_pos w, ?_⟩
  rintro ⟨x, hx, h⟩
  exact h.trans_le <| single_le_sum (fun a _ => hw a) (mem_filter.mpr ⟨mem_univ _, hx⟩)

theorem mass_mono_support (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) {P Q : X → Prop}
    (h : ∀ x, 0 < w x → P x → Q x) : mass w P ≤ mass w Q := by
  classical
  simp only [mass, sum_filter]; apply sum_le_sum; intro x _
  by_cases hp : P x <;> by_cases hq : Q x <;> simp [hp, hq, hw]
  exact le_of_not_gt fun hw' => hq (h x hw' hp)

theorem mass_or_le (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (P Q : X → Prop) :
    mass w (fun x => P x ∨ Q x) ≤ mass w P + mass w Q := by
  classical
  simp only [mass, sum_filter, ← sum_add_distrib]; apply sum_le_sum; intro x _
  by_cases hp : P x <;> by_cases hq : Q x <;> simp [hp, hq, hw]

theorem mass_add_not (w : X → ℝ) (P : X → Prop) : mass w P + mass w (fun x => ¬P x) = ∑ x, w x := by
  classical
  simp only [mass, sum_filter, ← sum_add_distrib]; apply sum_congr rfl; intro x _
  by_cases h : P x <;> simp [h]

/-- Marginalization to *any injective list of groups*. -/
theorem mass_pi_embed [DecidableEq I] (w : I → X → ℝ) (hw : ∀ i, ∑ x, w i x = 1)
    (e : J ↪ I) (P : J → X → Prop) :
    mass (fun a : I → X => ∏ i, w i (a i)) (fun a => ∀ j, P j (a (e j))) =
      ∏ j, mass (w (e j)) (P j) := by
  classical
  let A (t : I) (x : X) := ∀ j, e j = t → P j x
  have he : (fun a : I → X => ∀ j, P j (a (e j))) = (fun a => ∀ t, A t (a t)) := by
    funext a; apply propext
    exact ⟨fun h _ j hj => hj ▸ h j, fun h j => h _ j rfl⟩
  rw [he, mass_pi]
  calc
    _ = ∏ t : I, ∏ j, if e j = t then mass (w (e j)) (P j) else 1 := by
      apply prod_congr rfl; intro t _; by_cases h : ∃ j, e j = t
      · obtain ⟨j, rfl⟩ := h; simp [A]
      · simp [A, not_exists.mp h, mass_true, hw]
    _ = _ := by rw [prod_comm]; simp

end FiniteMass

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {r b : ℕ}

theorem prob_true (hZ : 0 < Z G) : prob G (fun _ : Sample r b V => True) = 1 := by
  simp [prob, sum_sampleWt G hZ]
theorem probStar_true (hZ : 0 < Z G) : probStar G (fun _ : Star b V => True) = 1 := by
  simp [probStar, sum_starWt G hZ]
theorem prob_not (hZ : 0 < Z G) (P : Sample r b V → Prop) : prob G (fun a => ¬P a) = 1 - prob G P := by
  have h := mass_add_not (sampleWt G) P
  change prob G P + prob G (fun a => ¬P a) = _ at h
  rw [sum_sampleWt G hZ] at h; linarith

theorem probStar_not (hZ : 0 < Z G) (P : Star b V → Prop) : probStar G (fun s => ¬P s) = 1 - probStar G P := by
  have h := mass_add_not (starWt G) P
  change probStar G P + probStar G (fun s => ¬P s) = _ at h
  rw [sum_starWt G hZ] at h; linarith

theorem prob_le_one (hZ : 0 < Z G) (P : Sample r b V → Prop) : prob G P ≤ 1 :=
  (prob_mono G (Q := fun _ => True) (fun _ _ => trivial)).trans_eq (prob_true G hZ)
theorem probStar_le_one (hZ : 0 < Z G) (P : Star b V → Prop) : probStar G P ≤ 1 :=
  (mass_mono _ (starWt_nonneg G) (Q := fun _ => True) (fun _ _ => trivial)).trans_eq (probStar_true G hZ)

theorem prob_or_le (P Q : Sample r b V → Prop) : prob G (fun a => P a ∨ Q a) ≤ prob G P + prob G Q :=
  mass_or_le _ (sampleWt_nonneg G) P Q
theorem probStar_or_le (P Q : Star b V → Prop) : probStar G (fun s => P s ∨ Q s) ≤ probStar G P + probStar G Q :=
  mass_or_le _ (starWt_nonneg G) P Q

theorem prob_pos_iff (P : Sample r b V → Prop) : 0 < prob G P ↔ ∃ a, P a ∧ 0 < sampleWt G a :=
  mass_pos_iff _ (sampleWt_nonneg G) P
theorem probStar_pos_iff (P : Star b V → Prop) : 0 < probStar G P ↔ ∃ s, P s ∧ 0 < starWt G s :=
  mass_pos_iff _ (starWt_nonneg G) P

theorem prob_mono_support {P Q : Sample r b V → Prop} (h : ∀ a, 0 < sampleWt G a → P a → Q a) :
    prob G P ≤ prob G Q := mass_mono_support _ (sampleWt_nonneg G) h

theorem prob_embed (hZ : 0 < Z G) {I : Type*} [Fintype I] (e : I ↪ Fin r) (P : I → Star b V → Prop) :
    prob G (fun a => ∀ i, P i (a (e i))) = ∏ i, probStar G (P i) :=
  mass_pi_embed (fun _ => starWt G) (fun _ => sum_starWt G hZ) e P

theorem prob_three (hZ : 0 < Z G) {i j k : Fin r} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (P Q R : Star b V → Prop) : prob G (fun a => P (a i) ∧ Q (a j) ∧ R (a k)) =
    probStar G P * probStar G Q * probStar G R := by
  classical
  let A (t : Fin r) (s : Star b V) := (t = i → P s) ∧ (t = j → Q s) ∧ (t = k → R s)
  have he : (fun a : Sample r b V => P (a i) ∧ Q (a j) ∧ R (a k)) = (fun a => ∀ t, A t (a t)) := by
    simp [A, forall_and]
  rw [he, prob_forall]; calc
    _ = ∏ t : Fin r, (if t = i then probStar G P else 1) * (if t = j then probStar G Q else 1) *
          (if t = k then probStar G R else 1) := by
      apply prod_congr rfl; intro t _; by_cases hi : t = i
      · subst t; simp [A, hij, hik]
      · by_cases hj : t = j
        · subst t; simp [A, hi, hjk]
        · by_cases hk : t = k
          · subst t; simp [A, hi, hj]
          · simp [A, hi, hj, hk, probStar_true G hZ]
    _ = _ := by simp only [prod_mul_distrib]; simp

open scoped Classical in
/-- Exact law of an arbitrary test on observables of two distinct groups. -/
theorem prob_two_map (hZ : 0 < Z G) {X Y : Type*} [Fintype X] [Fintype Y]
    {i j : Fin r} (hij : i ≠ j) (f : Star b V → X) (g : Star b V → Y) (P : X → Y → Prop) :
    prob G (fun a => P (f (a i)) (g (a j))) = ∑ t : X × Y with P t.1 t.2,
      probStar G (fun s => f s = t.1) * probStar G (fun s => g s = t.2) := by
  rw [show prob G (fun a => P (f (a i)) (g (a j))) = _ from
    mass_map (sampleWt G) (fun a => (f (a i), g (a j))) (fun t => P t.1 t.2)]
  apply sum_congr rfl; intro t _; simp only [Prod.ext_iff]
  exact prob_two G hZ hij (fun s => f s = t.1) (fun s => g s = t.2)

open scoped Classical in
/-- Three distinct groups; the test need not factor. -/
theorem prob_three_map (hZ : 0 < Z G) {X Y T : Type*} [Fintype X] [Fintype Y] [Fintype T]
    {i j k : Fin r} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (f : Star b V → X) (g : Star b V → Y) (h : Star b V → T) (P : X → Y → T → Prop) :
    prob G (fun a => P (f (a i)) (g (a j)) (h (a k))) = ∑ t : X × Y × T with P t.1 t.2.1 t.2.2,
      probStar G (fun s => f s = t.1) * probStar G (fun s => g s = t.2.1) *
        probStar G (fun s => h s = t.2.2) := by
  rw [show prob G (fun a => P (f (a i)) (g (a j)) (h (a k))) = _ from
    mass_map (sampleWt G) (fun a => (f (a i), g (a j), h (a k))) (fun t => P t.1 t.2.1 t.2.2)]
  apply sum_congr rfl; intro t _; simp only [Prod.ext_iff]
  exact prob_three G hZ hij hik hjk (fun s => f s = t.1) (fun s => g s = t.2.1) (fun s => h s = t.2.2)

end NonFano.StarTest
