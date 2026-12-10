import Mathlib

/-!
# Dependent random choice with triples

Given a finite bipartite relation represented by `N : X → Finset Y`, we pick
three vertices of `Y` (with replacement), and remove a single `X`-vertex
of each ordered triple of common neighbours having too few extensions.
The exact cube-moment estimate gives a set all of whose triples are rich.
-/

namespace Erdos713.DRC

open Finset
open scoped BigOperators Classical

abbrev Triple (X : Type*) := X × X × X

/-- The ordered triples, with repetitions, of elements of `s`. -/
def cube {X : Type*} (s : Finset X) : Finset (Triple X) := s ×ˢ (s ×ˢ s)

@[simp] theorem mem_cube {X : Type*} (s : Finset X) (t : Triple X) :
    t ∈ cube s ↔ t.1 ∈ s ∧ t.2.1 ∈ s ∧ t.2.2 ∈ s := by simp [cube]

@[simp] theorem card_cube {X : Type*} (s : Finset X) : (cube s).card = s.card ^ 3 := by
  simp [cube]; ring

/-- Common neighbours of three `X`-vertices. -/
noncomputable def common {X Y : Type*} (N : X → Finset Y) (t : Triple X) : Finset Y :=
  N t.1 ∩ N t.2.1 ∩ N t.2.2

@[simp] theorem mem_common {X Y : Type*} (N : X → Finset Y) (t : Triple X) (y : Y) :
    y ∈ common N t ↔ y ∈ N t.1 ∧ y ∈ N t.2.1 ∧ y ∈ N t.2.2 := by
  simp [common]

variable {X Y : Type*} [Fintype X] [Fintype Y]

private theorem incidence_count {A B : Type*} [Fintype B] [DecidableEq B] (s : Finset A)
    (Z : A → Finset B) :
    ∑ b : B, (s.filter fun a => b ∈ Z a).card = ∑ a ∈ s, (Z a).card := by
  have h : ∀ a, univ.filter (· ∈ Z a) = Z a := fun a => by ext; simp
  simpa only [bipartiteAbove, bipartiteBelow, h] using
    (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := s) (t := univ)
      (fun a b => b ∈ Z a)).symm

private noncomputable def pool (N : X → Finset Y) (u : Triple Y) : Finset X :=
  univ.filter fun x => u ∈ cube (N x)

private noncomputable def bad (N : X → Finset Y) (h : ℕ) : Finset (Triple X) :=
  univ.filter fun t => (common N t).card < h

private noncomputable def culprits (N : X → Finset Y) (h : ℕ) (u : Triple Y) : Finset (Triple X) :=
  (bad N h).filter fun t => u ∈ cube (common N t)

private theorem sum_pool_card (N : X → Finset Y) :
    ∑ u : Triple Y, (pool N u).card = ∑ x, (N x).card ^ 3 := by
  simpa [pool] using incidence_count univ (fun x => cube (N x))

private theorem sum_culprits_card_le (N : X → Finset Y) (h : ℕ) :
    ∑ u : Triple Y, (culprits N h u).card ≤ Fintype.card X ^ 3 * h ^ 3 := by
  calc
    ∑ u : Triple Y, (culprits N h u).card = ∑ t ∈ bad N h, (cube (common N t)).card :=
      by simpa only [culprits] using incidence_count (bad N h) (fun t => cube (common N t))
    _ ≤ ∑ _t ∈ bad N h, h ^ 3 := by
      apply sum_le_sum; intro t ht
      rw [card_cube]; apply Nat.pow_le_pow_left
      exact (mem_filter.mp ht).2.le
    _ = (bad N h).card * h ^ 3 := by simp
    _ ≤ Fintype.card (Triple X) * h ^ 3 :=
      Nat.mul_le_mul_right _ (card_le_univ (bad N h))
    _ = Fintype.card X ^ 3 * h ^ 3 := by simp [Triple, pow_succ, mul_assoc]

/-- Finite dependent random choice, in its degree-moment form. `S` consists of
vertices on the left. Every triple of `S`, including triples with repeated
vertices, has at least `h` common neighbours on the right. -/
theorem rich_triples_of_moment (N : X → Finset Y) (M h : ℕ)
    (hm : Fintype.card Y ^ 3 * M + Fintype.card X ^ 3 * h ^ 3 < ∑ x, (N x).card ^ 3) :
    ∃ S : Finset X, M < S.card ∧
      ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, h ≤ (common N (a,b,c)).card := by
  have hex : ∃ u : Triple Y, M + (culprits N h u).card < (pool N u).card := by
    by_contra! H
    have htot := sum_le_sum (s := (univ : Finset (Triple Y))) (fun u _ => H u)
    rw [sum_pool_card, sum_add_distrib] at htot
    have hM : (∑ _ : Triple Y, M) = Fintype.card Y ^ 3 * M := by
      simp [Triple, pow_succ, mul_assoc]
    rw [hM] at htot
    have := sum_culprits_card_le N h
    omega
  obtain ⟨u, hu⟩ := hex
  let T := (culprits N h u).image Prod.fst
  refine ⟨pool N u \ T, ?_, ?_⟩
  · have hT : T.card ≤ (culprits N h u).card := card_image_le
    have hs := card_le_card_sdiff_add_card (s := pool N u) (t := T)
    omega
  · intro a ha b hb c hc
    by_contra! hf
    have ha' := mem_sdiff.mp ha
    have hb' := (mem_sdiff.mp hb).1
    have hc' := (mem_sdiff.mp hc).1
    have ht : (a,b,c) ∈ culprits N h u := by
      simp only [culprits, bad, mem_filter, mem_univ, true_and, hf, mem_cube, mem_common]
      simp only [pool, mem_filter, mem_univ, true_and, mem_cube] at ha' hb' hc'
      tauto
    exact ha'.2 (mem_image_of_mem Prod.fst ht)

/-- Finite dependent random choice, in its edge-count form. -/
theorem rich_triples_of_edges (N : X → Finset Y) (M h : ℕ)
    (he : Fintype.card X ^ 2 * (Fintype.card Y ^ 3 * M + Fintype.card X ^ 3 * h ^ 3)
        < (∑ x, (N x).card)^3) :
    ∃ S : Finset X, M < S.card ∧
      ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, h ≤ (common N (a,b,c)).card := by
  apply rich_triples_of_moment N M h
  have hJ : (∑ x, (N x).card)^3 ≤ Fintype.card X ^ 2 * (∑ x, (N x).card ^ 3) := by
    simpa only [card_univ, Nat.cast_id] using
      pow_sum_le_card_mul_sum_pow (s := (univ : Finset X)) (f := (fun x => (N x).card))
        (fun x _ => Nat.zero_le _) 2
  exact lt_of_mul_lt_mul_left' (he.trans_le hJ)


open Filter

universe u v

/-- If the total number of edges is bounded below by a fixed positive multiple
of `n ^ s` for `s > 5/3`, the finite triple extraction works for all large `n`.
Its threshold depends only on `M, h, k, s`, and not on the vertex types, the
relation, or an upper bound on its maximum degree. -/
theorem rich_triples_large (M h : ℕ) {k s : ℝ} (hk : 0 < k) (hs : 5/3 < s) :
    ∀ᶠ n : ℕ in atTop, ∀ (A : Type u) (B : Type v) [Fintype A] [Fintype B]
      (N : A → Finset B), Fintype.card A ≤ n → Fintype.card B ≤ n →
      k * (n : ℝ)^s ≤ ((∑ x, (N x).card : ℕ) : ℝ) →
      ∃ S : Finset A, M < S.card ∧
        ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, h ≤ (common N (a,b,c)).card := by
  have htop : Tendsto (fun n : ℕ => k^3 * (n : ℝ)^(s*3-5)) atTop atTop :=
    Tendsto.const_mul_atTop (pow_pos hk _) ((tendsto_rpow_atTop (by linarith)).comp
      tendsto_natCast_atTop_atTop)
  filter_upwards [htop.eventually <| eventually_gt_atTop ((M : ℝ) + (h : ℝ)^3),
    eventually_gt_atTop (0 : ℕ)] with n hn hn₀
  intro A B _ _ N hA hB he
  apply rich_triples_of_edges N M h
  refine lt_of_le_of_lt (show Fintype.card A ^ 2 * _ ≤ n^2 * (n^3*M + n^3*h^3) by gcongr) ?_
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn₀
  have hpow : (n : ℝ)^5 * (n:ℝ)^(s*3-5) = ((n : ℝ)^s)^3 := by
    rw [← Real.rpow_natCast _ 5, ← Real.rpow_add hp, ← Real.rpow_mul_natCast hp.le]
    congr 1; norm_num
  have hh : (n : ℝ)^2 * ((n : ℝ)^3 * M + (n : ℝ)^3 * (h:ℝ)^3) <
      (((∑ x, (N x).card : ℕ) : ℝ))^3 := calc
    _ = (n : ℝ)^5 * ((M : ℝ)+(h:ℝ)^3) := by ring
    _ < (n:ℝ)^5 * (k^3 * (n:ℝ)^(s*3-5)) := mul_lt_mul_of_pos_left hn (pow_pos hp 5)
    _ = k^3 * ((n:ℝ)^5 * (n:ℝ)^(s*3-5)) := by ring
    _ = (k * (n:ℝ)^s)^3 := by rw [hpow, mul_pow]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) he 3
  exact_mod_cast hh

end Erdos713.DRC
