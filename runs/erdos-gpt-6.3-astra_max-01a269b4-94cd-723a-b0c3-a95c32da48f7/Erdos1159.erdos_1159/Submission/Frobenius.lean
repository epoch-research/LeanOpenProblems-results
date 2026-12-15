import Submission.Affine

/-!
# Blocking sets from Frobenius graphs

In the dual affine model with ordinary field multiplication, one can
obtain a bound which does not depend on the extension degree.
-/

namespace Erdos1159.Affine

open Label

variable {K : Type} [Field K] [Fintype K]

private def graph (p : ℕ) (a : K) : Set (Label K) :=
  Set.range fun m => pair m (a * m ^ p)

private def test (l : Label K) : Set (Label K) := {s | On (· * ·) s l}

private def lineMap (p : ℕ) (a x m : K) := m * x + a * m ^ p

omit [Fintype K] in
private theorem affine_mem {x y a : K} {p : ℕ}
    (h : ∃ m, lineMap p a x m = y) : (graph p a ∩ test (pair x y)).Nonempty := by
  obtain ⟨m, hm⟩ := h
  exact ⟨_, ⟨m, rfl⟩, Eq.symm hm⟩

private theorem affine_le {x y a : K} {p : ℕ} :
    (graph p a ∩ test (pair x y)).ncard ≤ {m | lineMap p a x m = y}.ncard := by
  refine le_trans (Set.ncard_le_ncard ?_) (Set.ncard_image_le
    (f := fun m => pair m (a * m ^ p)))
  rintro _ ⟨⟨m,rfl⟩, hm⟩
  exact ⟨m, Eq.symm hm, rfl⟩

private theorem affine_unique {x a : K} {p : ℕ} (y : K)
    (h : Function.Injective (lineMap p a x)) :
    (graph p a ∩ test (pair x y)).ncard ≤ 1 := by
  refine affine_le.trans ((Set.ncard_le_one (Set.toFinite _)).mpr ?_)
  intro m hm n hn
  exact h (Eq.trans hm (Eq.symm hn))

omit [Fintype K] in
private theorem at_side (a m : K) (p : ℕ) :
    graph p a ∩ test (side m) = {pair m (a * m ^ p)} := by
  ext t
  constructor
  · rintro ⟨⟨n,rfl⟩, hn⟩
    change n = m at hn
    rw [hn]; rfl
  · rintro rfl
    exact ⟨⟨_, rfl⟩, rfl⟩

omit [Fintype K] in
private theorem at_tip (a : K) (p : ℕ) : graph p a ∩ test tip = ∅ := by
  refine Set.eq_empty_of_forall_notMem ?_
  rintro _ ⟨⟨m,rfl⟩, hm⟩
  exact hm

/-- Add a single point of type `side` to meet the remaining lines. -/
private theorem complete (S : Set (Label K)) (C : ℕ) (hc : 1 ≤ C)
    (h₁ : ∀ x y : K, x ≠ 0 → (S ∩ test (pair x y)).Nonempty ∧
      (S ∩ test (pair x y)).ncard ≤ C)
    (h₂ : ∀ y : K, (S ∩ test (pair 0 y)).ncard < C)
    (h₃ : ∀ m : K, (S ∩ test (side m)).Nonempty ∧ (S ∩ test (side m)).ncard ≤ C)
    (h₄ : S ∩ test tip = ∅) :
    ∃ T : Set (Label K), ∀ l, 1 ≤ (T ∩ test l).ncard ∧ (T ∩ test l).ncard ≤ C := by
  refine ⟨insert (side 0) S, fun l => ?_⟩
  by_cases h : side 0 ∈ test l
  · rw [Set.insert_inter_of_mem h]
    refine ⟨(Set.ncard_pos (Set.toFinite _)).mpr (Set.insert_nonempty _ _),
      (Set.ncard_insert_le _ _).trans ?_⟩
    cases l with
    | pair x y =>
      change (0 : K) = x at h
      subst x
      exact h₂ y
    | side => exact False.elim h
    | tip => simpa [h₄] using hc
  · rw [Set.insert_inter_of_notMem h]
    rw [show ∀ U : Set (Label K), 1 ≤ U.ncard ↔ U.Nonempty from
      fun _ => Set.ncard_pos (Set.toFinite _)]
    cases l with
    | pair x y => exact h₁ x y (fun hx => h (Eq.symm hx))
    | side m => exact h₃ m
    | tip => exact (h trivial).elim

variable {p : ℕ} [hp : Fact p.Prime] [CharP K p]

omit [CharP K p] in
open Polynomial in
private theorem affine_bound {a : K} (ha : a ≠ 0) (x y : K) :
    (graph p a ∩ test (pair x y)).ncard ≤ p := by
  classical
  let F : K[X] := C a * X ^ p + (X * C x - C y)
  have hdeg : F.natDegree = p := by
    unfold F
    rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_C_mul ha, natDegree_X_pow]
    rw [natDegree_C_mul ha, natDegree_X_pow]
    refine lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt ?_ ?_)
    · refine lt_of_le_of_lt natDegree_mul_le ?_
      simpa using hp.out.one_lt
    · simpa using hp.out.pos
  have hF : F ≠ 0 := fun h => by
    rw [h, natDegree_zero] at hdeg
    exact hp.out.ne_zero hdeg.symm
  refine affine_le.trans (le_trans (Set.ncard_le_ncard
    (t := (↑F.roots.toFinset : Set K)) ?_) ?_)
  · intro m hm
    change m * x + a * m ^ p = y at hm
    rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hF, IsRoot.def]
    simp only [F, eval_add, eval_sub, eval_mul, eval_C, eval_pow, eval_X]
    linear_combination hm
  · rw [Set.ncard_coe_finset]
    exact (Multiset.toFinset_card_le _).trans ((card_roots' F).trans hdeg.le)

omit [Fintype K] in
private theorem injective_zero {a : K} (ha : a ≠ 0) :
    Function.Injective (lineMap p a 0) := by
  intro u v h
  simp only [lineMap, mul_zero, zero_add] at h
  exact frobenius_inj K p (mul_left_cancel₀ ha h)

omit [Fintype K] in
private theorem collision {x a : K} (h : ¬Function.Injective (lineMap p a x)) :
    ∃ w : K, w ≠ 0 ∧ -x = a * w ^ (p - 1) := by
  unfold Function.Injective at h
  push Not at h
  obtain ⟨u, v, e, ne⟩ := h
  refine ⟨u-v, sub_ne_zero.mpr ne, mul_right_cancel₀ (sub_ne_zero.mpr ne) ?_⟩
  rw [mul_assoc a, ← pow_succ, Nat.sub_add_cancel hp.out.pos, sub_pow_char]
  unfold lineMap at e
  linear_combination -e

private theorem odd_coeff (K : Type) [Field K] [Fintype K] [CharP K p]
    (hp' : 2 < p) : ∃ b : K, b ≠ 0 ∧ ∀ x : K,
      Function.Injective (lineMap p 1 x) ∨ Function.Injective (lineMap p b x) := by
  let _ : Fact (2 < p) := ⟨hp'⟩
  have heven : Even (p - 1) := by
    obtain ⟨t, ht⟩ := hp.out.odd_of_ne_two hp'.ne'
    exact ⟨t, by omega⟩
  have hns : ¬ Function.Surjective (fun z : K => z ^ (p-1)) := by
    intro h
    exact CharP.neg_one_ne_one K p (Finite.injective_iff_surjective.mpr h
      (heven.neg_pow (1 : K)))
  unfold Function.Surjective at hns
  push Not at hns
  obtain ⟨b, hb⟩ := hns
  refine ⟨b, fun e => hb 0 ((zero_pow (by omega : p-1 ≠ 0)).trans e.symm), ?_⟩
  intro x
  by_contra! he
  obtain ⟨u, _, hu⟩ := collision he.1
  obtain ⟨v, hv, hv'⟩ := collision he.2
  apply hb (u/v)
  rw [div_pow, div_eq_iff (pow_ne_zero _ hv), ← hv', hu, one_mul]

private theorem odd_case (K : Type) [Field K] [Fintype K] [CharP K p] (hp' : 2 < p) :
    ∃ S : Set (Label K), ∀ l, 1 ≤ (S ∩ test l).ncard ∧ (S ∩ test l).ncard ≤ p + 1 := by
  obtain ⟨b, hb, hi⟩ := odd_coeff K hp'
  refine complete (graph p 1 ∪ graph p b) _ (by omega) ?_ ?_ ?_ ?_
  · intro x y _
    rw [Set.union_inter_distrib_right]
    rcases hi x with h|h
    · exact ⟨(affine_mem (Finite.surjective_of_injective h y)).inl,
        (Set.ncard_union_le _ _).trans (by
          rw [add_comm p]
          exact Nat.add_le_add (affine_unique y h) (affine_bound hb x y))⟩
    · exact ⟨(affine_mem (Finite.surjective_of_injective h y)).inr,
        (Set.ncard_union_le _ _).trans
          (Nat.add_le_add (affine_bound one_ne_zero x y) (affine_unique y h))⟩
  · intro y
    rw [Set.union_inter_distrib_right]
    exact lt_of_le_of_lt ((Set.ncard_union_le _ _).trans (Nat.add_le_add
      (affine_unique y (injective_zero one_ne_zero)) (affine_unique y (injective_zero hb))))
        (by omega)
  · intro m
    rw [Set.union_inter_distrib_right, at_side, at_side]
    exact ⟨⟨_, .inl rfl⟩, (Set.ncard_union_le _ _).trans (by simp; omega)⟩
  · rw [Set.union_inter_distrib_right, at_tip, at_tip, Set.union_self]

section CharTwo

variable [CharP K 2]

private theorem split_quadratic (u v : K) :
    (∃ z : K, z ^ 2 + z = u) ∨ (∃ z : K, z ^ 2 + z = v) ∨
    (∃ z : K, z ^ 2 + z = u + v) := by
  let f : K →+ K := (frobenius K 2).toAddMonoidHom + AddMonoidHom.id K
  have hk : (↑f.ker : Set K) = {0, 1} := by
    ext z
    change z ^ 2 + z = 0 ↔ z = 0 ∨ z = 1
    rw [← CharTwo.neg_eq z] -- negation is trivial in characteristic two
    rw [neg_sq, ← sub_eq_add_neg, sq, ← mul_sub_one, mul_eq_zero, sub_eq_zero,
      CharTwo.neg_eq]
  have hi : f.range.index = 2 := by
    rw [AddSubgroup.index_range]
    change (↑f.ker : Set K).ncard = 2
    rw [hk, Set.ncard_pair zero_ne_one]
  change u ∈ f.range ∨ v ∈ f.range ∨ u+v ∈ f.range
  rw [AddSubgroup.add_mem_iff_of_index_two hi]
  tauto

omit [Fintype K] [CharP K 2] in
private theorem from_quadratic {a x y : K} (ha : a ≠ 0) (hx : x ≠ 0)
    (h : ∃ z, z ^ 2 + z = a*y/x^2) :
    (graph 2 a ∩ test (pair x y)).Nonempty := by
  obtain ⟨z, hz⟩ := h
  refine affine_mem ⟨z*x/a, ?_⟩
  unfold lineMap
  rw [eq_div_iff (pow_ne_zero _ hx)] at hz
  field_simp
  linear_combination hz

private theorem even_case (K : Type) [Field K] [Fintype K] [CharP K 2] :
    ∃ S : Set (Label K), ∀ l, 1 ≤ (S ∩ test l).ncard ∧ (S ∩ test l).ncard ≤ 6 := by
  by_cases hex : ∃ b : K, b ≠ 0 ∧ b ≠ 1
  · obtain ⟨b,hb,hb'⟩ := hex
    have hc : 1 + b ≠ 0 := by
      intro h
      apply hb'
      rw [← CharTwo.neg_eq (1 : K)]
      exact eq_neg_of_add_eq_zero_right h
    refine complete (graph 2 1 ∪ (graph 2 b ∪ graph 2 (1 + b))) 6 (by decide) ?_ ?_ ?_ ?_
    · intro x y hx
      simp only [Set.union_inter_distrib_right]
      constructor
      · rcases split_quadratic (1*y/x^2) (b*y/x^2) with h|h|h
        · exact (from_quadratic one_ne_zero hx h).inl
        · exact (from_quadratic hb hx h).inl.inr
        · rw [← add_div, ← add_mul] at h
          exact (from_quadratic hc hx h).inr.inr
      · exact (Set.ncard_union_le _ _).trans (Nat.add_le_add (affine_bound one_ne_zero x y)
          ((Set.ncard_union_le _ _).trans
            (Nat.add_le_add (affine_bound hb x y) (affine_bound hc x y))))
    · intro y
      simp only [Set.union_inter_distrib_right]
      exact lt_of_le_of_lt ((Set.ncard_union_le _ _).trans (Nat.add_le_add
        (affine_unique y (injective_zero one_ne_zero)) ((Set.ncard_union_le _ _).trans
          (Nat.add_le_add (affine_unique y (injective_zero hb))
            (affine_unique y (injective_zero hc)))))) (by decide)
    · intro m
      simp only [Set.union_inter_distrib_right, at_side]
      exact ⟨⟨_, .inl rfl⟩, (Set.ncard_union_le _ _).trans (Nat.add_le_add
        (Set.ncard_singleton _).le ((Set.ncard_union_le _ _).trans (show _ ≤ 5 by simp)))⟩
    · simp only [Set.union_inter_distrib_right, at_tip, Set.union_self]
  · have hcard : Nat.card K ≤ 2 := by
      rw [← Set.ncard_univ, ← Set.ncard_pair (zero_ne_one : (0 : K) ≠ 1)]
      refine Set.ncard_le_ncard ?_
      intro z _
      by_contra hz
      exact hex ⟨z, fun h => hz (.inl h), fun h => hz (.inr h)⟩
    have hmax (x y : K) : (graph 2 0 ∩ test (pair x y)).ncard ≤ 2 :=
      affine_le.trans ((Set.ncard_le_card _).trans hcard)
    refine complete (graph 2 0) _ (by decide) ?_ ?_ ?_ (at_tip _ _)
    · intro x y hx
      exact ⟨affine_mem ⟨y/x, by simp [lineMap, hx]⟩, (hmax _ _).trans (by decide)⟩
    · exact fun _ => lt_of_le_of_lt (hmax _ _) (by decide)
    · intro m
      rw [at_side, Set.ncard_singleton]
      exact ⟨⟨_, rfl⟩, by decide⟩

end CharTwo

/-- For field planes, two Frobenius graphs suffice for odd characteristic,
three for characteristic two. A single extra point handles the tip. -/
theorem frobenius_bound (K : Type) [Field K] [Fintype K] [CharP K p] :
    let _ := incidence (K := K) (· * ·)
    ∃ S : Set (Label K), ∀ l : Label K,
      1 ≤ (S ∩ {a | a ∈ l}).ncard ∧
        (S ∩ {a | a ∈ l}).ncard ≤ if p = 2 then 6 else p+1 := by
  by_cases h : p = 2
  · subst p
    rw [if_pos rfl]
    exact even_case K
  · rw [if_neg h]
    exact odd_case K (lt_of_le_of_ne hp.out.two_le (Ne.symm h))

end Erdos1159.Affine
