import FormalConjecturesUtil

/-! # The finite-field construction of Bose and Chowla -/

open Finset Polynomial
namespace Erdos241

def UniqueSums (A : Finset ℕ) (h : ℕ) : Prop :=
  ∀ m₁ m₂ : Multiset ℕ, m₁.card = h → m₂.card = h →
      (∀ x ∈ m₁, x ∈ A) → (∀ x ∈ m₂, x ∈ A) → m₁.sum = m₂.sum → m₁ = m₂

private theorem lift_image {K : Type*} [Fintype K] (c : K → ℕ) (s : Multiset ℕ)
    (hs : ∀ a ∈ s, a ∈ univ.image c) : ∃ t : Multiset K, t.map c = s := by
  classical
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, rfl⟩
  | cons a s ih =>
    obtain ⟨x, _, rfl⟩ := mem_image.1 <| hs a (by simp)
    obtain ⟨t, rfl⟩ := ih fun y hy ↦ hs y (by simp [hy])
    exact ⟨x ::ₘ t, by simp⟩

private theorem prod_diff_injective {k K : Type*} [Field k] [Field K] [Algebra k K]
    (pb : PowerBasis k K) (s t : Multiset k) (hs : s.card = pb.dim) (ht : t.card = pb.dim)
    (he : (s.map (fun x ↦ pb.gen - algebraMap k K x)).prod =
          (t.map (fun x ↦ pb.gen - algebraMap k K x)).prod) : s = t := by
  let P (u : Multiset k) := (u.map (fun x ↦ X - C x)).prod
  have hm (u : Multiset k) (h : u.card = pb.dim) : (P u).IsMonicOfDegree pb.dim :=
    ⟨(natDegree_multiset_prod_X_sub_C_eq_card u).trans h, monic_multisetProd_X_sub_C u⟩
  have hr : aeval pb.gen (P s - P t) = 0 := by
    simpa [P, map_multiset_prod, Multiset.map_map, Function.comp_def] using sub_eq_zero.mpr he
  have hst : P s = P t := by
    by_contra h
    exact (hm s hs |>.natDegree_sub_lt pb.dim_ne_zero (hm t ht)).not_ge <|
      pb.dim_le_natDegree_of_root (sub_ne_zero.mpr h) hr
  simpa [P, roots_multiset_prod_X_sub_C] using congrArg roots hst

theorem exists_BoseChowla (k : Type*) [Field k] [Finite k] (p h : ℕ) [Fact p.Prime] [CharP k p]
    (hh : 2 ≤ h) : ∃ A : Finset ℕ, A ⊆ Icc 1 (Nat.card k ^ h - 1) ∧
      A.card = Nat.card k ∧ UniqueSums A h := by
  classical
  letI : NeZero h := ⟨by omega⟩
  let K := FiniteField.Extension k p h
  let pb : PowerBasis k K := Field.powerBasisOfFiniteOfSeparable k K
  have dim_eq : pb.dim = h := pb.finrank.symm.trans (FiniteField.finrank_extension k p h)
  have gen_not_in (x : k) : pb.gen ≠ algebraMap k K x := by
    intro he
    have hd := pb.natDegree_minpoly
    rw [he, minpoly.eq_X_sub_C, natDegree_X_sub_C] at hd
    omega
  letI : Fintype k := Fintype.ofFinite k
  let v (x : k) : Kˣ := Units.mk0 (pb.gen - algebraMap k K x) (sub_ne_zero.mpr (gen_not_in x))
  obtain ⟨g, hg⟩ := IsCyclic.exists_monoid_generator (α := Kˣ)
  have ex (x : k) : ∃ n : ℕ, n < Nat.card Kˣ ∧ g ^ n = v x := by
    obtain ⟨m, hm⟩ := hg (v x)
    exact ⟨m % Nat.card Kˣ, Nat.mod_lt _ Nat.card_pos, (pow_mod_natCard g m).trans hm⟩
  choose c hc hc' using ex
  have hc0 (x : k) : (g : K) ^ c x = pb.gen - algebraMap k K x := by
    simpa only [Units.val_pow_eq_pow_val, v, Units.val_mk0] using (congrArg Units.val (hc' x))
  have hpos (x : k) : 0 < c x := by
    by_contra! hz
    have hz' : c x = 0 := by omega
    have hv := hc0 x
    rw [hz', pow_zero] at hv
    apply gen_not_in (x + 1)
    rw [map_add, map_one]
    linear_combination -hv
  have inj : Function.Injective c := by
    intro x y he
    have hv := hc0 x
    rw [he, hc0 y] at hv
    exact (algebraMap k K).injective (sub_right_inj.mp hv.symm)
  have card_units : Nat.card Kˣ = Nat.card k ^ h - 1 :=
    (Nat.card_units K).trans (by rw [FiniteField.natCard_extension k p h])
  refine ⟨univ.image c, ?_, by rw [card_image_of_injective _ inj, Finset.card_univ, Fintype.card_eq_nat_card], ?_⟩
  · intro n hn
    obtain ⟨x, _, rfl⟩ := mem_image.1 hn
    exact mem_Icc.2 ⟨hpos x, (hc x).le.trans_eq card_units⟩
  · intro m n hm hn hms hns he
    obtain ⟨s, rfl⟩ := lift_image c m hms
    obtain ⟨t, rfl⟩ := lift_image c n hns
    have eval_prod (u : Multiset k) : (u.map (fun x ↦ pb.gen - algebraMap k K x)).prod =
        (g : K) ^ (u.map c).sum := by
      induction u using Multiset.induction_on with
      | empty => simp
      | cons x u ih => simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons,
          pow_add, ih, hc0]
    exact congrArg (Multiset.map c) <| prod_diff_injective pb s t
      (by simpa [dim_eq] using hm) (by simpa [dim_eq] using hn) (by rw [eval_prod, eval_prod, he])

theorem exists_BoseChowla_prime (p h : ℕ) (hp : p.Prime) (hh : 2 ≤ h) :
    ∃ A : Finset ℕ, A ⊆ Icc 1 (p ^ h - 1) ∧ A.card = p ∧ UniqueSums A h := by
  letI : Fact p.Prime := ⟨hp⟩
  simpa using exists_BoseChowla (ZMod p) p h hh
end Erdos241