import FormalConjecturesUtil

/-!
# Partial Latin Square Power-of-2 Sandwich Theorem

This module proves that any dense partial Latin square satisfying the `2 × 2` symmetry
axiom almost everywhere has row/column cardinality sandwiched close to a power of `2`.
-/

open Finset

namespace Erdos713

section TwoGroupCard

instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Any finite group of exponent 2 has cardinality equal to a power of 2. -/
theorem card_eq_two_pow_of_sq_eq_one {G : Type*} [Group G] [Fintype G]
    (h : ∀ g : G, g * g = 1) : ∃ r : ℕ, Fintype.card G = 2 ^ r := by
  have hp : IsPGroup 2 G := fun g => ⟨1, by rw [pow_one, sq, h g]⟩
  rw [Fintype.card_eq_nat_card]
  exact IsPGroup.iff_card.mp hp

/-- Helper constructor for a `Group` where every element is its own inverse (`g * g = 1`). -/
@[instance_reducible]
def groupOfSqEqOne {G : Type*} (mul : G → G → G) (one : G)
    (mul_assoc : ∀ a b c : G, mul (mul a b) c = mul a (mul b c))
    (one_mul : ∀ a : G, mul one a = a)
    (mul_self : ∀ a : G, mul a a = one) : Group G where
  mul := mul
  one := one
  inv a := a
  mul_assoc := mul_assoc
  one_mul := one_mul
  mul_one a := by
    calc mul a one = mul a (mul a a) := by rw [mul_self a]
      _ = mul (mul a a) a := by rw [← mul_assoc a a a]
      _ = mul one a := by rw [mul_self a]
      _ = a := one_mul a
  inv_mul_cancel a := mul_self a

end TwoGroupCard

section PartialMaps

variable {B : Type*} [Fintype B] [DecidableEq B]

/-- Composition of partial maps `B → Option B`. -/
def pcomp (f g : B → Option B) (x : B) : Option B :=
  (g x).bind f

omit [Fintype B] [DecidableEq B] in
theorem pcomp_assoc (f g h : B → Option B) :
    pcomp (pcomp f g) h = pcomp f (pcomp g h) := by
  funext x
  dsimp [pcomp]
  rcases h x with _ | y <;> rfl

omit [Fintype B] [DecidableEq B] in
@[simp]
theorem pcomp_some (f : B → Option B) : pcomp some f = f := by
  funext x
  dsimp [pcomp]
  rcases f x with _ | y <;> rfl

omit [Fintype B] [DecidableEq B] in
@[simp]
theorem some_pcomp (f : B → Option B) : pcomp f some = f := rfl

/-- The set of points `x : B` where `f` and `g` fail to agree on a defined value. -/
def Disagree (f g : B → Option B) : Finset B :=
  Finset.univ.filter (fun x : B => ¬(f x = g x ∧ f x ≠ none))

theorem mem_disagree {f g : B → Option B} {x : B} :
    x ∈ Disagree f g ↔ ¬(f x = g x ∧ f x ≠ none) := by
  simp [Disagree]

theorem not_mem_disagree {f g : B → Option B} {x : B} :
    x ∉ Disagree f g ↔ (f x = g x ∧ f x ≠ none) := by
  simp [Disagree]

theorem disagree_comm (f g : B → Option B) :
    (Disagree f g).card = (Disagree g f).card := by
  congr 1
  ext x
  simp only [mem_disagree]
  constructor <;> (intro h ⟨h1, h2⟩; apply h; exact ⟨h1.symm, h1 ▸ h2⟩)

theorem disagree_triangle (f g h : B → Option B) :
    (Disagree f h).card ≤ (Disagree f g).card + (Disagree g h).card := by
  calc (Disagree f h).card ≤ (Disagree f g ∪ Disagree g h).card := by
        apply Finset.card_le_card
        intro x hx
        rw [Finset.mem_union]
        by_contra h12
        rw [not_or] at h12
        have h1 := (not_mem_disagree).mp h12.1
        have h2 := (not_mem_disagree).mp h12.2
        exact (mem_disagree.mp hx) ⟨h1.1.trans h2.1, h1.2⟩
    _ ≤ (Disagree f g).card + (Disagree g h).card := Finset.card_union_le _ _

theorem disagree_self (f : B → Option B) :
    Disagree f f = Finset.univ.filter (fun x : B => f x = none) := by
  ext x
  simp [Disagree]

/-- Congruence of `Disagree` under `pcomp` when `g₁` is injective where defined. -/
theorem disagree_pcomp {f₁ f₂ g₁ g₂ : B → Option B}
    (hg₁ : ∀ x y z : B, g₁ x = some z → g₁ y = some z → x = y) :
    (Disagree (pcomp f₁ g₁) (pcomp f₂ g₂)).card ≤
      (Disagree f₁ f₂).card + (Disagree g₁ g₂).card := by
  let S := Finset.univ.filter (fun x : B => ∃ y ∈ Disagree f₁ f₂, g₁ x = some y)
  have hsub : Disagree (pcomp f₁ g₁) (pcomp f₂ g₂) ⊆ S ∪ Disagree g₁ g₂ := by
    intro x hx
    rw [Finset.mem_union]
    by_cases hxg : x ∈ Disagree g₁ g₂
    · exact Or.inr hxg
    · left
      rw [not_mem_disagree] at hxg
      rcases Option.ne_none_iff_exists'.mp hxg.2 with ⟨y, hy⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨y, ?_, hy⟩
      rw [mem_disagree]
      intro hfy
      rw [mem_disagree] at hx
      apply hx
      have hy2 : g₂ x = some y := hxg.1.symm.trans hy
      refine ⟨?_, ?_⟩
      · simp [pcomp, hy, hy2, hfy.1]
      · simp [pcomp, hy, hfy.2]
  have hS : S.card ≤ (Disagree f₁ f₂).card := by
    let φ : B → B := fun x => (g₁ x).getD x
    have hφ : ∀ x ∈ S, φ x ∈ Disagree f₁ f₂ := by
      intro x hx
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rcases hx with ⟨y, hy, hgx⟩
      simp [φ, hgx, hy]
    apply Finset.card_le_card_of_injOn φ hφ
    intro x₁ hx₁ x₂ hx₂ heq
    have hx₁' : x₁ ∈ S := Finset.mem_coe.mp hx₁
    have hx₂' : x₂ ∈ S := Finset.mem_coe.mp hx₂
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁' hx₂'
    rcases hx₁' with ⟨y₁, _, hgx₁⟩
    rcases hx₂' with ⟨y₂, _, hgx₂⟩
    have hy12 : y₁ = y₂ := by
      simpa [φ, hgx₁, hgx₂] using heq
    subst hy12
    exact hg₁ x₁ x₂ y₁ hgx₁ hgx₂
  calc (Disagree (pcomp f₁ g₁) (pcomp f₂ g₂)).card
      ≤ (S ∪ Disagree g₁ g₂).card := Finset.card_le_card hsub
    _ ≤ S.card + (Disagree g₁ g₂).card := Finset.card_union_le _ _
    _ ≤ (Disagree f₁ f₂).card + (Disagree g₁ g₂).card := Nat.add_le_add_right hS _

end PartialMaps

section ApproxTwoGroup

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

omit [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] in
theorem sigma_inj_of_inv {σ : A → A → B → Option B}
    (h_inv : ∀ a₁ a₂ : A, ∀ x y : B, σ a₁ a₂ x = some y ↔ σ a₂ a₁ y = some x)
    (a₁ a₂ : A) (x y z : B)
    (hx : σ a₁ a₂ x = some z) (hy : σ a₁ a₂ y = some z) : x = y := by
  have hx' := (h_inv a₁ a₂ x z).mp hx
  have hy' := (h_inv a₁ a₂ y z).mp hy
  exact Option.some.inj (hx'.symm.trans hy')

omit [Fintype A] [DecidableEq A] in
theorem disagree_pcomp_sigma {σ : A → A → B → Option B} {K : ℕ}
    (h_inv : ∀ a₁ a₂ : A, ∀ x y : B, σ a₁ a₂ x = some y ↔ σ a₂ a₁ y = some x)
    (h_comp : ∀ a₁ a₂ a₃ : A, ∀ x y z : B,
      σ a₂ a₃ x = some y → σ a₁ a₂ y = some z → σ a₁ a₃ x = some z)
    (h_dom : ∀ a₁ a₂ : A, (Disagree (σ a₁ a₂) (σ a₁ a₂)).card ≤ K)
    (a₁ a₂ a₃ : A) :
    (Disagree (pcomp (σ a₁ a₂) (σ a₂ a₃)) (σ a₁ a₃)).card ≤ 2 * K := by
  have hsub : Disagree (pcomp (σ a₁ a₂) (σ a₂ a₃)) (σ a₁ a₃) ⊆
      Disagree (pcomp (σ a₁ a₂) (σ a₂ a₃)) (pcomp (σ a₁ a₂) (σ a₂ a₃)) := by
    intro x hx
    by_contra hnx
    rw [not_mem_disagree] at hnx
    rcases Option.ne_none_iff_exists'.mp hnx.2 with ⟨z, hz⟩
    dsimp [pcomp] at hz
    rcases h23 : σ a₂ a₃ x with _ | y
    · rw [h23] at hz; cases hz
    · rw [h23] at hz
      dsimp at hz
      have h13 := h_comp a₁ a₂ a₃ x y z h23 hz
      apply (mem_disagree.mp hx)
      refine ⟨?_, hnx.2⟩
      dsimp [pcomp]
      rw [h23]
      dsimp
      rw [hz, h13]
  calc (Disagree (pcomp (σ a₁ a₂) (σ a₂ a₃)) (σ a₁ a₃)).card
      ≤ (Disagree (pcomp (σ a₁ a₂) (σ a₂ a₃)) (pcomp (σ a₁ a₂) (σ a₂ a₃))).card :=
        Finset.card_le_card hsub
    _ ≤ (Disagree (σ a₁ a₂) (σ a₁ a₂)).card + (Disagree (σ a₂ a₃) (σ a₂ a₃)).card :=
        disagree_pcomp (sigma_inj_of_inv h_inv a₂ a₃)
    _ ≤ K + K := Nat.add_le_add (h_dom a₁ a₂) (h_dom a₂ a₃)
    _ = 2 * K := (two_mul K).symm

omit [Fintype A] [DecidableEq A] in
theorem disagree_pcomp_self {σ : A → A → B → Option B} {K : ℕ}
    (h_self : ∀ a : A, (Disagree (σ a a) some).card ≤ K)
    (h_inv : ∀ a₁ a₂ : A, ∀ x y : B, σ a₁ a₂ x = some y ↔ σ a₂ a₁ y = some x)
    (h_comp : ∀ a₁ a₂ a₃ : A, ∀ x y z : B,
      σ a₂ a₃ x = some y → σ a₁ a₂ y = some z → σ a₁ a₃ x = some z)
    (h_dom : ∀ a₁ a₂ : A, (Disagree (σ a₁ a₂) (σ a₁ a₂)).card ≤ K)
    (h_symm : ∀ a₁ a₂ : A, (Disagree (σ a₁ a₂) (σ a₂ a₁)).card ≤ K)
    (a₁ a₂ : A) :
    (Disagree (pcomp (σ a₁ a₂) (σ a₁ a₂)) some).card ≤ 5 * K := by
  have h1 : (Disagree (pcomp (σ a₁ a₂) (σ a₁ a₂)) (pcomp (σ a₁ a₂) (σ a₂ a₁))).card ≤ 2 * K := by
    calc (Disagree (pcomp (σ a₁ a₂) (σ a₁ a₂)) (pcomp (σ a₁ a₂) (σ a₂ a₁))).card
        ≤ (Disagree (σ a₁ a₂) (σ a₁ a₂)).card + (Disagree (σ a₁ a₂) (σ a₂ a₁)).card :=
          disagree_pcomp (sigma_inj_of_inv h_inv a₁ a₂)
      _ ≤ K + K := Nat.add_le_add (h_dom a₁ a₂) (h_symm a₁ a₂)
      _ = 2 * K := (two_mul K).symm
  have h2 := disagree_pcomp_sigma h_inv h_comp h_dom a₁ a₂ a₁
  have h3 := h_self a₁
  have h12 := disagree_triangle (pcomp (σ a₁ a₂) (σ a₁ a₂)) (pcomp (σ a₁ a₂) (σ a₂ a₁)) (σ a₁ a₁)
  have h123 := disagree_triangle (pcomp (σ a₁ a₂) (σ a₁ a₂)) (σ a₁ a₁) some
  omega

/-- Abstract power-of-2 sandwich theorem for an approximate family of involutions `σ`. -/
theorem approx_two_group_sandwich (a₀ : A) (d K : ℕ) (σ : A → A → B → Option B)
    (h_self : ∀ a : A, (Disagree (σ a a) some).card ≤ K)
    (h_inv : ∀ a₁ a₂ : A, ∀ x y : B, σ a₁ a₂ x = some y ↔ σ a₂ a₁ y = some x)
    (h_comp : ∀ a₁ a₂ a₃ : A, ∀ x y z : B,
      σ a₂ a₃ x = some y → σ a₁ a₂ y = some z → σ a₁ a₃ x = some z)
    (h_dom : ∀ a₁ a₂ : A, (Disagree (σ a₁ a₂) (σ a₁ a₂)).card ≤ K)
    (h_symm : ∀ a₁ a₂ : A, (Disagree (σ a₁ a₂) (σ a₂ a₁)).card ≤ K)
    (h_gap : ∀ p q : A × A,
      (Disagree (σ p.1 p.2) (σ q.1 q.2)).card ≤ K ∨
      Fintype.card B - K ≤ (Disagree (σ p.1 p.2) (σ q.1 q.2)).card)
    (h_fiber_fst : ∀ p : A × A,
      Fintype.card A - d ≤
        (Finset.univ.filter (fun a₃ : A => ∃ a₄ : A,
          (Disagree (σ p.1 p.2) (σ a₃ a₄)).card ≤ K)).card)
    (h_fiber_snd : ∀ p : A × A,
      Fintype.card A - d ≤
        (Finset.univ.filter (fun a₄ : A => ∃ a₃ : A,
          (Disagree (σ p.1 p.2) (σ a₃ a₄)).card ≤ K)).card)
    (h_base_inj : ∀ a₁ a₂ : A, (Disagree (σ a₁ a₀) (σ a₂ a₀)).card ≤ K → a₁ = a₂)
    (hdA : 2 * d < Fintype.card A)
    (hKB : 25 * K < Fintype.card B) :
    ∃ r : ℕ, Fintype.card A ≤ 2 ^ r ∧ (Fintype.card A - d) * 2 ^ r ≤ (Fintype.card A) ^ 2 := by
  let rel : A × A → A × A → Prop := fun p q =>
    (Disagree (σ p.1 p.2) (σ q.1 q.2)).card ≤ K
  have rel_refl : ∀ p, rel p p := fun p => h_dom p.1 p.2
  have rel_symm : ∀ {p q}, rel p q → rel q p := by
    intro p q h
    dsimp [rel] at h ⊢
    rw [disagree_comm]
    exact h
  have rel_trans : ∀ {p q r}, rel p q → rel q r → rel p r := by
    intro p q r hpq hqr
    dsimp [rel] at hpq hqr ⊢
    have htri := disagree_triangle (σ p.1 p.2) (σ q.1 q.2) (σ r.1 r.2)
    rcases h_gap p r with hle | hge
    · exact hle
    · omega
  let s : Setoid (A × A) := ⟨rel, ⟨rel_refl, rel_symm, rel_trans⟩⟩
  let _ : DecidableRel s.r := fun p q =>
    inferInstanceAs (Decidable ((Disagree (σ p.1 p.2) (σ q.1 q.2)).card ≤ K))
  let Q := Quotient s
  let σbar : Q → B → Option B := fun g => σ (Quotient.out g).1 (Quotient.out g).2
  have h_eq_of_disagree : ∀ {g₁ g₂ : Q},
      (Disagree (σbar g₁) (σbar g₂)).card < Fintype.card B - K → g₁ = g₂ := by
    intro g₁ g₂ hlt
    rw [← Quotient.out_eq g₁, ← Quotient.out_eq g₂]
    apply Quotient.sound
    change rel (Quotient.out g₁) (Quotient.out g₂)
    rcases h_gap (Quotient.out g₁) (Quotient.out g₂) with hle | hge
    · exact hle
    · dsimp [σbar] at hlt; omega
  have h_exists_mul : ∀ g₁ g₂ : Q, ∃ g₃ : Q,
      (Disagree (σbar g₃) (pcomp (σbar g₁) (σbar g₂))).card ≤ 5 * K := by
    intro g₁ g₂
    let p₁ := Quotient.out g₁
    let p₂ := Quotient.out g₂
    let S₁ := Finset.univ.filter (fun m : A => ∃ a'₁ : A, rel p₁ (a'₁, m))
    let S₂ := Finset.univ.filter (fun m : A => ∃ a'₃ : A, rel p₂ (m, a'₃))
    have hS₁ : Fintype.card A - d ≤ S₁.card := h_fiber_snd p₁
    have hS₂ : Fintype.card A - d ≤ S₂.card := h_fiber_fst p₂
    have hinter : (S₁ ∩ S₂).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hcard := Finset.card_union_add_card_inter S₁ S₂
      rw [hemp, Finset.card_empty, add_zero] at hcard
      have huniv : (S₁ ∪ S₂).card ≤ Fintype.card A := Finset.card_le_univ _
      omega
    rcases hinter with ⟨m, hm⟩
    rw [Finset.mem_inter] at hm
    simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hm
    rcases hm with ⟨⟨a'₁, hm₁⟩, ⟨a'₃, hm₂⟩⟩
    let g₃ : Q := ⟦(a'₁, a'₃)⟧
    refine ⟨g₃, ?_⟩
    have hout₃ : (Disagree (σbar g₃) (σ a'₁ a'₃)).card ≤ K :=
      Quotient.mk_out (s := s) (a'₁, a'₃)
    have hcomp1 : (Disagree (σ a'₁ a'₃) (pcomp (σ a'₁ m) (σ m a'₃))).card ≤ 2 * K := by
      rw [disagree_comm]
      exact disagree_pcomp_sigma h_inv h_comp h_dom a'₁ m a'₃
    have hcomp2 : (Disagree (pcomp (σ a'₁ m) (σ m a'₃)) (pcomp (σbar g₁) (σbar g₂))).card ≤ 2 * K := by
      calc (Disagree (pcomp (σ a'₁ m) (σ m a'₃)) (pcomp (σbar g₁) (σbar g₂))).card
          ≤ (Disagree (σ a'₁ m) (σbar g₁)).card + (Disagree (σ m a'₃) (σbar g₂)).card :=
            disagree_pcomp (sigma_inj_of_inv h_inv m a'₃)
        _ ≤ K + K := Nat.add_le_add (rel_symm hm₁) (rel_symm hm₂)
        _ = 2 * K := (two_mul K).symm
    have ht1 := disagree_triangle (σbar g₃) (σ a'₁ a'₃) (pcomp (σ a'₁ m) (σ m a'₃))
    have ht2 := disagree_triangle (σbar g₃) (pcomp (σ a'₁ m) (σ m a'₃)) (pcomp (σbar g₁) (σbar g₂))
    omega
  let mul : Q → Q → Q := fun g₁ g₂ => Classical.choose (h_exists_mul g₁ g₂)
  have hmul : ∀ g₁ g₂ : Q,
      (Disagree (σbar (mul g₁ g₂)) (pcomp (σbar g₁) (σbar g₂))).card ≤ 5 * K :=
    fun g₁ g₂ => Classical.choose_spec (h_exists_mul g₁ g₂)
  let one : Q := ⟦(a₀, a₀)⟧
  have hone : (Disagree (σbar one) some).card ≤ 2 * K := by
    have hout0 : (Disagree (σbar one) (σ a₀ a₀)).card ≤ K :=
      Quotient.mk_out (s := s) (a₀, a₀)
    have h0 := h_self a₀
    have ht := disagree_triangle (σbar one) (σ a₀ a₀) some
    omega
  have h_σbar_inj : ∀ g : Q, ∀ x y z : B, σbar g x = some z → σbar g y = some z → x = y :=
    fun g => sigma_inj_of_inv h_inv (Quotient.out g).1 (Quotient.out g).2
  have h_σbar_dom : ∀ g : Q, (Disagree (σbar g) (σbar g)).card ≤ K :=
    fun g => h_dom (Quotient.out g).1 (Quotient.out g).2
  have mul_assoc : ∀ g₁ g₂ g₃ : Q, mul (mul g₁ g₂) g₃ = mul g₁ (mul g₂ g₃) := by
    intro g₁ g₂ g₃
    apply h_eq_of_disagree
    have hL1 := hmul (mul g₁ g₂) g₃
    have hL2 : (Disagree (pcomp (σbar (mul g₁ g₂)) (σbar g₃))
        (pcomp (pcomp (σbar g₁) (σbar g₂)) (σbar g₃))).card ≤ 6 * K := by
      calc (Disagree (pcomp (σbar (mul g₁ g₂)) (σbar g₃))
            (pcomp (pcomp (σbar g₁) (σbar g₂)) (σbar g₃))).card
          ≤ (Disagree (σbar (mul g₁ g₂)) (pcomp (σbar g₁) (σbar g₂))).card +
            (Disagree (σbar g₃) (σbar g₃)).card := disagree_pcomp (h_σbar_inj g₃)
        _ ≤ 5 * K + K := Nat.add_le_add (hmul g₁ g₂) (h_σbar_dom g₃)
        _ = 6 * K := by ring
    have hR1 := hmul g₁ (mul g₂ g₃)
    have hR2 : (Disagree (pcomp (σbar g₁) (σbar (mul g₂ g₃)))
        (pcomp (σbar g₁) (pcomp (σbar g₂) (σbar g₃)))).card ≤ 6 * K := by
      calc (Disagree (pcomp (σbar g₁) (σbar (mul g₂ g₃)))
            (pcomp (σbar g₁) (pcomp (σbar g₂) (σbar g₃)))).card
          ≤ (Disagree (σbar g₁) (σbar g₁)).card +
            (Disagree (σbar (mul g₂ g₃)) (pcomp (σbar g₂) (σbar g₃))).card :=
            disagree_pcomp (h_σbar_inj (mul g₂ g₃))
        _ ≤ K + 5 * K := Nat.add_le_add (h_σbar_dom g₁) (hmul g₂ g₃)
        _ = 6 * K := by ring
    rw [← pcomp_assoc] at hR2
    have htL := disagree_triangle (σbar (mul (mul g₁ g₂) g₃))
      (pcomp (σbar (mul g₁ g₂)) (σbar g₃)) (pcomp (pcomp (σbar g₁) (σbar g₂)) (σbar g₃))
    have htR := disagree_triangle (σbar (mul g₁ (mul g₂ g₃)))
      (pcomp (σbar g₁) (σbar (mul g₂ g₃))) (pcomp (pcomp (σbar g₁) (σbar g₂)) (σbar g₃))
    have ht := disagree_triangle (σbar (mul (mul g₁ g₂) g₃))
      (pcomp (pcomp (σbar g₁) (σbar g₂)) (σbar g₃)) (σbar (mul g₁ (mul g₂ g₃)))
    rw [disagree_comm (pcomp (pcomp (σbar g₁) (σbar g₂)) (σbar g₃))] at ht
    omega
  have one_mul : ∀ g : Q, mul one g = g := by
    intro g
    apply h_eq_of_disagree
    have h1 := hmul one g
    have h2 : (Disagree (pcomp (σbar one) (σbar g)) (pcomp some (σbar g))).card ≤ 3 * K := by
      calc (Disagree (pcomp (σbar one) (σbar g)) (pcomp some (σbar g))).card
          ≤ (Disagree (σbar one) some).card + (Disagree (σbar g) (σbar g)).card :=
            disagree_pcomp (h_σbar_inj g)
        _ ≤ 2 * K + K := Nat.add_le_add hone (h_σbar_dom g)
        _ = 3 * K := by ring
    rw [pcomp_some] at h2
    have ht := disagree_triangle (σbar (mul one g)) (pcomp (σbar one) (σbar g)) (σbar g)
    omega
  have mul_self : ∀ g : Q, mul g g = one := by
    intro g
    apply h_eq_of_disagree
    have h1 := hmul g g
    have h2 : (Disagree (pcomp (σbar g) (σbar g)) some).card ≤ 5 * K :=
      disagree_pcomp_self h_self h_inv h_comp h_dom h_symm
        (Quotient.out g).1 (Quotient.out g).2
    have h3 : (Disagree some (σbar one)).card ≤ 2 * K := by
      rw [disagree_comm]; exact hone
    have ht1 := disagree_triangle (σbar (mul g g)) (pcomp (σbar g) (σbar g)) some
    have ht2 := disagree_triangle (σbar (mul g g)) some (σbar one)
    omega
  let _ : Group Q := groupOfSqEqOne mul one mul_assoc one_mul mul_self
  rcases card_eq_two_pow_of_sq_eq_one (G := Q) mul_self with ⟨r, hr⟩
  refine ⟨r, ?_, ?_⟩
  · rw [← hr]
    apply Fintype.card_le_of_injective (fun a : A => (⟦(a, a₀)⟧ : Q))
    intro a₁ a₂ heq
    have hrel : rel (a₁, a₀) (a₂, a₀) := Quotient.exact heq
    exact h_base_inj a₁ a₂ hrel
  · rw [← hr]
    have hfib : ∀ g : Q,
        Fintype.card A - d ≤ (Finset.univ.filter (fun p : A × A => (⟦p⟧ : Q) = g)).card := by
      intro g
      let Fg := Finset.univ.filter (fun p : A × A => (⟦p⟧ : Q) = g)
      let S := Finset.univ.filter (fun a₃ : A => ∃ a₄ : A, rel (Quotient.out g) (a₃, a₄))
      have hsub : S ⊆ Fg.image Prod.fst := by
        intro a₃ ha₃
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ha₃
        rcases ha₃ with ⟨a₄, hrel⟩
        rw [Finset.mem_image]
        refine ⟨(a₃, a₄), ?_, rfl⟩
        simp only [Fg, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [ ← Quotient.out_eq g]
        exact Quotient.sound (rel_symm hrel)
      calc Fintype.card A - d ≤ S.card := h_fiber_fst (Quotient.out g)
        _ ≤ (Fg.image Prod.fst).card := Finset.card_le_card hsub
        _ ≤ Fg.card := Finset.card_image_le
    calc (Fintype.card A - d) * Fintype.card Q
        = ∑ _g : Q, (Fintype.card A - d) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
      _ ≤ ∑ g : Q, (Finset.univ.filter (fun p : A × A => (⟦p⟧ : Q) = g)).card :=
          Finset.sum_le_sum (fun g _ => hfib g)
      _ = (Finset.univ : Finset (A × A)).card := by
          rw [← Finset.card_eq_sum_card_fiberwise (f := fun p : A × A => (⟦p⟧ : Q))]
          intro p _; exact Finset.mem_univ _
      _ = (Fintype.card A) ^ 2 := by
          rw [Finset.card_univ, Fintype.card_prod, sq]

end ApproxTwoGroup

section LatinSquareSigma

variable {A B C : Type*}

/-- Given a partial binary operation `op : A → B → Option C`, `sigma op a₁ a₂ x` is the unique
    `y : B` (if it exists) such that `op a₁ y = op a₂ x ≠ none`. -/
noncomputable def sigma (op : A → B → Option C) (a₁ a₂ : A) (x : B) : Option B :=
  letI := Classical.propDecidable
  if h : ∃ y : B, op a₁ y = op a₂ x ∧ op a₂ x ≠ none then
    some (Classical.choose h)
  else
    none

theorem sigma_eq_some_iff {op : A → B → Option C}
    (h_row_inj : ∀ a b₁ b₂ c, op a b₁ = some c → op a b₂ = some c → b₁ = b₂)
    (a₁ a₂ : A) (x y : B) :
    sigma op a₁ a₂ x = some y ↔ op a₁ y = op a₂ x ∧ op a₂ x ≠ none := by
  unfold sigma
  split_ifs with h
  · constructor
    · intro heq
      have hy := Option.some.inj heq
      subst hy
      exact Classical.choose_spec h
    · rintro ⟨h1, h2⟩
      congr 1
      have hc := Classical.choose_spec h
      rcases Option.ne_none_iff_exists'.mp h2 with ⟨c, hc2⟩
      exact h_row_inj a₁ _ y c (hc.1.trans hc2) (h1.trans hc2)
  · constructor
    · intro heq; cases heq
    · intro hy; exact False.elim (h ⟨y, hy⟩)

theorem sigma_inv {op : A → B → Option C}
    (h_row_inj : ∀ a b₁ b₂ c, op a b₁ = some c → op a b₂ = some c → b₁ = b₂)
    (a₁ a₂ : A) (x y : B) :
    sigma op a₁ a₂ x = some y ↔ sigma op a₂ a₁ y = some x := by
  rw [sigma_eq_some_iff h_row_inj, sigma_eq_some_iff h_row_inj]
  constructor <;> (rintro ⟨h1, h2⟩; exact ⟨h1.symm, h1 ▸ h2⟩)

theorem sigma_comp {op : A → B → Option C}
    (h_row_inj : ∀ a b₁ b₂ c, op a b₁ = some c → op a b₂ = some c → b₁ = b₂)
    (a₁ a₂ a₃ : A) (x y z : B)
    (h23 : sigma op a₂ a₃ x = some y) (h12 : sigma op a₁ a₂ y = some z) :
    sigma op a₁ a₃ x = some z := by
  rw [sigma_eq_some_iff h_row_inj] at h23 h12 ⊢
  exact ⟨h12.1.trans h23.1, h23.2⟩

/-- The 4-line master commutation identity for `sigma op`. -/
theorem sigma_master_comm {op : A → B → Option C}
    (h_row_inj : ∀ a b₁ b₂ c, op a b₁ = some c → op a b₂ = some c → b₁ = b₂)
    (a₁ a₂ a : A) (x₀ y₀ x z : B)
    (h1 : sigma op a₂ a₁ x₀ = some y₀)
    (h2 : sigma op a₂ a x₀ = some x)
    (h3 : sigma op a₁ a x₀ = some z)
    (h4 : sigma op a a₁ x₀ = some z) :
    sigma op a₁ a₂ x = some z ∧ sigma op a a₂ y₀ = some z := by
  have h2' : sigma op a a₂ x = some x₀ := (sigma_inv h_row_inj a₂ a x₀ x).mp h2
  have h1' : sigma op a₁ a₂ y₀ = some x₀ := (sigma_inv h_row_inj a₂ a₁ x₀ y₀).mp h1
  exact ⟨sigma_comp h_row_inj a₁ a a₂ x x₀ z h2' h3,
         sigma_comp h_row_inj a a₁ a₂ y₀ x₀ z h1' h4⟩

variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]

omit [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C] in
theorem disagree_sigma_self_le {op : A → B → Option C} {d : ℕ}
    (h_row_inj : ∀ a b₁ b₂ c, op a b₁ = some c → op a b₂ = some c → b₁ = b₂)
    (h_row_def : ∀ a : A, (Finset.univ.filter (fun b : B => op a b = none)).card ≤ d)
    (a : A) :
    (Disagree (sigma op a a) some).card ≤ d := by
  calc (Disagree (sigma op a a) some).card
      ≤ (Finset.univ.filter (fun x : B => op a x = none)).card := by
        apply Finset.card_le_card
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_contra hne
        have hs : sigma op a a x = some x :=
          (sigma_eq_some_iff h_row_inj a a x x).mpr ⟨rfl, hne⟩
        exact (mem_disagree.mp hx) ⟨hs, by simp [hs]⟩
    _ ≤ d := h_row_def a

/-- Universal matching bound for two partial injections `f : X → Option C` and `g : Y → Option C`. -/
theorem card_unmatched_option_le {X Y : Type*} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] {f : X → Option C} {g : Y → Option C} {d₁ d₂ : ℕ}
    (hf_inj : ∀ x₁ x₂ c, f x₁ = some c → f x₂ = some c → x₁ = x₂)
    (hg_inj : ∀ y₁ y₂ c, g y₁ = some c → g y₂ = some c → y₁ = y₂)
    (hf_none : (Finset.univ.filter (fun x : X => f x = none)).card ≤ d₁)
    (hg_none : (Finset.univ.filter (fun y : Y => g y = none)).card ≤ d₂) :
    (Finset.univ.filter (fun y : Y => ¬(∃ x : X, f x = g y ∧ g y ≠ none))).card +
      Fintype.card X ≤ Fintype.card C + d₁ + d₂ := by
  let D₁ := Finset.univ.filter (fun x : X => f x ≠ none)
  let N₁ := Finset.univ.filter (fun x : X => f x = none)
  let Bad := Finset.univ.filter (fun y : Y => g y ≠ none ∧ ¬(∃ x : X, f x = g y ∧ g y ≠ none))
  let N₂ := Finset.univ.filter (fun y : Y => g y = none)
  let M := Finset.univ.filter (fun y : Y => ¬(∃ x : X, f x = g y ∧ g y ≠ none))
  have hX : Fintype.card X ≤ D₁.card + N₁.card := by
    have huniv : (Finset.univ : Finset X) ⊆ D₁ ∪ N₁ := by
      intro x _
      rw [Finset.mem_union]
      by_cases hfx : f x = none
      · right; simp [N₁, hfx]
      · left; simp [D₁, hfx]
    calc Fintype.card X = (Finset.univ : Finset X).card := Finset.card_univ.symm
      _ ≤ (D₁ ∪ N₁).card := Finset.card_le_card huniv
      _ ≤ D₁.card + N₁.card := Finset.card_union_le _ _
  have hM : M ⊆ Bad ∪ N₂ := by
    intro y hy
    rw [Finset.mem_union]
    by_cases hgy : g y = none
    · right; simp [N₂, hgy]
    · left
      simp only [M, Bad, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      exact ⟨hgy, hy⟩
  have hM_card : M.card ≤ Bad.card + d₂ := by
    calc M.card ≤ (Bad ∪ N₂).card := Finset.card_le_card hM
      _ ≤ Bad.card + N₂.card := Finset.card_union_le _ _
      _ ≤ Bad.card + d₂ := Nat.add_le_add_left hg_none _
  let I₁ := D₁.image f
  let I₂ := Bad.image g
  have hI₁ : I₁.card = D₁.card := by
    apply Finset.card_image_of_injOn
    intro x₁ hx₁ x₂ hx₂ heq
    have hx₁' : x₁ ∈ D₁ := Finset.mem_coe.mp hx₁
    have hx₂' : x₂ ∈ D₁ := Finset.mem_coe.mp hx₂
    simp only [D₁, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁' hx₂'
    rcases Option.ne_none_iff_exists'.mp hx₁' with ⟨c, hc⟩
    exact hf_inj x₁ x₂ c hc (heq.symm.trans hc)
  have hI₂ : I₂.card = Bad.card := by
    apply Finset.card_image_of_injOn
    intro y₁ hy₁ y₂ hy₂ heq
    have hy₁' : y₁ ∈ Bad := Finset.mem_coe.mp hy₁
    have hy₂' : y₂ ∈ Bad := Finset.mem_coe.mp hy₂
    simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and] at hy₁' hy₂'
    rcases Option.ne_none_iff_exists'.mp hy₁'.1 with ⟨c, hc⟩
    exact hg_inj y₁ y₂ c hc (heq.symm.trans hc)
  have hdisj : Disjoint I₁ I₂ := by
    rw [Finset.disjoint_left]
    intro o ho₁ ho₂
    rw [Finset.mem_image] at ho₁ ho₂
    rcases ho₁ with ⟨x, _, rfl⟩
    rcases ho₂ with ⟨y, hy, heq⟩
    simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    exact hy.2 ⟨x, heq.symm, hy.1⟩
  have hsubC : I₁ ∪ I₂ ⊆ Finset.univ.image (some : C → Option C) := by
    intro o ho
    rw [Finset.mem_union] at ho
    rcases ho with ho₁ | ho₂
    · rw [Finset.mem_image] at ho₁
      rcases ho₁ with ⟨x, hx, rfl⟩
      simp only [D₁, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rcases Option.ne_none_iff_exists'.mp hx with ⟨c, hc⟩
      rw [Finset.mem_image]
      exact ⟨c, Finset.mem_univ c, hc.symm⟩
    · rw [Finset.mem_image] at ho₂
      rcases ho₂ with ⟨y, hy, rfl⟩
      simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      rcases Option.ne_none_iff_exists'.mp hy.1 with ⟨c, hc⟩
      rw [Finset.mem_image]
      exact ⟨c, Finset.mem_univ c, hc.symm⟩
  have hIC : D₁.card + Bad.card ≤ Fintype.card C := by
    calc D₁.card + Bad.card = I₁.card + I₂.card := by rw [hI₁, hI₂]
      _ = (I₁ ∪ I₂).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ (Finset.univ.image (some : C → Option C)).card := Finset.card_le_card hsubC
      _ ≤ (Finset.univ : Finset C).card := Finset.card_image_le
      _ = Fintype.card C := Finset.card_univ
  have hN₁ : N₁.card ≤ d₁ := hf_none
  change M.card + Fintype.card X ≤ Fintype.card C + d₁ + d₂
  omega

omit [Fintype A] [DecidableEq A] in
theorem disagree_sigma_dom_le {op : A → B → Option C} {d : ℕ}
    (h_row_inj : ∀ a b₁ b₂ c, op a b₁ = some c → op a b₂ = some c → b₁ = b₂)
    (h_row_def : ∀ a : A, (Finset.univ.filter (fun b : B => op a b = none)).card ≤ d)
    (h_cardC_B : Fintype.card C ≤ Fintype.card B + d)
    (a₁ a₂ : A) :
    (Disagree (sigma op a₁ a₂) (sigma op a₁ a₂)).card ≤ 3 * d := by
  have hm := card_unmatched_option_le (h_row_inj a₁) (h_row_inj a₂) (h_row_def a₁) (h_row_def a₂)
  have heq : Disagree (sigma op a₁ a₂) (sigma op a₁ a₂) =
      Finset.univ.filter (fun y : B => ¬(∃ x : B, op a₁ x = op a₂ y ∧ op a₂ y ≠ none)) := by
    ext y
    rw [disagree_self]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Option.eq_none_iff_forall_not_mem]
    constructor
    · intro h ⟨x, hx⟩
      exact h x ((sigma_eq_some_iff h_row_inj a₁ a₂ y x).mpr hx)
    · intro h x hx
      exact h ⟨x, (sigma_eq_some_iff h_row_inj a₁ a₂ y x).mp hx⟩
  rw [heq]
  omega

theorem card_sigma_col_none_le {op : A → B → Option C} {d : ℕ}
    (h_row_inj : ∀ a b₁ b₂ c, op a b₁ = some c → op a b₂ = some c → b₁ = b₂)
    (h_col_inj : ∀ a₁ a₂ b c, op a₁ b = some c → op a₂ b = some c → a₁ = a₂)
    (h_row_def : ∀ a : A, (Finset.univ.filter (fun b : B => op a b = none)).card ≤ d)
    (h_col_def : ∀ b : B, (Finset.univ.filter (fun a : A => op a b = none)).card ≤ d)
    (h_cardC_B : Fintype.card C ≤ Fintype.card B + d)
    (a₂ : A) (x₀ : B) :
    (Finset.univ.filter (fun a : A => sigma op a₂ a x₀ = none)).card ≤ 3 * d := by
  have hm := card_unmatched_option_le (f := op a₂) (g := fun a : A => op a x₀)
    (h_row_inj a₂) (fun a₁ a'₁ c h1 h2 => h_col_inj a₁ a'₁ x₀ c h1 h2)
    (h_row_def a₂) (h_col_def x₀)
  have heq : Finset.univ.filter (fun a : A => sigma op a₂ a x₀ = none) =
      Finset.univ.filter (fun a : A => ¬(∃ x : B, op a₂ x = op a x₀ ∧ op a x₀ ≠ none)) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Option.eq_none_iff_forall_not_mem]
    constructor
    · intro h ⟨x, hx⟩
      exact h x ((sigma_eq_some_iff h_row_inj a₂ a x₀ x).mpr hx)
    · intro h x hx
      exact h ⟨x, (sigma_eq_some_iff h_row_inj a₂ a x₀ x).mp hx⟩
  rw [heq]
  omega

omit [Fintype B] in
theorem card_col_match_le {op : A → B → Option C} {d : ℕ}
    (h_row_inj : ∀ a b₁ b₂ c, op a b₁ = some c → op a b₂ = some c → b₁ = b₂)
    (h_col_inj : ∀ a₁ a₂ b c, op a₁ b = some c → op a₂ b = some c → a₁ = a₂)
    (h_col_def : ∀ b : B, (Finset.univ.filter (fun a : A => op a b = none)).card ≤ d)
    (h_cardC_A : Fintype.card C ≤ Fintype.card A + d)
    (x₀ y₀ : B) :
    (Finset.univ.filter (fun a₃ : A => ¬(∃ a₄ : A, sigma op a₄ a₃ x₀ = some y₀))).card ≤ 3 * d := by
  have hm := card_unmatched_option_le (f := fun a₄ : A => op a₄ y₀) (g := fun a₃ : A => op a₃ x₀)
    (fun a₁ a₂ c h1 h2 => h_col_inj a₁ a₂ y₀ c h1 h2)
    (fun a₁ a₂ c h1 h2 => h_col_inj a₁ a₂ x₀ c h1 h2)
    (h_col_def y₀) (h_col_def x₀)
  have heq : Finset.univ.filter (fun a₃ : A => ¬(∃ a₄ : A, sigma op a₄ a₃ x₀ = some y₀)) =
      Finset.univ.filter (fun a₃ : A => ¬(∃ a₄ : A, op a₄ y₀ = op a₃ x₀ ∧ op a₃ x₀ ≠ none)) := by
    ext a₃
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, sigma_eq_some_iff h_row_inj]
  rw [heq]
  omega

omit [Fintype A] [DecidableEq A] in
/-- For any triangle `(a₁, a₂, a₃)` whose three edges have small symmetry disagreement `≤ L`,
    `sigma op a₁ a₂` and `sigma op a₂ a₃` commute up to `12 * d + 3 * L` disagreements. -/
theorem sigma_comm_three {op : A → B → Option C} {d L : ℕ}
    (h_row_inj : ∀ a b₁ b₂ c, op a b₁ = some c → op a b₂ = some c → b₁ = b₂)
    (h_row_def : ∀ a : A, (Finset.univ.filter (fun b : B => op a b = none)).card ≤ d)
    (h_cardC_B : Fintype.card C ≤ Fintype.card B + d)
    {a₁ a₂ a₃ : A}
    (h12 : (Disagree (sigma op a₁ a₂) (sigma op a₂ a₁)).card ≤ L)
    (h23 : (Disagree (sigma op a₂ a₃) (sigma op a₃ a₂)).card ≤ L)
    (h13 : (Disagree (sigma op a₁ a₃) (sigma op a₃ a₁)).card ≤ L) :
    (Disagree (pcomp (sigma op a₁ a₂) (sigma op a₂ a₃))
              (pcomp (sigma op a₂ a₃) (sigma op a₁ a₂))).card ≤ 12 * d + 3 * L := by
  have hdom : ∀ u v : A, (Disagree (sigma op u v) (sigma op u v)).card ≤ 3 * d :=
    disagree_sigma_dom_le h_row_inj h_row_def h_cardC_B
  have hinj : ∀ u v : A, ∀ x y z : B, sigma op u v x = some z → sigma op u v y = some z → x = y :=
    sigma_inj_of_inv (sigma_inv h_row_inj)
  have hc1 := disagree_pcomp_sigma (sigma_inv h_row_inj) (sigma_comp h_row_inj) hdom a₁ a₂ a₃
  have hc2 : (Disagree (sigma op a₃ a₁) (pcomp (sigma op a₃ a₂) (sigma op a₂ a₁))).card ≤ 2 * (3 * d) := by
    rw [disagree_comm]
    exact disagree_pcomp_sigma (sigma_inv h_row_inj) (sigma_comp h_row_inj) hdom a₃ a₂ a₁
  have hc3 : (Disagree (pcomp (sigma op a₃ a₂) (sigma op a₂ a₁))
                       (pcomp (sigma op a₂ a₃) (sigma op a₁ a₂))).card ≤ 2 * L := by
    have h23' : (Disagree (sigma op a₃ a₂) (sigma op a₂ a₃)).card ≤ L := by
      rw [disagree_comm]; exact h23
    have h12' : (Disagree (sigma op a₂ a₁) (sigma op a₁ a₂)).card ≤ L := by
      rw [disagree_comm]; exact h12
    calc (Disagree (pcomp (sigma op a₃ a₂) (sigma op a₂ a₁))
                   (pcomp (sigma op a₂ a₃) (sigma op a₁ a₂))).card
        ≤ (Disagree (sigma op a₃ a₂) (sigma op a₂ a₃)).card +
          (Disagree (sigma op a₂ a₁) (sigma op a₁ a₂)).card := disagree_pcomp (hinj a₂ a₁)
      _ ≤ L + L := Nat.add_le_add h23' h12'
      _ = 2 * L := (two_mul L).symm
  have ht1 := disagree_triangle (pcomp (sigma op a₁ a₂) (sigma op a₂ a₃))
    (sigma op a₁ a₃) (sigma op a₃ a₁)
  have ht2 := disagree_triangle (pcomp (sigma op a₁ a₂) (sigma op a₂ a₃))
    (sigma op a₃ a₁) (pcomp (sigma op a₃ a₂) (sigma op a₂ a₁))
  have ht3 := disagree_triangle (pcomp (sigma op a₁ a₂) (sigma op a₂ a₃))
    (pcomp (sigma op a₃ a₂) (sigma op a₂ a₁)) (pcomp (sigma op a₂ a₃) (sigma op a₁ a₂))
  omega

omit [DecidableEq A] [Fintype B] [Fintype C] [DecidableEq C] in
/-- If a partial map `g : A → Option B` is injective where defined, at most `S.card` elements
    `a : A` can map into `some '' S`. -/
theorem card_preimage_disagree_le {g : A → Option B}
    (hg_inj : ∀ a₁ a₂ y, g a₁ = some y → g a₂ = some y → a₁ = a₂)
    (S : Finset B) :
    (Finset.univ.filter (fun a : A => ∃ y ∈ S, g a = some y)).card ≤ S.card := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
  · simp
  · let φ : A → B := fun a => (g a).getD y₀
    have hφ : ∀ a ∈ Finset.univ.filter (fun a : A => ∃ y ∈ S, g a = some y), φ a ∈ S := by
      intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      rcases ha with ⟨y, hy, hga⟩
      simp [φ, hga, hy]
    apply Finset.card_le_card_of_injOn φ hφ
    intro a₁ ha₁ a₂ ha₂ heq
    have ha₁' := Finset.mem_coe.mp ha₁
    have ha₂' := Finset.mem_coe.mp ha₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha₁' ha₂'
    rcases ha₁' with ⟨y₁, _, hga₁⟩
    rcases ha₂' with ⟨y₂, _, hga₂⟩
    have hy : y₁ = y₂ := by simpa [φ, hga₁, hga₂] using heq
    subst hy
    exact hg_inj a₁ a₂ y₁ hga₁ hga₂

omit [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C] in
theorem sigma_col_inj {op : A → B → Option C}
    (h_row_inj : ∀ a b₁ b₂ c, op a b₁ = some c → op a b₂ = some c → b₁ = b₂)
    (h_col_inj : ∀ a₁ a₂ b c, op a₁ b = some c → op a₂ b = some c → a₁ = a₂)
    (a₀ : A) (x₀ : B) (a₁ a₂ : A) (y : B)
    (h1 : sigma op a₀ a₁ x₀ = some y) (h2 : sigma op a₀ a₂ x₀ = some y) :
    a₁ = a₂ := by
  rw [sigma_eq_some_iff h_row_inj] at h1 h2
  rcases Option.ne_none_iff_exists'.mp h1.2 with ⟨c, hc⟩
  have hc2 : op a₂ x₀ = some c := h2.1.symm.trans (h1.1.trans hc)
  exact h_col_inj a₁ a₂ x₀ c hc hc2

/-- **Lemma A (`disagree_le_of_good_point`)**:
    If `sigma op a₁ a₂ x₀ = some y₀` and `sigma op a₄ a₃ x₀ = some y₀` at a point `x₀`
    where `x₀, y₀` are col-good and `a₄` is row-good for `a₁, a₂`, then
    `(Disagree (sigma op a₁ a₂) (sigma op a₃ a₄)).card ≤ 32 * d`. -/
theorem disagree_le_of_good_point {op : A → B → Option C} {d : ℕ}
    (h_row_inj : ∀ a b₁ b₂ c, op a b₁ = some c → op a b₂ = some c → b₁ = b₂)
    (h_col_inj : ∀ a₁ a₂ b c, op a₁ b = some c → op a₂ b = some c → a₁ = a₂)
    (h_row_def : ∀ a : A, (Finset.univ.filter (fun b : B => op a b = none)).card ≤ d)
    (h_col_def : ∀ b : B, (Finset.univ.filter (fun a : A => op a b = none)).card ≤ d)
    (h_cardC_B : Fintype.card C ≤ Fintype.card B + d)
    (h_cardB_A : Fintype.card B ≤ Fintype.card A + 2 * d)
    {a₁ a₂ a₃ a₄ : A} {x₀ y₀ : B}
    (h12 : sigma op a₁ a₂ x₀ = some y₀)
    (h43 : sigma op a₄ a₃ x₀ = some y₀)
    (hcol_a₂_x₀ : (Finset.univ.filter (fun a : A => x₀ ∈ Disagree (sigma op a₂ a) (sigma op a a₂))).card ≤ 4 * d)
    (hcol_a₃_x₀ : (Finset.univ.filter (fun a : A => x₀ ∈ Disagree (sigma op a₃ a) (sigma op a a₃))).card ≤ 4 * d)
    (hcol_a₁_y₀ : (Finset.univ.filter (fun a : A => y₀ ∈ Disagree (sigma op a₁ a) (sigma op a a₁))).card ≤ 4 * d)
    (hcol_a₄_y₀ : (Finset.univ.filter (fun a : A => y₀ ∈ Disagree (sigma op a₄ a) (sigma op a a₄))).card ≤ 4 * d)
    (hrow_a₁_a₄ : (Disagree (sigma op a₁ a₄) (sigma op a₄ a₁)).card ≤ 4 * d)
    (hrow_a₂_a₄ : (Disagree (sigma op a₂ a₄) (sigma op a₄ a₂)).card ≤ 4 * d) :
    (Disagree (sigma op a₁ a₂) (sigma op a₃ a₄)).card ≤ 32 * d := by
  let E2 := Finset.univ.filter (fun a : A => x₀ ∈ Disagree (sigma op a₂ a) (sigma op a a₂))
  let E3 := Finset.univ.filter (fun a : A => x₀ ∈ Disagree (sigma op a₃ a) (sigma op a a₃))
  let E4 := Finset.univ.filter (fun a : A => sigma op a₄ a x₀ = none)
  let E5 := Finset.univ.filter (fun a : A => y₀ ∈ Disagree (sigma op a₁ a) (sigma op a a₁))
  let E6 := Finset.univ.filter (fun a : A => sigma op a₂ a y₀ = none)
  let E7 := Finset.univ.filter (fun a : A => y₀ ∈ Disagree (sigma op a₄ a) (sigma op a a₄))
  let E8 := Finset.univ.filter (fun a : A => ∃ u ∈ Disagree (sigma op a₁ a₄) (sigma op a₄ a₁),
    sigma op a₂ a x₀ = some u)
  let E9 := Finset.univ.filter (fun a : A => ∃ u ∈ Disagree (sigma op a₂ a₄) (sigma op a₄ a₂),
    sigma op a₂ a x₀ = some u)
  have hE2 : E2.card ≤ 4 * d := hcol_a₂_x₀
  have hE3 : E3.card ≤ 4 * d := hcol_a₃_x₀
  have hE4 : E4.card ≤ 3 * d :=
    card_sigma_col_none_le h_row_inj h_col_inj h_row_def h_col_def h_cardC_B a₄ x₀
  have hE5 : E5.card ≤ 4 * d := hcol_a₁_y₀
  have hE6 : E6.card ≤ 3 * d :=
    card_sigma_col_none_le h_row_inj h_col_inj h_row_def h_col_def h_cardC_B a₂ y₀
  have hE7 : E7.card ≤ 4 * d := hcol_a₄_y₀
  have hE8 : E8.card ≤ 4 * d :=
    (card_preimage_disagree_le (sigma_col_inj h_row_inj h_col_inj a₂ x₀) _).trans hrow_a₁_a₄
  have hE9 : E9.card ≤ 4 * d :=
    (card_preimage_disagree_le (sigma_col_inj h_row_inj h_col_inj a₂ x₀) _).trans hrow_a₂_a₄
  let BadA := E2 ∪ E3 ∪ E4 ∪ E5 ∪ E6 ∪ E7 ∪ E8 ∪ E9
  have hBadA : BadA.card ≤ 30 * d := by
    have u1 := Finset.card_union_le (E2 ∪ E3 ∪ E4 ∪ E5 ∪ E6 ∪ E7 ∪ E8) E9
    have u2 := Finset.card_union_le (E2 ∪ E3 ∪ E4 ∪ E5 ∪ E6 ∪ E7) E8
    have u3 := Finset.card_union_le (E2 ∪ E3 ∪ E4 ∪ E5 ∪ E6) E7
    have u4 := Finset.card_union_le (E2 ∪ E3 ∪ E4 ∪ E5) E6
    have u5 := Finset.card_union_le (E2 ∪ E3 ∪ E4) E5
    have u6 := Finset.card_union_le (E2 ∪ E3) E4
    have u7 := Finset.card_union_le E2 E3
    change BadA.card ≤ (E2 ∪ E3 ∪ E4 ∪ E5 ∪ E6 ∪ E7 ∪ E8).card + E9.card at u1
    omega
  let GoodA := Finset.univ.filter (fun a : A => a ∉ BadA)
  have hGoodA_union : (Finset.univ : Finset A) ⊆ GoodA ∪ BadA := by
    intro a _
    rw [Finset.mem_union]
    by_cases ha : a ∈ BadA
    · exact Or.inr ha
    · left; simp [GoodA, ha]
  have hGoodA_card : Fintype.card A ≤ GoodA.card + BadA.card := by
    calc Fintype.card A = (Finset.univ : Finset A).card := Finset.card_univ.symm
      _ ≤ (GoodA ∪ BadA).card := Finset.card_le_card hGoodA_union
      _ ≤ GoodA.card + BadA.card := Finset.card_union_le _ _
  have h_good_agree : ∀ a ∈ GoodA, ∃ x : B,
      sigma op a₄ a x₀ = some x ∧ x ∉ Disagree (sigma op a₁ a₂) (sigma op a₃ a₄) := by
    intro a ha
    simp only [GoodA, BadA, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      not_or] at ha
    rcases ha with ⟨⟨⟨⟨⟨⟨⟨ha2, ha3⟩, ha4⟩, ha5⟩, ha6⟩, ha7⟩, ha8⟩, ha9⟩
    simp only [E2, E3, E4, E5, E6, E7, E8, E9, Finset.mem_filter, Finset.mem_univ, true_and,
      not_mem_disagree, not_exists, not_and] at ha2 ha3 ha4 ha5 ha6 ha7 ha8 ha9
    rcases Option.ne_none_iff_exists'.mp ha2.2 with ⟨u, hu⟩
    have hu' : sigma op a a₂ x₀ = some u := ha2.1.symm.trans hu
    rcases Option.ne_none_iff_exists'.mp ha3.2 with ⟨z₃, hz₃⟩
    have hz₃' : sigma op a a₃ x₀ = some z₃ := ha3.1.symm.trans hz₃
    rcases Option.ne_none_iff_exists'.mp ha4 with ⟨x, hx⟩
    rcases Option.ne_none_iff_exists'.mp ha5.2 with ⟨z'₁, hz'₁⟩
    have hz'₁' : sigma op a a₁ y₀ = some z'₁ := ha5.1.symm.trans hz'₁
    rcases Option.ne_none_iff_exists'.mp ha6 with ⟨v, hv⟩
    rcases Option.ne_none_iff_exists'.mp ha7.2 with ⟨w, hw⟩
    have hw' : sigma op a a₄ y₀ = some w := ha7.1.symm.trans hw
    have hu8 : u ∉ Disagree (sigma op a₁ a₄) (sigma op a₄ a₁) := fun h => ha8 u h hu
    have hu9 : u ∉ Disagree (sigma op a₂ a₄) (sigma op a₄ a₂) := fun h => ha9 u h hu
    rw [not_mem_disagree] at hu8 hu9
    rcases Option.ne_none_iff_exists'.mp hu8.2 with ⟨q₁, hq₁⟩
    have hq₁' : sigma op a₄ a₁ u = some q₁ := hu8.1.symm.trans hq₁
    rcases Option.ne_none_iff_exists'.mp hu9.2 with ⟨q₂, hq₂⟩
    have hq₂' : sigma op a₄ a₂ u = some q₂ := hu9.1.symm.trans hq₂
    -- Step 1: sigma_master_comm on (a₁, a₂, a) at y₀
    have h21_y0 : sigma op a₂ a₁ y₀ = some x₀ := (sigma_inv h_row_inj a₁ a₂ x₀ y₀).mp h12
    have step1 := sigma_master_comm h_row_inj a₁ a₂ a y₀ x₀ v z'₁ h21_y0 hv hz'₁ hz'₁'
    have hz1_eq_u : z'₁ = u := Option.some.inj (step1.2.symm.trans hu')
    have h12_vu : sigma op a₁ a₂ v = some u := hz1_eq_u ▸ step1.1
    have h21_u : sigma op a₂ a₁ u = some v := (sigma_inv h_row_inj a₁ a₂ v u).mp h12_vu
    -- Step 2: sigma_master_comm on (a₁, a₂, a₄) at u
    have step2 := sigma_master_comm h_row_inj a₁ a₂ a₄ u v q₂ q₁ h21_u hq₂ hq₁ hq₁'
    have hq2_eq_x : q₂ = x :=
      Option.some.inj ((sigma_comp h_row_inj a₄ a₂ a x₀ u q₂ hu hq₂').symm.trans hx)
    have hq1_eq_w : q₁ = w :=
      Option.some.inj ((sigma_comp h_row_inj a₄ a₂ a y₀ v q₁ hv step2.2).symm.trans hw)
    have h12_xw : sigma op a₁ a₂ x = some w := hq2_eq_x ▸ hq1_eq_w ▸ step2.1
    -- Step 3: sigma_master_comm on (a₃, a₄, a) at x₀
    have step3 := sigma_master_comm h_row_inj a₃ a₄ a x₀ y₀ x z₃ h43 hx hz₃ hz₃'
    have hz3_eq_w : z₃ = w := Option.some.inj (step3.2.symm.trans hw')
    have h34_xw : sigma op a₃ a₄ x = some w := hz3_eq_w ▸ step3.1
    refine ⟨x, hx, ?_⟩
    rw [not_mem_disagree]
    exact ⟨h12_xw.trans h34_xw.symm, by simp [h12_xw]⟩
  let GoodB := Finset.univ.filter (fun x : B => x ∉ Disagree (sigma op a₁ a₂) (sigma op a₃ a₄))
  have hGoodA_le_GoodB : GoodA.card ≤ GoodB.card := by
    rcases GoodA.eq_empty_or_nonempty with h_emp | ⟨a_def, ha_def⟩
    · simp [h_emp]
    · rcases h_good_agree a_def ha_def with ⟨x_def, _, hx_def⟩
      let ψ : A → B := fun a => (sigma op a₄ a x₀).getD x_def
      have hψ : ∀ a ∈ GoodA, ψ a ∈ GoodB := by
        intro a ha
        rcases h_good_agree a ha with ⟨x, hx, hx_nd⟩
        simp [GoodB, ψ, hx, hx_nd]
      apply Finset.card_le_card_of_injOn ψ hψ
      intro r₁ hr₁ r₂ hr₂ heq
      rcases h_good_agree r₁ (Finset.mem_coe.mp hr₁) with ⟨x₁, hx₁, _⟩
      rcases h_good_agree r₂ (Finset.mem_coe.mp hr₂) with ⟨x₂, hx₂, _⟩
      have hx12 : x₁ = x₂ := by simpa [ψ, hx₁, hx₂] using heq
      subst hx12
      exact sigma_col_inj h_row_inj h_col_inj a₄ x₀ r₁ r₂ x₁ hx₁ hx₂
  have hGoodB_le : GoodB.card + (Disagree (sigma op a₁ a₂) (sigma op a₃ a₄)).card ≤ Fintype.card B := by
    have hdisj : Disjoint GoodB (Disagree (sigma op a₁ a₂) (sigma op a₃ a₄)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [GoodB, Finset.mem_filter, Finset.mem_univ, true_and] at hx1
      exact hx1 hx2
    calc GoodB.card + (Disagree (sigma op a₁ a₂) (sigma op a₃ a₄)).card
        = (GoodB ∪ Disagree (sigma op a₁ a₂) (sigma op a₃ a₄)).card :=
          (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ Fintype.card B := Finset.card_le_univ _
  omega

omit [DecidableEq C] in
/-- If `sigma op a₁ a₂ x₀ = some y₀` and `sigma op a₃ a₄ x₀ = some y₀`, then
    `(Disagree (sigma op a₁ a₂) (sigma op a₃ a₄)).card ≤ 36 * d`. -/
theorem disagree_le_of_agree_at_point {op : A → B → Option C} {d : ℕ}
    (h_row_inj : ∀ a b₁ b₂ c, op a b₁ = some c → op a b₂ = some c → b₁ = b₂)
    (h_col_inj : ∀ a₁ a₂ b c, op a₁ b = some c → op a₂ b = some c → a₁ = a₂)
    (h_row_def : ∀ a : A, (Finset.univ.filter (fun b : B => op a b = none)).card ≤ d)
    (h_col_def : ∀ b : B, (Finset.univ.filter (fun a : A => op a b = none)).card ≤ d)
    (h_cardC_B : Fintype.card C ≤ Fintype.card B + d)
    (h_cardB_A : Fintype.card B ≤ Fintype.card A + 2 * d)
    (h_symm_raw : ∀ a₁ a₂ : A, (Disagree (sigma op a₁ a₂) (sigma op a₂ a₁)).card ≤ 4 * d)
    (h_col_symm : ∀ a₀ : A, ∀ x : B, op a₀ x ≠ none →
      (Finset.univ.filter (fun a : A => x ∈ Disagree (sigma op a₀ a) (sigma op a a₀))).card ≤ 4 * d)
    {a₁ a₂ a₃ a₄ : A} {x₀ y₀ : B}
    (h12 : sigma op a₁ a₂ x₀ = some y₀)
    (h34 : sigma op a₃ a₄ x₀ = some y₀) :
    (Disagree (sigma op a₁ a₂) (sigma op a₃ a₄)).card ≤ 36 * d := by
  classical
  have h12' := (sigma_eq_some_iff h_row_inj a₁ a₂ x₀ y₀).mp h12
  have h34' := (sigma_eq_some_iff h_row_inj a₃ a₄ x₀ y₀).mp h34
  have hop_a₂_x₀ : op a₂ x₀ ≠ none := h12'.2
  have hop_a₁_y₀ : op a₁ y₀ ≠ none := by rw [h12'.1]; exact h12'.2
  have hop_a₄_x₀ : op a₄ x₀ ≠ none := h34'.2
  have hop_a₃_y₀ : op a₃ y₀ ≠ none := by rw [h34'.1]; exact h34'.2
  have h1 : (Disagree (sigma op a₁ a₂) (sigma op a₄ a₃)).card ≤ 32 * d :=
    disagree_le_of_good_point h_row_inj h_col_inj h_row_def h_col_def h_cardC_B h_cardB_A h12 h34
      (h_col_symm a₂ x₀ hop_a₂_x₀) (h_col_symm a₄ x₀ hop_a₄_x₀)
      (h_col_symm a₁ y₀ hop_a₁_y₀) (h_col_symm a₃ y₀ hop_a₃_y₀)
      (h_symm_raw a₁ a₃) (h_symm_raw a₂ a₃)
  have h2 : (Disagree (sigma op a₄ a₃) (sigma op a₃ a₄)).card ≤ 4 * d := h_symm_raw a₄ a₃
  have htri := disagree_triangle (sigma op a₁ a₂) (sigma op a₄ a₃) (sigma op a₃ a₄)
  omega

omit [DecidableEq A] [DecidableEq C] in
/-- **The Partial Latin Square Power-of-2 Sandwich Theorem**:
    Given an approximate partial Latin square `op : A → B → Option C` with defect parameter `d`
    satisfying row/column injectivity, row/column definedness, and `2 × 2` symmetry bounds,
    there exists `r : ℕ` such that `Fintype.card A ≤ 2 ^ r` and
    `(Fintype.card A - 3 * d) * 2 ^ r ≤ (Fintype.card A) ^ 2`. -/
theorem partial_latin_square_two_pow_sandwich (a₀ : A) {op : A → B → Option C} {d : ℕ}
    (h_row_inj : ∀ a b₁ b₂ c, op a b₁ = some c → op a b₂ = some c → b₁ = b₂)
    (h_col_inj : ∀ a₁ a₂ b c, op a₁ b = some c → op a₂ b = some c → a₁ = a₂)
    (h_row_def : ∀ a : A, (Finset.univ.filter (fun b : B => op a b = none)).card ≤ d)
    (h_col_def : ∀ b : B, (Finset.univ.filter (fun a : A => op a b = none)).card ≤ d)
    (h_cardC_B : Fintype.card C ≤ Fintype.card B + d)
    (h_cardC_A : Fintype.card C ≤ Fintype.card A + d)
    (h_cardB_A : Fintype.card B ≤ Fintype.card A + 2 * d)
    (h_symm_raw : ∀ a₁ a₂ : A, (Disagree (sigma op a₁ a₂) (sigma op a₂ a₁)).card ≤ 4 * d)
    (h_col_symm : ∀ a₀ : A, ∀ x : B, op a₀ x ≠ none →
      (Finset.univ.filter (fun a : A => x ∈ Disagree (sigma op a₀ a) (sigma op a a₀))).card ≤ 4 * d)
    (hdA : 6 * d < Fintype.card A)
    (hdB : 900 * d < Fintype.card B) :
    ∃ r : ℕ, Fintype.card A ≤ 2 ^ r ∧
      (Fintype.card A - 3 * d) * 2 ^ r ≤ (Fintype.card A) ^ 2 := by
  classical
  let K := 36 * d
  have h_self : ∀ a : A, (Disagree (sigma op a a) some).card ≤ K := by
    intro a
    have := disagree_sigma_self_le h_row_inj h_row_def a
    omega
  have h_inv : ∀ a₁ a₂ : A, ∀ x y : B,
      sigma op a₁ a₂ x = some y ↔ sigma op a₂ a₁ y = some x :=
    sigma_inv h_row_inj
  have h_comp : ∀ a₁ a₂ a₃ : A, ∀ x y z : B,
      sigma op a₂ a₃ x = some y → sigma op a₁ a₂ y = some z → sigma op a₁ a₃ x = some z :=
    sigma_comp h_row_inj
  have h_dom : ∀ a₁ a₂ : A, (Disagree (sigma op a₁ a₂) (sigma op a₁ a₂)).card ≤ K := by
    intro a₁ a₂
    have := disagree_sigma_dom_le h_row_inj h_row_def h_cardC_B a₁ a₂
    omega
  have h_symm : ∀ a₁ a₂ : A, (Disagree (sigma op a₁ a₂) (sigma op a₂ a₁)).card ≤ K := by
    intro a₁ a₂
    have := h_symm_raw a₁ a₂
    omega
  have h_gap : ∀ p q : A × A,
      (Disagree (sigma op p.1 p.2) (sigma op q.1 q.2)).card ≤ K ∨
      Fintype.card B - K ≤ (Disagree (sigma op p.1 p.2) (sigma op q.1 q.2)).card := by
    intro p q
    by_cases h_all : Disagree (sigma op p.1 p.2) (sigma op q.1 q.2) = Finset.univ
    · right
      rw [h_all, Finset.card_univ]
      omega
    · left
      have h_ne : (Finset.univ \ Disagree (sigma op p.1 p.2) (sigma op q.1 q.2)).Nonempty := by
        rw [Finset.sdiff_nonempty]
        intro hsub
        exact h_all (Finset.eq_univ_of_forall fun x => hsub (Finset.mem_univ x))
      rcases h_ne with ⟨x₀, hx₀⟩
      rw [Finset.mem_sdiff, not_mem_disagree] at hx₀
      rcases Option.ne_none_iff_exists'.mp hx₀.2.2 with ⟨y₀, hy₀⟩
      have hq : sigma op q.1 q.2 x₀ = some y₀ := hx₀.2.1.symm.trans hy₀
      exact disagree_le_of_agree_at_point h_row_inj h_col_inj h_row_def h_col_def h_cardC_B h_cardB_A
        h_symm_raw h_col_symm hy₀ hq
  have h_exists_good_x : ∀ p : A × A, ∃ x₀ y₀ : B, sigma op p.1 p.2 x₀ = some y₀ := by
    intro p
    have hdom_p := disagree_sigma_dom_le h_row_inj h_row_def h_cardC_B p.1 p.2
    have h_ne_univ : Disagree (sigma op p.1 p.2) (sigma op p.1 p.2) ≠ Finset.univ := by
      intro hall
      rw [hall, Finset.card_univ] at hdom_p
      omega
    have h_ne : (Finset.univ \ Disagree (sigma op p.1 p.2) (sigma op p.1 p.2)).Nonempty := by
      rw [Finset.sdiff_nonempty]
      intro hsub
      exact h_ne_univ (Finset.eq_univ_of_forall fun x => hsub (Finset.mem_univ x))
    rcases h_ne with ⟨x₀, hx₀⟩
    rw [Finset.mem_sdiff, not_mem_disagree] at hx₀
    rcases Option.ne_none_iff_exists'.mp hx₀.2.2 with ⟨y₀, hy₀⟩
    exact ⟨x₀, y₀, hy₀⟩
  have h_fiber_fst : ∀ p : A × A,
      Fintype.card A - 3 * d ≤
        (Finset.univ.filter (fun a₃ : A => ∃ a₄ : A,
          (Disagree (sigma op p.1 p.2) (sigma op a₃ a₄)).card ≤ K)).card := by
    intro p
    rcases h_exists_good_x p with ⟨x₀, y₀, hp⟩
    let S0 := Finset.univ.filter (fun a₃ : A => ¬(∃ a₄ : A, sigma op a₄ a₃ y₀ = some x₀))
    have hS0 : S0.card ≤ 3 * d := card_col_match_le h_row_inj h_col_inj h_col_def h_cardC_A y₀ x₀
    let S1 := Finset.univ.filter (fun a₃ : A => ∃ a₄ : A,
      (Disagree (sigma op p.1 p.2) (sigma op a₃ a₄)).card ≤ K)
    have huniv : (Finset.univ : Finset A) ⊆ S1 ∪ S0 := by
      intro a₃ _
      rw [Finset.mem_union]
      by_cases h : ∃ a₄ : A, sigma op a₄ a₃ y₀ = some x₀
      · left
        simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases h with ⟨a₄, ha₄⟩
        have ha₄' : sigma op a₃ a₄ x₀ = some y₀ := (sigma_inv h_row_inj a₃ a₄ x₀ y₀).mpr ha₄
        exact ⟨a₄, disagree_le_of_agree_at_point h_row_inj h_col_inj h_row_def h_col_def h_cardC_B h_cardB_A
          h_symm_raw h_col_symm hp ha₄'⟩
      · right
        simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and]
        exact h
    have hcard : Fintype.card A ≤ S1.card + S0.card := by
      calc Fintype.card A = (Finset.univ : Finset A).card := Finset.card_univ.symm
        _ ≤ (S1 ∪ S0).card := Finset.card_le_card huniv
        _ ≤ S1.card + S0.card := Finset.card_union_le _ _
    change Fintype.card A - 3 * d ≤ S1.card
    omega
  have h_fiber_snd : ∀ p : A × A,
      Fintype.card A - 3 * d ≤
        (Finset.univ.filter (fun a₄ : A => ∃ a₃ : A,
          (Disagree (sigma op p.1 p.2) (sigma op a₃ a₄)).card ≤ K)).card := by
    intro p
    rcases h_exists_good_x p with ⟨x₀, y₀, hp⟩
    let S0 := Finset.univ.filter (fun a₄ : A => ¬(∃ a₃ : A, sigma op a₃ a₄ x₀ = some y₀))
    have hS0 : S0.card ≤ 3 * d := card_col_match_le h_row_inj h_col_inj h_col_def h_cardC_A x₀ y₀
    let S1 := Finset.univ.filter (fun a₄ : A => ∃ a₃ : A,
      (Disagree (sigma op p.1 p.2) (sigma op a₃ a₄)).card ≤ K)
    have huniv : (Finset.univ : Finset A) ⊆ S1 ∪ S0 := by
      intro a₄ _
      rw [Finset.mem_union]
      by_cases h : ∃ a₃ : A, sigma op a₃ a₄ x₀ = some y₀
      · left
        simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases h with ⟨a₃, ha₃⟩
        exact ⟨a₃, disagree_le_of_agree_at_point h_row_inj h_col_inj h_row_def h_col_def h_cardC_B h_cardB_A
          h_symm_raw h_col_symm hp ha₃⟩
      · right
        simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and]
        exact h
    have hcard : Fintype.card A ≤ S1.card + S0.card := by
      calc Fintype.card A = (Finset.univ : Finset A).card := Finset.card_univ.symm
        _ ≤ (S1 ∪ S0).card := Finset.card_le_card huniv
        _ ≤ S1.card + S0.card := Finset.card_union_le _ _
    change Fintype.card A - 3 * d ≤ S1.card
    omega
  have h_base_inj : ∀ a₁ a₂ : A,
      (Disagree (sigma op a₁ a₀) (sigma op a₂ a₀)).card ≤ K → a₁ = a₂ := by
    intro a₁ a₂ hle
    have h_ne_univ : Disagree (sigma op a₁ a₀) (sigma op a₂ a₀) ≠ Finset.univ := by
      intro hall
      rw [hall, Finset.card_univ] at hle
      omega
    have h_ne : (Finset.univ \ Disagree (sigma op a₁ a₀) (sigma op a₂ a₀)).Nonempty := by
      rw [Finset.sdiff_nonempty]
      intro hsub
      exact h_ne_univ (Finset.eq_univ_of_forall fun x => hsub (Finset.mem_univ x))
    rcases h_ne with ⟨x₀, hx₀⟩
    rw [Finset.mem_sdiff, not_mem_disagree] at hx₀
    rcases Option.ne_none_iff_exists'.mp hx₀.2.2 with ⟨y₀, hy₀⟩
    have hy₀' : sigma op a₂ a₀ x₀ = some y₀ := hx₀.2.1.symm.trans hy₀
    have h1 : sigma op a₀ a₁ y₀ = some x₀ := (sigma_inv h_row_inj a₁ a₀ x₀ y₀).mp hy₀
    have h2 : sigma op a₀ a₂ y₀ = some x₀ := (sigma_inv h_row_inj a₂ a₀ x₀ y₀).mp hy₀'
    exact sigma_col_inj h_row_inj h_col_inj a₀ y₀ a₁ a₂ x₀ h1 h2
  exact approx_two_group_sandwich a₀ (3 * d) K (sigma op)
    h_self h_inv h_comp h_dom h_symm h_gap h_fiber_fst h_fiber_snd h_base_inj
    (by omega) (by omega)

omit [Fintype A] [DecidableEq A] in
/-- Row symmetry bound `(Disagree (sigma op a₁ a₂) (sigma op a₂ a₁)).card ≤ 4 * d` derived directly
    from the universal `2 × 2` rectangle law `h_rect`. -/
theorem disagree_symm_of_rect {op : A → B → Option C} {d : ℕ}
    (h_row_inj : ∀ a b₁ b₂ c, op a b₁ = some c → op a b₂ = some c → b₁ = b₂)
    (h_row_def : ∀ a : A, (Finset.univ.filter (fun b : B => op a b = none)).card ≤ d)
    (h_row_surj : ∀ a : A, (Finset.univ.filter (fun c : C => ¬∃ b : B, op a b = some c)).card ≤ d)
    (h_rect : ∀ a₁ a₂ b₁ b₂ c₁ c₂ c'₂,
      op a₁ b₁ = some c₁ → op a₂ b₂ = some c₁ →
      op a₁ b₂ = some c₂ → op a₂ b₁ = some c'₂ → c₂ = c'₂)
    (a₁ a₂ : A) :
    (Disagree (sigma op a₁ a₂) (sigma op a₂ a₁)).card ≤ 4 * d := by
  classical
  let E1 := Finset.univ.filter (fun b₁ : B => op a₁ b₁ = none)
  let E2 := Finset.univ.filter (fun b₁ : B => op a₂ b₁ = none)
  let BadC := Finset.univ.filter (fun c : C => ¬∃ b₂ : B, op a₂ b₂ = some c)
  let E3 := Finset.univ.filter (fun b₁ : B => ∃ c ∈ BadC, op a₁ b₁ = some c)
  let E4 := Finset.univ.filter (fun b₁ : B => ∃ b₂ ∈ E1, sigma op a₂ a₁ b₁ = some b₂)
  have hE1 : E1.card ≤ d := h_row_def a₁
  have hE2 : E2.card ≤ d := h_row_def a₂
  have hE3 : E3.card ≤ d :=
    (card_preimage_disagree_le (h_row_inj a₁) BadC).trans (h_row_surj a₂)
  have hE4 : E4.card ≤ d :=
    (card_preimage_disagree_le (sigma_inj_of_inv (sigma_inv h_row_inj) a₂ a₁) E1).trans hE1
  have hsub : Disagree (sigma op a₁ a₂) (sigma op a₂ a₁) ⊆ E1 ∪ E2 ∪ E3 ∪ E4 := by
    intro b₁ hb₁
    rw [Finset.mem_union, Finset.mem_union, Finset.mem_union]
    by_cases h1 : b₁ ∈ E1
    · exact Or.inl (Or.inl (Or.inl h1))
    by_cases h2 : b₁ ∈ E2
    · exact Or.inl (Or.inl (Or.inr h2))
    by_cases h3 : b₁ ∈ E3
    · exact Or.inl (Or.inr h3)
    by_cases h4 : b₁ ∈ E4
    · exact Or.inr h4
    exfalso
    have h1' : op a₁ b₁ ≠ none := by simpa [E1] using h1
    have h2' : op a₂ b₁ ≠ none := by simpa [E2] using h2
    rcases Option.ne_none_iff_exists'.mp h1' with ⟨c₁, hc₁⟩
    rcases Option.ne_none_iff_exists'.mp h2' with ⟨c'₂, hc'₂⟩
    have hc₁_good : ∃ b₂ : B, op a₂ b₂ = some c₁ := by
      by_contra hnc
      exact h3 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, c₁,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnc⟩, hc₁⟩)
    rcases hc₁_good with ⟨b₂, hb₂⟩
    have hsig21 : sigma op a₂ a₁ b₁ = some b₂ :=
      (sigma_eq_some_iff h_row_inj a₂ a₁ b₁ b₂).mpr ⟨hb₂.trans hc₁.symm, hc₁ ▸ Option.some_ne_none c₁⟩
    have hb₂_ne : op a₁ b₂ ≠ none := fun hnone =>
      h4 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, b₂,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnone⟩, hsig21⟩)
    rcases Option.ne_none_iff_exists'.mp hb₂_ne with ⟨c₂, hc₂⟩
    have heq : c₂ = c'₂ := h_rect a₁ a₂ b₁ b₂ c₁ c₂ c'₂ hc₁ hb₂ hc₂ hc'₂
    have hsig12 : sigma op a₁ a₂ b₁ = some b₂ :=
      (sigma_eq_some_iff h_row_inj a₁ a₂ b₁ b₂).mpr ⟨hc₂.trans (heq ▸ hc'₂.symm), hc'₂ ▸ Option.some_ne_none c'₂⟩
    exact (mem_disagree.mp hb₁) ⟨hsig12.trans hsig21.symm, hsig12 ▸ Option.some_ne_none b₂⟩
  have hcard : (Disagree (sigma op a₁ a₂) (sigma op a₂ a₁)).card ≤ E1.card + E2.card + E3.card + E4.card := by
    calc (Disagree (sigma op a₁ a₂) (sigma op a₂ a₁)).card
        ≤ (E1 ∪ E2 ∪ E3 ∪ E4).card := Finset.card_le_card hsub
      _ ≤ (E1 ∪ E2 ∪ E3).card + E4.card := Finset.card_union_le _ _
      _ ≤ (E1 ∪ E2).card + E3.card + E4.card := by
          have := Finset.card_union_le (E1 ∪ E2) E3; omega
      _ ≤ E1.card + E2.card + E3.card + E4.card := by
          have := Finset.card_union_le E1 E2; omega
  omega

omit [DecidableEq A] [Fintype C] in
/-- Column symmetry bound derived directly from the universal `2 × 2` rectangle law `h_rect`. -/
theorem col_symm_of_rect {op : A → B → Option C} {d : ℕ}
    (h_row_inj : ∀ a b₁ b₂ c, op a b₁ = some c → op a b₂ = some c → b₁ = b₂)
    (h_col_inj : ∀ a₁ a₂ b c, op a₁ b = some c → op a₂ b = some c → a₁ = a₂)
    (h_row_def : ∀ a : A, (Finset.univ.filter (fun b : B => op a b = none)).card ≤ d)
    (h_col_def : ∀ b : B, (Finset.univ.filter (fun a : A => op a b = none)).card ≤ d)
    (h_col_surj : ∀ c : C, (Finset.univ.filter (fun a : A => ¬∃ b : B, op a b = some c)).card ≤ d)
    (h_rect : ∀ a₁ a₂ b₁ b₂ c₁ c₂ c'₂,
      op a₁ b₁ = some c₁ → op a₂ b₂ = some c₁ →
      op a₁ b₂ = some c₂ → op a₂ b₁ = some c'₂ → c₂ = c'₂)
    (a₀ : A) (b₁ : B) (hb₁ : op a₀ b₁ ≠ none) :
    (Finset.univ.filter (fun a : A => b₁ ∈ Disagree (sigma op a₀ a) (sigma op a a₀))).card ≤ 4 * d := by
  classical
  rcases Option.ne_none_iff_exists'.mp hb₁ with ⟨c₁, hc₁⟩
  let F1 := Finset.univ.filter (fun a : A => op a b₁ = none)
  let F2 := Finset.univ.filter (fun a : A => ¬∃ b₂ : B, op a b₂ = some c₁)
  let BadB := Finset.univ.filter (fun b₂ : B => op a₀ b₂ = none)
  let g : A → Option B := fun a =>
    if h : ∃ b₂ : B, op a b₂ = some c₁ then some (Classical.choose h) else none
  have hg_inj : ∀ a₁ a₂ b₂, g a₁ = some b₂ → g a₂ = some b₂ → a₁ = a₂ := by
    intro a₁ a₂ b₂ hg1 hg2
    dsimp [g] at hg1 hg2
    split_ifs at hg1 with h1
    split_ifs at hg2 with h2
    have hb1 : Classical.choose h1 = b₂ := Option.some.inj hg1
    have hb2 : Classical.choose h2 = b₂ := Option.some.inj hg2
    have hop1 : op a₁ b₂ = some c₁ := hb1 ▸ Classical.choose_spec h1
    have hop2 : op a₂ b₂ = some c₁ := hb2 ▸ Classical.choose_spec h2
    exact h_col_inj a₁ a₂ b₂ c₁ hop1 hop2
  let F3 := Finset.univ.filter (fun a : A => ∃ b₂ ∈ BadB, g a = some b₂)
  have hF1 : F1.card ≤ d := h_col_def b₁
  have hF2 : F2.card ≤ d := h_col_surj c₁
  have hF3 : F3.card ≤ d := (card_preimage_disagree_le hg_inj BadB).trans (h_row_def a₀)
  have hsub : Finset.univ.filter (fun a : A => b₁ ∈ Disagree (sigma op a₀ a) (sigma op a a₀)) ⊆
      F1 ∪ F2 ∪ F3 := by
    intro a ha
    rw [Finset.mem_union, Finset.mem_union]
    by_cases h1 : a ∈ F1
    · exact Or.inl (Or.inl h1)
    by_cases h2 : a ∈ F2
    · exact Or.inl (Or.inr h2)
    by_cases h3 : a ∈ F3
    · exact Or.inr h3
    exfalso
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    have h1' : op a b₁ ≠ none := by simpa [F1] using h1
    have h2' : ∃ b₂ : B, op a b₂ = some c₁ := by
      by_contra hnb
      exact h2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnb⟩)
    rcases Option.ne_none_iff_exists'.mp h1' with ⟨c'₂, hc'₂⟩
    let b₂ := Classical.choose h2'
    have hb₂ : op a b₂ = some c₁ := Classical.choose_spec h2'
    have hga : g a = some b₂ := dif_pos h2'
    have hb₂_ne : op a₀ b₂ ≠ none := fun hnone =>
      h3 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, b₂,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnone⟩, hga⟩)
    rcases Option.ne_none_iff_exists'.mp hb₂_ne with ⟨c₂, hc₂⟩
    have heq : c₂ = c'₂ := h_rect a₀ a b₁ b₂ c₁ c₂ c'₂ hc₁ hb₂ hc₂ hc'₂
    have hsig_a_a0 : sigma op a a₀ b₁ = some b₂ :=
      (sigma_eq_some_iff h_row_inj a a₀ b₁ b₂).mpr ⟨hb₂.trans hc₁.symm, hc₁ ▸ Option.some_ne_none c₁⟩
    have hsig_a0_a : sigma op a₀ a b₁ = some b₂ :=
      (sigma_eq_some_iff h_row_inj a₀ a b₁ b₂).mpr ⟨hc₂.trans (heq ▸ hc'₂.symm), hc'₂ ▸ Option.some_ne_none c'₂⟩
    exact (mem_disagree.mp ha) ⟨hsig_a0_a.trans hsig_a_a0.symm, hsig_a0_a ▸ Option.some_ne_none b₂⟩
  have hcard : (Finset.univ.filter (fun a : A => b₁ ∈ Disagree (sigma op a₀ a) (sigma op a a₀))).card ≤
      F1.card + F2.card + F3.card := by
    calc (Finset.univ.filter (fun a : A => b₁ ∈ Disagree (sigma op a₀ a) (sigma op a a₀))).card
        ≤ (F1 ∪ F2 ∪ F3).card := Finset.card_le_card hsub
      _ ≤ (F1 ∪ F2).card + F3.card := Finset.card_union_le _ _
      _ ≤ F1.card + F2.card + F3.card := by
          have := Finset.card_union_le F1 F2; omega
  omega

omit [DecidableEq A] in
/-- **Power-of-2 Sandwich Theorem from Universal `2 × 2` Rectangle Law**:
    Directly applies `partial_latin_square_two_pow_sandwich` when `op` satisfies the
    exception-free rectangle commutation law `h_rect`. -/
theorem partial_latin_square_two_pow_sandwich_of_rect (a₀ : A) {op : A → B → Option C} {d : ℕ}
    (h_row_inj : ∀ a b₁ b₂ c, op a b₁ = some c → op a b₂ = some c → b₁ = b₂)
    (h_col_inj : ∀ a₁ a₂ b c, op a₁ b = some c → op a₂ b = some c → a₁ = a₂)
    (h_row_def : ∀ a : A, (Finset.univ.filter (fun b : B => op a b = none)).card ≤ d)
    (h_col_def : ∀ b : B, (Finset.univ.filter (fun a : A => op a b = none)).card ≤ d)
    (h_row_surj : ∀ a : A, (Finset.univ.filter (fun c : C => ¬∃ b : B, op a b = some c)).card ≤ d)
    (h_col_surj : ∀ c : C, (Finset.univ.filter (fun a : A => ¬∃ b : B, op a b = some c)).card ≤ d)
    (h_cardC_B : Fintype.card C ≤ Fintype.card B + d)
    (h_cardC_A : Fintype.card C ≤ Fintype.card A + d)
    (h_cardB_A : Fintype.card B ≤ Fintype.card A + 2 * d)
    (h_rect : ∀ a₁ a₂ b₁ b₂ c₁ c₂ c'₂,
      op a₁ b₁ = some c₁ → op a₂ b₂ = some c₁ →
      op a₁ b₂ = some c₂ → op a₂ b₁ = some c'₂ → c₂ = c'₂)
    (hdA : 6 * d < Fintype.card A)
    (hdB : 900 * d < Fintype.card B) :
    ∃ r : ℕ, Fintype.card A ≤ 2 ^ r ∧
      (Fintype.card A - 3 * d) * 2 ^ r ≤ (Fintype.card A) ^ 2 :=
  partial_latin_square_two_pow_sandwich a₀ h_row_inj h_col_inj h_row_def h_col_def
    h_cardC_B h_cardC_A h_cardB_A
    (disagree_symm_of_rect h_row_inj h_row_def h_row_surj h_rect)
    (col_symm_of_rect h_row_inj h_col_inj h_row_def h_col_def h_col_surj h_rect)
    hdA hdB

omit [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C] in
theorem card_filter_gt_le_of_sum_le {α : Type*} (s : Finset α) (f : α → ℕ) (d₀ : ℕ)
    (h : ∑ x ∈ s, f x ≤ d₀ * (d₀ + 1)) :
    (s.filter (fun x => d₀ < f x)).card ≤ d₀ := by
  have h1 : (s.filter (fun x => d₀ < f x)).card * (d₀ + 1) ≤ ∑ x ∈ s, f x := by
    calc (s.filter (fun x => d₀ < f x)).card * (d₀ + 1)
        = ∑ _x ∈ s.filter (fun x => d₀ < f x), (d₀ + 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ x ∈ s.filter (fun x => d₀ < f x), f x := by
          apply Finset.sum_le_sum
          intro x hx
          simp only [Finset.mem_filter] at hx
          omega
      _ ≤ ∑ x ∈ s, f x := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  exact Nat.le_of_mul_le_mul_right (h1.trans h) (Nat.succ_pos d₀)

omit [Fintype A] [DecidableEq A] [DecidableEq B] in
theorem card_missed_add_card_def_eq {f : B → Option C}
    (hf_inj : ∀ b₁ b₂ c, f b₁ = some c → f b₂ = some c → b₁ = b₂) :
    (Finset.univ.filter (fun c : C => ¬∃ b : B, f b = some c)).card +
      (Finset.univ.filter (fun b : B => f b ≠ none)).card = Fintype.card C := by
  classical
  let D := Finset.univ.filter (fun b : B => f b ≠ none)
  let R := Finset.univ.filter (fun c : C => ∃ b : B, f b = some c)
  have hDR : D.image f = R.image (some : C → Option C) := by
    ext o
    simp only [D, R, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨b, hb, rfl⟩
      rcases Option.ne_none_iff_exists'.mp hb with ⟨c, hc⟩
      exact ⟨c, ⟨b, hc⟩, hc.symm⟩
    · rintro ⟨c, ⟨b, hb⟩, rfl⟩
      exact ⟨b, hb ▸ Option.some_ne_none c, hb⟩
  have hD : (D.image f).card = D.card := by
    apply Finset.card_image_of_injOn
    intro b₁ hb₁ b₂ hb₂ heq
    have hb₁' : b₁ ∈ D := Finset.mem_coe.mp hb₁
    have hb₂' : b₂ ∈ D := Finset.mem_coe.mp hb₂
    simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hb₁' hb₂'
    rcases Option.ne_none_iff_exists'.mp hb₁' with ⟨c, hc⟩
    exact hf_inj b₁ b₂ c hc (heq.symm.trans hc)
  have hR : (R.image (some : C → Option C)).card = R.card :=
    Finset.card_image_of_injective R (Option.some_injective C)
  have hcard : D.card = R.card := by rw [← hD, hDR, hR]
  have hcompl := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset C)) (p := fun c : C => ∃ b : B, f b = some c)
  rw [Finset.card_univ] at hcompl
  change _ + D.card = Fintype.card C
  change R.card + _ = Fintype.card C at hcompl
  omega

/-- **1-Step Non-Iterative Pruning Power-of-2 Sandwich Theorem**:
    Reduces `partial_latin_square_two_pow_sandwich_of_rect` on `op₀ : A → B → Option C`
    directly to a single lower bound on the number of defined pairs `(a, b) ∈ A × B`
    with `op₀ a b ≠ none` and approximate equality of `|A|, |B|, |C|`. -/
theorem partial_latin_square_two_pow_sandwich_of_total_defect {op₀ : A → B → Option C} {d₀ : ℕ}
    (h_row_inj₀ : ∀ a b₁ b₂ c, op₀ a b₁ = some c → op₀ a b₂ = some c → b₁ = b₂)
    (h_col_inj₀ : ∀ a₁ a₂ b c, op₀ a₁ b = some c → op₀ a₂ b = some c → a₁ = a₂)
    (h_rect₀ : ∀ a₁ a₂ b₁ b₂ c₁ c₂ c'₂,
      op₀ a₁ b₁ = some c₁ → op₀ a₂ b₂ = some c₁ →
      op₀ a₁ b₂ = some c₂ → op₀ a₂ b₁ = some c'₂ → c₂ = c'₂)
    (h_def_AB : Fintype.card A * Fintype.card B ≤
      ((Finset.univ : Finset (A × B)).filter (fun p => op₀ p.1 p.2 ≠ none)).card + d₀ * (d₀ + 1))
    (h_def_AC : Fintype.card A * Fintype.card C ≤
      ((Finset.univ : Finset (A × B)).filter (fun p => op₀ p.1 p.2 ≠ none)).card + d₀ * (d₀ + 1))
    (h_cardC_B₀ : Fintype.card C ≤ Fintype.card B + d₀)
    (h_cardC_A₀ : Fintype.card C ≤ Fintype.card A + d₀)
    (h_cardB_A₀ : Fintype.card B ≤ Fintype.card A + d₀)
    (hdA₀ : 20 * d₀ < Fintype.card A)
    (hdB₀ : 2701 * d₀ < Fintype.card B) :
    ∃ r : ℕ, Fintype.card A ≤ 2 ^ r + 2 * d₀ ∧
      (Fintype.card A - 11 * d₀) * 2 ^ r ≤ (Fintype.card A) ^ 2 := by
  classical
  let Def := ((Finset.univ : Finset (A × B)).filter (fun p => op₀ p.1 p.2 ≠ none)).card
  have hDef_sum : ∑ a : A, (Finset.univ.filter (fun b : B => op₀ a b ≠ none)).card = Def := by
    simp only [Def, Finset.card_filter, Fintype.sum_prod_type]
  have hsum_row_none : ∑ a : A, (Finset.univ.filter (fun b : B => op₀ a b = none)).card ≤ d₀ * (d₀ + 1) := by
    have h1 : ∀ a : A, (Finset.univ.filter (fun b : B => op₀ a b = none)).card +
        (Finset.univ.filter (fun b : B => op₀ a b ≠ none)).card = Fintype.card B := by
      intro a
      simpa using Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset B)) (p := fun b : B => op₀ a b = none)
    have h2 : ∑ a : A, (Finset.univ.filter (fun b : B => op₀ a b = none)).card + Def =
        Fintype.card A * Fintype.card B := by
      rw [← hDef_sum, ← Finset.sum_add_distrib, Finset.sum_congr rfl (fun a _ => h1 a)]
      simp
    omega
  have hsum_col_none : ∑ b : B, (Finset.univ.filter (fun a : A => op₀ a b = none)).card ≤ d₀ * (d₀ + 1) := by
    have hcomm : ∑ b : B, (Finset.univ.filter (fun a : A => op₀ a b = none)).card =
        ∑ a : A, (Finset.univ.filter (fun b : B => op₀ a b = none)).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    rw [hcomm]
    exact hsum_row_none
  have hsum_row_miss : ∑ a : A, (Finset.univ.filter (fun c : C => ¬∃ b : B, op₀ a b = some c)).card ≤
      d₀ * (d₀ + 1) := by
    have h1 : ∀ a : A, (Finset.univ.filter (fun c : C => ¬∃ b : B, op₀ a b = some c)).card +
        (Finset.univ.filter (fun b : B => op₀ a b ≠ none)).card = Fintype.card C :=
      fun a => card_missed_add_card_def_eq (h_row_inj₀ a)
    have h2 : ∑ a : A, (Finset.univ.filter (fun c : C => ¬∃ b : B, op₀ a b = some c)).card + Def =
        Fintype.card A * Fintype.card C := by
      rw [← hDef_sum, ← Finset.sum_add_distrib, Finset.sum_congr rfl (fun a _ => h1 a)]
      simp
    omega
  have hsum_col_miss : ∑ c : C, (Finset.univ.filter (fun a : A => ¬∃ b : B, op₀ a b = some c)).card ≤
      d₀ * (d₀ + 1) := by
    have hcomm : ∑ c : C, (Finset.univ.filter (fun a : A => ¬∃ b : B, op₀ a b = some c)).card =
        ∑ a : A, (Finset.univ.filter (fun c : C => ¬∃ b : B, op₀ a b = some c)).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    rw [hcomm]
    exact hsum_row_miss
  let BadA₁ := Finset.univ.filter (fun a : A => d₀ < (Finset.univ.filter (fun b : B => op₀ a b = none)).card)
  let BadA₂ := Finset.univ.filter (fun a : A => d₀ < (Finset.univ.filter (fun c : C => ¬∃ b : B, op₀ a b = some c)).card)
  let BadB := Finset.univ.filter (fun b : B => d₀ < (Finset.univ.filter (fun a : A => op₀ a b = none)).card)
  let BadC := Finset.univ.filter (fun c : C => d₀ < (Finset.univ.filter (fun a : A => ¬∃ b : B, op₀ a b = some c)).card)
  have hBadA₁ : BadA₁.card ≤ d₀ := card_filter_gt_le_of_sum_le _ _ d₀ hsum_row_none
  have hBadA₂ : BadA₂.card ≤ d₀ := card_filter_gt_le_of_sum_le _ _ d₀ hsum_row_miss
  have hBadB : BadB.card ≤ d₀ := card_filter_gt_le_of_sum_le _ _ d₀ hsum_col_none
  have hBadC : BadC.card ≤ d₀ := card_filter_gt_le_of_sum_le _ _ d₀ hsum_col_miss
  let A_set := (Finset.univ : Finset A) \ (BadA₁ ∪ BadA₂)
  let B_set := (Finset.univ : Finset B) \ BadB
  let C_set := (Finset.univ : Finset C) \ BadC
  have hA_card : Fintype.card A ≤ A_set.card + 2 * d₀ := by
    have h1 : A_set.card + (BadA₁ ∪ BadA₂).card = (Finset.univ : Finset A).card :=
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _)
    have h2 := Finset.card_union_le BadA₁ BadA₂
    rw [Finset.card_univ] at h1
    omega
  have hB_card : Fintype.card B ≤ B_set.card + d₀ := by
    have h1 : B_set.card + BadB.card = (Finset.univ : Finset B).card :=
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _)
    rw [Finset.card_univ] at h1
    omega
  have hA_le : A_set.card ≤ Fintype.card A := Finset.card_le_univ _
  have hB_le : B_set.card ≤ Fintype.card B := Finset.card_le_univ _
  have hC_le : C_set.card ≤ Fintype.card C := Finset.card_le_univ _
  let A' := {a : A // a ∈ A_set}
  let B' := {b : B // b ∈ B_set}
  let C' := {c : C // c ∈ C_set}
  have hcardA' : Fintype.card A' = A_set.card := Fintype.card_coe A_set
  have hcardB' : Fintype.card B' = B_set.card := Fintype.card_coe B_set
  have hcardC' : Fintype.card C' = C_set.card := Fintype.card_coe C_set
  let op : A' → B' → Option C' := fun a b =>
    match op₀ a.1 b.1 with
    | some c => if hc : c ∈ C_set then some ⟨c, hc⟩ else none
    | none => none
  have hop_some : ∀ (a : A') (b : B') (c : C'), op a b = some c ↔ op₀ a.1 b.1 = some c.1 := by
    intro a b c
    dsimp [op]
    cases hop : op₀ a.1 b.1 with
    | none => simp
    | some c₀ =>
      by_cases hc₀ : c₀ ∈ C_set
      · simp only [dif_pos hc₀, Option.some.injEq]
        exact ⟨congrArg Subtype.val, fun h => Subtype.ext h⟩
      · simp [hc₀]
        rintro rfl
        exact hc₀ c.2
  have h_row_inj : ∀ a b₁ b₂ c, op a b₁ = some c → op a b₂ = some c → b₁ = b₂ := by
    intro a b₁ b₂ c h1 h2
    exact Subtype.ext (h_row_inj₀ a.1 b₁.1 b₂.1 c.1 ((hop_some a b₁ c).mp h1) ((hop_some a b₂ c).mp h2))
  have h_col_inj : ∀ a₁ a₂ b c, op a₁ b = some c → op a₂ b = some c → a₁ = a₂ := by
    intro a₁ a₂ b c h1 h2
    exact Subtype.ext (h_col_inj₀ a₁.1 a₂.1 b.1 c.1 ((hop_some a₁ b c).mp h1) ((hop_some a₂ b c).mp h2))
  have h_rect : ∀ a₁ a₂ b₁ b₂ c₁ c₂ c'₂,
      op a₁ b₁ = some c₁ → op a₂ b₂ = some c₁ →
      op a₁ b₂ = some c₂ → op a₂ b₁ = some c'₂ → c₂ = c'₂ := by
    intro a₁ a₂ b₁ b₂ c₁ c₂ c'₂ h11 h22 h12 h21
    exact Subtype.ext (h_rect₀ a₁.1 a₂.1 b₁.1 b₂.1 c₁.1 c₂.1 c'₂.1
      ((hop_some a₁ b₁ c₁).mp h11) ((hop_some a₂ b₂ c₁).mp h22)
      ((hop_some a₁ b₂ c₂).mp h12) ((hop_some a₂ b₁ c'₂).mp h21))
  let d := 3 * d₀
  have h_row_def : ∀ a : A', (Finset.univ.filter (fun b : B' => op a b = none)).card ≤ d := by
    intro a
    have ha : a.1 ∉ BadA₁ := by
      have ha_mem := a.2
      simp only [A_set, Finset.mem_sdiff, Finset.mem_union] at ha_mem
      exact fun h => ha_mem.2 (Or.inl h)
    simp only [BadA₁, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at ha
    let S₁ := Finset.univ.filter (fun b : B => op₀ a.1 b = none)
    let S₂ := Finset.univ.filter (fun b : B => ∃ c ∈ BadC, op₀ a.1 b = some c)
    have hS₁ : S₁.card ≤ d₀ := ha
    have hS₂ : S₂.card ≤ d₀ := (card_preimage_disagree_le (h_row_inj₀ a.1) BadC).trans hBadC
    have hsub : (Finset.univ.filter (fun b : B' => op a b = none)).image Subtype.val ⊆ S₁ ∪ S₂ := by
      intro b₀ hb₀
      rw [Finset.mem_image] at hb₀
      rcases hb₀ with ⟨b, hb, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      rw [Finset.mem_union]
      cases hop : op₀ a.1 b.1 with
      | none => left; simp [S₁, hop]
      | some c =>
        right
        have hc : c ∉ C_set := by
          intro hc_mem
          have : op a b = some ⟨c, hc_mem⟩ := (hop_some a b ⟨c, hc_mem⟩).mpr hop
          rw [hb] at this
          cases this
        simp only [C_set, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at hc
        simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨c, hc, hop⟩
    have hcard : (Finset.univ.filter (fun b : B' => op a b = none)).card ≤ (S₁ ∪ S₂).card := by
      rw [← Finset.card_image_of_injective _ Subtype.val_injective]
      exact Finset.card_le_card hsub
    have hunion := Finset.card_union_le S₁ S₂
    change (Finset.univ.filter (fun b : B' => op a b = none)).card ≤ 3 * d₀
    omega
  have h_col_def : ∀ b : B', (Finset.univ.filter (fun a : A' => op a b = none)).card ≤ d := by
    intro b
    have hb : b.1 ∉ BadB := by
      have hb_mem := b.2
      simp only [B_set, Finset.mem_sdiff] at hb_mem
      exact hb_mem.2
    simp only [BadB, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hb
    let S₁ := Finset.univ.filter (fun a : A => op₀ a b.1 = none)
    let S₂ := Finset.univ.filter (fun a : A => ∃ c ∈ BadC, op₀ a b.1 = some c)
    have hS₁ : S₁.card ≤ d₀ := hb
    have hS₂ : S₂.card ≤ d₀ :=
      (card_preimage_disagree_le (fun a₁ a₂ c h1 h2 => h_col_inj₀ a₁ a₂ b.1 c h1 h2) BadC).trans hBadC
    have hsub : (Finset.univ.filter (fun a : A' => op a b = none)).image Subtype.val ⊆ S₁ ∪ S₂ := by
      intro a₀ ha₀
      rw [Finset.mem_image] at ha₀
      rcases ha₀ with ⟨a, ha, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      rw [Finset.mem_union]
      cases hop : op₀ a.1 b.1 with
      | none => left; simp [S₁, hop]
      | some c =>
        right
        have hc : c ∉ C_set := by
          intro hc_mem
          have : op a b = some ⟨c, hc_mem⟩ := (hop_some a b ⟨c, hc_mem⟩).mpr hop
          rw [ha] at this
          cases this
        simp only [C_set, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at hc
        simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨c, hc, hop⟩
    have hcard : (Finset.univ.filter (fun a : A' => op a b = none)).card ≤ (S₁ ∪ S₂).card := by
      rw [← Finset.card_image_of_injective _ Subtype.val_injective]
      exact Finset.card_le_card hsub
    have hunion := Finset.card_union_le S₁ S₂
    change (Finset.univ.filter (fun a : A' => op a b = none)).card ≤ 3 * d₀
    omega
  have h_row_surj : ∀ a : A', (Finset.univ.filter (fun c : C' => ¬∃ b : B', op a b = some c)).card ≤ d := by
    intro a
    have ha : a.1 ∉ BadA₂ := by
      have ha_mem := a.2
      simp only [A_set, Finset.mem_sdiff, Finset.mem_union] at ha_mem
      exact fun h => ha_mem.2 (Or.inr h)
    simp only [BadA₂, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at ha
    let S₁ := Finset.univ.filter (fun c : C => ¬∃ b : B, op₀ a.1 b = some c)
    let S₂ := BadB.biUnion (fun b : B => match op₀ a.1 b with | some c => {c} | none => ∅)
    have hS₁ : S₁.card ≤ d₀ := ha
    have hS₂ : S₂.card ≤ d₀ := by
      calc S₂.card ≤ ∑ b ∈ BadB, (match op₀ a.1 b with | some c => ({c} : Finset C) | none => ∅).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _b ∈ BadB, 1 := by
            apply Finset.sum_le_sum
            intro b _
            cases op₀ a.1 b <;> simp
        _ = BadB.card := by simp
        _ ≤ d₀ := hBadB
    have hsub : (Finset.univ.filter (fun c : C' => ¬∃ b : B', op a b = some c)).image Subtype.val ⊆ S₁ ∪ S₂ := by
      intro c₀ hc₀
      rw [Finset.mem_image] at hc₀
      rcases hc₀ with ⟨c, hc, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
      rw [Finset.mem_union]
      by_cases hex : ∃ b : B, op₀ a.1 b = some c.1
      · right
        rcases hex with ⟨b₀, hb₀⟩
        have hb₀_bad : b₀ ∈ BadB := by
          by_contra hnb
          have hb₀_mem : b₀ ∈ B_set := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnb⟩
          exact hc ⟨⟨b₀, hb₀_mem⟩, (hop_some a ⟨b₀, hb₀_mem⟩ c).mpr hb₀⟩
        simp only [S₂, Finset.mem_biUnion]
        refine ⟨b₀, hb₀_bad, ?_⟩
        simp [hb₀]
      · left
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hex⟩
    have hcard : (Finset.univ.filter (fun c : C' => ¬∃ b : B', op a b = some c)).card ≤ (S₁ ∪ S₂).card := by
      rw [← Finset.card_image_of_injective _ Subtype.val_injective]
      exact Finset.card_le_card hsub
    have hunion := Finset.card_union_le S₁ S₂
    change (Finset.univ.filter (fun c : C' => ¬∃ b : B', op a b = some c)).card ≤ 3 * d₀
    omega
  have h_col_surj : ∀ c : C', (Finset.univ.filter (fun a : A' => ¬∃ b : B', op a b = some c)).card ≤ d := by
    intro c
    have hc : c.1 ∉ BadC := by
      have hc_mem := c.2
      simp only [C_set, Finset.mem_sdiff] at hc_mem
      exact hc_mem.2
    simp only [BadC, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hc
    let S₁ := Finset.univ.filter (fun a : A => ¬∃ b : B, op₀ a b = some c.1)
    have hS₁ : S₁.card ≤ d₀ := hc
    let g : A → Option B := fun a =>
      if h : ∃ b : B, op₀ a b = some c.1 then some (Classical.choose h) else none
    have hg_inj : ∀ a₁ a₂ b, g a₁ = some b → g a₂ = some b → a₁ = a₂ := by
      intro a₁ a₂ b hg1 hg2
      dsimp [g] at hg1 hg2
      split_ifs at hg1 with h1
      split_ifs at hg2 with h2
      have hb1 : Classical.choose h1 = b := Option.some.inj hg1
      have hb2 : Classical.choose h2 = b := Option.some.inj hg2
      exact h_col_inj₀ a₁ a₂ b c.1 (hb1 ▸ Classical.choose_spec h1) (hb2 ▸ Classical.choose_spec h2)
    let S₂ := Finset.univ.filter (fun a : A => ∃ b ∈ BadB, g a = some b)
    have hS₂ : S₂.card ≤ d₀ := (card_preimage_disagree_le hg_inj BadB).trans hBadB
    have hsub : (Finset.univ.filter (fun a : A' => ¬∃ b : B', op a b = some c)).image Subtype.val ⊆ S₁ ∪ S₂ := by
      intro a₀ ha₀
      rw [Finset.mem_image] at ha₀
      rcases ha₀ with ⟨a, ha, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      rw [Finset.mem_union]
      by_cases hex : ∃ b : B, op₀ a.1 b = some c.1
      · right
        let b₀ := Classical.choose hex
        have hb₀ : op₀ a.1 b₀ = some c.1 := Classical.choose_spec hex
        have hga : g a.1 = some b₀ := dif_pos hex
        have hb₀_bad : b₀ ∈ BadB := by
          by_contra hnb
          have hb₀_mem : b₀ ∈ B_set := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnb⟩
          exact ha ⟨⟨b₀, hb₀_mem⟩, (hop_some a ⟨b₀, hb₀_mem⟩ c).mpr hb₀⟩
        simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨b₀, hb₀_bad, hga⟩
      · left
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hex⟩
    have hcard : (Finset.univ.filter (fun a : A' => ¬∃ b : B', op a b = some c)).card ≤ (S₁ ∪ S₂).card := by
      rw [← Finset.card_image_of_injective _ Subtype.val_injective]
      exact Finset.card_le_card hsub
    have hunion := Finset.card_union_le S₁ S₂
    change (Finset.univ.filter (fun a : A' => ¬∃ b : B', op a b = some c)).card ≤ 3 * d₀
    omega
  have hA_nonempty : A_set.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    rw [hemp, Finset.card_empty] at hA_card
    omega
  rcases hA_nonempty with ⟨a₀_val, ha₀_mem⟩
  let a₀ : A' := ⟨a₀_val, ha₀_mem⟩
  have h_cardC_B : Fintype.card C' ≤ Fintype.card B' + d := by
    change Fintype.card C' ≤ Fintype.card B' + 3 * d₀; omega
  have h_cardC_A : Fintype.card C' ≤ Fintype.card A' + d := by
    change Fintype.card C' ≤ Fintype.card A' + 3 * d₀; omega
  have h_cardB_A : Fintype.card B' ≤ Fintype.card A' + 2 * d := by
    change Fintype.card B' ≤ Fintype.card A' + 2 * (3 * d₀); omega
  have hdA' : 6 * d < Fintype.card A' := by
    change 6 * (3 * d₀) < Fintype.card A'; omega
  have hdB' : 900 * d < Fintype.card B' := by
    change 900 * (3 * d₀) < Fintype.card B'; omega
  rcases partial_latin_square_two_pow_sandwich_of_rect a₀ h_row_inj h_col_inj
      h_row_def h_col_def h_row_surj h_col_surj h_cardC_B h_cardC_A h_cardB_A
      h_rect hdA' hdB' with ⟨r, hr1, hr2⟩
  refine ⟨r, ?_, ?_⟩
  · omega
  · calc (Fintype.card A - 11 * d₀) * 2 ^ r
        ≤ (Fintype.card A' - 3 * d) * 2 ^ r := by
          apply Nat.mul_le_mul_right
          change Fintype.card A - 11 * d₀ ≤ Fintype.card A' - 3 * (3 * d₀)
          omega
      _ ≤ (Fintype.card A') ^ 2 := hr2
      _ ≤ (Fintype.card A) ^ 2 := Nat.pow_le_pow_left (by omega) 2

end LatinSquareSigma

end Erdos713
