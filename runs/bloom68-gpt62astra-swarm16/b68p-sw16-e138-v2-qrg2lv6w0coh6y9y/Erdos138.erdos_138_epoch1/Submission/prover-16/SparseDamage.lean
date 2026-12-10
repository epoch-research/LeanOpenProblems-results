import FormalConjecturesUtil

/-! # Finite sparse-table estimates -/

open scoped BigOperators
open Finset Fintype

namespace Erdos138.SparseDamage

set_option backward.isDefEq.respectTransparency false

noncomputable def prob {Ω : Type*} [Fintype Ω] (P : Ω → Prop) : ℝ := by
  classical
  exact ((univ.filter P).card : ℝ) / Fintype.card Ω

variable {ι α β γ δ Ω : Type*}

theorem prob_finset [Fintype Ω] (P : Ω → Prop) (s : Finset Ω) (hs : ∀ w, w ∈ s ↔ P w) :
    prob P = (s.card : ℝ) / Fintype.card Ω := by
  classical
  unfold prob
  congr 3
  ext w
  simp [hs]

theorem prob_mono [Fintype Ω] {P Q : Ω → Prop} (h : ∀ w, P w → Q w) : prob P ≤ prob Q := by
  classical
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast (card_le_card (fun w hw => mem_filter.mpr ⟨mem_univ _, h w (mem_filter.mp hw).2⟩) :
      (univ.filter P).card ≤ (univ.filter Q).card)

theorem prob_union [Fintype Ω] (S : Finset ι) (P : ι → Ω → Prop) :
    prob (fun w => ∃ i ∈ S, P i w) ≤ ∑ i ∈ S, prob (P i) := by
  classical
  rw [prob_finset _ (S.biUnion (fun i => univ.filter (P i))) (by simp)]
  simp only [prob, ← sum_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_biUnion_le

theorem prob_equiv [Fintype α] [Fintype β] (e : α ≃ β) (P : β → Prop) :
    prob (fun x => P (e x)) = prob P := by
  classical
  unfold prob
  rw [Fintype.card_congr e]
  congr 2
  exact Finset.card_equiv e (by simp)

theorem prob_rect [Fintype α] [Fintype β] (P : α → Prop) (Q : β → Prop) :
    prob (fun w : α × β => P w.1 ∧ Q w.2) = prob P * prob Q := by
  classical
  rw [prob_finset _ ((univ.filter P) ×ˢ (univ.filter Q)) (by simp), Finset.card_product, Fintype.card_prod,
    prob, prob]
  push_cast
  ring

theorem prob_coords [Fintype α] [DecidableEq α] [Fintype γ] (S : Finset α) (v : γ) :
    prob (fun f : α → γ => ∀ i ∈ S, f i = v) = (Fintype.card γ : ℝ)⁻¹ ^ S.card := by
  classical
  let A (i : α) : Finset γ := if i ∈ S then {v} else univ
  have heq : (univ.filter (fun f : α → γ => ∀ i ∈ S, f i = v)) = Fintype.piFinset A := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h i
      by_cases hi : i ∈ S <;> simp [A, hi, h]
    · intro h i hi
      simpa [A, hi] using h i
  have hcard : ∀ i, (A i).card = if i ∈ S then 1 else Fintype.card γ := by
    intro i; by_cases hi : i ∈ S <;> simp [A, hi]
  have hcomp : (univ.filter (fun i => i ∉ S)) = Sᶜ := by ext; simp
  have hle := S.card_le_univ
  have hadd : Fintype.card α = (Fintype.card α - S.card) + S.card := by omega
  have hv : (Fintype.card γ : ℝ) ≠ 0 := by
    have : Nonempty γ := ⟨v⟩
    positivity
  rw [prob_finset _ (Fintype.piFinset A) (fun f => by rw [← heq]; simp), Fintype.card_piFinset, Fintype.card_fun, Finset.prod_congr rfl (fun i _ => hcard i),
      Finset.prod_ite, hcomp]
  simp only [prod_const_one, prod_const, one_mul, card_compl, Nat.cast_pow]
  nth_rw 2 [hadd]
  rw [pow_add]; field_simp
  simp [hv]

section Fibers

variable [DecidableEq ι]

/-- At most two marked sites use any given table entry. -/
def Small (I : Finset ι) (φ : ι → α) [DecidableEq α] : Prop :=
  ∀ a, (I.filter (fun i => φ i = a)).card ≤ 2

omit [DecidableEq ι] in
theorem Small.mono {I S : Finset ι} {φ : ι → α} [DecidableEq α] (h : Small I φ) (hs : S ⊆ I) :
    Small S φ := fun a => (card_le_card (filter_subset_filter _ hs)).trans (h a)

omit [DecidableEq ι] in
theorem Small.card_le {I : Finset ι} {φ : ι → α} [DecidableEq α] (h : Small I φ) :
    I.card ≤ 2 * (I.image φ).card := card_le_mul_card_image I 2 (fun b _ => h b)

variable [Fintype α] [Fintype γ] [DecidableEq α]

omit [DecidableEq ι] in
/-- Probability that a sparse table covers all sites of a given set. -/
theorem erase_one (I : Finset ι) (φ : ι → α) (v : γ) (hf : Small I φ) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hd : (Fintype.card γ : ℝ)⁻¹ ≤ p) :
    prob (fun f : α → γ => ∀ i ∈ I, f (φ i) = v) ≤ p ^ ((I.card : ℝ) / 2) := by
  classical
  have heq (f : α → γ) : (∀ i ∈ I, f (φ i) = v) ↔ (∀ a ∈ I.image φ, f a = v) := by simp
  simp_rw [heq]
  rw [prob_coords]
  calc
    _ ≤ p ^ (I.image φ).card := pow_le_pow_left₀ (by positivity) hd _
    _ = p ^ ((I.image φ).card : ℝ) := (Real.rpow_natCast _ _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hp0 hp1 (by
      have h := hf.card_le
      exact (div_le_iff₀ (by norm_num : (0:ℝ)<2)).2 (by exact_mod_cast (by omega : I.card ≤ (I.image φ).card * 2)))

variable [Fintype β] [Fintype δ] [DecidableEq β]

/-- If each of two independent sparse tables can cover a site, choose a subfamily to be
covered by the first table and charge all other sites to the second. -/
theorem erase_two (I : Finset ι) (φ : ι → α) (ψ : ι → β) (u : γ) (v : δ)
    (hf : Small I φ) (hg : Small I ψ) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hdh : (Fintype.card γ : ℝ)⁻¹ ≤ p) (hdj : (Fintype.card δ : ℝ)⁻¹ ≤ p) :
    prob (fun f : (α → γ) × (β → δ) => ∀ i ∈ I, f.1 (φ i) = u ∨ f.2 (ψ i) = v) ≤
      2 ^ I.card * p ^ ((I.card : ℝ) / 2) := by
  classical
  let P (S : Finset ι) (f : (α → γ) × (β → δ)) :=
    (∀ i ∈ S, f.1 (φ i) = u) ∧ (∀ i ∈ I \ S, f.2 (ψ i) = v)
  calc
    _ ≤ prob (fun f => ∃ S ∈ I.powerset, P S f) := by
      apply prob_mono
      intro f h
      let S := I.filter (fun i => f.1 (φ i) = u)
      refine ⟨S, mem_powerset.mpr (filter_subset ..), fun i hi => (mem_filter.mp hi).2, fun i hi => ?_⟩
      obtain ⟨ha, hb⟩ := mem_sdiff.mp hi
      exact (h i ha).resolve_left (fun hc => hb (mem_filter.mpr ⟨ha, hc⟩))
    _ ≤ ∑ S ∈ I.powerset, prob (P S) := prob_union _ _
    _ ≤ ∑ _S ∈ I.powerset, p ^ ((I.card : ℝ)/2) := by
      apply sum_le_sum
      intro S hS
      have hs : S ⊆ I := mem_powerset.mp hS
      dsimp only [P]
      rw [prob_rect (fun f : α → γ => ∀ i ∈ S, f (φ i) = u)
        (fun f : β → δ => ∀ i ∈ I \ S, f (ψ i) = v)]
      have hS' := erase_one S φ u (hf.mono hs) hp0 hp1 hdh
      have hT' := erase_one (I \ S) ψ v (hg.mono sdiff_subset) hp0 hp1 hdj
      refine (mul_le_mul hS' hT' (by unfold prob; positivity) (by positivity)).trans_eq ?_
      rw [← Real.rpow_add hp0]
      congr 1
      have hadd : ((I \ S).card : ℝ) + (S.card : ℝ) = I.card := by exact_mod_cast card_sdiff_add_card_eq_card hs
      linarith
    _ = _ := by simp

end Fibers

/-- A rowwise pair of tables, flattened into two tables whose keys are tagged with a row. -/
def tablesEquiv {Z : Type*} (H J : Z → Type*) (γ δ : Type*) :
    ((z : Z) → (H z → γ) × (J z → δ)) ≃ (((z : Z) × H z) → γ) × (((z : Z) × J z) → δ) where
  toFun w := (fun x => (w x.1).1 x.2, fun y => (w y.1).2 y.2)
  invFun f z := (fun x => f.1 ⟨z,x⟩, fun y => f.2 ⟨z,y⟩)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Split a rowwise pair into independent arrays; useful in conjunction with sectional bounds. -/
def rowEquiv {Z : Type*} (H J : Z → Type*) :
    ((z : Z) → H z × J z) ≃ (((z : Z) → H z) × ((z : Z) → J z)) where
  toFun w := (fun z => (w z).1, fun z => (w z).2)
  invFun f z := (f.1 z, f.2 z)
  left_inv _ := rfl
  right_inv _ := rfl

section Rows
variable {Z : Type*} {H J : Z → Type*} [Fintype Z] [DecidableEq Z]
  [∀ z, Fintype (H z)] [∀ z, DecidableEq (H z)]
  [∀ z, Fintype (J z)] [∀ z, DecidableEq (J z)] [DecidableEq ι]

omit [DecidableEq ι] in
/-- Coverage of a large collection of sites by the second table, on fixing the first. -/
theorem erase_one_rows [Fintype δ] (I : Finset ι) (lab : ι → Z) (jk : (i : ι) → J (lab i)) (v : δ)
    (hg : Small I (fun i => Sigma.mk (lab i) (jk i)))
    {p s : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hd : (Fintype.card δ : ℝ)⁻¹ ≤ p)
    (hs : s ≤ (I.card : ℝ) / 2) :
    prob (fun w : (z : Z) → (J z → δ) => ∀ i ∈ I, w (lab i) (jk i) = v) ≤ p ^ s := by
  calc
    _ = prob (fun f : ((z : Z) × J z) → δ => ∀ i ∈ I, f ⟨lab i,jk i⟩ = v) :=
      prob_equiv (Equiv.piCurry fun z (_ : J z) => δ).symm _
    _ ≤ p ^ ((I.card : ℝ)/2) := erase_one I _ v hg hp0 hp1 hd
    _ ≤ p ^ s := Real.rpow_le_rpow_of_exponent_ge hp0 hp1 hs

/-- Sparse damage for rowwise independent pairs. The minimum witness count `s` need not
be an integer. -/
theorem erase_two_rows [Fintype γ] [Fintype δ] (I : Finset ι) (lab : ι → Z)
    (hk : (i : ι) → H (lab i)) (jk : (i : ι) → J (lab i)) (u : γ) (v : δ)
    (hf : Small I (fun i => Sigma.mk (lab i) (hk i))) (hg : Small I (fun i => Sigma.mk (lab i) (jk i)))
    {p s : ℝ} (hp0 : 0 < p) (hp1 : 2 * Real.sqrt p ≤ 1)
    (hdh : (Fintype.card γ : ℝ)⁻¹ ≤ p) (hdj : (Fintype.card δ : ℝ)⁻¹ ≤ p)
    (hs : s ≤ (I.card : ℝ)) :
    prob (fun w : (z : Z) → (H z → γ) × (J z → δ) =>
          ∀ i ∈ I, (w (lab i)).1 (hk i) = u ∨ (w (lab i)).2 (jk i) = v) ≤ (2 * Real.sqrt p) ^ s := by
  have hp : p ≤ 1 := by nlinarith [Real.sq_sqrt hp0.le, Real.sqrt_nonneg p]
  calc
    _ = prob (fun f : ((((z : Z) × H z) → γ) × (((z : Z) × J z) → δ)) =>
          ∀ i ∈ I, f.1 ⟨lab i,hk i⟩ = u ∨ f.2 ⟨lab i,jk i⟩ = v) :=
      prob_equiv (tablesEquiv H J γ δ) _
    _ ≤ (2 : ℝ)^I.card * p^((I.card : ℝ)/2) := erase_two I _ _ u v hf hg hp0 hp hdh hdj
    _ = (2 * Real.sqrt p)^(I.card : ℝ) := by
      rw [Real.rpow_natCast, mul_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast (p ^ (1/2:ℝ)),
        ← Real.rpow_mul hp0.le]; congr 2; ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge (by positivity) hp1 hs

end Rows

end Erdos138.SparseDamage
