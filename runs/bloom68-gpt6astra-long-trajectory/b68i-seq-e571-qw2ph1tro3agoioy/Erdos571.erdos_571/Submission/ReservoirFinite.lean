import FormalConjecturesUtil

/-!
# Finite averaging for reservoir marking

Only finite real sums occur here. In particular a block law is a joint law:
there is no independence assumption on its coordinates. The deterministic
selection lemma chooses a *single* block for each anchor.
-/

noncomputable section
open scoped Classical

namespace Erdos571.Reservoir

open Finset

variable {A B E V L : Type*}

/-- A normalized nonnegative finite weight has an atom whose observable is
at least its expectation. No positivity assumption on the observable. -/
theorem exists_ge_weighted_sum [Fintype B] (μ : B → ℝ)
    (hμ : ∀ b, 0 ≤ μ b) (h1 : ∑ b, μ b = 1) (f : B → ℝ) :
    ∃ b, (∑ c, μ c * f c) ≤ f b := by
  have hne : Nonempty B := by
    by_contra h
    have : IsEmpty B := not_nonempty_iff.mp h
    simp at h1
  obtain ⟨b, _, hb⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  refine ⟨b, ?_⟩
  calc
    (∑ c, μ c * f c) ≤ ∑ c, μ c * f b :=
      Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hb c (mem_univ _)) (hμ c)
    _ = f b := by rw [← Finset.sum_mul, h1, one_mul]

/-- The finite arithmetic mean is attained or exceeded. -/
theorem exists_ge_average [Fintype B] [Nonempty B] (f : B → ℝ) :
    ∃ b, (∑ c, f c) / Fintype.card B ≤ f b := by
  have hn : (Fintype.card B : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  obtain ⟨b, hb⟩ := exists_ge_weighted_sum (fun _ : B => (Fintype.card B : ℝ)⁻¹)
    (fun _ => by positivity) (by simp [hn]) f
  refine ⟨b, ?_⟩
  rw [← Finset.mul_sum] at hb
  simpa [div_eq_mul_inv, mul_comm] using hb

/-- One block per anchor captures at least the joint conditional expected
number of successful edges. Different edges need not be independent. -/
theorem exists_anchor_choice [Fintype A] [Fintype B] [Fintype E]
    (anchor : E → A) (μ : A → B → ℝ)
    (hμ : ∀ a b, 0 ≤ μ a b) (h1 : ∀ a, ∑ b, μ a b = 1)
    (good : E → B → Prop) :
    ∃ choice : A → B,
      (∑ e, ∑ b, if good e b then μ (anchor e) b else 0) ≤
        ∑ e, if good e (choice (anchor e)) then (1 : ℝ) else 0 := by
  let score (a : A) (b : B) : ℝ :=
    ∑ e, if anchor e = a then (if good e b then 1 else 0) else 0
  have hex (a : A) : ∃ b, (∑ c, μ a c * score a c) ≤ score a b :=
    exists_ge_weighted_sum (μ a) (hμ a) (h1 a) (score a)
  choose choice hc using hex
  refine ⟨choice, ?_⟩
  have h := Finset.sum_le_sum (s := (univ : Finset A)) (fun a _ => hc a)
  have hleft : (∑ a, ∑ b, μ a b * score a b) =
      ∑ e, ∑ b, if good e b then μ (anchor e) b else 0 := by
    simp only [score, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Eq.trans (Finset.sum_congr rfl (fun _ _ => Finset.sum_comm))
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    apply Finset.sum_congr rfl
    intro b _
    simp only [mul_ite, mul_one, mul_zero]
    simp
  have hright : (∑ a, score a (choice a)) =
      ∑ e, if good e (choice (anchor e)) then (1 : ℝ) else 0 := by
    simp only [score]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    simp
  rwa [hleft, hright] at h

/-- Colourings with prescribed values on a set are freely specified on its
complement. This is an explicit equivalence, not a probabilistic assumption. -/
def colourExtensionEquiv (s : Set V) (c : s → Bool) :
    {χ : V → Bool // ∀ v : s, χ v = c v} ≃ ({v : V // v ∉ s} → Bool) where
  toFun χ v := χ.val v
  invFun f := ⟨fun v => if h : v ∈ s then c ⟨v, h⟩ else f ⟨v, h⟩,
    fun v => by simp⟩
  left_inv χ := by
    apply Subtype.ext
    funext v
    by_cases h : v ∈ s
    · simpa [h] using (χ.property ⟨v, h⟩).symm
    · simp [h]
  right_inv f := by
    funext v
    simp [v.property]

/-- Exact number of extensions of a prescribed colouring. -/
theorem card_colour_extensions [Fintype V] (s : Set V) (c : s → Bool)
    [Fintype {χ : V → Bool // ∀ v : s, χ v = c v}] :
    Fintype.card {χ : V → Bool // ∀ v : s, χ v = c v} =
      2 ^ (Fintype.card V - Fintype.card s) := by
  rw [Fintype.card_congr (colourExtensionEquiv s c), Fintype.card_fun]
  simp [Fintype.card_subtype_compl]

/-- Prescribing colours at distinct labelled physical vertices costs exactly
one factor two per label. Both colours and all host vertices are treated alike. -/
theorem sum_colour_indicator [Fintype V] [Fintype L]
    (f : L → V) (hf : Function.Injective f) (c : L → Bool) :
    (∑ χ : V → Bool, if (∀ i, χ (f i) = c i) then (1 : ℝ) else 0) /
      Fintype.card (V → Bool) = (2 : ℝ)⁻¹ ^ Fintype.card L := by
  let e : L ≃ Set.range f := Equiv.ofInjective f hf
  let c' : Set.range f → Bool := fun v => c (e.symm v)
  have hpred (χ : V → Bool) : (∀ i, χ (f i) = c i) ↔
      ∀ v : Set.range f, χ v = c' v := by
    constructor
    · intro h v
      obtain ⟨i, rfl⟩ := e.surjective v
      simpa [e, c'] using h i
    · intro h i
      simpa [e, c'] using h (e i)
  have hc : ∀ [Fintype (Set.range f)], Fintype.card (Set.range f) = Fintype.card L :=
    by intro _; exact (Fintype.card_congr e).symm
  have hle : Fintype.card L ≤ Fintype.card V := Fintype.card_le_of_injective f hf
  simp_rw [hpred]
  rw [Finset.sum_boole, ← Fintype.card_subtype, card_colour_extensions (Set.range f) c', @hc,
    Fintype.card_fun]
  simp only [Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
  have hp : (2 : ℝ) ^ Fintype.card V =
      2 ^ (Fintype.card V - Fintype.card L) * 2 ^ Fintype.card L := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  rw [hp]
  field_simp
  rw [← mul_pow]
  norm_num

end Erdos571.Reservoir
