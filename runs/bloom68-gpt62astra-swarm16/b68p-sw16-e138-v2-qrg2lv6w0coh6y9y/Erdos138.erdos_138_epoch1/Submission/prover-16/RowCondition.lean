import FormalConjecturesUtil

/-! Finite probability on products of restricted row spaces. -/

open scoped BigOperators

namespace Erdos138.RowCondition

open Finset

/-- Uniform probability of a predicate on a finite sample space. -/
noncomputable def prob {α : Type*} [Fintype α] (E : α → Prop) : ℝ := by
  classical exact ((univ.filter E).card : ℝ) / Fintype.card α

@[simp] theorem prob_nonneg {α : Type*} [Fintype α] (E : α → Prop) : 0 ≤ prob E := by
  classical unfold prob; positivity

theorem prob_subtype {α : Type*} [Fintype α] (E : α → Prop) [Fintype {x // E x}] :
    prob E = (Fintype.card {x // E x} : ℝ) / Fintype.card α := by
  classical rw [Fintype.card_subtype, prob]

@[simp] theorem prob_mem {α : Type*} [Fintype α] (A : Finset α) :
    prob (fun x => x ∈ A) = (A.card : ℝ) / Fintype.card α := by
  classical simp [prob]

private theorem prod_card_off {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : ι → Type*} [∀ i, Fintype (Ω i)] (I : Finset ι) :
    Fintype.card ((i : {z // z ∉ I}) → Ω i.val) = ∏ z ∈ Iᶜ, Fintype.card (Ω z) := by
  classical rw [Fintype.card_pi, prod_subtype _ (fun i => mem_compl)]

/-- Changing every row's distribution to uniform on its allowed samples inflates the
probability of a cylinder event by at most the inverse product of the acceptance
probabilities of its own rows, not of the entire table. -/
theorem prob_condition_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : ι → Type*} [∀ i, Fintype (Ω i)]
    (A : ∀ i, Finset (Ω i)) (hA : ∀ i, (A i).Nonempty)
    (I : Finset ι) (E : ((i : ι) → Ω i) → Prop)
    (hdep : ∀ f g, (∀ i ∈ I, f i = g i) → (E f ↔ E g)) :
    prob (fun w : ∀ i, A i => E (fun z => (w z).val)) *
      (∏ z ∈ I, prob (fun v : Ω z => v ∈ A z)) ≤ prob E := by
  classical
  let C := {w : ∀ i, A i // E (fun z => (w z).val)}
  let R := {w : (i : ι) → Ω i // E w}
  let U := (z : {i // i ∉ I}) → Ω z.val
  let V := (z : {i // i ∉ I}) → A z.val
  let splice (w : C) (u : U) (i : ι) : Ω i :=
    if hi : i ∈ I then (w.val i).val else u ⟨i, hi⟩
  let φ (a : C × U) : R × V :=
    (⟨splice a.1 a.2, (hdep _ _ (fun i hi => by simp [splice, hi])).mp a.1.property⟩,
      fun i => a.1.val i.val)
  have inj : Function.Injective φ := by
    rintro ⟨w,u⟩ ⟨v,b⟩ hab
    have h1 := congrArg (fun s : R × V => s.1.val) hab
    have h2 := congrArg (fun s : R × V => s.2) hab
    apply Prod.ext
    · apply Subtype.ext
      funext i
      by_cases hi : i ∈ I
      · apply Subtype.ext
        simpa [φ, splice, hi] using congrFun h1 i
      · exact congrFun h2 ⟨i, hi⟩
    · funext i
      simpa [φ, splice, i.property] using congrFun h1 i.val
  have hc := Fintype.card_le_of_injective φ inj
  change Fintype.card (C × U) ≤ Fintype.card (R × V) at hc
  simp only [Fintype.card_prod] at hc
  change Fintype.card C * Fintype.card ((i : {i // i ∉ I}) → Ω i.val) ≤
    Fintype.card R * Fintype.card ((i : {i // i ∉ I}) → A i.val) at hc
  rw [prod_card_off (Ω := Ω) I, prod_card_off (Ω := fun z => ↥(A z)) I] at hc
  simp only [Fintype.card_coe] at hc
  have hcR : (Fintype.card C : ℝ) * (∏ z ∈ Iᶜ, Fintype.card (Ω z) : ℕ) ≤
    (Fintype.card R : ℝ) * (∏ z ∈ Iᶜ, (A z).card : ℕ) := by exact_mod_cast hc
  push_cast at hcR
  rw [prob_subtype _ (α := (∀ i, A i)), prob_subtype E]
  change (Fintype.card C : ℝ) / (Fintype.card ((i : ι) → A i) : ℝ) *
      (∏ z ∈ I, prob (fun v : Ω z => v ∈ A z)) ≤
      (Fintype.card R : ℝ) / (Fintype.card ((i : ι) → Ω i) : ℝ)
  simp only [Fintype.card_pi, Fintype.card_coe, Nat.cast_prod, prob_mem, prod_div_distrib]
  let a (i : ι) := ((A i).card : ℝ)
  let b (i : ι) := (Fintype.card (Ω i) : ℝ)
  change Fintype.card C / (∏ i, a i) * ((∏ z ∈ I, a z) / (∏ z ∈ I, b z)) ≤
    Fintype.card R / (∏ i, b i)
  have apos (i : ι) : 0 < a i := by dsimp [a]; exact_mod_cast card_pos.mpr (hA i)
  have bpos (i : ι) : 0 < b i := by
    have : Nonempty (Ω i) := ⟨(hA i).choose⟩
    dsimp [b]; exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Ω i))
  have PA (s : Finset ι) : 0 < ∏ i ∈ s, a i := prod_pos (fun i _ => apos i)
  have PB (s : Finset ι) : 0 < ∏ i ∈ s, b i := prod_pos (fun i _ => bpos i)
  rw [← prod_mul_prod_compl I a, ← prod_mul_prod_compl I b]
  have eqL : (Fintype.card C : ℝ) / ((∏ z ∈ I, a z) * ∏ z ∈ Iᶜ, a z) *
      ((∏ z ∈ I, a z) / ∏ z ∈ I, b z) = Fintype.card C / ((∏ z ∈ Iᶜ, a z) * ∏ z ∈ I, b z) := by
    field_simp [(PA I).ne', (PA Iᶜ).ne', (PB I).ne']
  rw [eqL, div_le_div_iff₀ (mul_pos (PA _) (PB _)) (mul_pos (PB _) (PB _))]
  change Fintype.card C * (∏ i ∈ Iᶜ, b i) ≤ Fintype.card R * ∏ i ∈ Iᶜ, a i at hcR
  calc _ = ((Fintype.card C : ℝ) * ∏ i ∈ Iᶜ, b i) * (∏ i ∈ I, b i) := by ring
       _ ≤ _ := by exact mul_le_mul_of_nonneg_right hcR (PB I).le |>.trans_eq (by ring)


theorem prob_le_one {α : Type*} [Fintype α] (E : α → Prop) : prob E ≤ 1 := by
  classical
  unfold prob
  by_cases h : Fintype.card α = 0
  · simp [h]
  · apply (div_le_one (by positivity)).mpr
    exact_mod_cast (card_filter_le univ E).trans card_univ.le

theorem prob_mono {α : Type*} [Fintype α] {E F : α → Prop} (h : ∀ x, E x → F x) :
    prob E ≤ prob F := by
  classical
  unfold prob
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hsub : univ.filter E ⊆ univ.filter F := by
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _, h x (mem_filter.mp hx).2⟩
  exact_mod_cast card_le_card hsub

/-- The factor due to local conditioning is at most two if total local failure
probability over the relevant labels is at most `1/2`. -/
theorem prob_condition_le_two {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : ι → Type*} [∀ i, Fintype (Ω i)]
    (A : ∀ i, Finset (Ω i)) (hA : ∀ i, (A i).Nonempty)
    (I : Finset ι) (E : ((i : ι) → Ω i) → Prop)
    (hdep : ∀ f g, (∀ i ∈ I, f i = g i) → (E f ↔ E g))
    (hsmall : ∑ z ∈ I, (1 - prob (fun v : Ω z => v ∈ A z)) ≤ 1/2) :
    prob (fun w : ∀ i, A i => E (fun z => (w z).val)) ≤ 2 * prob E := by
  classical
  let P (z : ι) := prob (fun v : Ω z => v ∈ A z)
  have h1 (z : ι) : P z ≤ 1 := prob_le_one _
  have h0 (z : ι) : 0 ≤ P z := prob_nonneg _
  have hs (s : Finset ι) : 0 ≤ ∑ z ∈ s, (1-P z) := sum_nonneg (by intro z hz; linarith [h1 z])
  have hprod (s : Finset ι) : 1 - ∑ z ∈ s, (1-P z) ≤ ∏ z ∈ s, P z := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [sum_insert hi, prod_insert hi]
      calc _ ≤ P i * (1 - ∑ z ∈ s, (1-P z)) := by nlinarith [mul_nonneg (sub_nonneg.mpr (h1 i)) (hs s)]
           _ ≤ _ := mul_le_mul_of_nonneg_left ih (h0 i)
  have hu := prob_condition_le A hA I E hdep
  have hh : (1/2 : ℝ) ≤ ∏ i ∈ I, P i := (by linarith : (1/2 : ℝ) ≤ 1 - ∑ z ∈ I, (1-P z)).trans (hprod I)
  exact le_trans (by linarith [mul_le_mul_of_nonneg_left hh (prob_nonneg (fun w : ∀ i, A i => E (fun z => (w z).val)))]) (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 2))

/-- Product-space uniform probability is the average of the fiber probabilities. -/
theorem prob_prod {α β : Type*} [Fintype α] [Fintype β] (E : α × β → Prop) :
    prob E = (∑ x : α, prob (fun y : β => E (x,y))) / Fintype.card α := by
  classical
  let eqv : {s : α × β // E s} ≃ (x : α) × {y : β // E (x,y)} :=
    { toFun := fun s => ⟨s.1.1, ⟨s.1.2,s.2⟩⟩, invFun := fun u => ⟨(u.1,u.2.1),u.2.2⟩
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  rw [prob_subtype, Fintype.card_congr eqv, Fintype.card_sigma, Fintype.card_prod]
  simp only [prob_subtype, Nat.cast_sum, Nat.cast_mul, sum_div]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Combine a lower bound for a good first row with a uniform lower bound for an
admissible second row, even if the second criterion depends on the first row. -/
theorem prob_good_pair {H J : Type*} [Fintype H] [Fintype J]
    (HG : H → Prop) (JG : H → J → Prop) (u : ℝ)
    (hj : ∀ h, HG h → u ≤ prob (JG h)) :
    prob HG * u ≤ prob (fun x : H × J => HG x.1 ∧ JG x.1 x.2) := by
  classical
  rw [prob_prod]
  have he (h : H) : (if HG h then u else 0) ≤ prob (fun j : J => HG h ∧ JG h j) := by
    by_cases hh : HG h
    · simpa [hh] using hj h hh
    · simp only [if_neg hh]; exact prob_nonneg _
  have hs := Finset.sum_le_sum (s := (univ : Finset H)) (fun h _ => he h)
  rw [← sum_filter, sum_const, nsmul_eq_mul] at hs
  calc prob HG * u = ((#(univ.filter HG) : ℝ) * u) / Fintype.card H := by unfold prob; ring
       _ ≤ _ := div_le_div_of_nonneg_right hs (by positivity)

/-- A bound valid on each good first row gives a uniform bound for the joint
bad event intersected with first-row goodness. -/
theorem prob_bad_pair {H J : Type*} [Fintype H] [Fintype J] (HG : H → Prop) (B : H → J → Prop)
    (p : ℝ) (hp : 0 ≤ p) (hb : ∀ h, HG h → prob (B h) ≤ p) :
    prob (fun x : H × J => HG x.1 ∧ B x.1 x.2) ≤ p := by
  classical
  rw [prob_prod]
  have he (h : H) : prob (fun j : J => HG h ∧ B h j) ≤ p := by
    by_cases hh : HG h
    · simpa [hh] using hb h hh
    · simpa [prob,hh] using hp
  by_cases hn : Fintype.card H = 0
  · simp [hn,hp]
  apply (div_le_iff₀ (by positivity)).mpr
  simpa [mul_comm] using Finset.sum_le_sum (s := (univ : Finset H)) (fun h _ => he h)

/-- A finite union bound stated directly as an avoiding coloring. -/
theorem exists_avoiding {α ι : Type*} [Fintype α] [Nonempty α] [Fintype ι] (E : ι → α → Prop)
    (hsmall : ∑ i, prob (E i) < 1) : ∃ x, ∀ i, ¬ E i x := by
  classical
  by_contra! h
  let S (i : ι) := univ.filter (E i)
  have hu : univ.biUnion S = univ := by
    refine Finset.eq_univ_iff_forall.mpr (fun x => ?_)
    obtain ⟨i,hi⟩ := h x
    exact mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  have hs := card_biUnion_le (s := univ) (t := S)
  rw [hu, card_univ] at hs
  have hs' : (Fintype.card α : ℝ) ≤ ∑ i, ((S i).card : ℝ) := by exact_mod_cast hs
  have ha : (0:ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  unfold prob at hsmall
  rw [← sum_div, div_lt_one ha] at hsmall
  exact hsmall.not_ge hs'

end Erdos138.RowCondition
