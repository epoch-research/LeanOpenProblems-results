import Submission.VW.Defs

/-! Finite asymmetric Lovász local lemma, in counts rather than conditional
probabilities. There is no division by the cardinality of a conditioning event. -/

namespace VW.Guard

open Finset

/-- Outcomes avoiding the subfamily `T`. -/
noncomputable def avoiding {ι Ω : Type*} [Fintype Ω] (A : ι → Finset Ω) (T : Finset ι) :
    Finset Ω := by
  classical exact univ.filter fun z ↦ ∀ i ∈ T, z ∉ A i

lemma mem_avoiding {ι Ω : Type*} [Fintype Ω] {A : ι → Finset Ω} {T : Finset ι} {z : Ω} :
    z ∈ avoiding A T ↔ ∀ i ∈ T, z ∉ A i := by simp [avoiding]

/-- `p i` bounds the bad fraction even after avoiding non-neighbors of `i`.
The neighbors may include `i` itself. The product condition with charges `x`
implies that at least one outcome avoids all events. -/
theorem finite_asymmetric_lll {ι Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    (E : Finset ι) (A : ι → Finset Ω) (nbr : ι → Finset ι) (p x : ι → ℝ)
    (hnbr : ∀ i ∈ E, nbr i ⊆ E) (hx : ∀ i ∈ E, 0 ≤ x i ∧ x i < 1)
    (hprod : ∀ i ∈ E, p i ≤ x i * ∏ j ∈ nbr i, (1 - x j))
    (hind : ∀ i ∈ E, ∀ T ⊆ E, (∀ j ∈ T, j ∉ nbr i) →
      ((A i ∩ avoiding A T).card : ℝ) ≤ p i * (avoiding A T).card) :
    ∃ z : Ω, ∀ i ∈ E, z ∉ A i := by
  classical
  let P (T : Finset ι) : ℝ := (avoiding A T).card
  let w (j : ι) := 1 - x j
  have hw (j) (hj : j ∈ E) : 0 < w j ∧ w j ≤ 1 :=
    ⟨sub_pos.mpr (hx j hj).2, sub_le_self _ (hx j hj).1⟩
  have hsplit (i : ι) (T : Finset ι) :
      P (insert i T) + ((A i ∩ avoiding A T).card : ℝ) = P T := by
    have he : avoiding A (insert i T) = avoiding A T \ A i := by
      ext z
      simp only [mem_avoiding, mem_sdiff, forall_mem_insert]
      tauto
    have hc := card_sdiff_add_card_inter (avoiding A T) (A i)
    rw [← he, inter_comm] at hc
    dsimp only [P]
    exact_mod_cast hc
  -- All avoidance ratios at once. Remove one event `i` from `T`. The
  -- induction hypothesis for the remaining set compares it to its non-neighbors.
  have ratio : ∀ T ⊆ E, ∀ U ⊆ T, P U * ∏ j ∈ T \ U, w j ≤ P T := by
    refine Finset.strongInduction ?_
    intro T ih hTE U hUT
    by_cases hTU : T ⊆ U
    · have he : T = U := Subset.antisymm hTU hUT
      simp [he]
    obtain ⟨i, hiT, hniU⟩ := Finset.not_subset.mp hTU
    let R := T.erase i
    let S := R \ nbr i
    have hRT : R ⊂ T := erase_ssubset hiT
    have hRE : R ⊆ E := (erase_subset ..).trans hTE
    have hSR : S ⊆ R := sdiff_subset
    have hUR : U ⊆ R := fun j hj ↦ mem_erase.mpr ⟨fun e ↦ hniU (e ▸ hj), hUT hj⟩
    have hsub : R \ S ⊆ nbr i := by
      intro j hj
      obtain ⟨hjR, hjS⟩ := mem_sdiff.mp hj
      exact Classical.byContradiction fun h ↦ hjS (mem_sdiff.mpr ⟨hjR, h⟩)
    have hiE := hTE hiT
    have hsmall : p i ≤ x i * ∏ j ∈ R \ S, w j := (hprod i hiE).trans <|
      mul_le_mul_of_nonneg_left (prod_le_prod_of_subset_of_le_one hsub
        (fun j hj ↦ (hw j (hnbr i hiE hj)).1.le) (fun j hj _ ↦ (hw j (hnbr i hiE hj)).2))
        (hx i hiE).1
    have hmono : avoiding A R ⊆ avoiding A S := fun _ hz ↦ mem_avoiding.mpr
      fun j hj ↦ mem_avoiding.mp hz j (hSR hj)
    have hloss : ((A i ∩ avoiding A R).card : ℝ) ≤ x i * P R := calc
      _ ≤ ((A i ∩ avoiding A S).card : ℝ) := by
        exact_mod_cast card_le_card (inter_subset_inter_left (s := A i) hmono)
      _ ≤ p i * P S := hind i hiE S (hSR.trans hRE) (fun _ hj ↦ (mem_sdiff.mp hj).2)
      _ ≤ (x i * ∏ j ∈ R \ S, w j) * P S := mul_le_mul_of_nonneg_right hsmall (Nat.cast_nonneg _)
      _ = x i * (P S * ∏ j ∈ R \ S, w j) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (ih R hRT hRE S hSR) (hx i hiE).1
    have he : insert i R = T := insert_erase hiT
    have hstep : P R * w i ≤ P T := by
      have hc := hsplit i R
      rw [he] at hc
      dsimp only [w]
      nlinarith only [hc, hloss]
    have hdiff : T \ U = insert i (R \ U) := by
      ext j
      by_cases h : j = i <;> simp [h, R, hiT, hniU]
    have hnot : i ∉ R \ U := fun h ↦ notMem_erase i T (mem_sdiff.mp h).1
    rw [hdiff, prod_insert hnot]
    calc
      _ = (P U * ∏ j ∈ R \ U, w j) * w i := by ring
      _ ≤ P R * w i := mul_le_mul_of_nonneg_right (ih R hRT hRE U hUR) (hw i hiE).1.le
      _ ≤ P T := hstep
  have h₀ : 0 < P ∅ := by simp [P, avoiding, Fintype.card_pos]
  have hP : 0 < P E := (mul_pos h₀ (prod_pos fun j hj ↦ (hw j (mem_sdiff.mp hj).1).1)).trans_le
    (ratio E (Subset.refl _) ∅ (empty_subset _))
  dsimp only [P] at hP
  obtain ⟨z, hz⟩ := card_pos.mp (show 0 < (avoiding A E).card by exact_mod_cast hP)
  exact ⟨z, mem_avoiding.mp hz⟩

/-- A union bound in product form. -/
private lemma one_sub_sum_le_prod_compl {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (hx : ∀ j ∈ s, 0 ≤ x j ∧ x j ≤ 1) :
    1 - ∑ j ∈ s, x j ≤ ∏ j ∈ s, (1 - x j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    obtain ⟨h₀, h₁⟩ := hx j (mem_insert_self ..)
    have hs := fun i (hi : i ∈ s) ↦ hx i (mem_insert_of_mem hi)
    have hn := sum_nonneg (fun i hi ↦ (hs i hi).1)
    rw [sum_insert hj, prod_insert hj]
    calc
      _ ≤ (1 - x j) * (1 - ∑ i ∈ s, x i) := by nlinarith [mul_nonneg h₀ hn]
      _ ≤ _ := mul_le_mul_of_nonneg_left (ih hs) (sub_nonneg.mpr h₁)

/-- Independence on the finite cube, in counts. In a pair `(f,g)` with
`f ∈ A ∩ B`, exchange all coordinates off `s`: the first coloring still
belongs to `A` and the second now belongs to `B`. The exchange is involutive. -/
private theorem inter_count {V : Type*} [Fintype V] [DecidableEq V] (s : Finset V)
    (A B : Finset (V → Bool)) (hA : DependsOn (fun f ↦ f ∈ A) (s : Set V))
    (hB : DependsOn (fun f ↦ f ∈ B) (s : Set V)ᶜ) :
    (A ∩ B).card * Fintype.card (V → Bool) ≤ A.card * B.card := by
  let swap (p : (V → Bool) × (V → Bool)) := (s.piecewise p.1 p.2, s.piecewise p.2 p.1)
  have hinv : Function.LeftInverse swap swap := by
    rintro ⟨f, g⟩
    apply Prod.ext <;> funext v <;> by_cases hv : v ∈ s <;> simp [swap, piecewise, hv]
  suffices ((A ∩ B) ×ˢ (univ : Finset (V → Bool))).card ≤ (A ×ˢ B).card by
    simpa only [card_product, card_univ] using this
  apply card_le_card_of_injOn swap _ hinv.injective.injOn
  intro p hp
  obtain ⟨ha, hb⟩ := mem_inter.mp (mem_product.mp hp).1
  apply mem_product.mpr
  constructor
  · exact (hA (x := p.1) (y := (swap p).1) fun v hv ↦
      (s.piecewise_eq_of_mem _ _ hv).symm).mp ha
  · exact (hB (x := p.1) (y := (swap p).2) fun v hv ↦
      (s.piecewise_eq_of_notMem _ _ hv).symm).mp hb

/-- Variable asymmetric local lemma for independent fair bits. An event has
charge `x i` and bad fraction at most `x i / 2`. Include the event itself
among its neighbors: the half-unit budget then also ensures `x i < 1`. -/
theorem finite_bit_lll {ι V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset ι) (s : ι → Finset V) (A : ι → Finset (V → Bool)) (nbr : ι → Finset ι)
    (x : ι → ℝ) (hdep : ∀ i ∈ E, DependsOn (fun f ↦ f ∈ A i) (s i : Set V))
    (hnbr : ∀ i ∈ E, nbr i ⊆ E) (hself : ∀ i ∈ E, i ∈ nbr i)
    (hdis : ∀ i ∈ E, ∀ j ∈ E, j ∉ nbr i → Disjoint (s i) (s j))
    (hx₀ : ∀ i ∈ E, 0 ≤ x i)
    (hp : ∀ i ∈ E, ((A i).card : ℝ) ≤ x i / 2 * Fintype.card (V → Bool))
    (hbudget : ∀ i ∈ E, ∑ j ∈ nbr i, x j ≤ 1/2) :
    ∃ f : V → Bool, ∀ i ∈ E, f ∉ A i := by
  have hx (i) (hi : i ∈ E) : 0 ≤ x i ∧ x i < 1 := by
    have h := (single_le_sum (fun j hj ↦ hx₀ j (hnbr i hi hj)) (hself i hi)).trans (hbudget i hi)
    exact ⟨hx₀ i hi, by linarith⟩
  apply finite_asymmetric_lll E A nbr (fun i ↦ x i / 2) x hnbr hx
  · intro i hi
    have h := one_sub_sum_le_prod_compl (nbr i) x fun j hj ↦
      ⟨(hx j (hnbr i hi hj)).1, (hx j (hnbr i hi hj)).2.le⟩
    have hhalf : 1/2 ≤ ∏ j ∈ nbr i, (1 - x j) := by linarith [hbudget i hi]
    simpa only [div_eq_mul_inv, one_mul] using mul_le_mul_of_nonneg_left hhalf (hx₀ i hi)
  · intro i hi T hT hfar
    let B := avoiding A T
    have hB : DependsOn (fun f ↦ f ∈ B) (s i : Set V)ᶜ := by
      intro f g heq
      apply propext
      simp only [B, mem_avoiding]
      apply forall_congr'
      intro j
      apply forall_congr'
      intro hj
      exact not_congr <| Iff.of_eq <| hdep j (hT hj) fun v hv ↦
        heq v (disjoint_right.mp (hdis i hi j (hT hj) (hfar j hj)) hv)
    have hc : ((A i ∩ B).card : ℝ) * Fintype.card (V → Bool) ≤ (A i).card * (B.card : ℝ) := by
      exact_mod_cast inter_count (s i) (A i) B (hdep i hi) hB
    apply le_of_mul_le_mul_right (a := (Fintype.card (V → Bool) : ℝ)) _
      (by exact_mod_cast Fintype.card_pos (α := V → Bool))
    calc
      _ ≤ _ := hc
      _ ≤ (x i / 2 * Fintype.card (V → Bool)) * B.card :=
        mul_le_mul_of_nonneg_right (hp i hi) (Nat.cast_nonneg _)
      _ = _ := by dsimp only [B]; ring

end VW.Guard
