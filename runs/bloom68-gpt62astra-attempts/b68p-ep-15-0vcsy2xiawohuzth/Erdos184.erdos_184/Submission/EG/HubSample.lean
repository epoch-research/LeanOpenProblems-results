import Submission.EG.Interface

/-! # A small simultaneous reservoir

Inside each test choose `t^800` disjoint blocks of size `t`. Count colorings with
1000 colors: the fraction missing a given color on a given block is `(999/1000)^t`.
Eventually even the union of all these bad events does not exhaust the colorings.
The smallest color class in `C` then supplies the reservoir.
-/

namespace Research184
open Finset Filter
open scoped Classical
universe u

/-- Colorings which avoid `c` everywhere on `S`. -/
private noncomputable def avoiding {V : Type*} [Fintype V] (S : Finset V) (c : Fin 1000) :
    Finset (V → Fin 1000) :=
  Fintype.piFinset fun v => if v ∈ S then univ.erase c else univ

private theorem mem_avoiding {V : Type*} [Fintype V] {S : Finset V} {c : Fin 1000}
    {f : V → Fin 1000} : f ∈ avoiding S c ↔ ∀ v ∈ S, f v ≠ c := by
  rw [avoiding, Fintype.mem_piFinset]
  constructor
  · intro h v hv
    simpa [hv] using h v
  · intro h v
    by_cases hv : v ∈ S
    · simpa [hv] using h v hv
    · simp [hv]

private theorem card_avoiding {V : Type*} [Fintype V] (S : Finset V) (c : Fin 1000) :
    (avoiding S c).card = 999 ^ S.card * 1000 ^ (Fintype.card V - S.card) := by
  rw [avoiding, Fintype.card_piFinset]
  simp_rw [apply_ite Finset.card]
  rw [Finset.prod_ite, Finset.filter_mem_eq_inter, ← Finset.sdiff_eq_filter]
  simp [card_erase_of_mem, card_sdiff_of_subset]

/-- Finite union bound for the events that a block misses a color. -/
private theorem color_blocks {V I : Type*} [Fintype V] [Fintype I] (n : ℕ)
    (B : I → Finset V) (hB : ∀ i, (B i).card = n)
    (hcount : Fintype.card I * 1000 * 999 ^ n < 1000 ^ n) :
    ∃ f : V → Fin 1000, ∀ (i : I) (c : Fin 1000), ∃ v ∈ B i, f v = c := by
  classical
  cases isEmpty_or_nonempty I with
  | inl h => exact ⟨fun _ => 0, fun i => isEmptyElim i⟩
  | inr h =>
    have hn : n ≤ Fintype.card V := hB h.some ▸ (B h.some).card_le_univ
    let bad (p : I × Fin 1000) := avoiding (B p.1) p.2
    have hlt : (univ.biUnion bad).card < (univ : Finset (V → Fin 1000)).card := calc
      _ ≤ ∑ p, (bad p).card := card_biUnion_le
      _ = Fintype.card I * 1000 * 999 ^ n * 1000 ^ (Fintype.card V - n) := by
        simp [bad, card_avoiding, hB, mul_assoc]
      _ < 1000 ^ n * 1000 ^ (Fintype.card V - n) :=
        Nat.mul_lt_mul_of_pos_right hcount (pow_pos (by decide) _)
      _ = _ := by rw [← pow_add, Nat.add_sub_of_le hn]; simp
    obtain ⟨f, _, hf⟩ := exists_mem_notMem_of_card_lt_card hlt
    refine ⟨f, fun i c => ?_⟩
    by_contra! hmiss
    exact hf (mem_biUnion.mpr ⟨(i, c), mem_univ _, mem_avoiding.mpr hmiss⟩)

private theorem eventually_color_bound :
    ∀ᶠ t : ℕ in atTop, t ^ 2810 * 1000 * 999 ^ t < 1000 ^ t := by
  have h := tendsto_pow_const_mul_const_pow_of_lt_one 2810
    (r := (999 : ℝ) / 1000) (by norm_num) (by norm_num)
  filter_upwards [h.eventually_lt_const (show (0 : ℝ) < 1 / 1000 by norm_num)] with t ht
  rw [div_pow, ← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by norm_num), one_mul] at ht
  rw [mul_right_comm] at ht
  exact_mod_cast ht

set_option exponentiation.threshold 1001 in
/-- A small subset of `C` simultaneously samples polynomially many large tests. -/
theorem hub_sample : ∀ᶠ t : ℕ in Filter.atTop,
    ∀ {V : Type u} [Fintype V] (C : Finset V) (A : Finset (Finset V)),
    C.card ≤ t^1001 → A.card ≤ t^2010 → (∀ X ∈ A, X ⊆ C ∧ t^890 ≤ X.card) →
    ∃ U ⊆ C, 1000*U.card ≤ C.card ∧ ∀ X ∈ A, t^800 ≤ (X ∩ U).card := by
  classical
  filter_upwards [eventually_color_bound, eventually_ge_atTop 1] with t ht ht1
  intro V _ C A _ hA hX
  have emb (X : A) : ∃ e : (Fin (t^800) × Fin t) ↪ V, Set.range e ⊆ (X.val : Set V) := by
    apply Function.Embedding.exists_of_card_le_finset
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ← pow_succ]
    calc
      t^(800 + 1) ≤ t^890 := Nat.pow_le_pow_right ht1 (by decide)
      _ ≤ _ := (hX X.val X.property).2
  choose e he using emb
  let b (p : A × Fin (t^800)) (j : Fin t) : V := e p.1 (p.2, j)
  let B (p : A × Fin (t^800)) : Finset V := univ.image (b p)
  have hB (p) : (B p).card = t := by
    have inj : Function.Injective (b p) := fun _ _ h => congrArg Prod.snd ((e p.1).injective h)
    simp [B, card_image_of_injective _ inj]
  have hcount : Fintype.card (A × Fin (t^800)) * 1000 * 999 ^ t < 1000 ^ t := by
    rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
    calc
      _ ≤ t^2010 * t^800 * 1000 * 999 ^ t := by gcongr
      _ = t^2810 * 1000 * 999 ^ t := by rw [← pow_add]
      _ < _ := ht
  obtain ⟨f, hf⟩ := color_blocks t B hB hcount
  have hsmall : C.card < (univ : Finset (Fin 1000)).card * (C.card / 1000 + 1) := by
    simp only [card_univ, Fintype.card_fin]; omega
  obtain ⟨c, _, hc⟩ := exists_card_fiber_lt_of_card_lt_mul (f := f) hsmall
  let U := C.filter (fun v => f v = c)
  refine ⟨U, filter_subset _ _, ?_, ?_⟩
  · change U.card < _ at hc
    omega
  · intro X hXA
    let a : A := ⟨X, hXA⟩
    have hit (i : Fin (t^800)) : ∃ j : Fin t, f (b (a, i) j) = c := by
      obtain ⟨v, hv, hfc⟩ := hf (a, i) c
      obtain ⟨j, _, rfl⟩ := mem_image.mp hv
      exact ⟨j, hfc⟩
    choose j hj using hit
    have hin (i : Fin (t^800)) : b (a, i) (j i) ∈ X := he a ⟨(i, j i), rfl⟩
    let pick (i : Fin (t^800)) : ↥(X ∩ U) :=
      ⟨b (a, i) (j i), mem_inter.mpr ⟨hin i, mem_filter.mpr ⟨(hX X hXA).1 (hin i), hj i⟩⟩⟩
    have hp : Function.Injective pick := fun _ _ h =>
      congrArg Prod.fst ((e a).injective (congrArg Subtype.val h))
    simpa only [Fintype.card_fin, Fintype.card_coe] using Fintype.card_le_of_injective pick hp

end Research184
