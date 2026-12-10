import FormalConjecturesUtil

/-!
# Hash selection on finite supports

Count palette-valued assignments on the union of the supports. A union bound over
size-`b` subsets leaves an assignment with fewer than `b` bad keys in each support.
-/

namespace Erdos138.Selection

theorem choose_hash {I X P : Type*} [DecidableEq X] [DecidableEq P]
    (E : Finset I) (A : I → Finset X) (bad : I → Finset P) (palette : Finset P)
    (k b : ℕ) (δ : ℝ) (hne : palette.Nonempty) (hδ : 0 ≤ δ)
    (hA : ∀ i ∈ E, (A i).card ≤ k)
    (hbad : ∀ i ∈ E, ((bad i ∩ palette).card : ℝ) ≤ δ * palette.card)
    (hsize : (E.card : ℝ) * ((k:ℝ)*δ)^b < 1) :
    ∃ h : X → P, (∀ s, h s ∈ palette) ∧
      ∀ i ∈ E, ((A i).filter (fun s => h s ∈ bad i)).card < b := by
  classical
  let U := E.biUnion A
  let Ω := Fintype.piFinset (fun _ : U => palette)
  let choices (i : I) (t : Finset X) (x : X) := if x ∈ t then bad i ∩ palette else palette
  let event (i : I) (t : Finset X) := Fintype.piFinset (fun x : U => choices i t x)
  -- Requiring all keys of t to be bad costs a factor of at most δ for each key.
  have hevent (i : I) (hi : i ∈ E) (t : Finset X) (ht : t ∈ (A i).powersetCard b) :
      ((event i t).card : ℝ) ≤ δ ^ b * Ω.card := by
    obtain ⟨hta, htc⟩ := Finset.mem_powersetCard.mp ht
    have htU : t ⊆ U := fun x hx => Finset.mem_biUnion.mpr ⟨i, hi, hta hx⟩
    calc
      ((event i t).card : ℝ) = ∏ x ∈ U, ((choices i t x).card : ℝ) := by
        simp only [event, Fintype.card_piFinset, Nat.cast_prod]
        exact Finset.prod_coe_sort U (fun x => ((choices i t x).card : ℝ))
      _ ≤ ∏ x ∈ U, ((if x ∈ t then δ else 1) * palette.card) := by
        refine Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _) fun x _ => ?_
        by_cases hx : x ∈ t
        · simpa only [choices, if_pos hx] using hbad i hi
        · simp [choices, hx]
      _ = δ ^ b * Ω.card := by
        rw [Finset.prod_mul_distrib, Finset.prod_ite_mem U t (fun _ => δ),
          Finset.inter_eq_right.mpr htU]
        simp [htc, Ω]
  -- Count witnesses (i, t), then bound the size of the union of their events.
  let W := E.sigma fun i => (A i).powersetCard b
  let B := W.biUnion fun w => event w.1 w.2
  have hW : W.card ≤ E.card * k ^ b := calc
    W.card = ∑ i ∈ E, (A i).card.choose b := by simp [W, Finset.card_sigma]
    _ ≤ ∑ _i ∈ E, k ^ b := Finset.sum_le_sum fun i hi =>
      (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (hA i hi) b)
    _ = _ := by simp
  obtain ⟨p, hp⟩ := hne
  have hΩpos : 0 < Ω.card := Finset.card_pos.mpr
    ⟨fun _ => p, Fintype.mem_piFinset.mpr fun _ => hp⟩
  have hlt : (B.card : ℝ) < Ω.card := calc
    (B.card : ℝ) ≤ ∑ w ∈ W, ((event w.1 w.2).card : ℝ) := by
      dsimp only [B]
      exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _w ∈ W, δ ^ b * Ω.card := by
      refine Finset.sum_le_sum fun w hw => ?_
      obtain ⟨hi, ht⟩ := Finset.mem_sigma.mp hw
      exact hevent w.1 hi w.2 ht
    _ = W.card * (δ ^ b * Ω.card) := by simp
    _ ≤ ((E.card : ℝ) * (k : ℝ) ^ b) * (δ ^ b * Ω.card) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast hW
    _ = ((E.card : ℝ) * ((k : ℝ) * δ) ^ b) * Ω.card := by rw [mul_pow]; ring
    _ < Ω.card := by
      simpa only [one_mul] using
        mul_lt_mul_of_pos_right hsize (Nat.cast_pos.mpr hΩpos : (0 : ℝ) < Ω.card)
  obtain ⟨f, hf, hfB⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show B.card < Ω.card by exact_mod_cast hlt)
  have hfpal : ∀ x : U, f x ∈ palette := Fintype.mem_piFinset.mp hf
  let h (x : X) := if hx : x ∈ U then f ⟨x, hx⟩ else p
  refine ⟨h, ?_, ?_⟩
  · intro x
    dsimp only [h]
    split
    · exact hfpal _
    · exact hp
  · intro i hi
    apply lt_of_not_ge
    intro hlarge
    obtain ⟨t, hts, htc⟩ := Finset.exists_subset_card_eq hlarge
    have hta : t ⊆ A i := hts.trans (Finset.filter_subset _ _)
    apply hfB
    refine Finset.mem_biUnion.mpr ⟨⟨i, t⟩, Finset.mem_sigma.mpr
      ⟨hi, Finset.mem_powersetCard.mpr ⟨hta, htc⟩⟩, ?_⟩
    apply Fintype.mem_piFinset.mpr
    intro x
    by_cases hx : (x : X) ∈ t
    · simp only [choices, if_pos hx, Finset.mem_inter]
      refine ⟨?_, hfpal x⟩
      simpa [h, x.property] using (Finset.mem_filter.mp (hts hx)).2
    · simpa only [choices, if_neg hx] using hfpal x

end Erdos138.Selection
