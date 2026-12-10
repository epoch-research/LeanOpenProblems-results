import Submission.Interfaces

/-! # Weight rows for the three splitting tables -/

namespace VDW.SplitProof

open Finset
open scoped Classical

/-- The row of symbol counts on the selected positions `S`. -/
def freq {ι α : Type} [DecidableEq α] (S : Finset ι) (a : ι → α) (x : α) : ℕ :=
  (S.filter fun j ↦ a j = x).card

private lemma total_freq {ι α : Type} [Fintype α] (S : Finset ι) (a : ι → α) :
    total (freq S a) = S.card :=
  (card_eq_sum_card_fiberwise (f := a) (t := univ) fun j _ ↦ mem_univ (a j)).symm

private lemma hits_freq {ι α : Type} [Fintype α] (S : Finset ι) (a : ι → α)
    (t : α → Bool) (c : Bool) : hits (freq S a) t c = freq S (fun j ↦ t (a j)) c := by
  unfold hits
  rw [← sum_filter]
  simpa [freq] using sum_card_fiberwise_eq_card_filter S (univ.filter fun x ↦ t x = c) a

private lemma freq_mono {ι α : Type} {S S' : Finset ι} (h : S ⊆ S') (a : ι → α) (x : α) :
    freq S a x ≤ freq S' a x := card_le_card (filter_subset_filter _ h)

/-- Positions whose symbol is selected. -/
noncomputable def onWord {k : ℕ} {α : Type} (a : Fin k → α) (P : α → Prop) : Finset (Fin k) :=
  univ.filter fun j ↦ P (a j)

/-- For a symbol that is kept, restriction keeps all its occurrences. Other
symbols have weight zero, so no multiplicity hypothesis on them is needed. -/
private lemma freq_on_le {k u : ℕ} {α : Type} (a : Fin k → α) (P : α → Prop)
    (h : ∀ x, P x → freq univ a x ≤ u) (x : α) : freq (onWord a P) a x ≤ u := by
  by_cases hx : P x
  · exact (freq_mono (subset_univ _) a x).trans (h x hx)
  · have hempty : ((onWord a P).filter fun j ↦ a j = x) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro j hj
      obtain ⟨hP, he⟩ := mem_filter.mp hj
      exact hx (he ▸ (mem_filter.mp hP).2)
    simp [freq, hempty]

noncomputable def shortPos {k : ℕ} {Z : Type} (cut : ℕ) (w : Fin k → Z) : Finset (Fin k) :=
  onWord w fun z ↦ (fiber w z).card < cut

/-- Only coarse words with enough short mass need a low test; there are no high tests. -/
lemma coarse_table {k cut nlo : ℕ} {V Z : Type} [Fintype V] [Fintype Z]
    (tab : CanTable k (k / 2) cut 2 0 nlo 0) (w : V → Fin k → Z)
    (hc : (wordSet w).card ≤ nlo) :
    ∃ G : Z → Bool, ∀ v, k ≤ 2 * (shortPos cut (w v)).card → ∀ c,
      (shortPos cut (w v)).card ≤ 8 * freq (shortPos cut (w v)) (fun j ↦ G (w v j)) c := by
  let words := (wordSet w).filter fun W ↦ k ≤ 2 * (shortPos cut W).card
  let row (W : Fin k → Z) := freq (shortPos cut W) W
  have hsize : (words.image row).card ≤ nlo :=
    card_image_le.trans ((card_filter_le _ _).trans hc)
  have hrow : ∀ b ∈ words.image row, k / 2 ≤ total b ∧ ∀ x, b x ≤ cut := by
    intro b hb
    obtain ⟨W, hW, rfl⟩ := mem_image.mp hb
    have hS := (mem_filter.mp hW).2
    refine ⟨?_, freq_on_le W _ fun x hx ↦ Nat.le_of_lt hx⟩
    dsimp only [row]
    rw [total_freq]
    omega
  obtain ⟨G, hG, -⟩ := tab Z (words.image row) ∅ (fun _ ↦ false) hsize (by simp) hrow (by simp)
  refine ⟨G, fun v hS c ↦ ?_⟩
  have hm : w v ∈ words := mem_filter.mpr ⟨mem_image_of_mem w (mem_univ v), hS⟩
  simpa only [row, total_freq, hits_freq, Bool.false_xor] using hG _ (mem_image_of_mem row hm) c

/-- Reading the counts from an option-valued word ignores all positions outside the fiber. -/
private noncomputable def localFreq {k : ℕ} {α : Type} (W : Fin k → Option α) (x : α) : ℕ :=
  freq univ W (some x)

private lemma localFreq_eq {k : ℕ} {Z α : Type} (w : Fin k → Z) (a : Fin k → α) (q : Z) :
    localFreq (localWord w a q) = freq (fiber w q) a := by
  funext x
  unfold localFreq freq
  apply congrArg Finset.card
  ext j
  by_cases hj : w j = q <;> simp [localWord, fiber, hj]

/-- The common selection step for the middle and fine alphabets. Low rows are counts on
eligible fibers, but their number is bounded by the number of *local words*. High rows
count only the positions carrying good keys, and are indexed by actual rows. -/
lemma fiber_table {k mass p budget nlo nhi : ℕ} {V Z α : Type} [Fintype V] [Fintype Z] [Fintype α]
    (tab : CanTable k mass 2 p budget nlo nhi) (a : V → Fin k → α) (z : α → Z)
    (good : V → Z → Prop) (off : α → Bool)
    (hlo : (localSet (fun v ↦ z ∘ a v) a).card ≤ nlo) (hhi : Fintype.card V ≤ nhi)
    (hmult : ∀ v x, good v (z x) → freq univ (a v) x ≤ 2) :
    ∃ t : α → Bool,
      (∀ v q, good v q → mass ≤ (fiber (z ∘ a v) q).card → ∀ c,
        (fiber (z ∘ a v) q).card ≤ 4 * p * freq (fiber (z ∘ a v) q)
          (fun j ↦ Bool.xor (off (a v j)) (t (a v j))) c) ∧
      (∀ v, freq (onWord (z ∘ a v) (good v)) (fun j ↦ t (a v j)) true ≤ budget) := by
  let w (v : V) := z ∘ a v
  let pairs := univ.filter fun i : V × Z ↦ good i.1 i.2 ∧ mass ≤ (fiber (w i.1) i.2).card
  let low (i : V × Z) := freq (fiber (w i.1) i.2) (a i.1)
  let high (v : V) := freq (onWord (w v) (good v)) (a v)
  have hsize : (pairs.image low).card ≤ nlo := calc
    _ ≤ ((localSet w a).image localFreq).card := by
      apply card_le_card
      intro b hb
      obtain ⟨i, -, rfl⟩ := mem_image.mp hb
      have hm : localWord (w i.1) (a i.1) i.2 ∈ localSet w a :=
        mem_image_of_mem (fun r : V × Z ↦ localWord (w r.1) (a r.1) r.2) (mem_univ i)
      exact mem_image.mpr ⟨_, hm, localFreq_eq ..⟩
    _ ≤ _ := card_image_le.trans hlo
  have hhigh (v : V) : ∀ x, high v x ≤ 2 :=
    freq_on_le (a v) (fun x ↦ good v (z x)) (hmult v)
  have hlow : ∀ b ∈ pairs.image low, mass ≤ total b ∧ ∀ x, b x ≤ 2 := by
    intro b hb
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hb
    obtain ⟨hg, hmass⟩ := (mem_filter.mp hi).2
    refine ⟨by simpa only [low, total_freq] using hmass, fun x ↦ ?_⟩
    have hsub : fiber (w i.1) i.2 ⊆ onWord (w i.1) (good i.1) := by
      intro j hj
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2.symm ▸ hg⟩
    exact (freq_mono hsub _ _).trans (hhigh i.1 x)
  obtain ⟨t, tlow, thigh⟩ := tab α (pairs.image low) (univ.image high) off hsize
    (card_image_le.trans (by simpa only [card_univ] using hhi)) hlow (by
      intro b hb
      obtain ⟨v, -, rfl⟩ := mem_image.mp hb
      refine ⟨?_, hhigh v⟩
      simpa only [high, total_freq, card_univ, Fintype.card_fin] using
        card_le_card (subset_univ (onWord (w v) (good v))))
  refine ⟨t, ?_, ?_⟩
  · intro v q hg hm c
    have hi : (v, q) ∈ pairs := mem_filter.mpr ⟨mem_univ _, hg, hm⟩
    simpa only [low, total_freq, hits_freq] using tlow _ (mem_image_of_mem low hi) c
  · intro v
    simpa only [high, hits_freq] using thigh _ (mem_image_of_mem high (mem_univ v))

end VDW.SplitProof
