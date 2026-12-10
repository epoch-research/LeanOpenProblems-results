import Submission.E713.WordHoles
import Submission.E713.WordRecords

/-! # Internal state, color and witness collisions on a single cycle -/
namespace E713.Word
open Finset SimpleGraph Round Shadow
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V} {D : Steiner V}

/-- On a valid cycle, matching two different slots costs one fresh state.
For labels at two different gates, expose an endpoint of the second gate
which is not used by the first (also for adjacent gates). -/
lemma internal_pair (hs : Cert G D) {d : ℕ} (hd : ∀ a, G.degree a ≤ d)
    {u v : Slot} (hne : u ≠ v) : prob (fun x ↦ Valid D x ∧ label G D x u = label G D x v) ≤
    (1+(d:ℝ)) / size V := by
  let C : ℝ := 1+d
  have zero (p : States V → Prop) (h : ∀ x, ¬p x) : prob p ≤ C/size V := by
    rw [prob_congr (Q := fun _ ↦ False) (fun x ↦ iff_false_intro (h x)),prob_false]; dsimp [C]; positivity
  have one : (1:ℝ) ≤ C := by dsimp [C]; linarith
  have state_entry (i j : Fin 4) (k : LocalSlot) :
      prob (fun x ↦ Valid D x ∧ x i = label G D x (.inr (j,k))) ≤ C/size V := by
    by_cases hi : i = j ∨ i = j+1
    · apply zero; rintro x ⟨hc,he⟩; obtain ⟨hl,hr⟩ := entry_away G D hs (hc j) k
      rcases hi with rfl|rfl; exact hl he.symm; exact hr he.symm
    · apply fresh_coord i _ (fun x ↦ {label G D x (.inr (j,k))})
      · intro; simpa using one
      · intro x y h; simp only [label]; rw [h j (by tauto),h (j+1) (by tauto)]
      · intro x h; simpa using h.2
  rcases u with i|⟨i,k⟩ <;> rcases v with j|⟨j,l⟩
  · apply fresh_coord i _ (fun x ↦ {x j})
    · intro; simpa using one
    · intro x y h; rw [h j (by rintro rfl; exact hne rfl)]
    · intro x h; simpa [label] using h.2
  · exact state_entry i j l
  · exact (prob_mono fun x (h : Valid D x ∧ _) ↦ ⟨h.1,h.2.symm⟩).trans (state_entry j i k)
  · by_cases he : i = j
    · subst j; apply zero; rintro x ⟨hc,eq⟩; have := entry_inj G D hs (hc i) eq; exact hne (by rw [this])
    have fresh : ∀ i j : Fin 4, i ≠ j → ∃ a b, ((a=j ∧ b=j+1) ∨ (a=j+1 ∧ b=j)) ∧ a ≠ i ∧ a ≠ i+1 ∧ a ≠ b := by decide
    obtain ⟨a,b,hab,hi,hi',hb⟩ := fresh i j he
    apply fresh_coord a _ (fun x ↦ envelope G D (x b) (label G D x (.inr (i,k))))
    · intro x
      have cap := card_insert_le (D.row (x b) (label G D x (.inr (i,k)))) (G.neighborFinset (label G D x (.inr (i,k))))
      rw [G.card_neighborFinset_eq_degree] at cap
      change ((envelope G D _ _).card : ℝ) ≤ 1+d
      exact_mod_cast (cap.trans (by have := hd (label G D x (.inr (i,k))); omega))
    · intro x y h; simp only [label]; rw [h b hb.symm,h i hi.symm,h (i+1) hi'.symm]
    · rintro x ⟨hc,eq⟩; rw [eq]; have hh := entry_hit G D hs (hc j) l
      rcases hab with ⟨rfl,rfl⟩|⟨rfl,rfl⟩; exact hh.1; exact hh.2

lemma dirty_bound (hs : Cert G D) {d : ℕ} (hd : ∀ a, G.degree a ≤ d) :
    prob (fun x ↦ ¬ Clean G D x) ≤ 4*((D.holes : ℝ)/size V^2) + 256*((1+(d:ℝ))/size V) := by
  let B (p : Slot × Slot) (x : States V) := Valid D x ∧ p.1 ≠ p.2 ∧ label G D x p.1 = label G D x p.2
  have hit (x : States V) (h : Valid D x ∧ ¬ Function.Injective (label G D x)) : ∃ p, B p x := by
    obtain ⟨hv,hn⟩ := h
    unfold Function.Injective at hn; push Not at hn
    obtain ⟨u,v,he,hne⟩ := hn; exact ⟨(u,v),hv,hne,he⟩
  have cap (p : Slot × Slot) : prob (B p) ≤ (1+(d:ℝ))/size V := by
    by_cases he : p.1 = p.2
    · simp [B, he, prob_false]; positivity
    · exact (prob_mono fun x (h : B p x) ↦ ⟨h.1,h.2.2⟩).trans (internal_pair hs hd he)
  have internal := prob_cover B hit cap
  have card : size (Slot × Slot) = 256 := by norm_num [size,Slot,LocalSlot]
  rw [card] at internal
  apply (prob_mono (Q := fun x ↦ ¬ Valid D x ∨ (Valid D x ∧ ¬ Function.Injective (label G D x)))
    (by intro x; unfold Clean; tauto)).trans
  exact (prob_or ..).trans (add_le_add (invalid_bound D) internal)

/-- Transport the count of clean state tuples, where every edge has the hole
marginal, to fixed-color words, where every state is a permutation of the start. -/
lemma path_bound (hs : Cert G D) {d : ℕ} (hd : ∀ a, G.degree a ≤ d) :
    prob (fun p ↦ ¬ Good G D p) ≤ 4*((D.holes : ℝ)/size V^2) + 256*((1+(d:ℝ))/size V) := by
  rw [← prob_equiv (encode D) (fun p ↦ ¬ Good G D p)]
  exact (prob_mono fun _ ↦ mt (good_encode G D)).trans (dirty_bound hs hd)

end
end E713.Word
