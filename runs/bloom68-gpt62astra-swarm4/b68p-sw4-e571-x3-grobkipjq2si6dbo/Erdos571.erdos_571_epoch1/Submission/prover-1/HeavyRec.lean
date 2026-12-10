import Submission.HeavyAdmiss

/-!
# Construction of the light path families

At each length discard paths containing an already exceptional proper contiguous window,
and the heavy endpoint fibers among the remaining (admissible) paths.
-/

namespace Erdos571.Heavy
open Finset

variable {V : Type*}

open scoped Classical in
/-- Simple walks not selected at this length. -/
noncomputable def exceptional [Fintype V] (G : SimpleGraph V) {j : ℕ} (A : Finset (Seq V j)) :
    Finset (Seq V j) := univ.filter fun p ↦ Follows G p ∧ Function.Injective p ∧ p ∉ A

@[simp] theorem mem_exceptional [Fintype V] {G : SimpleGraph V} {j : ℕ}
    {A : Finset (Seq V j)} {p : Seq V j} :
    p ∈ exceptional G A ↔ Follows G p ∧ Function.Injective p ∧ p ∉ A := by
  classical
  simp [exceptional]

open scoped Classical in
/-- Number of walks with the window in a *set* of possible patterns. -/
theorem count_extensions_to [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : ℕ) (hD : ∀ v, G.degree v ≤ D) {l : ℕ} (o m : ℕ) (h : o+m ≤ l)
    (Q : Finset (Seq V m)) :
    (univ.filter fun p : Seq V l ↦ Follows G p ∧ segment p o m h ∈ Q).card ≤ D^(l-m) * Q.card := by
  classical
  apply card_le_mul_card_image_of_maps_to (f := fun p ↦ segment p o m h)
    (fun _ hp ↦ (mem_filter.mp hp).2.2) _
  intro q _
  apply le_trans _ (count_extensions G D hD o m h q)
  apply card_le_card
  intro p hp
  obtain ⟨hp,he⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2.1, he⟩

/-- Charge a non-admissible simple path to any of its exceptional proper windows.
The `(l+1)^2` loss is the total number of candidate offset/length pairs. -/
theorem count_nonadmiss [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : ℕ) (hD : ∀ v, G.degree v ≤ D) (g : (j : ℕ) → Finset (Seq V j)) (l K : ℕ)
    (hprev : ∀ m, 0 < m → m < l → K * (exceptional G (g m)).card ≤ Fintype.card V * D^m) :
    K * (exceptional G (admissiblePaths g G l)).card ≤ (l+1)^2 * (Fintype.card V * D^l) := by
  classical
  let T := range (l+1) ×ˢ range (l+1)
  let W (w : ℕ × ℕ) : Finset (Seq V l) :=
    if h : 0 < w.2 ∧ w.2 < l ∧ w.1+w.2 ≤ l then
      univ.filter fun p ↦ Follows G p ∧ segment p w.1 w.2 h.2.2 ∈ exceptional G (g w.2)
    else ∅
  have hc : ∀ p ∈ exceptional G (admissiblePaths g G l), ∃ t ∈ T, p ∈ W t := by
    intro p hp
    obtain ⟨hF,hI,hn⟩ := mem_exceptional.mp hp
    have hnw : ¬ ∀ o m (_ : 0 < m) (_ : m < l) (h : o+m ≤ l), segment p o m h ∈ g m :=
      fun h ↦ hn (mem_admissiblePaths.mpr ⟨hF,hI,h⟩)
    push Not at hnw
    obtain ⟨o,m,hm,hl,h,hbad⟩ := hnw
    refine ⟨(o,m),mem_product.mpr ⟨mem_range.mpr (by dsimp; omega), mem_range.mpr (by dsimp; omega)⟩,?_⟩
    have hw : 0 < m ∧ m < l ∧ o+m ≤ l := ⟨hm,hl,h⟩
    simp only [W, dif_pos hw, mem_filter, mem_univ, true_and]
    exact ⟨hF,mem_exceptional.mpr ⟨follows_segment hF o m h,injective_segment hI o m h,hbad⟩⟩
  have hb : ∀ w ∈ T, K * (W w).card ≤ Fintype.card V * D^l := by
    intro w _
    by_cases h : 0 < w.2 ∧ w.2 < l ∧ w.1+w.2 ≤ l
    · have hx := count_extensions_to G D hD w.1 w.2 h.2.2 (exceptional G (g w.2))
      calc
        _ ≤ K * (D^(l-w.2) * (exceptional G (g w.2)).card) := by
          simpa only [W,dif_pos h] using Nat.mul_le_mul_left K hx
        _ = D^(l-w.2) * (K * (exceptional G (g w.2)).card) := by ac_rfl
        _ ≤ D^(l-w.2) * (Fintype.card V * D^w.2) :=
          Nat.mul_le_mul_left _ (hprev _ h.1 h.2.1)
        _ = Fintype.card V * (D^(l-w.2) * D^w.2) := by ac_rfl
        _ = _ := by rw [← pow_add, Nat.sub_add_cancel h.2.1.le]
    · simp only [W,dif_neg h,card_empty,mul_zero,zero_le]
  simpa only [T,card_product,card_range,pow_two] using scaled_cover_bound _ T W hc hb

open scoped Classical in
private theorem keep_caps {j : ℕ} (A : Finset (Seq V j)) (B : ℕ) (a b : V) :
    (endFiber (A \ heavyPart A B) a b).card ≤ B := by
  classical
  by_cases hs : (endFiber A a b).card ≤ B
  · apply le_trans _ hs
    apply card_le_card
    intro p hp
    obtain ⟨hp,h₀,h₁⟩ := mem_endFiber.mp hp
    exact mem_endFiber.mpr ⟨(mem_sdiff.mp hp).1,h₀,h₁⟩
  · have he : endFiber (A \ heavyPart A B) a b = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨hp,h₀,h₁⟩ := mem_endFiber.mp hp
      obtain ⟨hp,hn⟩ := mem_sdiff.mp hp
      exact hn (mem_heavyPart.mpr ⟨hp, by rw [h₀,h₁]; exact lt_of_not_ge hs⟩)
    simp only [he,card_empty,zero_le]

open scoped Classical in
private theorem exceptional_keep [Fintype V] (G : SimpleGraph V) {j : ℕ}
    (A : Finset (Seq V j)) (B : ℕ) :
    (exceptional G (A \ heavyPart A B)).card ≤ (exceptional G A).card + (heavyPart A B).card := by
  classical
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro p hp
  obtain ⟨hF,hI,hn⟩ := mem_exceptional.mp hp
  by_cases h : p ∈ A
  · apply mem_union.mpr ∘ Or.inr
    by_contra hp'
    exact hn (mem_sdiff.mpr ⟨h,hp'⟩)
  · exact mem_union.mpr (Or.inl (mem_exceptional.mpr ⟨hF,hI,h⟩))

private theorem extend_light [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : ℕ) (hD : ∀ v, G.degree v ≤ D) (l B₀ B₁ K : ℕ) (g : (j : ℕ) → Finset (Seq V j))
    (hcaps : PriorCaps g l B₀)
    (hprev : ∀ m, 0 < m → m < l →
      (K * ((l+1)^2+1)) * (exceptional G (g m)).card ≤ Fintype.card V * D^m)
    (hnew : (K * ((l+1)^2+1)) * (heavyPart (admissiblePaths g G l) B₁).card ≤
      Fintype.card V * D^l) : LightFamilies G l D (max B₀ B₁) K := by
  classical
  let M := (l+1)^2
  let A := admissiblePaths g G l
  let L := A \ heavyPart A B₁
  refine ⟨Function.update g l L,?_,?_⟩
  · intro j hj hjl a b
    change (endFiber (Function.update g l L j) a b).card ≤ max B₀ B₁
    by_cases h : j = l
    · subst j
      rw [Function.update_self]
      exact (keep_caps A B₁ a b).trans (le_max_right ..)
    · rw [Function.update_of_ne h]
      exact (hcaps j hj (lt_of_le_of_ne hjl h) _ _).trans (le_max_left ..)
  · intro j hj hjl
    change K * (exceptional G (Function.update g l L j)).card ≤ Fintype.card V * D^j
    by_cases h : j = l
    · subst j
      rw [Function.update_self]
      have hold := count_nonadmiss G D hD g l (K * (M+1)) hprev
      apply Nat.le_of_mul_le_mul_left (c := M+1) _ (Nat.succ_pos _)
      calc
        (M+1) * (K * (exceptional G L).card) = (K * (M+1)) * (exceptional G L).card := by ac_rfl
        _ ≤ (K * (M+1)) * ((exceptional G A).card + (heavyPart A B₁).card) :=
          Nat.mul_le_mul_left _ (exceptional_keep G A B₁)
        _ = _ := Nat.mul_add ..
        _ ≤ M * (Fintype.card V * D^l) + (Fintype.card V * D^l) := Nat.add_le_add hold hnew
        _ = (M+1) * (Fintype.card V * D^l) := by rw [Nat.add_mul,one_mul]
    · rw [Function.update_of_ne h]
      have hK : K ≤ K * (M+1) := by rw [Nat.mul_add, Nat.mul_one]; omega
      exact (Nat.mul_le_mul_right _ hK).trans (hprev j hj (lt_of_le_of_ne hjl h))

/-- At length one a sequence is determined by its endpoints. -/
private theorem base_light [Fintype V] (G : SimpleGraph V) (l D K : ℕ) (hl : l ≤ 1) :
    LightFamilies G l D 1 K := by
  classical
  refine ⟨fun _ ↦ univ,?_,?_⟩
  · intro j hj hjl a b
    have hj' : j = 1 := by omega
    subst j
    apply card_le_one.mpr
    intro p hp q hq
    funext i
    fin_cases i
    · exact (mem_filter.mp hp).2.1.trans (mem_filter.mp hq).2.1.symm
    · exact (mem_filter.mp hp).2.2.trans (mem_filter.mp hq).2.2.symm
  · intro j _ _
    simp

/-- A uniform high-fiber bound at each length supplies simultaneous light families.

In the induction the earlier error budget is requested with coefficient `K * ((l+1)^2+1)`:
there are at most `(l+1)^2` kinds of earlier windows and one new heavy part. -/
theorem heavy_main_of_admissBound (k s K : ℕ)
    (step : ∀ l, 2 ≤ l → l ≤ k → ∀ B₀ K', AdmissBound k s l B₀ K') :
    ∃ B D₀ : ℕ, ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (D : ℕ), D₀ ≤ D → (∀ v, G.degree v ≤ D) → ¬ Nonempty (DoubleHub G k s) →
      LightFamilies G k D B K := by
  suffices aux : ∀ l, l ≤ k → ∀ R : ℕ, ∃ B D₀ : ℕ,
      ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ),
        D₀ ≤ D → (∀ v, G.degree v ≤ D) → ¬ Nonempty (DoubleHub G k s) → LightFamilies G l D B R by
    exact aux k le_rfl K
  intro l
  induction l with
  | zero =>
    intro _ R
    refine ⟨1,0,?_⟩
    intro V _ G _ D _ _ _
    exact base_light G 0 D R (by decide)
  | succ t ih =>
    intro htk R
    by_cases ht : t = 0
    · subst t
      refine ⟨1,0,?_⟩
      intro V _ G _ D _ _ _
      exact base_light G 1 D R le_rfl
    let R' := R * (((t+1)+1)^2+1)
    obtain ⟨B₀,d₀,h₀⟩ := ih (by omega) R'
    obtain ⟨B₁,d₁,h₁⟩ := step (t+1) (by omega) htk B₀ R'
    refine ⟨max B₀ B₁, max d₀ d₁, ?_⟩
    intro V _ G _ D hd hD hf
    obtain ⟨g,hc,hb⟩ := h₀ G D ((le_max_left ..).trans hd) hD hf
    have caps : PriorCaps g (t+1) B₀ := fun m hm hmt a b ↦ hc hm (by omega) a b
    exact extend_light G D hD (t+1) B₀ B₁ R g caps (fun m hm hmt ↦ hb hm (by omega))
      (h₁ G D ((le_max_right ..).trans hd) hD g caps hf)

/-- Final reduction: it suffices to count rich admissible paths at one length at a time. -/
theorem heavy_main_of_level (k s K : ℕ)
    (step : ∀ l, 2 ≤ l → l ≤ k → ∀ B₀ K', SingleLevel k s l B₀ K') :
    ∃ B D₀ : ℕ, ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (D : ℕ), D₀ ≤ D → (∀ v, G.degree v ≤ D) → ¬ Nonempty (DoubleHub G k s) →
      LightFamilies G k D B K :=
  heavy_main_of_admissBound k s K fun l hl hlk B₀ K' ↦ admissBound_of_level hl (step l hl hlk B₀ K')

end Erdos571.Heavy
