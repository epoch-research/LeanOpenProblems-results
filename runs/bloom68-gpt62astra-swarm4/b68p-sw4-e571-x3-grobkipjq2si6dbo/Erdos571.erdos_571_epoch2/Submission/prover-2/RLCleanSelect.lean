import FormalConjecturesUtil

/-! # Finite clean-link occurrence selection for the short-pole transfer

Position coloring and bounded-fiber wire packing, on finite families of position arrays.
The API is independent of a particular representation of a path.
-/

namespace Erdos571.RLClean
open Finset

noncomputable def sel {I : Type*} (s : Finset I) (p : I → Prop) : Finset I :=
  open Classical in s.filter p

@[simp] theorem mem_sel {I : Type*} {i : I} {s : Finset I} {p : I → Prop} :
    i ∈ sel s p ↔ i ∈ s ∧ p i := by classical exact mem_filter

lemma sel_subset {I : Type*} (s : Finset I) (p : I → Prop) : sel s p ⊆ s :=
  fun _ h => (mem_sel.mp h).1

/-- Fix a common pair (or other label), losing at most the cardinality of its type. -/
theorem fix_label {I J : Type*} [Fintype J] [Nonempty J] (s : Finset I) (f : I → J) :
    ∃ j, #s ≤ Fintype.card J * #(sel s fun i => f i = j) := by
  classical
  obtain ⟨j, _, hj⟩ := (univ : Finset J).exists_max_image
    (fun j => #(sel s fun i => f i = j)) univ_nonempty
  refine ⟨j, ?_⟩
  calc
    #s = ∑ z : J, #(sel s fun i => f i = z) :=
      card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
    _ ≤ ∑ _ : J, #(sel s fun i => f i = j) := sum_le_sum hj
    _ = _ := by simp

/-- The number of all colorings is at most `card(P)^card(P)` times the number
that give the prescribed distinct position colors on one embedded array. -/
private theorem single_color_cap {P V : Type*} [Fintype P] [Fintype V] [DecidableEq V] (v : P ↪ V) :
    Fintype.card (V → P) ≤ Fintype.card P ^ Fintype.card P *
      #(sel (univ : Finset (V → P)) (fun c => ∀ j, c (v j) = j)) := by
  classical
  let tidy (c : V → P) (x : V) := if h : ∃ j, v j = x then h.choose else c x
  have htidy (c : V → P) (j : P) : tidy c (v j) = j := by
    dsimp [tidy]
    rw [dif_pos (show ∃ i, v i = v j from ⟨j,rfl⟩)]
    apply v.injective
    exact (show ∃ i, v i = v j from ⟨j,rfl⟩).choose_spec
  let good := sel (univ : Finset (V → P)) (fun c => ∀ j, c (v j) = j)
  let enc (c : V → P) : (P → P) × ↥good :=
    ⟨c ∘ v, ⟨tidy c, mem_sel.mpr ⟨mem_univ _, htidy c⟩⟩⟩
  have he : Function.Injective enc := by
    intro c c' h
    funext x
    by_cases hx : ∃ j, v j = x
    · obtain ⟨j, rfl⟩ := hx
      exact congrFun (congrArg Prod.fst h) j
    · have h' := congrFun (congrArg (fun a : (P → P) × ↥good => a.2.val) h) x
      change tidy c x = tidy c' x at h'
      simpa [tidy, hx] using h'
  have hb := Fintype.card_le_of_injective enc he
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_coe] at hb ⊢
  exact hb

/-- A constant density of simultaneously position-colored paths, with no probability imports. -/
theorem fix_position_colors {I V P : Type*} [Fintype V] [Fintype P] [Nonempty P]
    (s : Finset I) (v : I → P → V) (hv : ∀ i ∈ s, Function.Injective (v i)) : ∃ c : V → P,
    #s ≤ Fintype.card P ^ Fintype.card P * #(sel s fun a => ∀ j, c (v a j) = j) := by
  classical
  let r (i : I) (c : V → P) := ∀ j, c (v i j) = j
  let w := Fintype.card P ^ Fintype.card P
  let t := (univ : Finset (V → P))
  obtain ⟨χ, _, hχ⟩ := t.exists_max_image (fun c => #(bipartiteBelow r s c)) univ_nonempty
  refine ⟨χ, ?_⟩
  have hχset : (sel s fun a => ∀ j, χ (v a j) = j) = bipartiteBelow r s χ := by
    ext z; simp [bipartiteBelow,r]
  rw [hχset]
  change #s ≤ w * #(bipartiteBelow r s χ)
  apply Nat.le_of_mul_le_mul_left (c := #t) _ (card_pos.mpr univ_nonempty)
  calc
    #t * #s = ∑ _a ∈ s, #t := by simp [Nat.mul_comm]
    _ ≤ ∑ a ∈ s, w * #(bipartiteAbove r t a) := sum_le_sum (fun a ha => (by
      have heq : bipartiteAbove r t a = sel t (fun c => ∀ j, c (v a j) = j) := by
        ext z; simp [r]
      rw [heq]
      exact single_color_cap (⟨v a,hv a ha⟩ : P ↪ V)))
    _ = w * ∑ c ∈ t, #(bipartiteBelow r s c) := by
      rw [← mul_sum, sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow]
    _ ≤ w * (∑ _c ∈ t, #(bipartiteBelow r s χ)) := Nat.mul_le_mul_left _ (sum_le_sum hχ)
    _ = _ := by simp [Nat.mul_left_comm]

lemma sel_mono {I : Type*} {s t : Finset I} (h : s ⊆ t) (p : I → Prop) : sel s p ⊆ sel t p :=
  fun _ hi => mem_sel.mpr ⟨h (mem_sel.mp hi).1, (mem_sel.mp hi).2⟩

/-- Keep one per value of a bounded-fiber label. -/
theorem thin_one {I V : Type*} (s : Finset I) (f : I → V) (C : ℕ)
    (hf : ∀ v, #(sel s fun i => f i = v) ≤ C) :
    ∃ t ⊆ s, Set.InjOn f (t : Set I) ∧ #s ≤ C * #t := by
  classical
  have hmaps : (s : Set I).SurjOn f ((s.image f : Finset V) : Set V) := by
    intro y hy
    simpa only [Finset.coe_image] using hy
  obtain ⟨t,ht,hft,himg⟩ := exists_subset_injOn_image_eq_of_surjOn _ _ hmaps
  refine ⟨t,ht,hft,?_⟩
  calc
    #s ≤ C * #(s.image f) := card_le_mul_card_image _ _ (fun y _ => hf y)
    _ = C * #t := by rw [←himg,card_image_of_injOn hft]

/-- Thin successively at the given positions; only boundedly many are ever used. -/
theorem thin_positions {I V J : Type*} (s : Finset I) (pos : Finset J) (f : J → I → V) (C : ℕ)
    (hf : ∀ j ∈ pos, ∀ v, #(sel s fun i => f j i = v) ≤ C) :
    ∃ t ⊆ s, (∀ j ∈ pos, Set.InjOn (f j) (t : Set I)) ∧ #s ≤ C^(#pos) * #t := by
  classical
  induction pos using Finset.induction_on with
  | empty => exact ⟨s,Subset.rfl,by simp,by simp⟩
  | @insert j q hj ih =>
    obtain ⟨u,hus,hu,huCard⟩ := ih (fun i hi => hf i (mem_insert_of_mem hi))
    obtain ⟨t,htu,ht,htCard⟩ := thin_one u (f j) C (fun v =>
      (card_le_card (sel_mono hus _)).trans (hf j (mem_insert_self ..) v))
    refine ⟨t,htu.trans hus,?_,?_⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · exact ht
      · exact (hu i hi).mono htu
    · rw [card_insert_of_notMem hj, pow_succ, mul_assoc]
      exact huCard.trans (Nat.mul_le_mul_left _ htCard)

/-- Full clean-link selection: at common poles, distinct branch pairs, and globally
unused wires. Positions mark *all* distinct roles via `color`; in particular a wire
can never equal any branch/pole of another selected occurrence.  The fiber bounds
are needed only with both poles fixed. -/
theorem select_occurrences {I V P : Type*} [Fintype V] [Nonempty V] [Fintype P] [Nonempty P]
    (s : Finset I) (v : I → P → V) (hv : ∀ i ∈ s, Function.Injective (v i))
    (ends pair : I → V × V) (wires : Finset P) (B C : ℕ)
    (hpair : ∀ pq ab, #(sel (sel s fun i => ends i = pq) fun i => pair i = ab) ≤ B)
    (hwire : ∀ pq j, j ∈ wires → ∀ z,
      #(sel (sel s fun i => ends i = pq) fun i => v i j = z) ≤ C) :
    ∃ (pq : V × V) (color : V → P) (t : Finset I), t ⊆ s ∧
      (∀ i ∈ t, ends i = pq ∧ ∀ j, color (v i j) = j) ∧ Set.InjOn pair (t : Set I) ∧
      (∀ i ∈ t, ∀ k ∈ t, ∀ j ∈ wires, ∀ l ∈ wires,
        v i j = v k l → i = k ∧ j = l) ∧
      #s ≤ Fintype.card V^2 * Fintype.card P^(Fintype.card P) * B * C^(#wires) * #t := by
  classical
  obtain ⟨pq,hpq⟩ := fix_label s ends
  let s₁ := sel s fun i => ends i = pq
  have h₁ : s₁ ⊆ s := sel_subset ..
  obtain ⟨col,hcol⟩ := fix_position_colors s₁ v fun i hi => hv i (h₁ hi)
  let s₂ := sel s₁ fun i => ∀ j, col (v i j) = j
  have h₂ : s₂ ⊆ s₁ := sel_subset ..
  obtain ⟨s₃,h₃,hinj,h₃card⟩ := thin_one s₂ pair B (fun ab =>
    (card_le_card (sel_mono h₂ _)).trans (hpair pq ab))
  obtain ⟨t,ht,hpos,htcard⟩ := thin_positions s₃ wires (fun j i => v i j) C (fun j hj z =>
    (card_le_card (sel_mono (h₃.trans h₂) _)).trans (hwire pq j hj z))
  have h₄ : t ⊆ s₂ := ht.trans h₃
  have hs (i) (hi : i ∈ t) := (mem_sel.mp (show i ∈ s₂ from h₄ hi)).2
  refine ⟨pq,col,t,(h₄.trans h₂).trans h₁,?_,hinj.mono ht,?_,?_⟩
  · intro i hi
    exact ⟨(mem_sel.mp (show i ∈ s₁ from h₂ (h₄ hi))).2, hs i hi⟩
  · intro i hi k hk j hj l _ h
    have e : j = l := (hs i hi j).symm.trans ((congrArg col h).trans (hs k hk l))
    subst l
    exact ⟨hpos j hj hi hk h,rfl⟩
  · rw [Fintype.card_prod] at hpq
    rw [pow_two, mul_assoc, mul_assoc, mul_assoc]
    exact hpq.trans (Nat.mul_le_mul_left _ (hcol.trans
      (Nat.mul_le_mul_left _ (h₃card.trans (Nat.mul_le_mul_left _ htcard)))))

end Erdos571.RLClean
