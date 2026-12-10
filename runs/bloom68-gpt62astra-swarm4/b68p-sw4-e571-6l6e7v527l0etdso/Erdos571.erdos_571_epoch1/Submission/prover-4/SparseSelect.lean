import Submission.SparseTypes

/-! Selecting a position-separated, conflict-free subfamily of a bounded fiber. -/

namespace Erdos571.Sparse

open Function Finset
open scoped Classical

/-- Save the colors on the word, then overwrite them by their positions. The saved
colors and the corrected palette together retain exactly the original information. -/
private noncomputable def paletteEquiv {I V : Type*} (p : I → V) (hp : Injective p) :
    (V → I) ≃ (I → I) × {c : V → I // LeftInverse c p} where
  toFun c := (c ∘ p, ⟨extend p id c, fun i => hp.extend_apply id c i⟩)
  invFun g := extend p g.1 g.2.val
  left_inv c := by
    funext x
    by_cases hx : ∃ i, p i = x
    · obtain ⟨i, rfl⟩ := hx
      exact hp.extend_apply (c ∘ p) _ i
    · simp only [extend_apply' _ _ _ hx]
  right_inv := by
    rintro ⟨g, c, hc⟩
    apply Prod.ext
    · exact extend_comp hp _ _
    · apply Subtype.ext
      funext x
      by_cases hx : ∃ i, p i = x
      · obtain ⟨i, rfl⟩ := hx
        exact (hp.extend_apply id _ i).trans (hc i).symm
      · simp only [extend_apply' _ _ _ hx]

/-- Double-count matching pairs `(word, palette)`. Some palette keeps at least
one word in every `card I ^ card I` words on average. -/
private theorem exists_palette {I V : Type*} [Fintype I] [Nonempty I] [Fintype V]
    (s : Finset (I → V)) (hs : ∀ p ∈ s, Injective p) :
    ∃ (c : V → I) (t : Finset (I → V)), t ⊆ s ∧ (∀ p ∈ t, LeftInverse c p) ∧
      #s ≤ Fintype.card I ^ Fintype.card I * #t := by
  let colors : Finset (V → I) := univ
  let k := Fintype.card I ^ Fintype.card I
  let hit (p : I → V) (c : V → I) := LeftInverse c p
  have per (p : I → V) (hp : p ∈ s) : #colors = k * #(colors.bipartiteAbove hit p) := by
    simpa only [colors, k, hit, bipartiteAbove, card_univ, Fintype.card_prod,
      Fintype.card_subtype, Fintype.card_fun] using Fintype.card_congr (paletteEquiv p (hs p hp))
  have totals : (∑ _c ∈ colors, #s) = ∑ c ∈ colors, k * #(s.bipartiteBelow hit c) := calc
    _ = ∑ _p ∈ s, #colors := by simp [Nat.mul_comm]
    _ = ∑ p ∈ s, k * #(colors.bipartiteAbove hit p) := sum_congr rfl per
    _ = _ := by rw [← Finset.mul_sum, ← Finset.mul_sum, sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow]
  obtain ⟨c, _, hc⟩ := exists_le_of_sum_le (show colors.Nonempty from univ_nonempty) totals.le
  exact ⟨c, s.bipartiteBelow hit c, filter_subset _ _, fun _ hp => (mem_filter.mp hp).2, hc⟩

/-- Greedily keep words on which every key is injective. Each choice deletes at
most one fiber of each key, hence at most `card I * M` words (including itself). -/
private theorem pack_keys {I α β : Type*} [Fintype I] [Nonempty I] [DecidableEq β]
    (key : I → α → β)
    (s : Finset α) {M : ℕ} (hm : ∀ i a, #(s.filter fun b => key i b = key i a) ≤ M) :
    ∃ t ⊆ s, (∀ i, Set.InjOn (key i) t) ∧ #s ≤ (Fintype.card I * M) * #t := by
  induction s using Finset.strongInductionOn with | _ s ih
  obtain rfl | ⟨a, ha⟩ := s.eq_empty_or_nonempty
  · exact ⟨∅, Subset.rfl, by simp, by simp⟩
  let block (i : I) := s.filter fun b => key i b = key i a
  let U := univ.biUnion block
  have toU {b : α} (hb : b ∈ s) (i : I) (h : key i b = key i a) : b ∈ U :=
    mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨hb, h⟩⟩
  have haU : a ∈ U := toU ha (Classical.arbitrary I) rfl
  have hUs : U ⊆ s := by
    intro b hb
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hb
    exact (mem_filter.mp hi).1
  have hU : #U ≤ Fintype.card I * M := by
    simpa only [card_univ] using card_biUnion_le_card_mul univ block M (fun i _ => hm i a)
  have hrest (i : I) (b : α) : #((s \ U).filter fun d => key i d = key i b) ≤ M :=
    (card_le_card (filter_subset_filter _ sdiff_subset)).trans (hm i b)
  obtain ⟨t, ht, hinj, hcard⟩ := ih (s \ U) (sdiff_ssubset hUs ⟨a, haU⟩) hrest
  have hat : a ∉ t := fun h => (mem_sdiff.mp (ht h)).2 haU
  refine ⟨insert a t, insert_subset ha (ht.trans sdiff_subset), ?_, ?_⟩
  · intro i
    rw [coe_insert, Set.injOn_insert hat]
    refine ⟨hinj i, ?_⟩
    rintro ⟨b, hb, h⟩
    obtain ⟨hbs, hbU⟩ := mem_sdiff.mp (ht hb)
    exact hbU (toU hbs i h)
  · rw [card_insert_of_notMem hat, Nat.mul_add, Nat.mul_one]
    exact card_le_card_sdiff_add_card.trans (Nat.add_le_add hcard hU)

/-- Extract a private family from simple words with bounded endpoint-pair fibers
and bounded single-position interior fibers. The loss is uniform in the graph. -/
theorem select_private (l M : ℕ) : ∃ C : ℕ, 0 < C ∧
    ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (A : Fiber G l),
      (∀ x y, #(A.paths.filter (fun p => p (ixA l) = x ∧ p (ixB l) = y)) ≤ M) →
      (∀ (i : Fin l) (z : V), #(A.paths.filter (fun p => p (ixI i) = z)) ≤ M) →
      ∃ P : Private G l, A.paths.card ≤ C * P.paths.card := by
  let K := (l + 4) ^ (l + 4)
  let D := (l + 1) * M
  refine ⟨max 1 (K * D), lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _), ?_⟩
  intro V _ G A hpairs hmiddle
  obtain ⟨c, s, hs, hcs, hc⟩ := exists_palette A.paths A.simple
  -- The extra key `none` records the pair of endpoints of the subdivided edge.
  let key : Option (Fin l) → Word V l → V × V
    | none, p => (p (ixA l), p (ixB l))
    | some i, p => (p (ixI i), p (ixI i))
  have hkey (i : Option (Fin l)) (p : Word V l) : #(s.filter fun q => key i q = key i p) ≤ M := by
    refine (card_le_card (filter_subset_filter _ hs)).trans ?_
    cases i with
    | none => simpa only [key, Prod.mk.injEq] using hpairs (p (ixA l)) (p (ixB l))
    | some i => simpa only [key, Prod.mk.injEq, and_self] using hmiddle i (p (ixI i))
  obtain ⟨t, ht, hinj, hcard⟩ := pack_keys (M := M) key s hkey
  have htA : t ⊆ A.paths := ht.trans hs
  have hhit {p : Word V l} (hp : p ∈ t) : LeftInverse c p := hcs p (ht hp)
  let P : Private G l := {
    u := A.u
    v := A.v
    paths := t
    simple := fun p hp => A.simple p (htA hp)
    steps := fun p hp => A.steps p (htA hp)
    src := fun p hp => A.src p (htA hp)
    dst := fun p hp => A.dst p (htA hp)
    role := fun p hp q hq i j h => (hhit hp i).symm.trans ((congrArg c h).trans (hhit hq j))
    middle := fun p hp q hq i h => hinj (some i) hp hq (Prod.ext h h)
    pairs := fun p hp q hq h₁ h₂ => hinj none hp hq (Prod.ext h₁ h₂)
  }
  refine ⟨P, ?_⟩
  have hcard' : #s ≤ D * #t := by simpa only [D, Fintype.card_option, Fintype.card_fin] using hcard
  calc
    #A.paths ≤ K * #s := by simpa only [K, Fintype.card_fin] using hc
    _ ≤ K * (D * #t) := Nat.mul_le_mul_left _ hcard'
    _ = K * D * #t := (Nat.mul_assoc _ _ _).symm
    _ ≤ max 1 (K * D) * P.paths.card := Nat.mul_le_mul_right _ (le_max_right _ _)

end Erdos571.Sparse
