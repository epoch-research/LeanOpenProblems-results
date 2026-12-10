import Submission.ReservoirDef

/-! # Allocating spokes to endpoint incidences -/

namespace Erdos184

open Finset SimpleGraph

variable {V K : Type*}

open scoped Classical in
/-- Allocate targets on `s` without repeating any ordered source–target pair.
After excluding targets already used at the new source, there are more than
`card I / L` choices, so by pigeonhole one has load strictly below `L`. -/
private theorem assign_spoke_targets {I : Type*} [Fintype I] (src : I → V)
    (choices : V → Finset V) (Eload L : ℕ) (hL : 1 ≤ L)
    (hsrc : ∀ v, (univ.filter fun i ↦ src i = v).card ≤ Eload)
    (hchoices : ∀ v, Eload + Fintype.card I / L < (choices v).card) (s : Finset I) :
    ∃ f : I → V, (∀ i ∈ s, f i ∈ choices (src i)) ∧
      (∀ v, (s.filter fun i ↦ f i = v).card ≤ L) ∧
      Set.InjOn (fun i ↦ (src i, f i)) (s : Set I) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨src, by simp, by simp, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨f, hf, hload, hinj⟩ := ih
    let used := (s.filter fun i ↦ src i = src a).image f
    have hused : used.card ≤ Eload := calc
      used.card ≤ (s.filter fun i ↦ src i = src a).card := card_image_le
      _ ≤ (univ.filter fun i ↦ src i = src a).card :=
        card_le_card (filter_subset_filter _ (subset_univ s))
      _ ≤ Eload := hsrc (src a)
    let fresh := choices (src a) \ used
    have hfresh : Fintype.card I / L < fresh.card := by
      have h := le_card_sdiff used (choices (src a))
      have hc := hchoices (src a)
      dsimp only [fresh]
      omega
    obtain ⟨w, hw, hspace⟩ := exists_card_fiber_lt_of_card_lt_mul (f := f)
      (s.card_le_univ.trans_lt ((Nat.div_lt_iff_lt_mul hL).mp hfresh))
    obtain ⟨hwchoice, hwnot⟩ := mem_sdiff.mp hw
    let g (i : I) := if i = a then w else f i
    have ga : g a = w := if_pos rfl
    have gold (i : I) (hi : i ∈ s) : g i = f i :=
      if_neg (fun h : i = a ↦ ha (h ▸ hi))
    refine ⟨g, ?_, ?_, ?_⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl | hs
      · exact ga ▸ hwchoice
      · exact (gold i hs) ▸ hf i hs
    · intro v
      have hfilter : (s.filter fun i ↦ g i = v) = s.filter fun i ↦ f i = v :=
        filter_congr fun i hi ↦ by rw [gold i hi]
      rw [filter_insert, hfilter, ga]
      by_cases hv : w = v
      · subst v
        rw [if_pos rfl, card_insert_of_notMem (fun h ↦ ha (mem_filter.mp h).1)]
        exact hspace
      · simpa only [if_neg hv] using hload v
    · rw [Finset.coe_insert, Set.injOn_insert (show a ∉ (s : Set I) from ha)]
      refine ⟨hinj.congr (fun i hi ↦ Prod.ext rfl (gold i hi).symm), ?_⟩
      rintro ⟨i, hi, heq⟩
      have h₁ : src i = src a := congrArg Prod.fst heq
      have h₂ : g i = g a := congrArg Prod.snd heq
      exact hwnot (mem_image.mpr ⟨i, mem_filter.mpr ⟨hi, h₁⟩,
        (gold i hi).symm.trans (h₂.trans ga)⟩)

open scoped Classical in
/-- Splitting endpoint incidences by their Boolean coordinate recovers `EndLoad`. -/
private theorem card_endPort {G : SimpleGraph V} {col : V → Cell} {n : ℕ}
    (F : MonoFamily G col n) (v : V) :
    (univ.filter fun z ↦ EndPort F z = v).card = EndLoad G F.p v := by
  classical
  rw [card_filter, Fintype.sum_prod_type_right, Fintype.sum_bool]
  simp only [EndPort, Bool.false_eq_true, ↓reduceIte, EndLoad, card_filter]
  exact Nat.add_comm ..

/-- Two spoke steps advance the index in `Fin 3`, so a spoke cannot run both ways. -/
private theorem spokeCell_twice_ne : ∀ c : Cell, spokeCell (spokeCell c) ≠ c := by decide

open scoped Classical in
/-- Assign each endpoint incidence a neighbor in its own cluster and prescribed
spoke cell. No vertex receives more than `L` incidences, and all the resulting
unordered spoke edges are distinct. -/
theorem allocate_spokes [Fintype V] [Fintype K] (G : SimpleGraph V) (cl : V → K)
    (col : V → Cell) {n : ℕ} (F : MonoFamily G col n) (Eload L : ℕ) (hL : 1 ≤ L)
    (hend : ∀ v, EndLoad G F.p v ≤ Eload)
    (hneighbors : ∀ v, Eload + (2 * n) / L <
      (univ.filter fun w ↦ G.Adj v w ∧ cl w = cl v ∧ col w = spokeCell (col v)).card) :
    ∃ proxy : Fin n × Bool → V,
      (∀ z, G.Adj (EndPort F z) (proxy z)) ∧
      (∀ z, cl (proxy z) = cl (EndPort F z)) ∧
      (∀ z, col (proxy z) = spokeCell (col (EndPort F z))) ∧
      (∀ v, (univ.filter fun z ↦ proxy z = v).card ≤ L) ∧
      Function.Injective (fun z ↦ s(EndPort F z, proxy z)) := by
  classical
  let choices (v : V) := univ.filter fun w ↦ G.Adj v w ∧ cl w = cl v ∧ col w = spokeCell (col v)
  have hcard : Fintype.card (Fin n × Bool) = 2 * n := by simp [Nat.mul_comm]
  obtain ⟨f, hf, hload, hinj⟩ := assign_spoke_targets (EndPort F) choices Eload L hL
    (fun v ↦ (card_endPort F v).le.trans (hend v))
    (fun v ↦ by simpa only [hcard, choices] using hneighbors v) univ
  have good (z : Fin n × Bool) : G.Adj (EndPort F z) (f z) ∧
      cl (f z) = cl (EndPort F z) ∧ col (f z) = spokeCell (col (EndPort F z)) :=
    (mem_filter.mp (hf z (mem_univ _))).2
  have hcol z := (good z).2.2
  refine ⟨f, fun z ↦ (good z).1, fun z ↦ (good z).2.1, hcol, hload, ?_⟩
  intro a b he
  rcases Sym2.eq_iff.mp he with ⟨hsrc, htarget⟩ | ⟨h₁, h₂⟩
  · exact hinj (mem_univ _) (mem_univ _) (Prod.ext hsrc htarget)
  · exfalso
    apply spokeCell_twice_ne (col (EndPort F a))
    rw [← hcol a, h₂, ← hcol b, ← h₁]

end Erdos184
