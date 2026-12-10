import FormalConjecturesUtil

/-! # Conflict-avoiding Zarankiewicz: independent point and line labels

This file uses no asymptotic hypothesis.  The final statement selects the physical
labels of a graph with all degrees at most three on the line side. -/
namespace Erdos713.DRC

open Finset Fintype

variable {V : Type*} [Fintype V]

/-- An ordered list of roots in which no earlier root forbids a later one. -/
def Clean {k : ℕ} (conf : V → Finset V) (f : Fin k → V) : Prop :=
  ∀ i j, i < j → f j ∉ conf (f i)

private lemma clean_snoc {k : ℕ} {conf : V → Finset V} {f : Fin k → V} {v : V}
    (hc : Clean conf f) (hv : ∀ i, v ∉ conf (f i)) : Clean conf (Fin.snoc f v) := by
  intro i j
  refine Fin.lastCases ?_ (fun i => ?_) i
  · intro hij; exact absurd hij (not_lt_of_ge <| Fin.le_last j)
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · simpa using fun (_ : i.castSucc < Fin.last k) => hv i
    · simpa using hc i j

/-- Distinctness of a clean tuple follows if the exclusion sets contain their roots. -/
lemma Clean.injective {conf : V → Finset V} {k : ℕ} {f : Fin k → V}
    (hf : Clean conf f) (hs : ∀ x, x ∈ conf x) : Function.Injective f := by
  intro i j h; rcases lt_trichotomy i j with hij | hij | hij
  · exact False.elim (hf i j hij (h ▸ hs (f j)))
  · exact hij
  · exact False.elim (hf j i hij (h ▸ hs (f j)))

/-- A list of different candidate pools can be searched greedily while
avoiding a fixed forbidden set and the conflict sets of previously selected
labels. The minus-one slack is deliberately not optimized. -/
lemma clean_representatives {d D : ℕ} (C : Fin d → Finset V) (B : Finset V)
    (conf : V → Finset V) (hD : ∀ v, (conf v).card ≤ D)
    (hC : ∀ j, B.card + d*D < (C j).card) :
    ∃ g : Fin d → V, Clean conf g ∧ (∀ j, g j ∈ C j) ∧ ∀ j, g j ∉ B := by
  classical
  induction d with
  | zero => exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ d ih =>
    obtain ⟨a, ha, haC, haB⟩ := ih (fun j => C j.castSucc) (fun j => by
      have hc := hC j.castSucc; rw [Nat.succ_mul] at hc; omega)
    let B' := B ∪ univ.biUnion (fun i : Fin d => conf (a i))
    have hb' : B'.card ≤ B.card + d*D := by
      apply (Finset.card_union_le ..).trans
      exact Nat.add_le_add_left (by simpa using card_biUnion_le_card_mul univ (fun i : Fin d => conf (a i)) D (fun _ _ => hD _)) _
    have hc := hC (Fin.last d); rw [Nat.succ_mul] at hc
    have hn : ¬ C (Fin.last d) ⊆ B' := fun h => by have := card_le_card h; omega
    obtain ⟨v, hvc, hv⟩ := not_subset.mp hn
    have hb : v ∉ B := fun h => hv (mem_union_left _ h)
    have hq (i : Fin d) : v ∉ conf (a i) := fun h => hv <| mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,h⟩)
    refine ⟨Fin.snoc a v, clean_snoc ha hq, ?_, ?_⟩
    · intro j; exact Fin.lastCases (by simpa using hvc) (fun i => by simpa using haC i) j
    · intro j; exact Fin.lastCases (by simpa using hb) (fun i => by simpa using haB i) j

open Classical in
/-- Extract `x` point roots and `t` line roots from a common-neighborhood
DRC conclusion.  For each line the geometric pattern specifies three point
indices; if only two or one are needed, repeat one of the indices.  With
symmetrical reflexive exclusions `conf`, all roots (including across the
two parts) are distinct and mutually conflict-free. -/
lemma roots_of_rich_triples (S Y : Finset V) (N conf : V → Finset V) {x t D : ℕ}
    (p q r : Fin t → Fin x) (hD : ∀ v, (conf v).card ≤ D)
    (hS : x*D < S.card)
    (hT : ∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S,
      (x+t)*D < (Y ∩ N u ∩ N v ∩ N w).card) :
    ∃ (f : Fin x → V) (g : Fin t → V), Clean conf f ∧ Clean conf g ∧
      (∀ i, f i ∈ S) ∧ (∀ j, g j ∈ Y) ∧ (∀ i j, g j ∉ conf (f i)) ∧
      ∀ j, g j ∈ N (f (p j)) ∧ g j ∈ N (f (q j)) ∧ g j ∈ N (f (r j)) := by
  classical
  obtain ⟨f,hf,hfs,_⟩ := clean_representatives (fun _ : Fin x => S) ∅ conf hD (by simpa using fun _ : Fin x => hS)
  let B := univ.biUnion (fun i : Fin x => conf (f i))
  let C (j : Fin t) := Y ∩ N (f (p j)) ∩ N (f (q j)) ∩ N (f (r j))
  have hb : B.card ≤ x*D := by simpa [B] using card_biUnion_le_card_mul univ (fun i : Fin x => conf (f i)) D (fun _ _ => hD _)
  have hc (j) : B.card + t*D < (C j).card := by
    have h := hT _ (hfs (p j)) _ (hfs (q j)) _ (hfs (r j)); rw [Nat.add_mul] at h; exact lt_of_le_of_lt (Nat.add_le_add_right hb _) h
  obtain ⟨g,hg,hgc,hgb⟩ := clean_representatives C B conf hD hc
  simp only [C, mem_inter] at hgc
  exact ⟨f,g,hf,hg,hfs,fun j => (hgc j).1.1.1,fun i j h => hgb j <| mem_biUnion.mpr ⟨i,mem_univ _,h⟩,
    fun j => ⟨(hgc j).1.1.2,(hgc j).1.2,(hgc j).2⟩⟩

open Classical in
/-- An adapter returning a single injective labeling of the entire pattern,
including nonincidences between both sides. -/
lemma embedding_of_rich_triples (S Y : Finset V) (N conf : V → Finset V) {x t D : ℕ}
    (p q r : Fin t → Fin x) (hD : ∀ v, (conf v).card ≤ D) (hrefl : ∀ v, v ∈ conf v)
    (hsymm : ∀ u v, v ∈ conf u → u ∈ conf v) (hS : x*D < S.card)
    (hT : ∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S,
      (x+t)*D < (Y ∩ N u ∩ N v ∩ N w).card) :
    ∃ F : (Fin x ⊕ Fin t) ↪ V, (∀ i j, i ≠ j → F j ∉ conf (F i)) ∧
      (∀ i, F (.inl i) ∈ S) ∧ (∀ j, F (.inr j) ∈ Y) ∧
      ∀ j i, i=p j ∨ i=q j ∨ i=r j → F (.inr j) ∈ N (F (.inl i)) := by
  classical
  obtain ⟨f,g,hf,hg,hs,hy,hfg,hadj⟩ := roots_of_rich_triples S Y N conf p q r hD hS hT
  let F := Sum.elim f g
  have hF (i j : Fin x ⊕ Fin t) (h : i ≠ j) : F j ∉ conf (F i) := by
    rcases i with i | i <;> rcases j with j | j
    · have hij : i ≠ j := by simpa using h
      rcases lt_or_gt_of_ne hij with h | h
      · exact hf i j h
      · exact fun h' => hf j i h (hsymm _ _ h')
    · exact hfg i j
    · exact fun h => hfg j i (hsymm _ _ h)
    · have hij : i ≠ j := by simpa using h
      rcases lt_or_gt_of_ne hij with h | h
      · exact hg i j h
      · exact fun h' => hg j i h (hsymm _ _ h')
  refine ⟨⟨F,fun {i j} hij => by by_contra h; apply hF i j h; rw [hij]; exact hrefl _⟩,hF,hs,hy,?_⟩
  intro j i hi; rcases hi with rfl | rfl | rfl
  · exact (hadj j).1
  · exact (hadj j).2.1
  · exact (hadj j).2.2

end Erdos713.DRC
