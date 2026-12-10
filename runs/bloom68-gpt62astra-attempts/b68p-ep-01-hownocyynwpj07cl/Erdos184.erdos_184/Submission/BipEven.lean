import Submission.Base

/-! Removing at most one edge per vertex, on average, to make all degrees even. -/
namespace EG184.BipProof
open Finset

lemma nb_sub {A B : Edges} (h : A ⊆ B) (v : ℕ) : nb A v ⊆ nb B v :=
  fun _ hw => mem_nb.mpr (h (mem_nb.mp hw))

lemma nb_diff (A B : Edges) (v : ℕ) : nb (A \ B) v = nb A v \ nb B v := by
  ext; simp [mem_nb]

lemma nb_cup (A B : Edges) (v : ℕ) : nb (A ∪ B) v = nb A v ∪ nb B v := by
  ext; simp [mem_nb]

/-- Among the subsets of an edge set with more edges than vertices, two have identical
parity signatures. Their symmetric difference is a nonempty even subgraph. -/
lemma even_chunk (E : Edges) (V : Finset ℕ) (hlt : V.card < E.card) :
    ∃ C ⊆ E, C.Nonempty ∧ ∀ v ∈ V, deg C v % 2 = 0 := by
  classical
  let sig (A : Edges) := V.filter (fun v => deg A v % 2 = 1)
  have hc : V.powerset.card < E.powerset.card := by
    simp only [card_powerset]; exact Nat.pow_lt_pow_right (by decide) hlt
  obtain ⟨A,hA,B,hB,hne,heq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hc
    (f := sig) (fun _ _ => mem_powerset.mpr (filter_subset ..))
  replace hA := mem_powerset.mp hA
  replace hB := mem_powerset.mp hB
  let C := (A \ B) ∪ (B \ A)
  refine ⟨C, union_subset (sdiff_subset.trans hA) (sdiff_subset.trans hB), ?_, ?_⟩
  · by_contra! hempty
    apply hne
    ext e
    have : e ∉ C := by simp [hempty]
    simp only [C, mem_union, mem_sdiff] at this
    tauto
  · intro v hv
    have hs : v ∈ sig A ↔ v ∈ sig B := heq ▸ Iff.rfl
    have hp : deg A v % 2 = 1 ↔ deg B v % 2 = 1 :=
      ⟨fun ha => (mem_filter.mp (hs.mp (mem_filter.mpr ⟨hv,ha⟩))).2,
       fun hb => (mem_filter.mp (hs.mpr (mem_filter.mpr ⟨hv,hb⟩))).2⟩
    unfold deg at hp
    dsimp only [C, deg]
    rw [nb_cup, nb_diff, nb_diff, card_union_of_disjoint (by
      exact disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).1)]
    have h₁ := card_sdiff_add_card_inter (nb A v) (nb B v)
    have h₂ := card_sdiff_add_card_inter (nb B v) (nb A v)
    rw [inter_comm] at h₂
    omega

lemma even_remainder (E : Edges) (V : Finset ℕ) :
    ∃ R ⊆ E, R.card ≤ V.card ∧ ∀ v ∈ V, deg R v % 2 = deg E v % 2 := by
  classical
  by_cases h : E.card ≤ V.card
  · exact ⟨E, Subset.rfl, h, by simp⟩
  obtain ⟨C, hC, hn, hpar⟩ := even_chunk E V (by omega)
  obtain ⟨R, hR, hsize, he⟩ := even_remainder (E \ C) V
  exact ⟨R,hR.trans sdiff_subset,hsize,fun v hv => by
    rw [he v hv]
    obtain ht := card_sdiff_add_card_eq_card (nb_sub hC v)
    obtain hp := hpar v hv
    simp only [deg,nb_diff] at *
    omega⟩
termination_by E.card
decreasing_by
  have := card_sdiff_add_card_eq_card hC
  have := card_pos.mpr hn
  omega

lemma even_part (E : Edges) (V : Finset ℕ) :
    ∃ R ⊆ E, R.card ≤ V.card ∧ ∀ v ∈ V, deg (E \ R) v % 2 = 0 := by
  obtain ⟨R,hR,hs,hp⟩ := even_remainder E V
  refine ⟨R,hR,hs,fun v hv => ?_⟩
  have := hp v hv
  have := card_sdiff_add_card_eq_card (nb_sub hR v)
  simp only [deg,nb_diff] at *
  omega

lemma singles (E : Edges) (V : Finset ℕ) (h : On E V) : Sol E E.card := by
  classical
  induction E using Finset.induction_on with
  | empty => simpa using Sol.empty
  | @insert e E he ih =>
    induction e using Sym2.inductionOn with | _ x y =>
    have hh := h x y (mem_insert_self ..)
    have hE : On E V := fun _ _ hm => h _ _ (mem_insert_of_mem hm)
    simpa [he, Nat.add_comm] using
      Sol.join (B := E) (Finset.disjoint_singleton_left.mpr he) (Sol.edge x y hh.2.2) (ih hE)

end EG184.BipProof
