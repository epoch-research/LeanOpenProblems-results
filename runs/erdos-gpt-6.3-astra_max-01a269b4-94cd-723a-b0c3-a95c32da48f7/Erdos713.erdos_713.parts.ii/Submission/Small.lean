import Submission.Affine
import Submission.Leaf

/-! ## Forbidden graphs with a small part -/

open SimpleGraph Finset Filter Asymptotics

namespace Erdos713

variable {q : ℕ} {G : SimpleGraph (Fin q)} {α c : ℝ}

/-- A bipartition with at most two vertices on one side. -/
def SmallSide (G : SimpleGraph (Fin q)) : Prop :=
  ∃ s : Finset (Fin q), s.card ≤ 2 ∧ ∀ {x y}, G.Adj x y → (x ∈ s ↔ y ∉ s)

lemma SmallSide.of_le_five (hb : G.IsBipartite) (hq : q ≤ 5) : SmallSide G := by
  obtain ⟨f⟩ := hb
  let s := univ.filter fun x => f x = 0
  have hs (x : Fin q) : x ∈ s ↔ f x = 0 := by simp [s]
  have hf {x y} (hxy : G.Adj x y) : x ∈ s ↔ y ∉ s := by
    have h : f x ≠ f y := f.valid hxy
    rw [hs,hs]; omega
  by_cases h : s.card ≤ 2
  · exact ⟨s,h,fun hxy => hf hxy⟩
  refine ⟨sᶜ,by rw [card_compl,Fintype.card_fin]; omega, ?_⟩
  intro x y hxy
  rw [mem_compl,mem_compl]
  exact not_congr (hf hxy)

lemma SmallSide.sub {k : ℕ} {J : SimpleGraph (Fin k)} (h : SmallSide G) (hj : J ⊑ G) :
    SmallSide J := by
  obtain ⟨s,hs,hb⟩ := h
  obtain ⟨f⟩ := hj
  let t := univ.filter fun x => f x ∈ s
  have ht (x) : x ∈ t ↔ f x ∈ s := by simp [t]
  have hts : t.image f ⊆ s := by
    exact image_subset_iff.mpr fun x hx => (ht _).mp hx
  refine ⟨t, ?_, ?_⟩
  · rw [← card_image_of_injective _ f.injective]
    exact (card_le_card hts).trans hs
  · intro x y hxy
    rw [ht,ht]
    exact hb (f.toHom.map_adj hxy)

lemma SmallSide.contained (h : SmallSide G) :
    G ⊑ completeBipartiteGraph (Fin 2) (Fin q) := by
  obtain ⟨s,hs,hb⟩ := h
  obtain ⟨i⟩ : Nonempty (↥s ↪ Fin 2) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hs)
  let f : Fin q → Fin 2 ⊕ Fin q := fun x => if e : x ∈ s then .inl (i ⟨x,e⟩) else .inr x
  have hi : Function.Injective f := by
    intro x y h
    by_cases hx : x ∈ s <;> by_cases hy : y ∈ s <;> simp [f,hx,hy] at h
    · exact h
    · exact h
  refine ⟨⟨⟨f,?_⟩, hi⟩⟩
  intro x y hxy
  by_cases hx : x ∈ s
  · simp [f,hx,(hb hxy).mp hx]
  · have hy : y ∈ s := (hb hxy.symm).mpr hx
    simp [f,hx,hy]

open scoped Classical in
lemma SmallSide.square_of_degree (h : SmallSide G) (he : 2 ≤ G.edgeFinset.card)
    (hd : ∀ x, 2 ≤ G.degree x) : squareGraph ⊑ G := by
  obtain ⟨s,hs,hb⟩ := h
  have hm {x} (hx : x ∈ s) : G.neighborFinset x ⊆ sᶜ := by
    intro y hy
    exact mem_compl.mpr ((hb ((G.mem_neighborFinset _ _).mp hy)).mp hx)
  obtain ⟨a,ha⟩ : s.Nonempty := by
    have hG : G ≠ ⊥ := by
      intro hG
      have h' : G.edgeFinset = ∅ := by ext x; simp only [mem_edgeFinset, hG]; simp
      rw [h',card_empty] at he
      omega
    obtain ⟨u,v,huv⟩ := ne_bot_iff_exists_adj.mp hG
    by_cases hu : u ∈ s
    · exact ⟨u,hu⟩
    · exact ⟨v,(hb huv.symm).mpr hu⟩
  have hc : 2 ≤ sᶜ.card := by
    have hb' := card_le_card (hm ha)
    rw [card_neighborFinset_eq_degree] at hb'
    exact (hd a).trans hb'
  have hn {x} (hx : x ∈ sᶜ) : G.neighborFinset x = s := by
    apply eq_of_subset_of_card_le _ (by rw [card_neighborFinset_eq_degree]; exact hs.trans (hd x))
    intro y hy
    exact (hb ((G.mem_neighborFinset _ _).mp hy).symm).mpr (mem_compl.mp hx)
  obtain ⟨t,ht,htc⟩ := exists_subset_card_eq hc
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < sᶜ.card by omega)
  have hsc : s.card = 2 := by
    have h' := hd z
    rw [← G.card_neighborFinset_eq_degree, hn hz] at h'
    exact le_antisymm hs h'
  refine completeBipartiteGraph_isContained_iff.mpr
    ⟨t,s,by simpa using htc,by simpa using hsc,?_⟩
  intro x hx y hy
  apply (G.mem_neighborFinset _ _).mp
  rwa [hn (ht hx)]

theorem rational_small_side (hs : SmallSide G) (hα : α ∈ Set.Ico 1 2) (hc : 0 < c)
    (hf : (fun n : ℕ => (extremalNumber n G : ℝ)) ~[atTop]
      (fun n => c * (n : ℝ) ^ α)) : α ∈ Set.range ((↑) : ℚ → ℝ) := by
  classical
  by_contra hi
  obtain ⟨f⟩ := hs.contained
  have hb : G.IsBipartite := Colorable.of_hom f.toHom 
    (by simpa using (CompleteBipartiteGraph.bicoloring (Fin 2) (Fin q)).colorable)
  obtain ⟨k,_,J,hj,_,he,hd,_,hf'⟩ := core_reduction hb hα hc hf hi
  have hs' := hs.sub hj
  exact hi (rational_of_square_sandwich (hs'.square_of_degree he hd) hs'.contained hc hf')

theorem rational_le_five (hb : G.IsBipartite) (hq : q ≤ 5)
    (hα : α ∈ Set.Ico 1 2) (hc : 0 < c)
    (hf : (fun n : ℕ => (extremalNumber n G : ℝ)) ~[atTop]
      (fun n => c * (n : ℝ) ^ α)) : α ∈ Set.range ((↑) : ℚ → ℝ) :=
  rational_small_side (SmallSide.of_le_five hb hq) hα hc hf

end Erdos713
