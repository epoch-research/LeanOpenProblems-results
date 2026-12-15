import Submission.Small
import Submission.Rich
import Submission.Norm
import Submission.HexLower
import Submission.HexUpper

/-! ## Rationality with one bipartition class of size at most three -/

open Finset SimpleGraph Filter Asymptotics

namespace Erdos713

variable {k q : ℕ} {H : SimpleGraph (Fin q)} {J : SimpleGraph (Fin k)}

/-- A specified color class can be transferred to any subgraph. -/
def SideLe (s : ℕ) (H : SimpleGraph (Fin q)) : Prop :=
  ∃ A : Finset (Fin q), A.card ≤ s ∧ ∀ {x y}, H.Adj x y → (x ∈ A ↔ y ∉ A)

lemma SideLe.sub {s : ℕ} (h : SideLe s H) (hj : J ⊑ H) : SideLe s J := by
  obtain ⟨A,ha,hb⟩ := h
  obtain ⟨f⟩ := hj
  let T := univ.filter fun x => f x ∈ A
  have ht (x) : x ∈ T ↔ f x ∈ A := by simp [T]
  have hts : T.image f ⊆ A := image_subset_iff.mpr fun x hx => (ht _).mp hx
  refine ⟨T, ?_, ?_⟩
  · rw [← card_image_of_injective _ f.injective]
    exact (card_le_card hts).trans ha
  · intro x y hxy
    rw [ht,ht]
    exact hb (f.toHom.map_adj hxy)

lemma SideLe.of_order {s : ℕ} (hb : H.IsBipartite) (hq : q ≤ 2*s+1) : SideLe s H := by
  obtain ⟨f⟩ := hb
  let A := univ.filter fun x => f x = 0
  have ha (x) : x ∈ A ↔ f x = 0 := by simp [A]
  have hf {x y} (hxy : H.Adj x y) : x ∈ A ↔ y ∉ A := by
    have h : f x ≠ f y := f.valid hxy
    rw [ha,ha]; omega
  by_cases h : A.card ≤ s
  · exact ⟨A,h,fun hxy => hf hxy⟩
  refine ⟨Aᶜ,by rw [card_compl,Fintype.card_fin]; omega, ?_⟩
  intro x y hxy
  rw [mem_compl,mem_compl]
  exact not_congr (hf hxy)

section Hex


open scoped Classical in
private lemma square_unique (hs : squareGraph.Free H) {S : Finset (Fin q)} (hc : S.card = 2)
    {x y : Fin q} (hx : S ⊆ H.neighborFinset x) (hy : S ⊆ H.neighborFinset y) : x = y := by
  by_contra hne
  apply hs
  refine completeBipartiteGraph_isContained_iff.mpr
    ⟨{x,y},S,by simp [hne],by simpa using hc,?_⟩
  intro a ha b hb
  simp at ha
  rcases ha with rfl|rfl
  · exact (H.mem_neighborFinset _ _).mp (hx hb)
  · exact (H.mem_neighborFinset _ _).mp (hy hb)

variable {A : Finset (Fin q)}

open scoped Classical in
private lemma nbr_subset (hb : ∀ {x y}, H.Adj x y → (x ∈ A ↔ y ∉ A))
    {x} (hx : x ∉ A) : H.neighborFinset x ⊆ A := by
  intro y hy
  exact (hb ((H.mem_neighborFinset _ _).mp hy).symm).mpr hx

open scoped Classical in
/-- In a square-free core with three vertices in `A`, every vertex in `A`
has an opposite vertex whose neighborhood is precisely the rest of `A`. -/
private lemma hex_opposite (ha : A.card = 3)
    (hb : ∀ {x y}, H.Adj x y → (x ∈ A ↔ y ∉ A))
    (hd : ∀ x, 2 ≤ H.degree x) (hs : squareGraph.Free H) (x : ↥A) :
    ∃ y ∉ A, H.neighborFinset y = A.erase x.val := by
  have hc : (A.erase x.val).card = 2 := by rw [card_erase_of_mem x.property,ha]
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (A.erase x.val).card by omega)
  obtain ⟨hne,hza⟩ := mem_erase.mp hz
  obtain ⟨y,hy,hxy⟩ : ∃ y, H.Adj z y ∧ ¬ H.Adj x y := by
    by_contra! hn
    obtain ⟨T,ht,htc⟩ := exists_subset_card_eq
      (show 2 ≤ (H.neighborFinset z).card by rw [card_neighborFinset_eq_degree]; exact hd _)
    apply hne
    refine square_unique hs htc ht ?_
    intro w hw
    exact (H.mem_neighborFinset _ _).mpr (hn _ ((H.mem_neighborFinset _ _).mp (ht hw)))
  have hya := (hb hy).mp hza
  refine ⟨y,hya,eq_of_subset_of_card_le ?_ ?_⟩
  · intro w hw
    refine mem_erase.mpr ⟨?_,nbr_subset hb hya hw⟩
    intro he
    subst w
    exact hxy ((H.mem_neighborFinset _ _).mp hw).symm
  · rw [hc,card_neighborFinset_eq_degree]; exact hd _

open scoped Classical in
lemma iso_hex_of_core (ha : A.card = 3)
    (hb : ∀ {x y}, H.Adj x y → (x ∈ A ↔ y ∉ A))
    (hd : ∀ x, 2 ≤ H.degree x) (hs : squareGraph.Free H) : Nonempty (hexGraph ≃g H) := by
  let e : Fin 3 ≃ ↥A := (Fintype.equivFinOfCardEq (by simpa using ha)).symm
  let a (i : Fin 3) := (e i).val
  have hma (i) : a i ∈ A := (e i).property
  have hai : Function.Injective a := Subtype.val_injective.comp e.injective
  choose f hmf hnf using hex_opposite ha hb hd hs
  let b (i) := f (e i)
  have hmb (i) : b i ∉ A := hmf (e i)
  have hnb (i) : H.neighborFinset (b i) = A.erase (a i) := hnf (e i)
  have hadj (i j) : H.Adj (a i) (b j) ↔ i ≠ j := by
    rw [H.adj_comm, ← H.mem_neighborFinset, hnb, mem_erase, and_iff_left (hma i)]
    exact not_congr hai.eq_iff
  have hbi : Function.Injective b := by
    intro i j hij
    by_contra hne
    have hh := (hadj i j).mpr hne
    rw [← hij] at hh
    exact (hadj i i).mp hh rfl
  have hab (i j) : a i ≠ b j := fun h => hmb j (h ▸ hma i)
  have hexa {x} (hx : x ∈ A) : ∃ i, a i = x := by
    obtain ⟨i,hi⟩ := e.surjective ⟨x,hx⟩
    exact ⟨i,congrArg Subtype.val hi⟩
  let g := Sum.elim a b
  have hi : Function.Injective g := by
    rintro (i|i) (j|j) h
    · exact congrArg _ (hai h)
    · exact (hab _ _ h).elim
    · exact (hab _ _ h.symm).elim
    · exact congrArg _ (hbi h)
  have hsur : Function.Surjective g := by
    intro y
    by_cases hy : y ∈ A
    · obtain ⟨i,hi⟩ := hexa hy
      exact ⟨.inl i,hi⟩
    obtain ⟨T,ht,htc⟩ := exists_subset_card_eq
      (show 2 ≤ (H.neighborFinset y).card by rw [card_neighborFinset_eq_degree]; exact hd _)
    have htA := ht.trans (nbr_subset hb hy)
    have hc : (A \ T).card = 1 := by have := card_sdiff_add_card_eq_card htA; omega
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (A \ T).card by omega)
    obtain ⟨hx',hx''⟩ := mem_sdiff.mp hx
    obtain ⟨i,rfl⟩ := hexa hx'
    refine ⟨.inr i, square_unique hs htc ?_ ht⟩
    change T ⊆ H.neighborFinset (b i)
    rw [hnb]
    intro z hz
    exact mem_erase.mpr ⟨fun he => hx'' (he ▸ hz),htA hz⟩
  refine ⟨⟨Equiv.ofBijective g ⟨hi,hsur⟩,?_⟩⟩
  rintro (i|i) (j|j)
  · change H.Adj (a i) (a j) ↔ False
    exact iff_false_intro fun h => (hb h).mp (hma i) (hma j)
  · exact hadj i j
  · exact (H.adj_comm _ _).trans (hadj j i)
  · change H.Adj (b i) (b j) ↔ False
    exact iff_false_intro fun h => hmb i ((hb h).mpr (hmb j))

end Hex

variable {α c : ℝ}

theorem exponent_cube_few (h : FewHigh H 3) (hk : cubeBiclique ⊑ H)
    (hc : 0 < c) (hf : (fun n : ℕ => (extremalNumber n H : ℝ)) ~[atTop]
      (fun n => c * (n : ℝ) ^ α)) : α = 5/3 := by
  have hu := few_high_exponent (by decide) h hc hf
  have hl := lower_exponent_cube hk hc hf
  push_cast at hu
  linarith

open scoped Classical in
lemma three_core_cases (he : 2 ≤ H.edgeFinset.card) (hd : ∀ x, 2 ≤ H.degree x)
    (hs : SideLe 3 H) : Nonempty (hexGraph ≃g H) ∨
      (squareGraph ⊑ H ∧ FewHigh H 2) ∨ (cubeBiclique ⊑ H ∧ FewHigh H 3) := by
  obtain ⟨A,ha,hb⟩ := hs
  have hd' (x) (hx : x ∈ Aᶜ) : H.degree x ≤ 3 := by
    rw [← card_neighborFinset_eq_degree]
    exact (card_le_card (nbr_subset hb (mem_compl.mp hx))).trans ha
  by_cases hs : squareGraph ⊑ H
  · right
    let T := Aᶜ.filter fun x => 2 < H.degree x
    by_cases ht : T.card ≤ 2
    · exact .inl ⟨hs,A,fun h => hb h,ht⟩
    have h₃ : FewHigh H 3 := by
      refine ⟨A,fun h => hb h,?_⟩
      have hnil : (Aᶜ.filter fun x => 3 < H.degree x) = ∅ := by
        exact filter_eq_empty_iff.mpr fun x hx => not_lt.mpr (hd' x hx)
      rw [hnil]; simp
    right
    refine ⟨?_,h₃⟩
    obtain ⟨S,hS,hs⟩ := exists_subset_card_eq (show 3 ≤ T.card by omega)
    have hnb (x) (hx : x ∈ S) : H.neighborFinset x = A := by
      obtain ⟨h₁,h₂⟩ := mem_filter.mp (hS hx)
      exact eq_of_subset_of_card_le (nbr_subset hb (mem_compl.mp h₁))
        (by rw [card_neighborFinset_eq_degree]; omega)
    have hcA : A.card = 3 := by
      obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
      have hd := (mem_filter.mp (hS hx)).2
      rw [← card_neighborFinset_eq_degree, hnb x hx] at hd
      omega
    refine completeBipartiteGraph_isContained_iff.mpr
      ⟨S,A,by simpa using hs,by simpa using hcA,?_⟩
    intro x hx y hy
    rw [← H.mem_neighborFinset, hnb x hx]
    exact hy
  · left
    have ha' : A.card = 3 := by
      by_contra h
      have hsmall : SmallSide H := ⟨A, by omega, fun h => hb h⟩
      exact hs (hsmall.square_of_degree he hd)
    exact iso_hex_of_core ha' hb hd hs

open scoped Classical in
/-- All superlinear possibilities for a core with at most three vertices on one side. -/
theorem exponent_three_core (he : 2 ≤ H.edgeFinset.card) (hd : ∀ x, 2 ≤ H.degree x)
    (hs : SideLe 3 H) (hc : 0 < c) (hf : (fun n : ℕ => (extremalNumber n H : ℝ)) ~[atTop]
      (fun n => c * (n : ℝ) ^ α)) : α = 4/3 ∨ α = 3/2 ∨ α = 5/3 := by
  rcases three_core_cases he hd hs with ee|⟨h,g⟩|⟨h,g⟩
  · left
    obtain ⟨e⟩ := ee
    have hl := lower_exponent_hex e.isContained hc hf
    have hu := upper_exponent_hex e.isContained' hc hf
    linarith
  · exact .inr (.inl (exponent_square_few h g hc hf))
  · exact .inr (.inr (exponent_cube_few g h hc hf))

/-- The rationality conclusion for every forbidden graph admitting a bipartition
with a class of size at most three, without a bound on the order. -/
theorem rational_side_three (hb : H.IsBipartite) (hs : SideLe 3 H)
    (hα : α ∈ Set.Ico 1 2) (hc : 0 < c)
    (hf : (fun n : ℕ => (extremalNumber n H : ℝ)) ~[atTop]
      (fun n => c * (n : ℝ) ^ α)) : α ∈ Set.range ((↑) : ℚ → ℝ) := by
  classical
  by_contra hi
  obtain ⟨k,_,J,hj,_,he,hd,_,hf'⟩ := core_reduction hb hα hc hf hi
  apply hi
  rcases exponent_three_core he hd (hs.sub hj) hc hf' with h|h|h
  · exact ⟨4/3, by push_cast; exact h.symm⟩
  · exact ⟨3/2, by push_cast; exact h.symm⟩
  · exact ⟨5/3, by push_cast; exact h.symm⟩

theorem rational_le_seven (hb : H.IsBipartite) (hq : q ≤ 7)
    (hα : α ∈ Set.Ico 1 2) (hc : 0 < c)
    (hf : (fun n : ℕ => (extremalNumber n H : ℝ)) ~[atTop]
      (fun n => c * (n : ℝ) ^ α)) : α ∈ Set.range ((↑) : ℚ → ℝ) :=
  rational_side_three hb (SideLe.of_order hb hq) hα hc hf

end Erdos713
