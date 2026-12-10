import Submission.Frame

/-! A partial compression drops the labels in `L`. Their images are distinct
representatives, disjoint from `L`; everywhere else the map is the identity. -/
namespace EG.PairFold

/-- Original vertices already used as either end of a pair. -/
def used (L : VS) (π : ℕ → ℕ) : VS := L ∪ L.image π

structure Feasible (B : ES) (F : Finset VS) (L : VS) (π : ℕ → ℕ) : Prop where
  fixed : ∀ z ∉ L, π z = z
  apart : Disjoint L (L.image π)
  inj : Set.InjOn π (L : Set ℕ)
  grouped : ∀ z ∈ L, ∃ g ∈ F, z ∈ g ∧ π z ∈ g
  simple : ∀ e ∈ B.image (Sym2.map π), ¬e.IsDiag
  edges : Set.InjOn (Sym2.map π) (B : Set (Sym2 ℕ))

namespace Feasible
variable {B : ES} {F : Finset VS} {L : VS} {π : ℕ → ℕ}

lemma empty {S : VS} (h : Valid S B) : Feasible B F ∅ id :=
  ⟨by simp, by simp, by simp, by simp, by simpa using h.2, by simp⟩

lemma used_sub (h : Feasible B F L π) : used L π ⊆ F.biUnion id := by
  intro w hw
  rcases Finset.mem_union.mp hw with hw | hw
  · obtain ⟨g,hg,hz,_⟩ := h.grouped w hw
    exact Finset.mem_biUnion.mpr ⟨g,hg,hz⟩
  · obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨g,hg,_,him⟩ := h.grouped z hz
    exact Finset.mem_biUnion.mpr ⟨g,hg,him⟩

lemma used_card (h : Feasible B F L π) : (used L π).card = 2*L.card := by
  rw [used, Finset.card_union_of_disjoint h.apart, Finset.card_image_of_injOn h.inj, two_mul]

/-- An unused label has no other physical preimage. -/
lemma singleton_fiber (h : Feasible B F L π) {w z : ℕ} (hw : w ∉ used L π)
    (eq : π z = w) : z = w := by
  by_cases hz : z ∈ L
  · exact (hw (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨z,hz,eq⟩))).elim
  · rwa [h.fixed z hz] at eq

end Feasible

/-- Degree in an image graph is at most the size of any original edge account
covering all the stars over the queried vertex. This needs no edge injectivity. -/
private lemma degree_cover {B K : ES} {π : ℕ → ℕ} {w : ℕ}
    (cover : ∀ e ∈ B, ∀ z ∈ e, π z = w → e ∈ K) :
    deg (B.image (Sym2.map π)) w ≤ K.card := by
  apply (Finset.card_le_card (t := K.image (Sym2.map π)) ?_).trans Finset.card_image_le
  intro f hf
  obtain ⟨hf, hw⟩ := Finset.mem_filter.mp hf
  obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hf
  obtain ⟨z,hz,eq⟩ := Sym2.mem_map.mp hw
  exact Finset.mem_image_of_mem _ (cover e he z hz eq)

namespace Feasible
variable {B : ES} {F : Finset VS} {L : VS} {π : ℕ → ℕ}

lemma ordinary_degree (h : Feasible B F L π) {w : ℕ} (hw : w ∉ used L π) :
    deg (B.image (Sym2.map π)) w ≤ deg B w := by
  apply degree_cover
  intro e he z hz eq
  exact Finset.mem_filter.mpr ⟨he, h.singleton_fiber hw eq ▸ hz⟩

/-- A grouped label in the quotient has at most two preimages, both grouped. -/
lemma group_degree (h : Feasible B F L π) {D w : ℕ}
    (cap : ∀ z ∈ F.biUnion id, deg B z ≤ D) (hw : w ∈ F.biUnion id) :
    deg (B.image (Sym2.map π)) w ≤ 2*D := by
  by_cases him : w ∈ L.image π
  · obtain ⟨a,ha,eq⟩ := Finset.mem_image.mp him
    let K := (B.filter (a ∈ ·)) ∪ (B.filter (w ∈ ·))
    have bound : deg (B.image (Sym2.map π)) w ≤ K.card := by
      apply degree_cover; intro e he z hz pz
      by_cases hl : z ∈ L
      · have et := h.inj hl ha (pz.trans eq.symm)
        exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, et ▸ hz⟩)
      · rw [h.fixed z hl] at pz
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he, pz ▸ hz⟩)
    have az := cap a (h.used_sub (Finset.mem_union_left _ ha))
    calc
      _ ≤ K.card := bound
      _ ≤ deg B a + deg B w := Finset.card_union_le ..
      _ ≤ 2*D := by have := cap w hw; omega
  · have bound : deg (B.image (Sym2.map π)) w ≤ deg B w := by
      apply degree_cover; intro e he z hz eq
      have hl : z ∉ L := fun hl ↦ him (Finset.mem_image.mpr ⟨z,hl,eq⟩)
      rw [h.fixed z hl] at eq
      exact Finset.mem_filter.mpr ⟨he, eq ▸ hz⟩
    have := cap w hw; omega

end Feasible

/-- Keep `x` as the representative, dropping `y`. -/
def merge (x y z : ℕ) : ℕ := if z = y then x else z

private lemma merge_cases {x y a b : ℕ} (h : merge x y a = merge x y b) :
    a = b ∨ a = x ∧ b = y ∨ a = y ∧ b = x := by
  by_cases ha : a = y
  · subst a; by_cases hb : b = y
    · exact Or.inl hb.symm
    · exact Or.inr (Or.inr ⟨rfl, by simpa [merge, hb] using h.symm⟩)
  · by_cases hb : b = y
    · subst b; exact Or.inr (Or.inl ⟨by simpa [merge, ha] using h, rfl⟩)
    · exact Or.inl (by simpa [merge, ha, hb] using h)

lemma flip {E : ES} {a b : ℕ} (h : s(a,b) ∈ E) : s(b,a) ∈ E := Sym2.eq_swap ▸ h

/-- Distance greater than two is tested in the *current* quotient. It rules
out both ways folding a pair could spoil the one-to-one simple edge account. -/
private lemma safe_merge {Q : ES} {x y : ℕ}
    (simple : ∀ e ∈ Q, ¬e.IsDiag) (nonadj : s(x,y) ∉ Q)
    (far : ∀ w, s(x,w) ∈ Q → s(y,w) ∉ Q) :
    (∀ e ∈ Q.image (Sym2.map (merge x y)), ¬e.IsDiag) ∧
    Set.InjOn (Sym2.map (merge x y)) (Q : Set (Sym2 ℕ)) := by
  have sep {b d : ℕ} (hb : s(x,b) ∈ Q) (hd : s(y,d) ∈ Q)
      (eq : merge x y b = merge x y d) : False := by
    have by' : b ≠ y := fun et ↦ nonadj (et ▸ hb)
    have dy : d ≠ y := fun et ↦ simple _ (et ▸ hd : s(y,y) ∈ Q) rfl
    have eq' : b = d := by simpa [merge, by', dy] using eq
    exact far b hb (eq' ▸ hd)
  have leftEnd {a b c d : ℕ} (he : s(a,b) ∈ Q) (hf : s(c,d) ∈ Q)
      (e₁ : merge x y a = merge x y c) (e₂ : merge x y b = merge x y d) : a = c := by
    rcases merge_cases e₁ with et | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact et
    · exact (sep he hf e₂).elim
    · exact (sep hf he e₂.symm).elim
  have align {a b c d : ℕ} (he : s(a,b) ∈ Q) (hf : s(c,d) ∈ Q)
      (e₁ : merge x y a = merge x y c) (e₂ : merge x y b = merge x y d) : s(a,b) = s(c,d) :=
    Sym2.eq_iff.mpr (Or.inl ⟨leftEnd he hf e₁ e₂, leftEnd (flip he) (flip hf) e₂ e₁⟩)
  constructor
  · intro e he
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp he
    induction f using Sym2.inductionOn with | _ a b =>
      intro diag
      rcases merge_cases (show merge x y a = merge x y b from diag) with et | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact simple _ hf et
      · exact nonadj hf
      · exact nonadj (flip hf)
  · intro e he f hf
    induction e using Sym2.inductionOn with | _ a b =>
      induction f using Sym2.inductionOn with | _ c d =>
        intro eq
        rcases Sym2.eq_iff.mp eq with h | h
        · exact align he hf h.1 h.2
        · exact (align he (flip hf) h.1 h.2).trans Sym2.eq_swap

namespace Feasible
variable {B : ES} {F : Finset VS} {L g : VS} {π : ℕ → ℕ} {x y : ℕ}

/-- Extend a feasible partial matching by the free same-group pair `(x,y)`. -/
lemma extend (h : Feasible B F L π) (hg : g ∈ F) (hx : x ∈ g \ used L π)
    (hy : y ∈ g \ used L π) (ne : x ≠ y) (nonadj : s(x,y) ∉ B.image (Sym2.map π))
    (far : ∀ w, s(x,w) ∈ B.image (Sym2.map π) → s(y,w) ∉ B.image (Sym2.map π)) :
    Feasible B F (insert y L) (merge x y ∘ π) := by
  obtain ⟨hxg,hx⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨hyg,hy⟩ := Finset.mem_sdiff.mp hy
  have xl : x ∉ L := fun hm ↦ hx (Finset.mem_union_left _ hm)
  have yl : y ∉ L := fun hm ↦ hy (Finset.mem_union_left _ hm)
  have xr : x ∉ L.image π := fun hm ↦ hx (Finset.mem_union_right _ hm)
  have yr : y ∉ L.image π := fun hm ↦ hy (Finset.mem_union_right _ hm)
  let σ := merge x y ∘ π
  have old {a : ℕ} (ha : a ∈ L) : σ a = π a := by
    have py : π a ≠ y := fun eq ↦ yr (Finset.mem_image.mpr ⟨a,ha,eq⟩)
    simp [σ, merge, py]
  have newEnd : σ y = x := by simp [σ, h.fixed y yl, merge]
  have imageL : L.image σ = L.image π := Finset.image_congr fun _ ha ↦ old ha
  have imageB : B.image (Sym2.map σ) = (B.image (Sym2.map π)).image (Sym2.map (merge x y)) := by
    rw [Finset.image_image, ← Sym2.map_comp]
  obtain ⟨hs,hi⟩ := safe_merge h.simple nonadj far
  change Feasible B F (insert y L) σ
  constructor
  · intro z hz
    obtain ⟨zy,zl⟩ := not_or.mp (fun hm ↦ hz (Finset.mem_insert.mpr hm))
    simp [σ, merge, h.fixed z zl, zy]
  · rw [Finset.image_insert, newEnd, imageL]
    apply Finset.disjoint_left.mpr; intro z hz hr
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact (Finset.mem_insert.mp hr).elim ne.symm yr
    · rcases Finset.mem_insert.mp hr with rfl | hr
      · exact xl hz
      · exact Finset.disjoint_left.mp h.apart hz hr
  · rw [Finset.coe_insert, Set.injOn_insert (by exact yl)]
    constructor
    · intro a ha b hb eq
      rw [old ha, old hb] at eq; exact h.inj ha hb eq
    · rw [newEnd, ← Finset.coe_image, imageL]; exact xr
  · intro a ha; rcases Finset.mem_insert.mp ha with rfl | ha
    · exact ⟨g,hg,hyg,newEnd ▸ hxg⟩
    · rw [old ha]; exact h.grouped a ha
  · rwa [imageB]
  · intro e he f hf eq
    apply h.edges he hf
    apply hi (Finset.mem_image_of_mem _ he) (Finset.mem_image_of_mem _ hf)
    simpa only [Sym2.map_map] using eq

end Feasible
end EG.PairFold
