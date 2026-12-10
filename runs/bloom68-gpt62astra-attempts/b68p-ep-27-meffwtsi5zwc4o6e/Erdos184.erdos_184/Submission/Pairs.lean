import Submission.Frame
import Submission.PairsGreedy

/-! Pair compression of the post-wedge body. The projected edge set is simple
and in bijection with the physical edges. All order accounts include isolates. -/
namespace EG

/-- `T` is the child carrier, `O` its ordinary (uncharged) vertices, `P` the
charged original terminals, and `t` the number of disjoint pairs compressed. -/
structure PairCompression (S : VS) (B' : ES) (F : Finset VS) (X : VS)
    (π : ℕ → ℕ) (T O P : VS) (t : ℕ) : Prop where
  order : T.card + t = S.card
  ordinary_child : O ⊆ T
  ordinary_parent : O ⊆ S
  ordinary_degree : ∀ x ∈ O, deg (B'.image (Sym2.map π)) x ≤ deg B' x
  proxies : (T \ O).card ≤ t
  paired_sub : P ⊆ X
  paired_retired : P ⊆ S \ O
  paired_many : 2*t ≤ P.card
  compressed : X.card ≤ 3*t
  valid : Valid T (B'.image (Sym2.map π))
  edge_inj : Set.InjOn (Sym2.map π) (B' : Set (Sym2 ℕ))
  collision : ∀ x ∈ verts B', ∀ y ∈ verts B', x ≠ y → π x = π y →
    ∃ g ∈ F, x ∈ g ∧ y ∈ g

namespace PairFold
variable {S L : VS} {B : ES} {F : Finset VS} {π : ℕ → ℕ}

private lemma child_valid (h : Feasible B F L π) (v : Valid S B) (loc : F.biUnion id ⊆ S) :
    Valid (S \ L) (B.image (Sym2.map π)) := by
  refine ⟨Finset.biUnion_subset.mpr ?_,h.simple⟩
  intro e he
  obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp he
  intro w hw
  obtain ⟨z,hz,rfl⟩ := Sym2.mem_map.mp (Sym2.mem_toFinset.mp hw)
  by_cases hl : z ∈ L
  · have hr := Finset.mem_image_of_mem π hl
    exact Finset.mem_sdiff.mpr ⟨loc (h.used_sub (Finset.mem_union_right _ hr)),
      fun bad ↦ Finset.disjoint_left.mp h.apart bad hr⟩
  · rw [h.fixed z hl]
    exact Finset.mem_sdiff.mpr ⟨Thin.ends v hf (Sym2.mem_toFinset.mpr hz),hl⟩

private lemma collide (h : Feasible B F L π) {x y : ℕ} (ne : x ≠ y) (eq : π x = π y) :
    ∃ g ∈ F, x ∈ g ∧ y ∈ g := by
  by_cases hx : x ∈ L <;> by_cases hy : y ∈ L
  · exact (ne (h.inj hx hy eq)).elim
  · rw [h.fixed y hy] at eq
    obtain ⟨g,hg,hxg,hyg⟩ := h.grouped x hx; exact ⟨g,hg,hxg,eq ▸ hyg⟩
  · rw [h.fixed x hx] at eq
    obtain ⟨g,hg,hyg,hxg⟩ := h.grouped y hy; exact ⟨g,hg,eq ▸ hxg,hyg⟩
  · rw [h.fixed x hx, h.fixed y hy] at eq; exact (ne eq).elim

/-- Sum the unused-row bounds. At most one third of all terminals are
unused, and the complementary set has size exactly twice the number of pairs. -/
private lemma enough (h : Feasible B F L π) {D : ℕ} (dis : (F : Set VS).PairwiseDisjoint id)
    (big : ∀ g ∈ F, 100*(D+1)^2 ≤ g.card)
    (leftover : ∀ g ∈ F, (g \ used L π).card ≤ 1 + D + 2*D^2) :
    (F.biUnion id).card ≤ 3*L.card := by
  let P := used L π
  let X := F.biUnion id
  have cover : X \ P ⊆ F.biUnion (fun g ↦ g \ P) := by
    intro x hx
    obtain ⟨hX,hP⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨g,hg,hxg⟩ := Finset.mem_biUnion.mp hX
    exact Finset.mem_biUnion.mpr ⟨g,hg,Finset.mem_sdiff.mpr ⟨hxg,hP⟩⟩
  have ratio : 3*(1 + D + 2*D^2) ≤ 100*(D+1)^2 := by nlinarith only [Nat.zero_le D, Nat.zero_le (D^2)]
  have third : 3*(X \ P).card ≤ X.card := calc
    _ ≤ 3 * ∑ g ∈ F, (g \ P).card := Nat.mul_le_mul_left _ ((Finset.card_le_card cover).trans Finset.card_biUnion_le)
    _ = ∑ g ∈ F, 3*(g \ P).card := Finset.mul_sum ..
    _ ≤ ∑ g ∈ F, g.card := Finset.sum_le_sum fun g hg ↦
      (Nat.mul_le_mul_left 3 (leftover g hg)).trans (ratio.trans (big g hg))
    _ = _ := (Finset.card_biUnion dis).symm
  have total : (X \ P).card + P.card = X.card := Finset.card_sdiff_add_card_eq_card h.used_sub
  have pairs : P.card = 2*L.card := h.used_card
  change X.card ≤ 3*L.card
  omega

end PairFold

/-- Compress disjoint same-group pairs after the exterior-neighbor cleanup.
One original vertex of each pair serves as its representative. -/
theorem pair_compression {S X : VS} {B' : ES} {F : Finset VS} {D : ℕ}
    (v : Valid S B') (dis : (F : Set VS).PairwiseDisjoint id) (union : X = F.biUnion id)
    (loc : X ⊆ S) (big : ∀ g ∈ F, 100*(D+1)^2 ≤ g.card)
    (cap : ∀ x ∈ X, deg B' x ≤ D) (thin : ∀ g ∈ F, ∀ w ∉ X, (Thin.nb B' w g).card ≤ 1) :
    ∃ (π : ℕ → ℕ) (T O P : VS) (t : ℕ), PairCompression S B' F X π T O P t := by
  subst X
  obtain ⟨L,π,h,leftover⟩ := PairFold.maximal v cap thin
  let P := PairFold.used L π
  have lp : L ⊆ P := Finset.subset_union_left
  have ps : P ⊆ S := h.used_sub.trans loc
  have reps : (S \ L) \ (S \ P) ⊆ L.image π := by
    intro x hx
    obtain ⟨ht,ho⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨hs,hl⟩ := Finset.mem_sdiff.mp ht
    have hp : x ∈ P := by by_contra np; exact ho (Finset.mem_sdiff.mpr ⟨hs,np⟩)
    exact (Finset.mem_union.mp hp).resolve_left hl
  refine ⟨π, S \ L, S \ P, P, L.card, Finset.card_sdiff_add_card_eq_card (lp.trans ps), ?_,
    Finset.sdiff_subset, fun x hx ↦ h.ordinary_degree (Finset.mem_sdiff.mp hx).2,
    (Finset.card_le_card reps).trans Finset.card_image_le, h.used_sub, ?_, h.used_card.ge,
    PairFold.enough h dis big leftover, PairFold.child_valid h v loc, h.edges,
    fun _ _ _ _ ↦ PairFold.collide h⟩
  · intro x hx
    obtain ⟨hs,hp⟩ := Finset.mem_sdiff.mp hx
    exact Finset.mem_sdiff.mpr ⟨hs,fun hl ↦ hp (lp hl)⟩
  · intro x hx
    exact Finset.mem_sdiff.mpr ⟨ps hx,fun ho ↦ (Finset.mem_sdiff.mp ho).2 hx⟩

end EG
