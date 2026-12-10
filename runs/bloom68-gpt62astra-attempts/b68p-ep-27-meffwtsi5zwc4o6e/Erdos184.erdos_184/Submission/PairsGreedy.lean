import Submission.PairsBasic

/-! The distance-two greedy bound in a partial quotient, and its application
to a maximum-cardinality feasible set of dropped labels. -/
namespace EG.PairFold

variable {B : ES} {F : Finset VS} {L g : VS} {π : ℕ → ℕ} {D : ℕ}

/-- Between two unused labels every quotient adjacency already existed in `B`.
In particular an exterior center retains the post-wedge bound in each free row. -/
private lemma untouched_neighbors (h : Feasible B F L π) {w : ℕ} (hw : w ∉ used L π) :
    Thin.nb (B.image (Sym2.map π)) w (g \ used L π) ⊆ Thin.nb B w g := by
  intro z hz
  obtain ⟨hu,he⟩ := Finset.mem_filter.mp hz
  obtain ⟨hg,hz⟩ := Finset.mem_sdiff.mp hu
  obtain ⟨a,b,hab,ha,hb⟩ := Lift.orient he
  exact Finset.mem_filter.mpr ⟨hg, h.singleton_fiber hw ha ▸ h.singleton_fiber hz hb ▸ hab⟩

/-- From a free `x`, the forbidden set consists of `x`, its neighbors, and
one free row at each neighbor. The whole degree of an exterior neighbor need
not be small. -/
lemma Feasible.find_mate (h : Feasible B F L π) (hg : g ∈ F) {x : ℕ} (hx : x ∈ g \ used L π)
    (cap : ∀ z ∈ F.biUnion id, deg B z ≤ D)
    (thin : ∀ w ∉ F.biUnion id, (Thin.nb B w g).card ≤ 1)
    (large : 1 + D + 2*D^2 < (g \ used L π).card) :
    ∃ y ∈ g \ used L π, x ≠ y ∧ s(x,y) ∉ B.image (Sym2.map π) ∧
      ∀ w, s(x,w) ∈ B.image (Sym2.map π) → s(y,w) ∉ B.image (Sym2.map π) := by
  let Q := B.image (Sym2.map π)
  let U := g \ used L π
  let N := Thin.nb Q x (verts Q)
  let H := N.biUnion (fun w ↦ Thin.nb Q w U)
  have nx : N.card ≤ D := (Thin.card_nb_le_deg ..).trans ((h.ordinary_degree (Finset.mem_sdiff.mp hx).2).trans
    (cap x (Finset.mem_biUnion.mpr ⟨g,hg,(Finset.mem_sdiff.mp hx).1⟩)))
  have row (w : ℕ) (hw : w ∈ N) : (Thin.nb Q w U).card ≤ 2*D := by
    by_cases inside : w ∈ F.biUnion id
    · exact (Thin.card_nb_le_deg ..).trans (h.group_degree cap inside)
    · have outside : w ∉ used L π := fun hu ↦ inside (h.used_sub hu)
      have one : (Thin.nb Q w U).card ≤ 1 :=
        (Finset.card_le_card (untouched_neighbors h outside)).trans (thin w inside)
      have pos : 0 < N.card := Finset.card_pos.mpr ⟨w,hw⟩
      omega
  have nh : H.card ≤ D*(2*D) := (Finset.card_biUnion_le_card_mul N _ (2*D) row).trans
    (Nat.mul_le_mul_right _ nx)
  have small : (insert x (N ∪ H)).card ≤ 1 + D + 2*D^2 := calc
    _ ≤ (N ∪ H).card + 1 := Finset.card_insert_le ..
    _ ≤ (D + D*(2*D)) + 1 := Nat.add_le_add_right ((Finset.card_union_le ..).trans (Nat.add_le_add nx nh)) _
    _ = _ := by ring
  obtain ⟨y,hy,avoid⟩ := Finset.exists_mem_notMem_of_card_lt_card (small.trans_lt large)
  have first {w : ℕ} (he : s(x,w) ∈ Q) : w ∈ N := Finset.mem_filter.mpr ⟨(Lift.ends_mem he).2,he⟩
  refine ⟨y,hy,fun eq ↦ avoid (Finset.mem_insert.mpr (Or.inl eq.symm)),
    fun he ↦ avoid (Finset.mem_insert_of_mem (Finset.mem_union_left _ (first he))), ?_⟩
  intro w h₁ h₂
  exact avoid (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨w, first h₁, Finset.mem_filter.mpr ⟨hy,flip h₂⟩⟩)))

/-- In a largest feasible matching, *every* group has at most `1+D+2D²`
vertices still free. In maximizing, the labels are drawn from the full groups,
not just from the edge support. -/
theorem maximal {S : VS} (v : Valid S B) (cap : ∀ z ∈ F.biUnion id, deg B z ≤ D)
    (thin : ∀ g ∈ F, ∀ w ∉ F.biUnion id, (Thin.nb B w g).card ≤ 1) :
    ∃ L π, Feasible B F L π ∧ ∀ g ∈ F, (g \ used L π).card ≤ 1 + D + 2*D^2 := by
  classical
  let pool := (F.biUnion id).powerset.filter (fun L ↦ ∃ π, Feasible B F L π)
  have zero : ∅ ∈ pool := Finset.mem_filter.mpr ⟨by simp, id, Feasible.empty v⟩
  obtain ⟨L,hL,best⟩ := pool.exists_max_image Finset.card ⟨∅,zero⟩
  obtain ⟨bound,π,h⟩ := Finset.mem_filter.mp hL
  refine ⟨L,π,h,?_⟩
  intro g hg; by_contra! large
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < (g \ used L π).card by omega)
  obtain ⟨y,hy,ne,nonadj,far⟩ := h.find_mate hg hx cap (thin g hg) large
  have h' := h.extend hg hx hy ne nonadj far
  have fresh : y ∉ L := fun hyl ↦ (Finset.mem_sdiff.mp hy).2 (Finset.mem_union_left _ hyl)
  have loc : y ∈ F.biUnion id := Finset.mem_biUnion.mpr ⟨g,hg,(Finset.mem_sdiff.mp hy).1⟩
  have mem : insert y L ∈ pool := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.insert_subset loc (Finset.mem_powerset.mp bound)), _, h'⟩
  have no := best _ mem
  rw [Finset.card_insert_of_notMem fresh] at no; omega

end EG.PairFold
