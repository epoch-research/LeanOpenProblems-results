import Submission.ClosureBatch

/-! # Deterministic two-reservoir closure

Partition the nonreserved exterior into two batches, not three. Edges `X–X`
and `X–B` can be decomposed *together* on `X ∪ B` and closed in `A`.
The second batch is `X–A` on `X ∪ A`, closed in `B`. Hence one spoke per
potential end per reservoir suffices, including for senders in `X`.
-/

namespace EG.Closure
open Finset
noncomputable section
variable {V : Type*} [DecidableEq V]

/-- A partition of the finite support, not of the ambient type. -/
structure Split (S X A B : Finset V) : Prop where
  cover : S = X ∪ A ∪ B
  xa : Disjoint X A
  xb : Disjoint X B
  ab : Disjoint A B

namespace Split
variable {S X A B : Finset V} (h : Split S X A B)
include h

theorem awayA : Disjoint (X ∪ B) A := disjoint_union_left.mpr ⟨h.xa,h.ab.symm⟩
theorem awayB : Disjoint (X ∪ A) B := disjoint_union_left.mpr ⟨h.xb,h.ab⟩
theorem supportA : X ∪ B ⊆ S := h.cover ▸ union_subset (subset_union_left.trans subset_union_left) subset_union_right
theorem supportB : X ∪ A ⊆ S := h.cover ▸ subset_union_left

end Split

/-- The supplied spoke assignment. `oriented` rules out using the same
unordered `A–B` edge in both directions. Inside each fan, the sender is outside
the target reservoir. Distinctness in a row is built into the finset of ports. -/
structure Spokes (E : Edges V) (X A B : Finset V) (c R : ℕ) where
  toA : Fan E (X ∪ B) A c R
  toB : Fan E (X ∪ A) B c R
  oriented : ∀ a ∈ A, ∀ b ∈ B, b ∈ toB.ports a → a ∉ toA.ports b

/-- Constructor in the original §D spoke counts: `2*c,c` at each `x` and `c`
at each reservoir sender. Lower bounds suffice; surplus choices are allowed.
The two functions are indexed by sender, one list for each destination reservoir. -/
def Spokes.ofLists {E : Edges V} {X A B : Finset V} {c R : ℕ} (pa pb : V → Finset V)
    (validA : ∀ x ∈ X ∪ B, ∀ u ∈ pa x, u ∈ A ∧ s(x,u) ∈ E)
    (validB : ∀ x ∈ X ∪ A, ∀ u ∈ pb x, u ∈ B ∧ s(x,u) ∈ E)
    (rowX : ∀ x ∈ X, 2*c ≤ (pa x).card ∧ c ≤ (pb x).card)
    (rowA : ∀ a ∈ A, c ≤ (pb a).card) (rowB : ∀ b ∈ B, c ≤ (pa b).card)
    (loadA : ∀ u ∈ A, ((X ∪ B).filter fun x => u ∈ pa x).card ≤ R)
    (loadB : ∀ u ∈ B, ((X ∪ A).filter fun x => u ∈ pb x).card ≤ R)
    (orient : ∀ a ∈ A, ∀ b ∈ B, b ∈ pb a → a ∉ pa b) : Spokes E X A B c R where
  toA := ⟨pa,validA,fun x hx => (mem_union.mp hx).elim
    (fun hm => (show c ≤ 2*c by omega).trans (rowX x hm).1) (rowB x),loadA⟩
  toB := ⟨pb,validB,fun x hx => (mem_union.mp hx).elim (fun hm => (rowX x hm).2) (rowA x),loadB⟩
  oriented := orient

namespace Spokes
variable {E : Edges V} {X A B : Finset V} {c R : ℕ} (s : Spokes E X A B c R)

theorem edges_disjoint (hab : Disjoint A B) : Disjoint s.toA.edges s.toB.edges := by
  apply disjoint_left.mpr; intro e ha hb
  obtain ⟨x,hx,u,hu,rfl⟩ := s.toA.mem_edges.mp ha
  obtain ⟨y,hy,v,hv,he⟩ := s.toB.mem_edges.mp hb
  have huA := (s.toA.reserve_valid hx hu).1
  have hvB := (s.toB.reserve_valid hy hv).1
  rcases Sym2.eq_iff.mp he with ⟨_,h⟩ | ⟨h,h'⟩
  · exact disjoint_left.mp hab huA (h ▸ hvB)
  · subst y; subst v
    exact s.oriented u huA x hvB ((s.toB.reserve_spec hy).1 hv) ((s.toA.reserve_spec hx).1 hu)

theorem pools_disjoint (HA HB : Edges V) (hab : Disjoint A B) :
    Disjoint (s.toA.edges ∪ within HA A) (s.toB.edges ∪ within HB B) :=
  disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨s.edges_disjoint hab,s.toA.disjoint_within (.inr hab)⟩,
    disjoint_union_right.mpr ⟨(s.toB.disjoint_within (.inr hab.symm)).symm,within_disjoint hab⟩⟩

end Spokes

omit [DecidableEq V] in
private theorem within_into {H E : Edges V} {Q T : Finset V} (he : within H Q ⊆ E) (hv : Q ⊆ T) :
    within H Q ⊆ within E T := by
  classical
  intro e hm; exact mem_filter.mpr ⟨he hm,(mem_filter.mp hm).2.mono hv⟩

/-- **Exterior certificate.** Everything not paid for is supported in `A ∪ B`.
`HA` and `HB` may be different; only their internal edges need belong to `E`.
No hypothesis whatsoever on the residual reservoir graph is used here. -/
theorem coverExterior {E HA HB : Edges V} {S X A B : Finset V} {c C R : ℕ}
    (paths : BoundedEnds V c C) (hE : On E S) (h : Split S X A B) (s : Spokes E X A B c R)
    (hHA : within HA A ⊆ E) (hHB : within HB B ⊆ E) (rA : Router HA A R) (rB : Router HB B R) :
    ∃ D ⊆ E, On (E \ D) (A ∪ B) ∧
      Parts D (((C+c) * ((X ∪ B).card + (X ∪ A).card) : ℕ) : ℝ) := by
  classical
  let W := s.toA.edges ∪ s.toB.edges
  let block := W ∪ within E (A ∪ B)
  let K := E \ block
  let G := within K (X ∪ B)
  let F := K \ G
  have hGE : G ⊆ E := (within_sub ..).trans sdiff_subset
  have hFE : F ⊆ E := (sdiff_subset : F ⊆ K).trans sdiff_subset
  have gOn : On G (X ∪ B) := by
    intro x y he; exact ⟨(mem_within.mp he).2.1,(mem_within.mp he).2.2,(hE _ _ (hGE he)).2.2⟩
  have fOn : On F (X ∪ A) := by
    intro x y he; obtain ⟨hK,hout⟩ := mem_sdiff.mp he
    obtain ⟨he',hno⟩ := mem_sdiff.mp hK
    have hs := hE x y he'
    have ninner : ¬ (x ∈ A ∪ B ∧ y ∈ A ∪ B) := fun hm =>
      hno (mem_union_right _ (mem_within.mpr ⟨he',hm⟩))
    have nG : ¬ (x ∈ X ∪ B ∧ y ∈ X ∪ B) := fun hm => hout (mem_within.mpr ⟨hK,hm⟩)
    rw [h.cover] at hs; simp only [mem_union] at hs ninner nG ⊢; tauto
  let PA := s.toA.edges ∪ within HA A
  let PB := s.toB.edges ∪ within HB B
  have hPA : PA ⊆ block := union_subset (subset_union_left.trans subset_union_left)
    ((within_into hHA subset_union_left).trans subset_union_right)
  have hPB : PB ⊆ block := union_subset (subset_union_right.trans subset_union_left)
    ((within_into hHB subset_union_right).trans subset_union_right)
  have hW : W ⊆ E := union_subset s.toA.edges_sub s.toB.edges_sub
  have hblock : block ⊆ E := union_subset hW (within_sub ..)
  obtain ⟨dA⟩ := paths G _ gOn
  obtain ⟨dB⟩ := paths F _ fOn
  obtain ⟨D₁,hG,hD₁,p₁⟩ := closeBatch gOn h.awayA dA s.toA rA
  obtain ⟨D₂,hF,hD₂,p₂⟩ := closeBatch fOn h.awayB dB s.toB rB
  have ds : Disjoint K block := sdiff_disjoint
  have hd : Disjoint D₁ D₂ := by
    apply Disjoint.mono hD₁ hD₂
    exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨sdiff_disjoint.symm,ds.mono (within_sub ..) hPB⟩,
      disjoint_union_right.mpr ⟨(ds.mono (sdiff_subset : F ⊆ K) hPA).symm,s.pools_disjoint HA HB h.ab⟩⟩
  let D := D₁ ∪ D₂
  have hDE : D ⊆ E := union_subset (hD₁.trans (union_subset hGE (hPA.trans hblock)))
    (hD₂.trans (union_subset hFE (hPB.trans hblock)))
  have hKD : K ⊆ D := by
    intro e he; by_cases hg : e ∈ G
    · exact mem_union_left _ (hG hg)
    · exact mem_union_right _ (hF (mem_sdiff.mpr ⟨he,hg⟩))
  let unused := W \ D
  have hcost : unused.card ≤ c * (X ∪ B).card + c * (X ∪ A).card :=
    (card_le_card (sdiff_subset : unused ⊆ W)).trans ((card_union_le ..).trans
      (Nat.add_le_add s.toA.card_edges s.toB.card_edges))
  refine ⟨D ∪ unused,union_subset hDE (sdiff_subset.trans hW),?_,?_⟩
  · intro x y he
    obtain ⟨he',hout⟩ := mem_sdiff.mp he
    have hD : s(x,y) ∉ D := fun hd => hout (mem_union_left _ hd)
    have hW' : s(x,y) ∉ W := fun hw => hout (mem_union_right _ (mem_sdiff.mpr ⟨hw,hD⟩))
    have hi : s(x,y) ∈ within E (A ∪ B) := by
      by_contra hn
      exact hD (hKD (mem_sdiff.mpr ⟨he',by simpa only [block,mem_union,not_or] using And.intro hW' hn⟩))
    exact ⟨(mem_within.mp hi).2.1,(mem_within.mp hi).2.2,(hE x y he').2.2⟩
  · have p := Parts.union (sdiff_disjoint.symm : Disjoint D unused) (Parts.union hd p₁ p₂) (Parts.singles unused)
    apply p.mono
    exact_mod_cast (calc
      C * (X ∪ B).card + C * (X ∪ A).card + unused.card ≤ _ := Nat.add_le_add_left hcost _
      _ = (C+c) * ((X ∪ B).card + (X ∪ A).card) := by ring)

/-- **Deterministic closure with a parametric path partition.** At most
`2*(C+c)*|S|` additional pieces are needed beyond arbitrary cleanup on `A ∪ B`. -/
theorem twoReservoirClosure_of_boundedEnds {E H : Edges V} {S X A B : Finset V} {c C R : ℕ} {k : ℝ}
    (paths : BoundedEnds V c C) (hE : On E S) (h : Split S X A B) (s : Spokes E X A B c R)
    (hH : H ⊆ E) (rA : Router H A R) (rB : Router H B R)
    (cleanup : ∀ F : Edges V, On F (A ∪ B) → Parts F k) :
    Parts E (2 * ((C:ℝ) + c) * S.card + k) := by
  obtain ⟨D,hDE,hr,pD⟩ := coverExterior paths hE h s ((within_sub ..).trans hH) ((within_sub ..).trans hH) rA rB
  have p := Parts.union sdiff_disjoint (cleanup _ hr) pD
  rw [sdiff_union_of_subset hDE] at p
  apply p.mono
  have hn := Nat.mul_le_mul_left (C+c) (Nat.add_le_add (card_le_card h.supportA) (card_le_card h.supportB))
  have hn' : (((C+c)*((X ∪ B).card + (X ∪ A).card) : ℕ) : ℝ) ≤ 2 * ((C:ℝ)+c) * S.card := by
    calc
      _ ≤ (((C+c)*(S.card+S.card) : ℕ) : ℝ) := by exact_mod_cast hn
      _ = _ := by push_cast; ring
  linarith only [hn']

end
end EG.Closure
