import Submission.Bip
import Submission.Blueprint
import Submission.Bridges
import Submission.Clusters
import Submission.Inside
import Submission.Return
import Submission.Weight

/-! Charging the removal of a vertex set to its order. A local router pays
for all internal edges first, using some edges of the complement. The edges
still incident to the set then form one bipartite graph. -/

namespace EG
open SimpleGraph Finset
variable {V : Type*} [Fintype V]

/-- Fixed vertex budget, allowing for the terminal scale below the routing threshold. -/
def peelRate : ℕ := max (3 * cutoff) (39 * 256)

open Classical in
private theorem finish_cross {G : SimpleGraph V} {A W : Finset V} {E : Finset (Sym2 V)}
    {b : ℕ} (hin : inside G A ⊆ E) (hG : E ⊆ G.edgeFinset) (hp : Pack E b)
    (hA : A ⊆ W) (hN : ∀ a ∈ A, ∀ v, G.Adj a v → v ∈ W) :
    ∃ F ⊆ G.edgeFinset, Pack F (b + 2*W.card) ∧
      ∀ e ∈ G.edgeFinset, (∃ v ∈ e, v ∈ A) → e ∈ F := by
  classical
  let C := (G.edgeFinset \ E).filter fun e => ∃ v ∈ e, v ∈ A
  let K := fromEdgeSet (C : Set (Sym2 V))
  have sub : C ⊆ G.edgeFinset \ E := filter_subset ..
  have get (f : Fintype K.edgeSet) : @SimpleGraph.edgeFinset V K f = C := by
    ext e
    simp only [mem_edgeFinset, K, edgeSet_fromEdgeSet, Set.mem_sdiff, mem_coe, Sym2.mem_diagSet]
    exact and_iff_left_of_imp (fun h => G.not_isDiag_of_mem_edgeFinset (mem_sdiff.mp (sub h)).1)
  have hmem {a v : V} (h : K.Adj a v) : s(a,v) ∈ C :=
    (get _) ▸ (mem_edgeFinset.mpr (K.mem_edgeSet.mpr h))
  have pC : Pack C (2*W.card) := by
    convert bipPack_two K W A ?_ ?_ using 1
    · exact (get _).symm
    · intro e he v hv
      rw [get _] at he
      obtain ⟨he', a, hae, ha⟩ := mem_filter.mp he
      obtain ⟨b, rfl⟩ := Sym2.mem_iff_exists.mp hae
      have hab := G.mem_edgeSet.mp (mem_edgeFinset.mp (mem_sdiff.mp he').1)
      rcases Sym2.mem_iff.mp hv with rfl | rfl
      · exact hA ha
      · exact hN a ha _ hab
    · intro x y hxy
      obtain ⟨he, a, hae, ha⟩ := mem_filter.mp (hmem hxy)
      obtain ⟨heG, heE⟩ := mem_sdiff.mp he
      have notBoth (hx : x ∈ A) (hy : y ∈ A) : False :=
        heE (hin (mem_filter.mpr ⟨heG, fun z hz => (Sym2.mem_iff.mp hz).elim (· ▸ hx) (· ▸ hy)⟩))
      refine ⟨notBoth, fun h => ?_⟩
      rcases Sym2.mem_iff.mp hae with rfl | rfl
      · exact ha
      · contradiction
  refine ⟨E ∪ C, union_subset hG (sub.trans sdiff_subset),
    Pack.union hp pC (disjoint_sdiff.mono_right sub), ?_⟩
  intro e he ha
  by_cases h : e ∈ E
  · exact mem_union_left _ h
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨he, h⟩, ha⟩)

open Classical in
/-- Pay for every edge incident to a nonempty subset `A` of the light set `S`.
Only additional edges of the original graph are used for closing paths. -/
theorem peel (G : SimpleGraph V) (S W : Finset V) (hs : S.Nonempty) (hSW : S ⊆ W)
    (hN : ∀ a ∈ S, ∀ v, G.Adj a v → v ∈ W) (hW : W.card ≤ 3*S.card)
    (hw : (∑ x ∈ S, wt G x) < 1) :
    ∃ A ⊆ S, A.Nonempty ∧ ∃ F ⊆ G.edgeFinset, Pack F (peelRate*A.card) ∧
      ∀ e ∈ G.edgeFinset, (∃ v ∈ e, v ∈ A) → e ∈ F := by
  classical
  by_cases hbig : cutoff ≤ S.card
  · obtain ⟨k, hk, high⟩ := largeScale G S W hN hbig hw
    obtain ⟨R⟩ := makeRouters G W S k hk hSW hW high
    obtain ⟨B⟩ := makeBridges R hk
    obtain ⟨E, hin, hG, hp⟩ := closeInside B (fun P => by
      obtain ⟨D⟩ := blueprint P
      exact returns P D hk hW)
    have hAS := B.subT.trans R.terminals
    obtain ⟨F, hF, pF, paid⟩ := finish_cross hin hG hp (hAS.trans hSW) (fun a ha => hN a (hAS ha))
    have hsize := B.sizeA
    have hne : 0 < B.A.card := by have := hs.card_pos; omega
    refine ⟨B.A, hAS, card_pos.mp hne, F, hF, pF.mono ?_, paid⟩
    calc
      33*S.card + 2*W.card ≤ 39*S.card := by omega
      _ ≤ 39*(256*B.A.card) := Nat.mul_le_mul_left _ hsize
      _ = (39*256)*B.A.card := (Nat.mul_assoc ..).symm
      _ ≤ _ := Nat.mul_le_mul_right _ (le_max_right ..)
  · let F := G.edgeFinset.filter fun e => ∃ v ∈ e, v ∈ S
    have hF : F ⊆ G.edgeFinset := filter_subset ..
    have bound : F ⊆ (S ×ˢ W).image (fun p => s(p.1,p.2)) := by
      intro e he
      obtain ⟨heG, a, hae, ha⟩ := mem_filter.mp he
      obtain ⟨b, rfl⟩ := Sym2.mem_iff_exists.mp hae
      have hb := hN a ha b (G.mem_edgeSet.mp (mem_edgeFinset.mp heG))
      exact mem_image.mpr ⟨(a,b), mem_product.mpr ⟨ha,hb⟩, rfl⟩
    have hsmall : W.card ≤ 3*cutoff := hW.trans (Nat.mul_le_mul_left _ (Nat.le_of_not_ge hbig))
    refine ⟨S, Subset.rfl, hs, F, hF, (Bip.singles F (fun _ he =>
      G.not_isDiag_of_mem_edgeFinset (hF he))).mono ?_, fun _ he h => mem_filter.mpr ⟨he,h⟩⟩
    calc
      F.card ≤ _ := card_le_card bound
      _ ≤ (S ×ˢ W).card := card_image_le
      _ = W.card * S.card := (card_product ..).trans (Nat.mul_comm ..)
      _ ≤ _ := Nat.mul_le_mul_right _ (hsmall.trans (le_max_left ..))

end EG
