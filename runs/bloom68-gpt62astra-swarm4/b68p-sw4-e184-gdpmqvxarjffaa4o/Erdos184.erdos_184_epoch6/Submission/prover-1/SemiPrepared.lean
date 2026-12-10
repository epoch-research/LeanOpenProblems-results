import Submission.SemiBlocks
import Submission.SemiCross
import Submission.SemiColors
import Submission.SemiVirtual
import Submission.SemiCompose
import Submission.SemiFresh

/-! An almost-full set of high-degree marked vertices supports a small-label robust router. -/

namespace Erdos184.Semi
open SimpleGraph Finset
open scoped Classical
set_option exponentiation.threshold 2000
set_option maxRecDepth 5000

private lemma route_pow {r : ℕ} (hr : 10 ≤ r) :
    r^460 + 2*r^640 < r^690 ∧ r^3 * ((4*r^3+8)+1) ≤ r^7 := by
  have hr0 : 0 < r := by omega
  have hr1 : 1 ≤ r^3 := Nat.one_le_pow _ _ hr0
  constructor
  · calc _ ≤ 3*r^640 := by have := Nat.pow_le_pow_right hr0 (by decide : 460 ≤ 640); omega
         _ < r*r^640 := Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos hr0 _)
         _ = r^641 := (pow_succ' r 640).symm
         _ ≤ _ := Nat.pow_le_pow_right hr0 (by decide)
  · have hK : 9 ≤ r^3 := (Nat.pow_le_pow_left hr 3).trans' (by decide)
    calc _ ≤ r^3 * (r*r^3) := by gcongr; nlinarith [Nat.mul_le_mul_right (r^3) hr]
         _ = _ := by ring

/-- Place the ports among the nonspecial vertices of the blocks, and route using the local
atlases and the representatives of heavy links. -/
theorem region_router {V : Type*} [Fintype V] {G : SimpleGraph V} {A : Finset V} {r : ℕ}
    (X : RegionAtlas G A r) (C : CrossData G X.blocks r) (hr : 10 ≤ r) (B : Finset V)
    (hchoose : B ⊆ X.blocks.biUnion id) (hdis : Disjoint B (X.reserve ∪ C.reserve)) :
    Router G B (regionTag X.blocks C.J) r := by
  classical
  let R := X.reserve ∪ C.reserve
  intro u v hu hv hn hlabel Z U hz hU hdu hdv hres
  let S := R \ Z
  obtain ⟨i,hi,hui⟩ := mem_biUnion.mp (hchoose hu)
  obtain ⟨j,hj,hvj⟩ := mem_biUnion.mp (hchoose hv)
  let i' : ↥X.blocks := ⟨i,hi⟩; let j' : ↥X.blocks := ⟨j,hj⟩
  have hij := (regionTag_eq_iff C.J X.disj (i := i') (j := j') hui hvj).mp hlabel
  let allow := fun x => U.degree x ≤ r^640
  have hgood : ∀ x ∈ S, allow x := fun x hx => hres x (mem_sdiff.mp hx).2
  have cap : Z.card + 2*r^640 < r^690 :=
    lt_of_le_of_lt (Nat.add_le_add_right hz _) (route_pow hr).1
  have hL : ∀ p : ↥X.blocks, ∀ {u v}, u ∈ p.1 → v ∈ p.1 → allow u → allow v →
      Via (G\U) S u v (4*r^3+8) := by
    intro p a b ha hb hda hdb
    obtain ⟨L⟩ := X.atlas p.1 p.2
    exact inside_via (L.mono (show X.reserve ⊆ R from subset_union_left))
      (X.forks.mono subset_union_left) Z U cap hres ha hb hda hdb
  have hcross : ∀ i j : ↥X.blocks, C.J.Adj i j → ∃ a ∈ i.1, ∃ b ∈ j.1,
      a ∈ S ∧ b ∈ S ∧ (G\U).Adj a b := by
    intro i j h
    have d := X.disj _ i.2 _ j.2 (by simpa using h.ne)
    obtain ⟨a,ha,b,hb,haZ,hbZ,hab⟩ := fresh_link C hr h d Z U hz hU
    have hrsub : C.reserve \ Z ⊆ S := Finset.sdiff_subset_sdiff_left Z subset_union_right
    exact ⟨a,ha,b,hb,hrsub haZ,hrsub hbZ,hab⟩
  have p := via_chain C.J (fun i => i.val) S (G\U) allow _ hL hcross hgood hij hui hvj hdu hdv
  have subseq : B ⊆ Rᶜ := fun x hx => mem_compl.mpr (Finset.disjoint_left.mp hdis hx)
  have p' := p.mono_length (show Fintype.card (↥X.blocks) * (4*r^3+8+1) ≤ r^7 by
    simpa only [Fintype.card_coe] using ((Nat.mul_le_mul_right _ X.nblocks).trans (route_pow hr).2))
  obtain ⟨w,hw,hlo,hhi,hv⟩ := p'.finish (fun hh => (mem_compl.mp (subseq hu)) (mem_sdiff.mp hh).1)
    (fun hh => (mem_compl.mp (subseq hv)) (mem_sdiff.mp hh).1) hn
  refine ⟨w,hw,hlo,hhi,?_⟩
  intro x hx
  apply (hv x hx).imp_right <| Or.imp_right ?_
  intro hh
  obtain ⟨hxR,hxz⟩ := mem_sdiff.mp hh
  exact ⟨fun hxB => Finset.disjoint_left.mp hdis hxB hxR,hxz⟩

/-- Quantitative high-degree local decomposition infrastructure. Only the ports, labels,
weak-edge estimates and router are exported. -/
theorem prepared_exists {V : Type*} [Fintype V] (G : SimpleGraph V) (A : Finset V)
    (r : ℕ) (hr : 2^1000 ≤ r) (hnlo : r^1000 ≤ Fintype.card V)
    (hnhi : Fintype.card V ≤ 2*r^1000) (hsize : Fintype.card V ≤ 12*A.card)
    (hdeg : ∀ x ∈ A, (Fintype.card V)^9999 ≤ (G.degree x)^10000) :
    Nonempty (Prepared G A r) := by
  classical
  obtain ⟨X⟩ := regionAtlas_exists G A r hr hnlo hnhi hsize hdeg
  obtain ⟨C⟩ := crossData_exists G X.blocks r hr hnhi X.nblocks
  let T := X.blocks.biUnion id
  let D := X.reserve ∪ (C.reserve ∪ C.drop)
  let B := T \ D
  have hB : B ⊆ T := sdiff_subset
  have hsub : T ⊆ A := biUnion_subset.mpr X.ins
  have hmiss : (A \ B).card ≤ r^820 + (r^950+r^995) := by
    have h1 : A \ B ⊆ (A \ T) ∪ D := by dsimp [B]; grind
    have hcD := (card_union_le X.reserve (C.reserve ∪ C.drop)).trans (Nat.add_le_add X.rsize C.tiny)
    calc _ ≤ _ := card_le_card h1
         _ ≤ _ := card_union_le _ _
         _ ≤ _ := Nat.add_le_add X.missing hcD
  have hr' : 80 ≤ r := (show 80 ≤ 2^1000 by decide).trans hr
  have hr0 : 0 < r := by omega
  have h820 := Nat.pow_le_pow_right hr0 (by decide : 820 ≤ 995)
  have h950 := Nat.pow_le_pow_right hr0 (by decide : 950 ≤ 995)
  have hnum : 24*(A \ B).card ≤ Fintype.card V := calc
    24*(A \ B).card ≤ 72*r^995 := by omega
    _ ≤ r*r^995 := Nat.mul_le_mul_right _ (by omega)
    _ = r^996 := (pow_succ' r 995).symm
    _ ≤ r^1000 := Nat.pow_le_pow_right hr0 (by decide)
    _ ≤ _ := hnlo
  have hcards := card_sdiff_add_card_eq_card (hB.trans hsub)
  have hBD : Disjoint B D := sdiff_disjoint
  have hBR : Disjoint B (X.reserve ∪ C.reserve) :=
    hBD.mono_right (union_subset subset_union_left (subset_union_left.trans subset_union_right))
  refine ⟨⟨B,regionTag X.blocks C.J,hB.trans hsub,by omega,
    (card_tags_le C.J hB).trans X.nblocks,
    weakPair_from_cross C X.nblocks X.disj hB (hBD.mono_right (subset_union_right.trans subset_union_right)),
    region_router X C (by omega) B hB hBR⟩⟩

end Erdos184.Semi
