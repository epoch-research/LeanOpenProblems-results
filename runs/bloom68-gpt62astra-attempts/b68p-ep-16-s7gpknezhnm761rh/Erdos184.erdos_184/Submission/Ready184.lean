import Submission.ReadyPass184
import Submission.ReadyRepair184
import Submission.ReadyJoin184

/-! # Ready ribbons with bounded endpoint and key loads

An uncovered edge after the first pass touches a full anchor. Its *other*
end may be active: in particular internal active–active ribbons cannot just
be trimmed and forgotten. Re-pair precisely the missing edges needed by a
nonfull active vertex, oriented with that side as anchors. All centers in
this second pass are permanently excluded from `keep`. -/
namespace EG184
set_option linter.style.openClassical false
open scoped Classical
set_option exponentiation.threshold 4096
universe u

namespace Readying
variable {V : Type u}

private theorem hit_pair (L : Finset V) (x y : V) : Hit L s(x,y) ↔ x ∈ L ∨ y ∈ L := by
  constructor
  · rintro ⟨v,hv,he⟩; rcases Sym2.mem_iff.mp he with rfl | rfl <;> simp [hv]
  · rintro (h | h)
    · exact ⟨x,h,Sym2.mem_mk_left ..⟩
    · exact ⟨y,h,Sym2.mem_mk_right ..⟩

private theorem enough_keep (N a b i j k n : ℕ) (ha : a ≤ 22*N) (hb : b ≤ 3*N)
    (hi : room*i ≤ 2*a) (hj : room*j ≤ 2*b) (hr : N ≤ 10^14*n) (hk : n ≤ k+i+j) : N ≤ 10^15*k := by
  norm_num [room] at hi hj hr ⊢; omega

end Readying
open Readying in
/-- Every rough partition with conceptual hubs has a ready subfamily. No
existence theorem for an earlier or later stage is assumed. -/
theorem ready_exists : ∃ t₀ : ℕ, ∀ {V : Type u} [Fintype V] {t : ℕ}, t₀ ≤ t →
    ∀ {J : Scene V t} {B : Smooth J} {P : Painted J B} {F : Fans J B P} (D : Rough F),
      Hubs D → Nonempty (Ready F) := by
  classical
  refine ⟨1,?_⟩
  intro V _ t ht J B P F D H
  let A := active J B.Z P.col
  let D₀ : Family F := ⟨D.rs,D.good,D.disj⟩
  have allE : D.singles ∪ ink D₀.rs = mainEdges F := D.allEdges
  have scale : t^500 ≤ J.U.card := (Nat.pow_le_pow_right ht (by decide : 500 ≤ 1000)).trans J.lo
  -- First excise each supplied bad regular trip. Exceptional ribbons do not split.
  obtain ⟨C,E,orig,_,cutEq,cutLen,cutSing⟩ := cut_family D₀ H.bad
  have csub : regularTrips C.rs ⊆ regularTrips D.rs := by
    intro a ha; rw [← regLists_set] at ha
    obtain ⟨q,hq,ha⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp ha)
    obtain ⟨p,hp,hs⟩ := orig q hq; exact in_regular (D := D₀) hp (reg_slice hs ha)
  obtain ⟨firstH⟩ := preferred_supply ht D H C csub
  obtain ⟨U⟩ := pass C firstH
  let X := full room U.T.rs
  let L := A \ X
  let K := (D.singles ∪ E) ∪ U.singles
  let Q := K ∪ ink U.T.rs
  have sE : E ⊆ mainEdges F := (show E ⊆ ink D₀.rs from cutEq ▸ Finset.subset_union_left).trans D₀.sub
  have sK : K ⊆ mainEdges F := Finset.union_subset (Finset.union_subset
    (allE ▸ Finset.subset_union_left) sE) (U.sub.trans C.sub)
  have c₁ (e : Sym2 V) (he : e ∈ mainEdges F) : e ∈ Q ∨ Hit X e := by
    rw [← allE,← cutEq] at he
    rcases Finset.mem_union.mp he with h | h
    · exact Or.inl (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
    rcases Finset.mem_union.mp h with h | h
    · exact Or.inl (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
    · exact (U.cover e h).imp (fun h => Finset.union_subset_union_left Finset.subset_union_right h) id
  have subX : X ⊆ A := full_on U.T (fun p hp => (U.T.good p hp).activeAnc)
  let M := (mainEdges F \ Q).filter (Hit L)
  have inM {e : Sym2 V} (he : e ∈ M) : e ∈ mainEdges F ∧ e ∉ Q ∧ Hit L e := by
    obtain ⟨h,h'⟩ := Finset.mem_filter.mp he; exact ⟨(Finset.mem_sdiff.mp h).1,(Finset.mem_sdiff.mp h).2,h'⟩
  have cross (x y : V) (he : s(x,y) ∈ M) : RoughBuild.Cross L X x y := by
    obtain ⟨hs,hm,hl⟩ := inM he
    have hx := (hit_pair X x y).mp ((c₁ _ hs).resolve_left hm)
    have h := (hit_pair L x y).mp hl
    dsimp only [L] at h ⊢; simp only [Finset.mem_sdiff] at h ⊢; unfold RoughBuild.Cross
    simp only [Finset.mem_sdiff]; tauto
  -- Only this bipartite cut needs repair. All centers of the repair paths
  -- lie in X; its full ends, conversely, can only belong to L.
  obtain ⟨C',K',anc,repairEq,repairLen,repairSing⟩ := repair_family (F := F) M
    (show Disjoint L X from Finset.sdiff_disjoint) (show L ⊆ A from Finset.sdiff_subset) subX
    (fun _ he => (inM he).1) cross
  obtain ⟨repairH⟩ := half_supply C' ht
  obtain ⟨W⟩ := pass C' repairH
  let Y := full room W.T.rs
  have subY : Y ⊆ L := full_on W.T fun p hp x hx => by
    obtain ⟨q,hq,h⟩ := W.origin p hp; exact anc q hq x (h.anc hx)
  have iM : ink W.T.rs ⊆ M := (slice_ink W.origin).trans (repairEq ▸ Finset.subset_union_right)
  have dj : Disjoint (ink U.T.rs) (ink W.T.rs) := Finset.disjoint_left.mpr fun _ hU hW =>
    (inM (iM hW)).2.1 (Finset.mem_union_right _ hU)
  obtain ⟨mentions,known,localOnly,conn,load⟩ := join_labels U.T W.T U.labels W.labels dj
  let rs := U.T.rs ++ W.T.rs
  let singles := K ∪ (K' ∪ W.singles)
  let keep := (J.S ∩ A) \ (X ∪ Y)
  have cov (x : V) (hx : x ∈ keep) (y : V) (he : s(x,y) ∈ mainEdges F) : s(x,y) ∈ singles ∪ ink rs := by
    obtain ⟨hs,hnot⟩ := Finset.mem_sdiff.mp hx
    have free : x ∉ X ∧ x ∉ Y := by simpa using hnot
    have xl : x ∈ L := Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hs).2,free.1⟩
    change _ ∈ (K ∪ (K' ∪ W.singles)) ∪ ink (U.T.rs ++ W.T.rs); rw [ink_append]
    by_cases hq : s(x,y) ∈ Q
    · exact Finset.union_subset_union Finset.subset_union_left Finset.subset_union_left hq
    have hm : s(x,y) ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨he,hq⟩,
      (hit_pair L x y).mpr (Or.inl xl)⟩
    have yX : y ∈ X := ((hit_pair X x y).mp ((c₁ _ he).resolve_left hq)).resolve_left free.1
    have no : ¬ Hit Y s(x,y) := fun h => (Finset.mem_sdiff.mp (subY (((hit_pair Y x y).mp h).resolve_left free.2))).2 yX
    rw [← repairEq] at hm; rcases Finset.mem_union.mp hm with h | h
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ h))
    · exact Finset.union_subset_union (Finset.subset_union_right.trans Finset.subset_union_right) Finset.subset_union_right
        ((W.cover _ h).resolve_right no)
  have baseLen : D₀.rs.length ≤ 20*J.U.card := D.npath
  have few := H.few; have ul := U.length; have wl := W.length
  have a : U.T.rs.length ≤ 22*J.U.card := by omega
  have b : W.T.rs.length ≤ 3*J.U.card := by omega
  have rich : J.U.card ≤ 10^15*keep.card := by
    apply enough_keep J.U.card _ _ X.card Y.card _ (J.S ∩ A).card a b (full_small ..) (full_small ..) P.rich
    have h := Finset.card_sdiff_add_card_inter (J.S ∩ A) (X ∪ Y)
    have := (Finset.card_le_card (show (J.S ∩ A) ∩ (X ∪ Y) ⊆ X ∪ Y from Finset.inter_subset_right)).trans (Finset.card_union_le ..)
    dsimp only [keep]; omega
  have cardS : singles.card ≤ 1000*J.U.card := by
    have h₁ := Finset.card_union_le D.singles E
    have h₂ := Finset.card_union_le (D.singles ∪ E) U.singles
    have h₃ := Finset.card_union_le K' W.singles
    have h₄ := Finset.card_union_le K (K' ∪ W.singles)
    have := D.nsing; have := U.count; have := W.count
    dsimp only [singles,K] at *; omega
  have subM : M ⊆ mainEdges F := fun _ hm => (inM hm).1
  have subS : singles ⊆ mainEdges F := Finset.union_subset sK (Finset.union_subset
    ((show K' ⊆ M from repairEq ▸ Finset.subset_union_left).trans subM) (W.sub.trans C'.sub))
  refine ⟨{
    rs := rs
    singles := singles \ ink rs
    keep := keep
    good := fun p hp => (List.mem_append.mp hp).elim (U.T.good p) (W.T.good p)
    disj := disj_append U.T.disj W.T.disj dj
    spare := Finset.sdiff_disjoint
    sub := Finset.sdiff_subset.trans subS
    safe := Finset.sdiff_subset
    rich := rich
    cov := ?_
    npath := ?_
    nsing := (Finset.card_le_card Finset.sdiff_subset).trans cardS
    ends := ?_
    mentions := mentions
    known := known
    localOnly := localOnly
    conn := conn
    load := load }⟩
  · intro x hx y he; change _ ∈ (singles \ ink rs) ∪ ink rs
    by_cases h : s(x,y) ∈ ink rs
    · exact Finset.mem_union_right _ h
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp (cov x hx y he)).resolve_right h,h⟩)
  · simp only [rs,List.length_append]; omega
  · intro x; change cnt (U.T.rs++W.T.rs) x ≤ cap184; rw [cnt_append]
    exact (Nat.add_le_add (U.ends x) (W.ends x)).trans (by decide)

end EG184
