import Submission.Construction.PBGraph
import Submission.Construction.PBQuota
import Submission.Algebraic.BCCaterpillar

/-! An edge indexing convenient for the credit certificate. The old spine
and leaf edges in `BC.Caterpillar` index **links**, not private edges. The
index below enumerates bijectively the ordered edges of `PBase`. -/
namespace PP.PB
open Finset Fintype BC.Caterpillar
noncomputable section
open Classical

abbrev LinkId (n d : ℕ) := Fin n ⊕ Fin (roots n d)
abbrev EdgeId (k n d : ℕ) := Fin (n+1) ⊕ (LinkId n d × Fin k)

def linkOf {n d : ℕ} : LinkId n d → Link
  | .inl i => .spine i.val
  | .inr r => let z := (equivFin (Leaf n d)).symm r; .arm z.1 z.2

variable {k n d : ℕ}

@[simp] theorem schedule_hub (i : ℕ) : i∈(schedule k n d).hubs ↔ i<n+1 := by simp [schedule,Page.hubs]

theorem linkOf_mem (k : ℕ) (z : LinkId n d) : linkOf z∈(schedule k n d).links := by
  cases z with
  | inl i => simp [linkOf,schedule]
  | inr r =>
    let a := (equivFin (Leaf n d)).symm r
    change Link.arm a.1 a.2 ∈ _; rw [PL.has_arm,schedule_hub]
    exact ⟨a.1.isLt,by change a.2.val<arms n d a.1; rw [arms_eq]; exact a.2.isLt⟩

theorem linkOf_cover {l : Link} (hl : l∈(schedule k n d).links) : ∃ z : LinkId n d, linkOf z=l := by
  cases l with
  | spine i => exact ⟨.inl ⟨i,by simpa [schedule] using hl⟩,rfl⟩
  | arm i j =>
    obtain ⟨hi,hj⟩ := (PL.has_arm ..).mp hl
    let v : Fin (n+1) := ⟨i,(schedule_hub _).mp hi⟩
    let a : Leaf n d := ⟨v,j,by rw [← arms_eq]; exact hj⟩
    exact ⟨.inr (equivFin (Leaf n d) a),congrArg (fun z : Leaf n d => Link.arm z.1 z.2) ((equivFin (Leaf n d)).symm_apply_apply a)⟩

def arc : EdgeId k n d → Pos × Pos
  | .inl i => (.hub i,.direct i)
  | .inr (z,s) => ((linkOf z).atPos k s, (linkOf z).atPos k (s.val+1))

theorem arc_mem (j : EdgeId k n d) : arc j∈(schedule k n d).edges := by
  rcases j with i|⟨z,s⟩
  · exact mem_union_left _ (mem_image_of_mem _ ((schedule_hub _).mpr i.isLt))
  · exact mem_union_right _ (mem_biUnion.mpr ⟨_,linkOf_mem k z,mem_image_of_mem _ (mem_range.mpr s.isLt)⟩)

def edgeIndex (j : EdgeId k n d) : (schedule k n d).edges := ⟨arc j,arc_mem j⟩

theorem edgeIndex_bijective (hk : 2≤k) : Function.Bijective (edgeIndex (k:=k) (n:=n) (d:=d)) := by
  apply (Fintype.bijective_iff_surjective_and_card _).mpr; constructor
  · rintro ⟨e,he⟩; rcases mem_union.mp he with h|h
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact ⟨.inl ⟨i,(schedule_hub _).mp hi⟩,rfl⟩
    · obtain ⟨l,hl,h⟩ := mem_biUnion.mp h; obtain ⟨s,hs,rfl⟩ := mem_image.mp h
      obtain ⟨z,rfl⟩ := linkOf_cover hl
      exact ⟨.inr (z,⟨s,mem_range.mp hs⟩),rfl⟩
  · have card := PS.page_edge_card (T:=schedule k n d) hk (Nat.succ_pos _)
    simp only [EdgeId,LinkId,card_sum,card_prod,Fintype.card_fin,Fintype.card_coe,card,roots_eq,schedule_e]; ring

/-- With the true vertex support and true graph edges there is no slack in
these capacity and demand parameters. -/
abbrev cap (k n d : ℕ) := n+1+(k-1)*(n+1+d)
abbrev demand (k n d : ℕ) := n+1+k*(n+1+d)

theorem cap_add (hk : 0<k) (n d : ℕ) : cap k n d+(n+1+d)=demand k n d := by
  have eq := congrArg (fun z => z*(n+1+d)) (Nat.sub_add_cancel hk : k-1+1=k)
  simpa only [Nat.add_mul,Nat.one_mul,cap,demand,add_assoc] using congrArg (n+1+·) eq

theorem interior_card {T : Page} (h : T.lo<T.hi) (hk : 0<T.k) : T.interiors.card=T.a := by
  have size := PL.size_page h hk
  have parts := Fintype.card_congr (supportEquiv T)
  simp only [Vtx,BC.Vertex,Fintype.card_sum,Fintype.card_fin,Fintype.card_coe,size,PL.card_roots T h] at parts
  have mul := congrArg (· * T.p) (Nat.sub_add_cancel hk : T.k-1+1=T.k)
  rw [Nat.add_mul,Nat.one_mul] at mul; unfold Page.a; unfold Page.e at parts; omega

end
end PP.PB
