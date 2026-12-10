import Submission.EG184.PaymentSetup
import Submission.EG184.PaymentMain
import Submission.EG184.BulkJob

/-! # Wrapping main paths with two fresh spokes

The oriented spent-spoke table records the exact new edges. Its first
projection is charged to actual path ends, its second projection is the
endpoint multiset for routing. A one-edge path needs no spokes. On a long
path we also exclude the first tip when choosing the second, avoiding any
need to erase a loop or account for an unused part of a connector.
-/

open SimpleGraph Finset Research184.PathPartition
namespace EG184.Payment
variable {V : Type*} [Fintype V] {G J : SimpleGraph V} {k : ℕ} {B : Finset V}

def undart (p : V × V) : Sym2 V := s(p.1,p.2)

def pathEnds (D : Multiset (Piece G)) : Multiset V := starts D + finishes D

omit [Fintype V] in
private theorem pathEnds_cons (P : Piece G) (D : Multiset (Piece G)) :
    pathEnds (P ::ₘ D) = P.start ::ₘ P.finish ::ₘ pathEnds D := by
  simp [pathEnds, starts, finishes, Multiset.cons_swap]

open Classical in
/-- The reserved table bounds the load of the actual requests at both ends. -/
theorem tip_count (s : Access J k B) (T : Finset (V × V))
    (ht : ∀ p ∈ T, p.2 ∈ s.pick p.1) (x : V) :
    (T.val.map Prod.snd).count x ≤ 2*k^50 := by
  classical
  rw [Multiset.count_map, ← filter_val, card_val]
  apply le_trans _ (s.cap x)
  apply card_le_card_of_injOn Prod.fst
  · rintro ⟨y,z⟩ h
    obtain ⟨hm,rfl⟩ := mem_filter.mp h
    exact mem_column.mpr (ht _ hm)
  · rintro ⟨y,z⟩ h ⟨u,v⟩ h' he
    exact Prod.ext he ((mem_filter.mp h).2.symm.trans (mem_filter.mp h').2)

/-- Orientation is unambiguous (only the second vertex is in the bin). -/
theorem spent_set (s : Access J k B) (T : Finset (V × V)) (ht : ∀ p ∈ T, p.2 ∈ s.pick p.1) :
    ∃ C ⊆ s.spokes, C.val = T.val.map undart := by
  classical
  refine ⟨T.image undart,?_,image_val_of_injOn ?_⟩
  · intro e he
    obtain ⟨p,hp,rfl⟩ := mem_image.mp he
    exact s.mem_spokes.mpr ⟨_,_,ht p hp,rfl⟩
  · rintro ⟨y,x⟩ h ⟨v,u⟩ h' he
    rcases Sym2.eq_iff.mp he with ha|ha
    · exact Prod.ext ha.1 ha.2
    · exact ((s.valid (ht _ h)).1 (ha.1 ▸ (s.valid (ht _ h')).2.1)).elim

open Classical in
private theorem fresh_tip (s : Access J k B) (T : Finset (V × V)) (y z : V)
    (hy : y ∉ B) (hr : (T.val.map Prod.fst).count y ≤ 3) :
    ∃ x ∈ s.pick y, (y,x) ∉ T ∧ x ≠ z := by
  classical
  let R := (T.filter (fun p ↦ y = p.1)).image Prod.snd
  rw [Multiset.count_map, ← filter_val, card_val] at hr
  have hR : R.card ≤ 3 := card_image_le.trans hr
  have hl : (insert z R).card < (s.pick y).card := by
    have := card_insert_le z R; rw [s.ten y hy]; omega
  obtain ⟨x,hx,hno⟩ := exists_mem_notMem_of_card_lt_card hl
  refine ⟨x,hx,fun h ↦ hno (mem_insert_of_mem (mem_image.mpr ⟨(y,x),mem_filter.mpr ⟨h,rfl⟩,rfl⟩)),
    fun h ↦ hno (mem_insert.mpr (.inl h))⟩

/-- The supported walk `a -- main -- b` is simple and has exactly the two
chosen tips in the bin. Return all the equations used by the scheduler. -/
private theorem wrap_one (s : Access J k B) (P : Piece G) (avoid : ∀ z ∈ P.walk.support, z ∉ B)
    {a b : V} (ha : a ∈ s.pick P.start) (hb : b ∈ s.pick P.finish) (hab : a ≠ b) :
    ∃ j : Job V, j.Fits B ∧ j.segs.length = 1 ∧ j.ends = {a} + {b} ∧
      j.edges = P.edges + {s(P.start,a)} + {s(P.finish,b)} := by
  classical
  let p := P.walk.mapLe (show G ≤ ⊤ from le_top)
  have hp : p.IsPath := P.simple.mapLe le_top
  have miss {z : V} (hz : z ∈ B) : z ∉ p.support :=
    fun hm ↦ avoid z (by simpa [p] using hm) hz
  have h₁ : (⊤ : SimpleGraph V).Adj a P.start := (s.valid ha).2.2.symm.ne
  have h₂ : (⊤ : SimpleGraph V).Adj P.finish b := (s.valid hb).2.2.ne
  let w := Walk.cons h₁ (p.concat h₂)
  have hw : w.IsPath := (hp.concat (miss (s.valid hb).2.1) h₂).cons (by
    simpa only [Walk.support_concat,List.mem_append,List.mem_singleton,not_or] using
      And.intro (miss (s.valid ha).2.1) hab)
  let Q : Segment V := ⟨a,b,w,hw⟩
  let j : Job V := { segs := [Q], ne := by simp, long := by
                       intro t ht; obtain rfl := List.mem_singleton.mp ht
                       simp [Q,w,Walk.length_cons, Walk.length_concat]
                     simple := by simpa [Q] using hw.support_nodup }
  refine ⟨j,?_,rfl,by simp [j,Job.ends,Q],?_⟩
  · intro t ht; obtain rfl := List.mem_singleton.mp ht
    refine ⟨(s.valid ha).2.1,(s.valid hb).2.1,?_⟩
    intro z hz hzB
    change z ∈ w.support at hz
    simp only [w,Walk.support_cons, Walk.support_concat,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hz
    exact hz.elim Or.inl (fun h ↦ .inr (h.resolve_left (miss hzB)))
  · have hje : j.edges = Q.edges := by simp [j,Job.edges]
    rw [hje]
    change (w.edges : Multiset (Sym2 V)) = (P.walk.edges : Multiset (Sym2 V)) + {s(P.start,a)} + {s(P.finish,b)}
    rw [Walk.edges_cons,Walk.edges_concat,List.concat_eq_append,← Multiset.cons_coe,
        ← Multiset.coe_add,Multiset.coe_singleton,Sym2.eq_swap (a := a) (b := P.start), ← Multiset.singleton_add]
    simp only [p,Walk.edges_mapLe_eq_edges]; ac_rfl

structure Wrapping (s : Access J k B) (D : Multiset (Piece G)) where
  jobs : List (Job V)
  darts : Finset (V × V)
  singles : Multiset (Sym2 V)
  chosen : ∀ p ∈ darts, p.2 ∈ s.pick p.1
  rowBound : darts.val.map Prod.fst ≤ pathEnds D
  targets : jobEnds jobs = darts.val.map Prod.snd
  fits : ∀ j ∈ jobs, j.Fits B
  one : ∀ j ∈ jobs, j.segs.length = 1
  exactEdges : jobEdges jobs + singles = used D + darts.val.map undart
  price : singles.card + jobs.length ≤ D.card

open Classical in
/-- Allocate spokes in the bounded-endpoint partition, charging each spoke
once at its origin. Even after excluding the opposite tip, ten choices suffice. -/
theorem exists_wrapping (s : Access J k B) (D : Multiset (Piece G))
    (avoid : ∀ P ∈ D, P.start ≠ P.finish ∧ ∀ z ∈ P.walk.support, z ∉ B)
    (hend : ∀ v, (pathEnds D).count v ≤ 3) : Nonempty (Wrapping s D) := by
  classical
  induction D using Multiset.induction with
  | empty =>
    exact ⟨{ jobs := [], darts := ∅, singles := 0, chosen := by simp, rowBound := by simp,
             targets := by simp [Bulk.jobEnds_nil], fits := by simp, one := by simp,
             exactEdges := by simp [Bulk.jobEdges_nil,used], price := by simp }⟩
  | cons P D ih =>
    have hle : pathEnds D ≤ pathEnds (P ::ₘ D) := by
      rw [pathEnds_cons]
      exact (Multiset.le_cons_self ..).trans (Multiset.le_cons_self ..)
    have htail (v : V) := (Multiset.count_le_of_le v hle).trans (hend v)
    obtain ⟨w⟩ := ih (fun t ht ↦ avoid t (Multiset.mem_cons_of_mem ht)) htail
    obtain ⟨hne,hm⟩ := avoid P (Multiset.mem_cons_self ..)
    by_cases short : P.walk.length ≤ 1
    · refine ⟨{ w with singles := P.edges + w.singles, rowBound := w.rowBound.trans hle,
                       exactEdges := ?_, price := ?_ }⟩
      · rw [used_cons]
        calc jobEdges w.jobs + (P.edges + w.singles) = P.edges + (jobEdges w.jobs + w.singles) := by ac_rfl
             _ = _ := by rw [w.exactEdges]; ac_rfl
      · have hcard : P.edges.card = P.walk.length := by simp [Piece.edges]
        have := w.price
        rw [Multiset.card_add, Multiset.card_cons,hcard]; omega
    · have choose (y z : V) (hy : y ∉ B) := fresh_tip s w.darts y z hy
          ((Multiset.count_le_of_le y w.rowBound).trans (htail y))
      obtain ⟨a,ha,haf,_⟩ := choose _ P.start (hm _ P.walk.start_mem_support)
      obtain ⟨b,hb,hbf,hba⟩ := choose _ a (hm _ P.walk.end_mem_support)
      obtain ⟨j,hj,ho,he,hed⟩ := wrap_one s P hm ha hb hba.symm
      let T₁ := w.darts.cons (P.finish,b) hbf
      have haf' : (P.start,a) ∉ T₁ := fun h ↦ (mem_cons.mp h).elim (fun e ↦ hne (congrArg Prod.fst e)) haf
      let T := T₁.cons (P.start,a) haf'
      have hval : T.val = (P.start,a) ::ₘ (P.finish,b) ::ₘ w.darts.val := rfl
      refine ⟨⟨j::w.jobs,T,w.singles,?_,?_,?_,?_,?_,?_,?_⟩⟩
      · intro p hp
        rcases mem_cons.mp hp with rfl|hp
        · exact ha
        rcases mem_cons.mp hp with rfl|hp
        · exact hb
        · exact w.chosen _ hp
      · simp only [hval,Multiset.map_cons,pathEnds_cons,Multiset.cons_le_cons_iff]
        exact w.rowBound
      · rw [Bulk.jobEnds_cons,he,w.targets,hval]
        simp [Multiset.singleton_add]
      · intro i hi; exact (List.mem_cons.mp hi).elim (fun e ↦ e ▸ hj) (w.fits _)
      · intro i hi; exact (List.mem_cons.mp hi).elim (fun e ↦ e ▸ ho) (w.one _)
      · rw [Bulk.jobEdges_cons,add_assoc, w.exactEdges,hed,hval,used_cons]
        simp only [Multiset.map_cons]
        simp only [undart, ← Multiset.singleton_add]; ac_rfl
      · have := w.price; simp only [List.length_cons, Multiset.card_cons]; omega

end EG184.Payment
