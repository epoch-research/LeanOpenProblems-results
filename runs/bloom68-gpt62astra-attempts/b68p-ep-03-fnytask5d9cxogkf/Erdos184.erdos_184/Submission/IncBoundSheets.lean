import Submission.IncBoundPrune

/-! The two matchings on a template: consecutive pairs of targets, and their
one-position cyclic shift. With distinct supplied row labels their union lifts to
an actual `EG.Circuit`, even for a template with just two targets. -/
namespace EG.IncTools
open Finset
variable {V : Type*}

/-- Flatten the blocks `(a,b)` of a matching to their ordered targets. -/
def ends : List (V × V) → List V
  | [] => []
  | i::l => i.1 :: i.2 :: ends l

/-- At most one target is lost when an arbitrary row list is divided into pairs. -/
theorem pair_list : ∀ l : List V, ∃ bs : List (V × V), ∃ tail : List V,
    ends bs ++ tail = l ∧ tail.length ≤ 1
  | [] => ⟨[],[],rfl,by simp⟩
  | [v] => ⟨[],[v],rfl,by simp⟩
  | v::u::l => by
    obtain ⟨bs,tail,hh,hn⟩ := pair_list l
    exact ⟨(v,u)::bs,tail,by simp [ends,hh],hn⟩

/-- The second matching goes from each block end to the next block start. -/
def seams (z : V) : List (V × V) → List (V × V)
  | [] => []
  | i::bs => (i.2,(ends bs).headD z) :: seams z bs

def shifted (dflt : V) (bs : List (V × V)) := seams ((ends bs).headD dflt) bs

private theorem ends_seams (z : V) (i : V × V) (bs : List (V × V)) :
    ends (seams z (i::bs)) = i.2 :: (ends bs ++ [z]) := by
  induction bs generalizing i with
  | nil => rfl
  | cons j bs ih =>
    change i.2 :: j.1 :: ends (seams z (j::bs)) = _
    rw [ih]; rfl

theorem ends_shifted (dflt : V) (bs : List (V × V)) :
    (ends (shifted dflt bs)).Perm (ends bs) := by
  cases bs with
  | nil => rfl
  | cons i bs =>
    change (ends (seams i.1 (i::bs))).Perm (ends (i::bs)); rw [ends_seams]
    exact List.perm_append_singleton i.1 (i.2::ends bs)

private def slots (z : V) : List V → List (V × V)
  | [] => []
  | a::l => (a,l.headD z) :: slots z l

private theorem fst_slots (z : V) (l : List V) : (slots z l).map Prod.fst = l := by
  induction l with | nil => rfl | cons a l ih => simp [slots,ih]

private theorem slots_perm (z : V) (bs : List (V × V)) :
    (slots z (ends bs)).Perm (bs ++ seams z bs) := by
  induction bs with
  | nil => rfl
  | cons i bs ih => exact (List.perm_cons_append_cons _ ih).cons i

variable [DecidableEq V]

/-- Every slot has its own distinct first target; in particular the two ordered-key
sets on one row are disjoint. -/
theorem key_disjoint (dflt : V) (bs : List (V × V)) (hn : (ends bs).Nodup) :
    Disjoint bs.toFinset (shifted dflt bs).toFinset := by
  let z := (ends bs).headD dflt
  have hslots : (slots z (ends bs)).Nodup := List.Nodup.of_map Prod.fst (by simpa only [fst_slots] using hn)
  have hd := (List.nodup_append.mp ((slots_perm z bs).nodup_iff.mp hslots)).2.2
  rw [Finset.disjoint_left]; intro i hi hi'
  exact hd i (List.mem_toFinset.mp hi) i (List.mem_toFinset.mp hi') rfl

theorem card_keys (dflt : V) (bs : List (V × V)) (hn : (ends bs).Nodup) :
    (bs.toFinset ∪ (shifted dflt bs).toFinset).card = (ends bs).length := by
  let z := (ends bs).headD dflt
  have hh : (slots z (ends bs)).toFinset = bs.toFinset ∪ (shifted dflt bs).toFinset := by
    ext i; simp only [List.mem_toFinset,mem_union,← List.mem_append]; exact (slots_perm z bs).mem_iff
  rw [← hh,List.toFinset_card_of_nodup (List.Nodup.of_map Prod.fst (by simpa only [fst_slots] using hn))]
  simpa only [List.length_map] using congrArg List.length (fst_slots z (ends bs))

/-- The endpoints of a turn, without its row label. -/
def tips (i : V × V) : Finset V := {i.1,i.2}

/-- The two original, unoriented edges of a labelled turn. -/
def turnEdges (i : V × V) (v : V) : Ed V := (tips i).image (fun y => s(v,y))

theorem turnEdges_card (i : V × V) (v : V) : (turnEdges i v).card ≤ 2 :=
  card_image_le.trans (card_insert_le .. |>.trans (by simp))

theorem mem_ends {bs : List (V × V)} {y : V} : y ∈ ends bs ↔ ∃ i ∈ bs.toFinset, y ∈ tips i := by
  induction bs with
  | nil => simp [ends]
  | cons i bs ih => simp only [ends,List.mem_cons,ih,List.toFinset_cons,mem_insert,exists_eq_or_imp]; simp [tips,or_assoc]

/-- Within a matching an endpoint identifies its turn uniquely. -/
theorem turn_unique {bs : List (V × V)} (hn : (ends bs).Nodup) {i j : V × V}
    (hi : i ∈ bs.toFinset) (hj : j ∈ bs.toFinset) {y : V} (hy : y ∈ tips i) (hy' : y ∈ tips j) : i = j := by
  induction bs with
  | nil => simp at hi
  | cons k bs ih =>
    have hk := List.nodup_cons.mp hn
    have hk' := List.nodup_cons.mp hk.2
    have hnmem (ha : y ∈ tips k) : y ∉ ends bs := by
      rcases (show y = k.1 ∨ y = k.2 by simpa [tips] using ha) with e | e
      · exact e ▸ fun h => hk.1 (List.mem_cons_of_mem _ h)
      · exact e ▸ hk'.1
    simp only [List.toFinset_cons,mem_insert] at hi hj
    rcases hi with rfl | hi <;> rcases hj with rfl | hj
    · rfl
    · exact (hnmem hy (mem_ends.mpr ⟨j,hj,hy'⟩)).elim
    · exact (hnmem hy' (mem_ends.mpr ⟨i,hi,hy⟩)).elim
    · exact ih hk'.2 hi hj

private def weave (f : V × V → V) (z : V) : List V → List V
  | [] => []
  | a::l => a :: f (a,l.headD z) :: weave f z l

omit [DecidableEq V] in
private theorem weave_perm (f : V × V → V) (z : V) (l : List V) :
    (weave f z l).Perm (l ++ (slots z l).map f) := by
  induction l with | nil => rfl | cons a l ih => exact (List.perm_cons_append_cons _ ih).cons a

private theorem ed_weave (f : V × V → V) (z : V) (l : List V) :
    ed (weave f z l ++ [z]) = (slots z l).toFinset.biUnion (fun i => turnEdges i (f i)) := by
  induction l with
  | nil => simp [weave,slots,ed,links]
  | cons a l ih =>
    have hh : ed (weave f z (a::l) ++ [z]) = turnEdges (a,l.headD z) (f (a,l.headD z)) ∪ ed (weave f z l ++ [z]) := by
      cases l with
      | nil => simp [weave,ed,links,turnEdges,tips,Sym2.eq_swap (a := a) (b := f (a,z))]
      | cons b l =>
        simp only [weave,List.headD_cons,List.cons_append,ed_cons_cons,turnEdges,tips,image_insert,image_singleton,insert_union,singleton_union]
        rw [Sym2.eq_swap (a := a) (b := f (a,b))]
    rw [hh,ih]; simp [slots]

/-- Closing rule for a template. The empty template consumes nothing; a nonempty
one lifts to a single cycle, not merely an edge-simple closed walk. -/
theorem close_sheet (dflt : V) (bs : List (V × V)) (S R : Finset V) (hsep : Disjoint S R)
    (hn : (ends bs).Nodup) (hR : ∀ y ∈ ends bs, y ∈ R) (f : V × V → V)
    (hf : ∀ i ∈ bs.toFinset ∪ (shifted dflt bs).toFinset, f i ∈ S)
    (hinj : Set.InjOn f (bs.toFinset ∪ (shifted dflt bs).toFinset : Finset _)) :
    Pay ((bs.toFinset ∪ (shifted dflt bs).toFinset).biUnion (fun i => turnEdges i (f i))) 1 := by
  let z := (ends bs).headD dflt
  let l := ends bs
  have hh : (slots z l).toFinset = bs.toFinset ∪ (shifted dflt bs).toFinset := by
    ext i; simp only [List.mem_toFinset,mem_union,← List.mem_append]; exact (slots_perm z bs).mem_iff
  rw [← hh,← ed_weave]
  have hmn : ((slots z l).map f).Nodup := List.Nodup.map_on
    (fun i hi j hj => hinj (hh ▸ List.mem_toFinset.mpr hi) (hh ▸ List.mem_toFinset.mpr hj))
    (List.Nodup.of_map Prod.fst (by simpa only [fst_slots] using hn))
  have hw : (weave f z l).Nodup := (weave_perm f z l).nodup_iff.mpr (List.nodup_append.mpr ⟨hn,hmn,by
    rintro x hx y hy rfl; obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hy
    exact Finset.disjoint_left.mp hsep (hf i (hh ▸ List.mem_toFinset.mpr hi)) (hR _ hx)⟩)
  cases bs with
  | nil => simpa [l,z,ends,weave,ed,links] using (Pay.empty (V := V)).mono (b := 1) (by decide)
  | cons i bs =>
    let tail := f (i.1,i.2) :: weave f i.1 (i.2 :: ends bs)
    apply Pay.cycle
    exact ⟨i.1,tail,hw,by simp [tail,weave],rfl⟩

end EG.IncTools
