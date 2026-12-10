import Submission.OrderShavePaths

/-! Cutting the unpaid lists of a `Paths` certificate into short, edge-disjoint paths.
Only full `D`-edge cuts cost extra segments. -/
namespace EG.Port
open Finset OrderTools
variable {V : Type*} [DecidableEq V]

theorem vertex_of_edge {l : List V} {e : Sym2 V} {v : V} (he : e ∈ ed l) (hv : v ∈ e) : v ∈ l := by
  induction l with
  | nil => simp [ed,links] at he
  | cons a l ih => cases l with
    | nil => simp [ed,links] at he
    | cons b t =>
      rw [ed_cons_cons,mem_insert] at he
      rcases he with rfl | he
      · simpa using (Sym2.mem_iff.mp hv).imp_right (fun h => List.mem_cons.mpr (.inl h))
      · exact List.mem_cons_of_mem _ (ih he)

theorem incident {l : List V} (hl : 2 ≤ l.length) {x : V} (hx : x ∈ l) :
    ∃ y, s(x,y) ∈ ed l := by
  induction l with
  | nil => simp at hl
  | cons a l ih => cases l with
    | nil => simp at hl
    | cons b t =>
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨b,by simp⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨a,by rw [Sym2.eq_swap]; simp⟩
      obtain ⟨y,hy⟩ := ih (by have := List.length_pos_of_mem hx; simp; omega) (List.mem_cons_of_mem _ hx)
      exact ⟨y,by simp [hy]⟩

theorem card_path {l : List V} (hn : l.Nodup) : (ed l).card = l.length-1 := by
  induction l with
  | nil => simp [ed,links]
  | cons a l ih => cases l with
    | nil => simp [ed,links]
    | cons b t =>
      have hne : s(a,b) ∉ ed (b::t) := fun he => (List.nodup_cons.mp hn).1 (vertex_of_edge he (Sym2.mem_mk_left ..))
      rw [ed_cons_cons,card_insert_of_notMem hne,ih (List.nodup_cons.mp hn).2]; simp

private theorem split_sep (p : List V) (v : V) (t : List V) (hn : (p ++ v::t).Nodup) :
    Disjoint (ed (p ++ [v])) (ed (v::t)) := by
  induction p with
  | nil => simp [ed,links]
  | cons a p ih =>
    have ha := (List.nodup_cons.mp hn).1
    have hnot (b : V) : s(a,b) ∉ ed (v::t) := fun he => ha (List.mem_append_right _ (vertex_of_edge he (Sym2.mem_mk_left ..)))
    have hh := ih (List.nodup_cons.mp hn).2
    cases p with
    | nil => simpa [ed,links] using hnot v
    | cons b p => simpa only [List.cons_append,ed_cons_cons,disjoint_insert_left] using And.intro (hnot b) hh

omit [DecidableEq V] in
private theorem rev_links (l : List V) : links l.reverse = (links l).reverse := by
  have snoc (p : List V) (a b : V) : links (p ++ [a,b]) = links (p ++ [a]) ++ [s(a,b)] := by
    induction p with
    | nil => rfl
    | cons x p ih => cases p with
      | nil => rfl
      | cons y p => exact congrArg (List.cons s(x,y)) ih
  induction l with
  | nil => rfl
  | cons a l ih => cases l with
    | nil => rfl
    | cons b t =>
      rw [List.reverse_cons,List.reverse_cons,List.append_assoc]; change links (t.reverse ++ [b,a]) = _
      rw [snoc]; change _ = (s(a,b) :: links (b::t)).reverse
      rw [List.reverse_cons,← ih,List.reverse_cons,Sym2.eq_swap (a := a) (b := b)]

@[simp] theorem ed_reverse (l : List V) : ed l.reverse = ed l := by simp [ed,rev_links]

private theorem cut_one {E : Ed V} {k D : ℕ} {P : List (List V)} (hD : 0 < D)
    (hp : Paths E k P) (l : List V) (hn : l.Nodup) (hl : 2 ≤ l.length) (hs : Disjoint (ed l) E) :
    ∃ Q : List (List V), Paths (ed l ∪ E) k (Q ++ P) ∧
      (∀ q ∈ Q, q.length ≤ D+1) ∧ Q.length*D ≤ D + (l.length-1) := by
  by_cases h : l.length ≤ D+1
  · exact ⟨[l],Paths.cons l hn hl hs hp,by simpa using h,by simp⟩
  let p := l.take D
  have hdrop : l.drop D ≠ [] := by intro he; have := congrArg List.length he; simp at this; omega
  obtain ⟨z,t,hzt⟩ := List.exists_cons_of_ne_nil hdrop
  have eqn : l = p ++ z::t := by rw [← hzt,List.take_append_drop]
  have hlen : p.length = D := by simp [p,Nat.min_eq_left (by omega : D ≤ l.length)]
  have htotal : l.length = D + (z::t).length := by rw [eqn,List.length_append,hlen]
  have hnd := eqn ▸ hn
  have hn₁ : (p ++ [z]).Nodup := (List.nodup_append.mp (show ((p ++ [z]) ++ t).Nodup by simpa using hnd)).1
  have hn₂ : (z::t).Nodup := (List.nodup_append.mp hnd).2.1
  have es : ed l = ed (p++[z]) ∪ ed (z::t) := eqn ▸ ed_at p z t
  have hsep := es ▸ hs
  obtain ⟨Q,hq,hshort,hcard⟩ := cut_one hD hp (z::t) hn₂ (by omega) (hsep.mono_left subset_union_right)
  refine ⟨(p++[z])::Q,?_,?_,?_⟩
  · rw [es,union_assoc]; exact Paths.cons _ hn₁ (by simp [hlen]; omega)
      (disjoint_union_right.mpr ⟨split_sep p z t hnd,hsep.mono_left subset_union_left⟩) hq
  · simpa [hlen] using hshort
  · rw [List.length_cons,Nat.succ_mul]; omega
termination_by l.length
decreasing_by simp_wf; simp only [List.length_cons] at htotal; omega

theorem cut_paths {E : Ed V} {k D : ℕ} {P : List (List V)} (hD : 0 < D) (hp : Paths E k P) :
    ∃ Q, Paths E k Q ∧ (∀ q ∈ Q, q.length ≤ D+1) ∧ Q.length*D ≤ P.length*D + E.card := by
  induction hp with
  | paid h => exact ⟨[],.paid h,by simp,by simp⟩
  | @cons E k P l hn hl hd hp ih =>
    obtain ⟨T,ht,hT,hc⟩ := ih
    obtain ⟨Q,hq,hQ,hc'⟩ := cut_one hD ht l hn hl hd
    refine ⟨Q++T,hq,by simpa only [List.mem_append,or_imp,forall_and] using And.intro hQ hT,?_⟩
    rw [List.length_append,List.length_cons,Nat.add_mul,Nat.succ_mul,card_union_of_disjoint hd,card_path hn]; omega

/-- An oriented positive primary segment. -/
structure Segment (V : Type*) where
  a : V
  mid : List V
  b : V
  deriving DecidableEq

def Segment.vs (i : Segment V) := (i.a :: i.mid) ++ [i.b]
def Segment.pri (i : Segment V) := ed i.vs

omit [DecidableEq V] in
@[simp] theorem Segment.length_vs (i : Segment V) : i.vs.length = i.mid.length + 2 := by simp [vs,Nat.add_assoc]

def pool (T : Finset (Segment V)) : Ed V := T.biUnion Segment.pri

def Valid (W : Finset V) (D : ℕ) (T : Finset (Segment V)) :=
  ∀ i ∈ T, i.vs.Nodup ∧ i.vs.length ≤ D+1 ∧ i.a ∈ W ∧ i.b ∈ W

def Separate (T : Finset (Segment V)) :=
  ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint i.pri j.pri

end EG.Port
