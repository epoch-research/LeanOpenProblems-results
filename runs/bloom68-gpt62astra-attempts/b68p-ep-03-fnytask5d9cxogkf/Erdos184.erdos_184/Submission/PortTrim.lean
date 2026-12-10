import Submission.PortPaths

/-! Trim a non-owner end once. Since every edge hits `W`, the vertex after the cut is
already an owner. All discarded edges, and the original paid pieces, stay paid. -/
namespace EG.Port
open Finset OrderTools
variable {V : Type*} [DecidableEq V]

def Hits (E : Ed V) (W : Finset V) := ∀ x y, s(x,y) ∈ E → x ∈ W ∨ y ∈ W

private theorem peel {l : List V} {W : Finset V} (hl : 2 ≤ l.length) (hh : Hits (ed l) W) :
    ∃ p a t, l = p ++ a::t ∧ p.length ≤ 1 ∧ a ∈ W := by
  match l with
  | [] | [_] => simp at hl
  | x::y::t =>
    by_cases hx : x ∈ W
    · exact ⟨[],x,y::t,rfl,by simp,hx⟩
    · exact ⟨[x],y,t,rfl,by simp,(hh _ _ (by simp)).resolve_left hx⟩

private theorem trimmed {l : List V} {W : Finset V} (hl : 2 ≤ l.length) (hh : Hits (ed l) W) :
    l.length ≤ 3 ∨ ∃ p i t, l = p ++ (i : Segment V).a :: (i.mid ++ i.b :: t) ∧
      p.length ≤ 1 ∧ t.length ≤ 1 ∧ i.a ∈ W ∧ i.b ∈ W := by
  obtain ⟨p,a,r,h₁,hp,ha⟩ := peel hl hh
  by_cases hr : (a::r).length < 2
  · left; rw [h₁,List.length_append]; omega
  have sub : ed (a::r) ⊆ ed l := by rw [h₁,ed_at]; exact subset_union_right
  obtain ⟨q,b,s,h₂,hq,hb⟩ := peel (W := W) (show 2 ≤ (a::r).reverse.length by simpa using le_of_not_gt hr)
    (fun x y he => hh x y (sub (ed_reverse (a::r) ▸ he)))
  have heq : a::r = s.reverse ++ b :: q.reverse := by simpa using congrArg List.reverse h₂
  cases he : s.reverse with
  | nil =>
    left; rw [h₁,List.length_append,heq,he]; simp; omega
  | cons u m =>
    rw [he,List.cons_append,List.cons.injEq] at heq
    refine .inr ⟨p,⟨a,m,b⟩,q.reverse,?_,hp,by simpa using hq,ha,hb⟩
    rw [h₁,heq.2]

private theorem trim_one {l : List V} {W : Finset V} {D : ℕ} (hn : l.Nodup) (hl : 2 ≤ l.length)
    (hs : l.length ≤ D+1) (hh : Hits (ed l) W) :
    ∃ T, Valid W D T ∧ Separate T ∧ T.card ≤ 1 ∧ pool T ⊆ ed l ∧ Pay (ed l \ pool T) 2 := by
  rcases trimmed hl hh with h | ⟨p,i,t,he,hp,ht,ha,hb⟩
  · exact ⟨∅,by simp [Valid],by simp [Separate],by simp,by simp [pool],by
      simpa [pool] using (Pay.singles (ed l)).mono (b := 2) (by rw [card_path hn]; omega)⟩
  have es : ed l = ed (p++[i.a]) ∪ (i.pri ∪ ed (i.b::t)) := by
    rw [he,ed_at p i.a]; change _ ∪ ed ((i.a::i.mid) ++ i.b::t) = _; rw [ed_at (i.a::i.mid) i.b t]
    rfl
  have hi : i.vs.Nodup := by
    have hnd := (List.nodup_append.mp (he ▸ hn)).2.1
    exact (List.nodup_append.mp (show (i.vs ++ t).Nodup by simpa [Segment.vs] using hnd)).1
  have hlen : i.vs.length ≤ D+1 := by
    rw [he] at hs; simp only [List.length_append,List.length_cons] at hs
    rw [Segment.length_vs]; omega
  refine ⟨{i},by simpa only [Valid,mem_singleton,forall_eq] using And.intro hi ⟨hlen,ha,hb⟩,by simp [Separate],by simp,
    by simp only [pool,singleton_biUnion,es]; exact subset_union_left.trans subset_union_right,?_⟩
  have sub : ed l \ i.pri ⊆ ed (p++[i.a]) ∪ ed (i.b::t) := by rw [es]; intro e; simp; tauto
  have c := (card_le_card sub).trans (card_union_le ..)
  have c₁ := card_ed (p++[i.a]); have c₂ := card_ed (i.b::t)
  simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add,Nat.add_sub_cancel] at c₁ c₂
  simpa [pool] using (Pay.singles (ed l \ i.pri)).mono (b := 2) (by omega)

/-- A certificate for the untrimmed part is kept as an actual `Pay`, not just a size bound. -/
theorem trim_paths {E : Ed V} {W : Finset V} {k D : ℕ} {P : List (List V)} (hp : Paths E k P)
    (hs : ∀ q ∈ P, q.length ≤ D+1) (hh : Hits E W) :
    ∃ T, Valid W D T ∧ Separate T ∧ T.card ≤ P.length ∧ pool T ⊆ E ∧ Pay (E \ pool T) (k+2*P.length) := by
  induction hp with
  | paid h => exact ⟨∅,by simp [Valid],by simp [Separate],by simp,by simp [pool],by simpa [pool] using h⟩
  | @cons E k P l hn hl hd hp ih =>
    obtain ⟨T,hv,ht,hc,hT,hpT⟩ := ih (fun q hq => hs q (List.mem_cons_of_mem _ hq))
      (fun x y he => hh x y (mem_union_right _ he))
    obtain ⟨A,hv',ht',hc',hA,hpA⟩ := trim_one hn hl (hs _ (.head _)) (fun x y he => hh x y (mem_union_left _ he))
    have cross (i : Segment V) (hi : i ∈ A) (j : Segment V) (hj : j ∈ T) : Disjoint i.pri j.pri :=
      hd.mono ((subset_biUnion_of_mem Segment.pri hi).trans hA) ((subset_biUnion_of_mem Segment.pri hj).trans hT)
    have eqn : pool (A ∪ T) = pool A ∪ pool T := union_biUnion
    refine ⟨A∪T,fun i hi => (mem_union.mp hi).elim (hv' i) (hv i),?_,
      (card_union_le ..).trans (by simp only [List.length_cons]; omega),eqn ▸ union_subset_union hA hT,?_⟩
    · intro i hi j hj hn
      rcases mem_union.mp hi with hi|hi <;> rcases mem_union.mp hj with hj|hj
      · exact ht' i hi j hj hn
      · exact cross i hi j hj
      · exact (cross j hj i hi).symm
      · exact ht i hi j hj hn
    · have hdiff : (ed l ∪ E) \ pool (A ∪ T) = (ed l \ pool A) ∪ (E \ pool T) := by
        rw [eqn]; ext e
        have p : e ∈ pool A → e ∈ ed l := fun he => hA he
        have q : e ∈ pool T → e ∈ E := fun he => hT he
        have d : e ∈ ed l → e ∉ E := fun he => Finset.disjoint_left.mp hd he
        simp only [mem_sdiff,mem_union,not_or]; tauto
      rw [hdiff]; exact (hpA.add hpT (hd.mono sdiff_subset sdiff_subset)).mono (by simp; omega)

end EG.Port
