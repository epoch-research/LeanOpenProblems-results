import Submission.Targets

/-!
# Small pieces in the absence of long circuits

The search keeps a set `U` separated from the rest of the graph by a simple
path (the DFS stack, listed newest first). Each vertex of `U` has an arm to
the head of the stack. A component cut lets us keep the larger side without
changing the stack. In the connected case we can move a pivot onto the stack.
Thus we can stop with between `d` and `2*d` active vertices. Their external
neighbours are among the first `d` stack vertices: any edge to a more remote
ancestor closes a long circuit.
-/

namespace EG.ShaveTools
open Finset
variable {V : Type*} [DecidableEq V]

/-- All circuits of the given graph have fewer than `d` edges. -/
def Short (E : Ed V) (d : ℕ) : Prop := ∀ H ⊆ E, Circuit H → H.card < d

private theorem ed_step (v w : V) (l : List V) :
    ed (v :: w :: l) = insert s(v,w) (ed (w :: l)) := by simp [ed, links]

omit [DecidableEq V] in
private theorem split_links (l : List V) (v : V) (t : List V) :
    links (l ++ v :: t) = links (l ++ [v]) ++ links (v :: t) := by
  induction l with
  | nil => rfl
  | cons a l ih => cases l with
    | nil => rfl
    | cons b l => exact congrArg (List.cons s(a,b)) ih

private theorem ed_split (l : List V) (v : V) (t : List V) :
    ed (l ++ v :: t) = ed (l ++ [v]) ∪ ed (v :: t) := by
  simp [ed, split_links l v t]

private theorem endpoint_mem {l : List V} {e : Sym2 V} {v : V} (he : e ∈ ed l) (hv : v ∈ e) :
    v ∈ l := by
  induction l with
  | nil => simp [ed,links] at he
  | cons a l ih => cases l with
    | nil => simp [ed,links] at he
    | cons b t =>
      rw [ed_step, mem_insert] at he
      rcases he with rfl | he
      · simpa using (Sym2.mem_iff.mp hv).imp_right (fun h => List.mem_cons.mpr (.inl h))
      · exact List.mem_cons_of_mem _ (ih he)

private theorem card_ed_path {l : List V} (h : l.Nodup) : (ed l).card = l.length - 1 := by
  induction l with
  | nil => simp [ed,links]
  | cons a l ih => cases l with
    | nil => simp [ed,links]
    | cons b t =>
      have hn : s(a,b) ∉ ed (b::t) := fun he => (List.nodup_cons.mp h).1 (endpoint_mem he (Sym2.mem_mk_left ..))
      rw [ed_step,card_insert_of_notMem hn,ih (List.nodup_cons.mp h).2]; simp

/-- A simple arm from `v` up to `r`, using only `U` before the last vertex. -/
private def Arm (E : Ed V) (U : Finset V) (r v : V) : Prop :=
  ∃ l : List V, (v::l).Nodup ∧ (∀ x ∈ v::l, x ∈ U) ∧ ed ((v::l) ++ [r]) ⊆ E

/-- Closure with respect to edges *within* `U`. -/
private def ClosedIn (E : Ed V) (U A : Finset V) : Prop :=
  ∀ ⦃v w⦄, v ∈ A → w ∈ U → s(v,w) ∈ E → w ∈ A

private theorem chain_in {E : Ed V} {U A : Finset V} (hcl : ClosedIn E U A)
    {v : V} {l : List V} (hv : v ∈ A) (hu : ∀ x ∈ l, x ∈ U)
    (he : ed (v::l) ⊆ E) : ∀ x ∈ v::l, x ∈ A := by
  induction l generalizing v with
  | nil => simpa using hv
  | cons b t ih =>
    rw [ed_step, insert_subset_iff] at he
    have hb := hcl hv (hu b (by simp)) he.1
    exact fun x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ hv)
      (ih hb (fun y hy => hu y (List.mem_cons_of_mem _ hy)) he.2 x)

private theorem ed_prefix (l t : List V) : ed l ⊆ ed (l ++ t) := by
  induction l with
  | nil => simp [ed,links]
  | cons a l ih => cases l with
    | nil => simp [ed,links]
    | cons b l =>
      change ed (a::b::l) ⊆ ed (a::b::(l++t))
      rw [ed_step,ed_step]; exact insert_subset_insert _ ih

private theorem arm_restrict {E : Ed V} {U A : Finset V} {r v : V} (h : Arm E U r v)
    (hcl : ClosedIn E U A) (hv : v ∈ A) : Arm E A r v := by
  obtain ⟨l,hn,hu,he⟩ := h
  exact ⟨l,hn,chain_in hcl hv (fun x hx => hu x (List.mem_cons_of_mem _ hx))
    ((ed_prefix (v::l) [r]).trans he),he⟩

private theorem arm_neighbor {E : Ed V} {U : Finset V} {r v : V} (h : Arm E U r v) :
    ∃ w ∈ U, s(w,r) ∈ E := by
  obtain ⟨l,hn,hu,he⟩ := h
  induction l generalizing v with
  | nil => exact ⟨v,hu v (by simp),he (by simp [ed,links])⟩
  | cons b t ih =>
    change ed (v::b::(t++[r])) ⊆ E at he
    rw [ed_step,insert_subset_iff] at he
    exact ih (v := b) (List.nodup_cons.mp hn).2 (fun x hx => hu x (List.mem_cons_of_mem _ hx)) he.2

/-- Component of `r` inside `U`. Arms need not revisit `r`. -/
private noncomputable def component (E : Ed V) (U : Finset V) (r : V) : Finset V := by
  classical
  exact U.filter (fun v => v = r ∨ Arm E (U.erase r) r v)

private theorem component_closed (E : Ed V) (U : Finset V) (r : V) :
    ClosedIn E U (component E U r) := by
  classical
  intro v w hv hw he
  obtain ⟨_,hv⟩ := mem_filter.mp hv
  apply mem_filter.mpr; refine ⟨hw,?_⟩
  by_cases hwr : w = r
  · exact .inl hwr
  right
  have hwu : w ∈ U.erase r := mem_erase.mpr ⟨hwr,hw⟩
  rcases hv with rfl | ⟨l,hn,hu,hl⟩
  · exact ⟨[],by simp,by simpa using hwu,by simpa [ed,links] using (Sym2.eq_swap ▸ he : s(w,v) ∈ E)⟩
  · by_cases hwpath : w ∈ v::l
    · obtain ⟨p,t,hh⟩ := List.append_of_mem hwpath
      have hn' : (p ++ w::t).Nodup := hh ▸ hn
      refine ⟨t,(List.nodup_append.mp hn').2.1,fun x hx => hu x (by rw [hh]; simp [hx]),?_⟩
      rw [hh,List.append_assoc] at hl
      change ed (p ++ w :: (t++[r])) ⊆ E at hl
      rw [ed_split] at hl; exact subset_union_right.trans hl
    · refine ⟨v::l,List.nodup_cons.mpr ⟨hwpath,hn⟩,fun x hx => ?_,?_⟩
      · exact (List.mem_cons.mp hx).elim (fun h => h ▸ hwu) (hu x)
      · change ed (w::v::(l++[r])) ⊆ E
        rw [ed_step,insert_subset_iff]; exact ⟨Sym2.eq_swap ▸ he,hl⟩

private structure Search (E : Ed V) (U : Finset V) (P : List V) : Prop where
  path : ed P ⊆ E
  nodup : P.Nodup
  apart : ∀ v ∈ U, v ∉ P
  boundary : ∀ v ∈ U, ∀ w, s(v,w) ∈ E → w ∈ U ∨ w ∈ P
  arms : ∀ r t, P = r::t → ∀ v ∈ U, Arm E U r v

/-- Any external neighbour not on the recent part of the stack would close a
circuit containing all edges of a long initial segment of the stack. -/
private theorem short_boundary {E : Ed V} {d : ℕ} {U : Finset V} {P : List V}
    (h : Search E U P) (hd : 2 ≤ d) (hs : Short E d) {v y : V}
    (hv : v ∈ U) (he : s(v,y) ∈ E) (hy : y ∈ P) : y ∈ P.take d := by
  cases P with
  | nil => simp at hy
  | cons r t =>
    rcases List.mem_cons.mp hy with rfl | hyt
    · obtain ⟨k,rfl⟩ : ∃ k, d = k+1 := ⟨d-1,by omega⟩
      simp
    obtain ⟨a,b,rfl⟩ := List.append_of_mem hyt
    change y ∈ ((r::a) ++ y::b).take d
    by_cases hnear : (r::a).length < d
    · rw [List.take_append,show d-(r::a).length = (d-(r::a).length-1)+1 by omega,
        List.take_succ_cons]; simp
    exfalso
    obtain ⟨l,hl,hU,har⟩ := h.arms r _ rfl v hv
    let q := (r::a) ++ [y]
    have hq : q ++ b = r :: (a ++ y::b) := by simp [q]
    have hnq : q.Nodup := (List.nodup_append.mp (hq.symm ▸ h.nodup)).1
    have hqe : ed q ⊆ E := (ed_prefix q b).trans (hq.symm ▸ h.path)
    let H := ed ((v::l) ++ r :: (a ++ [y,v]))
    have hH : H = ed ((v::l) ++ [r]) ∪ (ed q ∪ ed [y,v]) := by
      change ed ((v::l) ++ r :: (a ++ [y,v])) = _
      rw [ed_split (v::l) r (a ++ [y,v])]
      exact congrArg (ed ((v::l) ++ [r]) ∪ ·) (ed_split (r::a) y [v])
    have hHE : H ⊆ E := by
      rw [hH]; exact union_subset har (union_subset hqe (by simpa [ed,links] using (Sym2.eq_swap ▸ he : s(y,v) ∈ E)))
    have hc : Circuit H := by
      refine ⟨v,l ++ q,?_,?_,by simp [H,q,List.append_assoc]⟩
      · change ((v::l) ++ q).Nodup
        apply List.nodup_append.mpr; refine ⟨hl,hnq,?_⟩
        rintro x hx z hz rfl
        exact h.apart x (hU x hx) (hq ▸ List.mem_append_left b hz)
      · simp only [q,List.length_append,List.length_cons,List.length_nil] at *; omega
    have hcard := card_le_card (show ed q ⊆ H by rw [hH]; exact subset_union_left.trans subset_union_right)
    rw [card_ed_path hnq] at hcard
    have := hs H hHE hc
    simp only [q,List.length_append,List.length_cons,List.length_nil] at hcard hnear
    omega

private theorem search_restrict {E : Ed V} {U A : Finset V} {P : List V}
    (h : Search E U P) (ha : A ⊆ U) (hcl : ClosedIn E U A) : Search E A P where
  path := h.path
  nodup := h.nodup
  apart x hx := h.apart x (ha hx)
  boundary v hv w he := (h.boundary v (ha hv) w he).imp_left (fun hw => hcl hv hw he)
  arms r t hh v hv := arm_restrict (h.arms r t hh v (ha hv)) hcl hv

private theorem search_chunk {E : Ed V} {d : ℕ} (hd : 2 ≤ d) (hs : Short E d)
    (U : Finset V) (P : List V) (h : Search E U P) (hu : d ≤ U.card) :
    ∃ A ⊆ U, d ≤ A.card ∧ A.card ≤ 2*d ∧ ∃ B : Finset V, B.card ≤ d ∧
      ∀ v ∈ A, ∀ y, s(v,y) ∈ E → y ∈ A ∨ y ∈ B := by
  classical
  induction U using Finset.strongInductionOn generalizing P with
  | _ U ih =>
    by_cases hstop : U.card ≤ 2*d
    · refine ⟨U,Subset.rfl,hu,hstop,(P.take d).toFinset,
        (List.toFinset_card_le _).trans (List.length_take_le ..),?_⟩
      intro v hv y he
      exact (h.boundary v hv y he).imp_right (fun hy => List.mem_toFinset.mpr (short_boundary h hd hs hv he hy))
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < U.card by omega)
    obtain ⟨w,hw,hp⟩ : ∃ w ∈ U, ed (w::P) ⊆ E := by
      cases P with
      | nil => exact ⟨z,hz,by simp [ed,links]⟩
      | cons r t =>
        obtain ⟨w,hw,he⟩ := arm_neighbor (h.arms _ _ rfl z hz)
        exact ⟨w,hw,by rw [ed_step,insert_subset_iff]; exact ⟨he,h.path⟩⟩
    let T := component E U w
    have hT : T ⊆ U := filter_subset ..
    have hwT : w ∈ T := mem_filter.mpr ⟨hw,Or.inl rfl⟩
    have down (A : Finset V) (ha : A ⊂ U) (hdA : d ≤ A.card) (Q : List V) (hh : Search E A Q) :
        ∃ X ⊆ U, d ≤ X.card ∧ X.card ≤ 2*d ∧ ∃ B : Finset V, B.card ≤ d ∧
          ∀ v ∈ X, ∀ y, s(v,y) ∈ E → y ∈ X ∨ y ∈ B := by
      obtain ⟨X,hX,h'⟩ := ih A ha Q hh hdA
      exact ⟨X,hX.trans ha.le,h'⟩
    by_cases hconn : T = U
    · apply down (U.erase w) (erase_ssubset hw) (by rw [card_erase_of_mem hw]; omega) (w::P)
      refine ⟨hp,List.nodup_cons.mpr ⟨h.apart w hw,h.nodup⟩,?_,?_,?_⟩
      · intro v hv; simp [(mem_erase.mp hv).1,h.apart v (mem_erase.mp hv).2]
      · intro v hv y he
        rcases h.boundary v (mem_erase.mp hv).2 y he with hy | hy
        · by_cases hyw : y = w
          · exact Or.inr (by simp [hyw])
          · exact Or.inl (mem_erase.mpr ⟨hyw,hy⟩)
        · exact Or.inr (List.mem_cons_of_mem _ hy)
      · rintro r t heq v hv; cases heq
        have hvt : v ∈ T := hconn.symm ▸ (mem_erase.mp hv).2
        exact (mem_filter.mp hvt).2.resolve_left (mem_erase.mp hv).1
    · have hss : T ⊂ U := ssubset_of_subset_of_ne hT hconn
      have hcl : ClosedIn E U T := component_closed ..
      by_cases ht : d ≤ T.card
      · exact down T hss ht P (search_restrict h hT hcl)
      · have hss' : U \ T ⊂ U := ssubset_of_subset_of_ne sdiff_subset (fun hh =>
            (mem_sdiff.mp (hh.symm ▸ hw)).2 hwT)
        apply down (U \ T) hss' (by have := card_sdiff_add_card_eq_card hT; omega) P
        apply search_restrict h sdiff_subset
        intro v y hv hy he
        exact mem_sdiff.mpr ⟨hy,fun hyt => (mem_sdiff.mp hv).2
          (hcl hyt (mem_sdiff.mp hv).1 (Sym2.eq_swap ▸ he))⟩

/-- A chunk whose external neighbourhood has at most `d` vertices. -/
theorem short_chunk {E : Ed V} {d : ℕ} (hd : 2 ≤ d) (hs : Short E d)
    (S : Finset V) (hon : On E S) (hn : d ≤ S.card) :
    ∃ A ⊆ S, d ≤ A.card ∧ A.card ≤ 2*d ∧ ∃ B : Finset V, B.card ≤ d ∧
      ∀ v ∈ A, ∀ y, s(v,y) ∈ E → y ∈ A ∨ y ∈ B := by
  apply search_chunk hd hs S [] _ hn
  exact ⟨by simp [ed,links],by simp,by simp,fun v _ y he => .inl (hon v y he).2,by simp⟩

/-- A partition into edge-disjoint graphs, each on at most `k` vertices;
`m` is the sum of the orders of the pieces (overlaps counted). -/
inductive Pieces (k : ℕ) : Ed V → ℕ → Prop where
  | single (S : Finset V) (E : Ed V) (hon : On E S) (hsize : S.card ≤ k) : Pieces k E S.card
  | join {G H : Ed V} {a b : ℕ} : Pieces k G a → Pieces k H b → Disjoint G H →
      Pieces k (G ∪ H) (a+b)

/-- Dividing at the chunks charges at most one extra copy of `|A|` for the
boundary of each removed `A`. Thus the sum of the piece orders is at most `2n`. -/
theorem short_pieces {d : ℕ} (hd : 2 ≤ d) (S : Finset V) (E : Ed V)
    (hs : Short E d) (hon : On E S) : ∃ m ≤ 2*S.card, Pieces (3*d) E m := by
  classical
  induction S using Finset.strongInductionOn generalizing E with
  | _ S ih =>
    by_cases hsmall : S.card ≤ 2*d
    · exact ⟨_,by omega,Pieces.single S E hon (by omega)⟩
    obtain ⟨A,ha,hlo,hhi,B,hB,hcl⟩ := short_chunk hd hs S hon (by omega)
    let G := E.filter (fun e => ¬ Disjoint e.toFinset A)
    have hG : G ⊆ E := filter_subset ..
    have memG {v w : V} : s(v,w) ∈ G ↔ s(v,w) ∈ E ∧ (v ∈ A ∨ w ∈ A) := by
      simp [G,Sym2.toFinset_mk_eq]; tauto
    have onG : On G (A ∪ B) := by
      intro v w he
      obtain ⟨he,hv | hw⟩ := memG.mp he
      · exact ⟨mem_union_left _ hv,mem_union.mpr (hcl v hv w he)⟩
      · exact ⟨mem_union.mpr (hcl w hw v (Sym2.eq_swap ▸ he)),mem_union_left _ hw⟩
    have onT : On (E \ G) (S \ A) := by
      intro v w he
      obtain ⟨hed,hng⟩ := mem_sdiff.mp he
      obtain ⟨hv,hw⟩ := hon v w hed
      exact ⟨mem_sdiff.mpr ⟨hv,fun h => hng (memG.mpr ⟨hed,.inl h⟩)⟩,
        mem_sdiff.mpr ⟨hw,fun h => hng (memG.mpr ⟨hed,.inr h⟩)⟩⟩
    have hcard := card_sdiff_add_card_eq_card ha
    have hlt : S \ A ⊂ S := ssubset_of_subset_of_ne sdiff_subset (fun hh => by rw [hh] at hcard; omega)
    obtain ⟨m,hm,ht⟩ := ih (S \ A) hlt (E \ G) (fun H hh => hs H (hh.trans sdiff_subset)) onT
    have horder := card_union_le A B
    refine ⟨(A∪B).card+m,by omega,?_⟩
    exact union_sdiff_of_subset hG ▸
      ((Pieces.single (A ∪ B) G onG (by omega : (A∪B).card ≤ 3*d)).join ht disjoint_sdiff)

end EG.ShaveTools
