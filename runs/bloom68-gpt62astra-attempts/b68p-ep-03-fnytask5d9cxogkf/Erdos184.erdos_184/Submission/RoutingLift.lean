import Submission.BandGoals

/-! Subdividing a paid graph once per edge. Distinct projected edges have
separate middle vertices, and none of those vertices occurs on the base graph. -/
namespace EG.Bands.Routing
open Finset OrderTools
variable {V : Type*} [DecidableEq V]

/-- The physical edges replacing one projected edge. -/
def legs (m : Sym2 V → V) (d : Sym2 V) : Ed V := d.toFinset.image (fun v => s(v,m d))

theorem legs_mk (m : Sym2 V → V) (x y : V) :
    legs m s(x,y) = {s(x,m s(x,y)), s(y,m s(x,y))} := by simp [legs,Sym2.toFinset_mk_eq]

private theorem legs_card (m : Sym2 V → V) (d : Sym2 V) : (legs m d).card ≤ 2 := by
  apply card_image_le.trans
  rw [Sym2.card_toFinset]; split <;> decide

/-- List of cyclic visits after inserting the middle of every link. `z` is the
successor of the last base vertex; it is not emitted a second time. -/
private def weave (m : Sym2 V → V) (z : V) : List V → List V
  | [] => []
  | a :: l => a :: m s(a,l.headD z) :: weave m z l

omit [DecidableEq V] in
private theorem links_step (a : V) (l : List V) (z : V) :
    links ((a :: l) ++ [z]) = s(a,l.headD z) :: links (l ++ [z]) := by cases l <;> rfl

omit [DecidableEq V] in
private theorem weave_perm (m : Sym2 V → V) (z : V) (l : List V) :
    (weave m z l).Perm (l ++ (links (l ++ [z])).map m) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [links_step,List.map_cons,List.cons_append,weave]
    exact (List.perm_cons_append_cons _ ih).cons a

private theorem ed_weave (m : Sym2 V → V) (z : V) (l : List V) :
    ed (weave m z l ++ [z]) = (ed (l ++ [z])).biUnion (legs m) := by
  induction l with
  | nil => simp [weave,ed,links]
  | cons a l ih =>
    have step : ed (weave m z (a::l) ++ [z]) =
        legs m s(a,l.headD z) ∪ ed (weave m z l ++ [z]) := by
      cases l with
      | nil => simp [weave,ed,links,legs_mk,Sym2.eq_swap (a := m s(a,z)) (b := z)]
      | cons b t =>
        simp only [weave,List.headD_cons,List.cons_append,ed_cons_cons,legs_mk,insert_union,singleton_union]
        rw [Sym2.eq_swap (a := m s(a,b)) (b := b)]
    rw [step,ih]
    change _ = (links ((a::l) ++ [z])).toFinset.biUnion _
    rw [links_step,List.toFinset_cons,biUnion_insert]
    rfl

private theorem links_nodup {l : List V} (hn : l.Nodup) : (links l).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a l ih => cases l with
    | nil => exact List.nodup_nil
    | cons b t =>
      exact List.nodup_cons.mpr ⟨fun h => (List.nodup_cons.mp hn).1
        (Port.vertex_of_edge (List.mem_toFinset.mpr h : s(a,b) ∈ ed (b::t)) (Sym2.mem_mk_left ..)),
        ih (List.nodup_cons.mp hn).2⟩

/-- Closing the path creates no repeated unoriented edge: the first edge
cannot be the next edge (three different vertices), nor a later edge (which
would have to visit the second vertex again). -/
private theorem closed_links_nodup {a : V} {l : List V} (hn : (a::l).Nodup) (hl : 2 ≤ l.length) :
    (links ((a::l) ++ [a])).Nodup := by
  match l with
  | [] | [_] => simp at hl
  | b :: c :: t =>
    have hr := (List.perm_append_singleton a (b::c::t)).nodup_iff.mpr hn
    have hnot : s(a,b) ∉ ed (b :: c :: (t ++ [a])) := by
      rw [ed_cons_cons,mem_insert]
      rintro (he | he)
      · have hx : a ∈ s(b,c) := he ▸ Sym2.mem_mk_left a b
        have ha := (List.nodup_cons.mp hn).1
        rcases Sym2.mem_iff.mp hx with h | h <;> simp [h] at ha
      · exact (List.nodup_cons.mp hr).1 (Port.vertex_of_edge he (Sym2.mem_mk_right ..))
    exact List.nodup_cons.mpr ⟨fun h => hnot (List.mem_toFinset.mpr h),links_nodup hr⟩

private theorem subdivide_circuit {E : Ed V} (hc : Circuit E) (P : Finset V) (m : Sym2 V → V)
    (hb : ∀ d ∈ E, d.toFinset ⊆ P) (hm : ∀ d ∈ E, m d ∉ P) (hi : Set.InjOn m E) :
    Circuit (E.biUnion (legs m)) := by
  obtain ⟨a,t,hn,hl,rfl⟩ := hc
  let l := a :: t
  have he {d : Sym2 V} (hd : d ∈ links (l ++ [a])) : d ∈ ed (l ++ [a]) := List.mem_toFinset.mpr hd
  have base (x : V) (hx : x ∈ l) : x ∈ P := by
    obtain ⟨y,hy⟩ := Port.incident (l := l ++ [a]) (by simp [l]) (List.mem_append_left _ hx)
    exact hb _ hy (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left ..))
  have nd : ((links (l ++ [a])).map m).Nodup := List.Nodup.map_on
    (fun _ h₁ _ h₂ => hi (he h₁) (he h₂)) (closed_links_nodup hn hl)
  have hw := (weave_perm m a l).nodup_iff.mpr (List.nodup_append.mpr ⟨hn,nd,by
    intro x hx y hy hxy
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hy
    exact hm d (he hd) (hxy ▸ base x hx)⟩)
  let tail := m s(a,t.headD a) :: weave m a t
  refine ⟨a,tail,hw,?_,(ed_weave m a l).symm⟩
  have hlen := (weave_perm m a l).length_eq
  change (a::tail).length = _ at hlen
  simp only [List.length_cons,List.length_append,l] at hlen
  omega

/-- Lift an arbitrary partition of a subgraph of `E`. Each singleton costs two
singletons, while a projected circuit still costs just one circuit. -/
theorem subdivide_pay {E : Ed V} (P : Finset V) (m : Sym2 V → V)
    (hb : ∀ d ∈ E, d.toFinset ⊆ P) (hm : ∀ d ∈ E, m d ∉ P) (hi : Set.InjOn m E)
    {A : Ed V} {n : ℕ} (hp : Pay A n) (hA : A ⊆ E) : Pay (A.biUnion (legs m)) (2*n) := by
  have sep : (E : Set (Sym2 V)).PairwiseDisjoint (legs m) := by
    intro a ha b hbd hab
    apply Finset.disjoint_left.mpr
    intro d hd hd'
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
    obtain ⟨y,hy,eqn⟩ := mem_image.mp hd'
    rcases Sym2.eq_iff.mp eqn with ⟨_,h⟩ | ⟨h,_⟩
    · exact hab (hi ha hbd h.symm)
    · exact hm a ha (h ▸ hb b hbd hy)
  induction hp with
  | empty => simpa using (Pay.empty (V := V))
  | one d => simpa using (Pay.singles (legs m d)).mono (legs_card m d)
  | cycle hc => exact (Pay.cycle (subdivide_circuit hc P m (fun d hd => hb d (hA hd))
      (fun d hd => hm d (hA hd)) (hi.mono hA))).mono (by decide)
  | @add A B p q _ _ hsep ih₁ ih₂ =>
    have h₁ : A ⊆ E := subset_union_left.trans hA
    have h₂ : B ⊆ E := subset_union_right.trans hA
    rw [union_biUnion,Nat.mul_add]
    apply (ih₁ h₁).add (ih₂ h₂)
    rw [disjoint_biUnion_left]; intro x hx; rw [disjoint_biUnion_right]; intro y hy
    exact sep (h₁ hx) (h₂ hy) (fun eqn => Finset.disjoint_left.mp hsep hx (eqn ▸ hy))
  | mono _ h ih => exact (ih hA).mono (Nat.mul_le_mul_left _ h)

end EG.Bands.Routing
