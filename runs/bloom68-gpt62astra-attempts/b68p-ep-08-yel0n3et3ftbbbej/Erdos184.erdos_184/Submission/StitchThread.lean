import Submission.StitchSegments

/-! Thread an even batch into a simple cycle. Alternating reversals solve the
mixed-color constraint. The closing connector is picked by the same recursion
as the internal connectors, with the initial vertex passed as a sentinel. -/
namespace EG.Stitching
open Finset
variable {V : Type*} [DecidableEq V]

abbrev Ed (G : ES V) (x y : V) := s(x,y) ∈ G

namespace Seg

def flip (p : Seg V) : Seg V := ⟨p.b,p.a,p.via⟩

@[simp] theorem base_flip (p : Seg V) : p.flip.base = p.base := by
  rcases p with ⟨a,b,_ | w⟩ <;> simp [base,flip,Sym2.eq_swap,pair_comm]

@[simp] theorem verts_flip (p : Seg V) : p.flip.verts = p.verts := by
  ext x; simp only [mem_verts,flip]; tauto

omit [DecidableEq V] in
theorem Good.flip {T : Finset V} {p : Seg V} (h : p.Good T) : p.flip.Good T :=
  ⟨h.2.1,h.1,h.2.2.1.symm,h.2.2.2⟩

theorem chain (p : Seg V) : p.path.IsChain (Ed p.base) := by
  rcases p with ⟨a,b,_ | w⟩ <;> simp [path,List.isChain_cons,Ed,base]

theorem occurs (p : Seg V) (e : Sym2 V) (he : e ∈ p.base) :
    ∃ x y, [x,y] <:+: p.path ∧ e = s(x,y) := by
  rcases p with ⟨a,b,_ | w⟩
  · obtain rfl := mem_singleton.mp he
    exact ⟨a,b,List.infix_refl _,rfl⟩
  · rcases mem_insert.mp he with rfl | h
    · exact ⟨a,w,⟨[],[b],rfl⟩,rfl⟩
    · exact ⟨w,b,⟨[a],[],rfl⟩,(mem_singleton.mp h).trans (Sym2.eq_swap ..)⟩

end Seg

/-- `Join` only concerns this batch and edges not used by earlier batches.
The caller supplies the common-neighbor count. `Z` will be the suffix already laid. -/
def Join (T U : Finset V) (col : V → ℕ) (E : ES V) (light : V → Prop) (M : ℕ) : Prop :=
  ∀ Z : Finset V, Z.card ≤ 4*M → ∀ x ∈ T, ∀ y ∈ T, x ≠ y → col x = col y →
    ∃ m, m ∉ Z ∧ m ∉ U ∧ light m ∧ Ed E x m ∧ Ed E y m

private def first (t : V) : List (Seg V) → V
  | [] => t
  | p :: _ => p.a

private def aligned (c : V → ℕ) (t : V) : List (Seg V) → Prop
  | [] => True
  | p :: ps => c p.b = c (first t ps) ∧ aligned c t ps

private def alt : List (Seg V) → List (Seg V)
  | p :: q :: ps => p :: q.flip :: alt ps
  | ps => ps

omit [DecidableEq V] in
private lemma alt_map {α : Type*} (f : Seg V → α) (h : ∀ p, f p.flip = f p) (ps : List (Seg V)) :
    (alt ps).map f = ps.map f := by
  induction ps using List.twoStepInduction with
  | nil => rfl
  | singleton => rfl
  | cons_cons p q ps ih _ => simp [alt,h,ih]

omit [DecidableEq V] in
private lemma alt_mem {p : Seg V} {ps : List (Seg V)} (h : p ∈ alt ps) :
    ∃ q ∈ ps, p = q ∨ p = q.flip := by
  induction ps using List.twoStepInduction with
  | nil => simp [alt] at h
  | singleton q => exact ⟨q,by simp,Or.inl (by simpa [alt] using h)⟩
  | cons_cons a b t ih _ =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨p,by simp,Or.inl rfl⟩
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨b,by simp,Or.inr rfl⟩
    obtain ⟨q,hq,eq⟩ := ih h
    exact ⟨q,by simp [hq],eq⟩

omit [DecidableEq V] in
private lemma alt_aligned {t : V} {c : V → ℕ} {ij : ℕ × ℕ} (ht : c t = ij.1)
    (ps : List (Seg V)) (h : 2 ∣ ps.length) (hc : ∀ p ∈ ps, p.typ c = ij) :
    aligned c t (alt ps) ∧ c (first t (alt ps)) = ij.1 := by
  induction ps using List.twoStepInduction with
  | nil => exact ⟨trivial,ht⟩
  | singleton => simp at h
  | cons_cons p q ps ih _ =>
    have h' : 2 ∣ ps.length := by simp only [List.length_cons] at h; omega
    obtain ⟨hr,hstart⟩ := ih h' (fun r hr => hc r (by simp [hr]))
    have hp := hc p (by simp)
    have hq := hc q (by simp)
    exact ⟨⟨(congrArg Prod.snd hp).trans (congrArg Prod.snd hq).symm,
      (congrArg Prod.fst hq).trans hstart.symm,hr⟩,congrArg Prod.fst hp⟩

private structure Thread (ps : List (Seg V)) (t : V) (G : ES V) (U : Finset V)
    (light : V → Prop) (L : List V) : Prop where
  nodup : L.Nodup
  lower : 3*ps.length ≤ L.length
  upper : L.length ≤ 4*ps.length
  start : (L ++ [t]).head? = some (first t ps)
  chain : (L ++ [t]).IsChain (Ed G)
  cover : ∀ p ∈ ps, ∀ e ∈ p.base, ∃ x y, [x,y] <:+: L ∧ e = s(x,y)
  inside : ∀ x ∈ L, (∃ p ∈ ps, x ∈ p.verts) ∨ (x ∉ U ∧ light x)

private theorem thread {T U : Finset V} {c : V → ℕ} {E G : ES V} {light : V → Prop} {M : ℕ}
    (hj : Join T U c E light M) (t : V) (ht : t ∈ T) (ps : List (Seg V)) (hn : ps.length ≤ M)
    (hd : ps.Pairwise fun p q => Disjoint p.verts q.verts) (hc : aligned c t ps)
    (hv : ∀ p ∈ ps, p.Good T ∧ p.verts ⊆ U ∧ p.base ⊆ G ∧ p.b ≠ t) :
    ∃ L, Thread ps t (G ∪ E) U light L := by
  classical
  induction ps with
  | nil => exact ⟨[],by constructor <;> simp [first]⟩
  | cons p ps ih =>
    obtain ⟨g,hU,hG,hne⟩ := hv p List.mem_cons_self
    have hsep := (List.pairwise_cons.mp hd).1
    obtain ⟨L,hL⟩ := ih (by simpa using (Nat.le_of_succ_le hn)) (List.pairwise_cons.mp hd).2
      hc.2 (fun q hq => hv q (List.mem_cons_of_mem _ hq))
    have hy : first t ps ∈ T ∧ p.b ≠ first t ps := by
      cases ps with
      | nil => exact ⟨ht,hne⟩
      | cons q qs =>
        exact ⟨(hv q (by simp)).1.1, fun eq => disjoint_left.mp (hsep q List.mem_cons_self)
          (Seg.mem_verts.mpr (Or.inr (Or.inl rfl))) (Seg.mem_verts.mpr (Or.inl eq))⟩
    have hz := List.toFinset_card_le L |>.trans hL.upper
    obtain ⟨m,hm,hmu,hlight,hpm,hym⟩ := hj L.toFinset (by simp only [List.length_cons] at hn; omega)
      p.b g.2.1 (first t ps) hy.1 hy.2 hc.1
    have hml : m ∉ L := fun h => hm (List.mem_toFinset.mpr h)
    refine ⟨p.path ++ m :: L,⟨?_,?_,?_,?_,?_,?_,?_⟩⟩
    · refine List.nodup_append.mpr ⟨g.nodup,List.nodup_cons.mpr ⟨hml,hL.nodup⟩,?_⟩
      intro x hx y hy eq
      subst y
      have hxv : x ∈ p.verts := List.mem_toFinset.mpr hx
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hmu (hU hxv)
      rcases hL.inside _ hy with ⟨q,hq,hxq⟩ | ⟨hnot,_⟩
      · exact disjoint_left.mp (hsep _ hq) hxv hxq
      · exact hnot (hU hxv)
    · simp only [List.length_append,List.length_cons]; have := p.path_length.1; have := hL.lower; omega
    · simp only [List.length_append,List.length_cons]; have := p.path_length.2; have := hL.upper; omega
    · rfl
    · have htail : (m :: (L ++ [t])).IsChain (Ed (G ∪ E)) := hL.chain.cons (by
        intro y hy; rw [hL.start] at hy
        cases Option.mem_some_iff.mp hy
        exact mem_union_right _ (Sym2.eq_swap .. ▸ hym))
      rw [List.append_assoc,List.cons_append]
      apply (p.chain.imp (fun _ _ he => mem_union_left _ (hG he))).append htail
      intro x hx y hy
      have lx : p.path.getLast? = some p.b := by rcases p with ⟨a,b,_ | w⟩ <;> rfl
      rw [lx] at hx
      cases Option.mem_some_iff.mp hx; cases Option.mem_some_iff.mp hy
      exact mem_union_right _ hpm
    · intro q hq e he
      rcases List.mem_cons.mp hq with rfl | hq
      · obtain ⟨x,y,hxy,eq⟩ := q.occurs e he
        exact ⟨x,y,List.infix_append_of_infix_left hxy,eq⟩
      · obtain ⟨x,y,hxy,eq⟩ := hL.cover _ hq _ he
        exact ⟨x,y,List.infix_append_of_infix_right (List.infix_cons hxy),eq⟩
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact Or.inl ⟨p,List.mem_cons_self,List.mem_toFinset.mpr hx⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Or.inr ⟨hmu,hlight⟩
      exact (hL.inside x hx).imp (fun ⟨q,hq,hxq⟩ => ⟨q,List.mem_cons_of_mem _ hq,hxq⟩) id

private lemma card_cyclicEdges (L : List V) : (cyclicEdges L).card ≤ L.length := by
  cases L with
  | nil => simp [cyclicEdges]
  | cons x L =>
    simp only [cyclicEdges,List.cons_ne_nil,not_false_eq_true,dif_neg,List.tail_cons,List.length_cons]
    apply (card_insert_le ..).trans
    have h := List.toFinset_card_le ((x :: L).zipWith (s(·,·)) L)
    simp only [List.length_zipWith,List.length_cons,Nat.min_eq_right (Nat.le_succ _)] at h
    omega

/-- The even nonempty part of one batch. Every vertex which is not a base vertex
is light; the caller may therefore update the global degree budget. -/
theorem even_cycle {T U : Finset V} {col : V → ℕ} {E G : ES V} {light : V → Prop} {M : ℕ}
    (hj : Join T U col E light M) (A : Finset (Seg V))
    (ha : A.Nonempty) (heven : 2 ∣ A.card) (hM : A.card ≤ M)
    (hsep : (A : Set (Seg V)).PairwiseDisjoint Seg.verts)
    (hv : ∀ p ∈ A, p.Good T ∧ p.verts ⊆ U) (hbase : bases A ⊆ G)
    (ij : ℕ × ℕ) (hc : ∀ p ∈ A, p.typ col = ij) :
    ∃ Q, Cyc Q ∧ bases A ⊆ Q ∧ Q ⊆ G ∪ E ∧ Q.card ≤ 4*A.card ∧
      ∀ x ∈ Bulk.verts Q, x ∈ A.biUnion Seg.verts ∨ light x := by
  classical
  let ps := A.toList
  let os := alt ps
  have hlen : os.length = A.card := by
    simpa [os,ps] using congrArg List.length (alt_map (fun _ : Seg V => ()) (fun _ => rfl) ps)
  have hne : os ≠ [] := List.length_pos_iff.mp (hlen ▸ card_pos.mpr ha)
  let p₀ := os.head hne
  let t := p₀.a
  have h0 : p₀ ∈ os := List.head_mem hne
  have ha0 : t = first t os := by cases h : os with | nil => exact (hne h).elim | cons a l => simp [t,p₀,h,first]
  have hps : ∀ p ∈ ps, p.typ col = ij := fun p hp => hc p (Finset.mem_toList.mp hp)
  have hct : col t = ij.1 := by
    cases h : ps with
    | nil => exact (hne (by simp [os,h,alt])).elim
    | cons a l =>
      have ho : os.head? = some a := by cases l <;> simp [os,h,alt]
      rw [List.head?_eq_some_head hne] at ho
      have eq := Option.some.inj ho
      exact (show col p₀.a = col a.a from congrArg (fun p : Seg V => col p.a) eq).trans
        (congrArg Prod.fst (hps a (by simp [h])))
  have horig {p} (hp : p ∈ os) : ∃ q ∈ A, p = q ∨ p = q.flip := by
    obtain ⟨q,hq,eq⟩ := alt_mem hp
    exact ⟨q,mem_toList.mp hq,eq⟩
  have vg {p} (hp : p ∈ os) : p.Good T ∧ p.verts ⊆ U ∧ p.base ⊆ G := by
    obtain ⟨q,hq,rfl | rfl⟩ := horig hp
    · exact ⟨(hv _ hq).1,(hv _ hq).2,(subset_biUnion_of_mem _ hq).trans hbase⟩
    · simpa using And.intro (hv q hq).1.flip (And.intro (hv q hq).2 ((subset_biUnion_of_mem _ hq).trans hbase))
  have sep : os.Pairwise (fun p q => Disjoint p.verts q.verts) := by
    rw [← List.pairwise_map (f := Seg.verts) (R := Disjoint),alt_map _ Seg.verts_flip,List.pairwise_map]
    exact A.nodup_toList.imp_of_mem (fun hp hq hn => hsep (mem_toList.mp hp) (mem_toList.mp hq) hn)
  have ends {p} (hp : p ∈ os) : p.b ≠ t := by
    by_cases eq : p = p₀
    · subst p; exact (vg h0).1.2.2.1.symm
    · have : Std.Symm (fun p q : Seg V => Disjoint p.verts q.verts) := ⟨fun _ _ h => h.symm⟩
      have d : Disjoint p.verts p₀.verts := sep.forall hp h0 eq
      exact fun e => disjoint_left.mp d (Seg.mem_verts.mpr (Or.inr (Or.inl rfl))) (Seg.mem_verts.mpr (Or.inl e))
  obtain ⟨L,hL⟩ := thread hj t (vg h0).1.1 os (hlen ▸ hM) sep
    (alt_aligned hct ps (by simpa [ps] using heven) hps).1
    (fun p hp => ⟨(vg hp).1,(vg hp).2.1,(vg hp).2.2,ends hp⟩)
  have long : 3 ≤ L.length := by have := hL.lower; have := List.length_pos_iff.mpr hne; omega
  have hnL : L ≠ [] := List.length_pos_iff.mp (by omega)
  have hstart : L.head? = some t := by simpa [List.head?_append_of_ne_nil _ hnL,←ha0] using hL.start
  refine ⟨cyclicEdges L,cyc_cyclicEdges hL.nodup long,?_,?_,(card_cyclicEdges L).trans
    (hL.upper.trans_eq (by rw [hlen])),?_⟩
  · intro e he
    obtain ⟨p,hp,hep⟩ := mem_biUnion.mp he
    have h : p.base ∈ os.map Seg.base := by
      rw [show os.map Seg.base = ps.map Seg.base from alt_map _ Seg.base_flip ps]
      exact List.mem_map.mpr ⟨p,mem_toList.mpr hp,rfl⟩
    obtain ⟨q,hq,eq⟩ := List.mem_map.mp h
    exact mem_cyclicEdges.mpr (Or.inl (hL.cover q hq _ (eq ▸ hep)))
  · refine cyclicEdges_subset_iff.mpr ⟨hL.chain.left_of_append,?_⟩
    intro a b ha hb
    rw [hstart] at hb; cases Option.some.inj hb
    exact (List.isChain_append.mp hL.chain).2.2 _ ha _ (by simp)
  · intro x hx
    have hx' : x ∈ L := List.mem_toFinset.mp (Bulk.verts_cyclic (L := L) ▸ hx)
    rcases hL.inside x hx' with ⟨p,hp,hxp⟩ | hl
    · obtain ⟨q,hq,rfl | rfl⟩ := horig hp
      · exact Or.inl (mem_biUnion.mpr ⟨_,hq,hxp⟩)
      · exact Or.inl (mem_biUnion.mpr ⟨q,hq,by simpa using hxp⟩)
    · exact Or.inr hl.2

end EG.Stitching
