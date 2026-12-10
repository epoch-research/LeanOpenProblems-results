import FormalConjecturesUtil

/-! # Longest-path rotations and a set with small neighborhood inside one cycle -/

set_option autoImplicit false
namespace Erdos184.Posa
open SimpleGraph List
variable {V : Type*} {G : SimpleGraph V}

inductive Step (G : SimpleGraph V) : List V → List V → Prop where
  | turn (f t : List V) (a b z : V) (az : G.Adj a z) :
      Step G (f ++ a :: b :: (t ++ [z])) (f ++ a :: z :: (t.reverse ++ [b]))

abbrev Reach (G : SimpleGraph V) : List V → List V → Prop := Relation.ReflTransGen (Step G)

def Tip (p : List V) (z : V) : Prop := ∃ q, Reach G p q ∧ q.getLast? = some z

private lemma revChain {R : V → V → Prop} (hR : ∀ {x y}, R x y → R y x) {s : List V} :
    s.reverse.IsChain R ↔ s.IsChain R := by
  rw [List.isChain_reverse]
  exact ⟨fun h => h.imp (fun _ _ h => hR h), fun h => h.imp (fun _ _ h => hR h)⟩

private lemma turnChain {R : V → V → Prop} (hR : ∀ {x y}, R x y → R y x) (f t : List V)
    (a b z : V) : (f ++ a :: z :: (t.reverse ++ [b])).IsChain R ↔
      (f ++ [a]).IsChain R ∧ R a z ∧ (b :: (t ++ [z])).IsChain R := by
  rw [List.isChain_append_cons_cons]
  have he : z :: (t.reverse ++ [b]) = (b :: (t ++ [z])).reverse := by simp
  rw [he, revChain hR]

theorem Step.chain {p q : List V} (h : Step G p q) (hp : p.IsChain G.Adj) : q.IsChain G.Adj := by
  cases h with
  | turn f t a b z az =>
    obtain ⟨h1, _, h2⟩ := List.isChain_append_cons_cons.mp hp
    exact (turnChain (G.adj_symm ·) ..).mpr ⟨h1, az, h2⟩

theorem Step.perm {p q : List V} (h : Step G p q) : q.Perm p := by
  cases h with
  | turn f t a b z az =>
    apply List.Perm.append_left
    apply List.Perm.cons
    simpa using (List.reverse_perm (b :: t ++ [z]))

theorem Reach.perm {p q : List V} (h : Reach G p q) : q.Perm p := by
  induction h with
  | refl => rfl
  | tail h h' ih => exact (Step.perm h').trans ih

theorem Reach.chain {p q : List V} (h : Reach G p q) (hp : p.IsChain G.Adj) : q.IsChain G.Adj := by
  induction h with
  | refl => exact hp
  | tail h h' ih => exact Step.chain h' ih

private def Near (l : List V) (x y : V) : Prop :=
  ¬ l.IsChain (fun a b => ¬((a=x ∧ b=y) ∨ (a=y ∧ b=x)))

private lemma Near.symm {l : List V} {x y : V} (h : Near l x y) : Near l y x := by
  simpa [Near, or_comm] using h

private lemma near_break (f t : List V) (a b : V) : Near (f ++ a :: b :: t) a b := by
  simp [Near]

private lemma near_turn_iff {f t : List V} {a b z x y : V} (ha : x ≠ a) (hb : x ≠ b) (hz : x ≠ z) :
    Near (f ++ a :: z :: (t.reverse ++ [b])) x y ↔ Near (f ++ a :: b :: (t ++ [z])) x y := by
  let R : V → V → Prop := fun c d => ¬((c=x ∧ d=y) ∨ (c=y ∧ d=x))
  have sr : ∀ {c d}, R c d → R d c := by intro c d; simp only [R]; tauto
  unfold Near
  change ¬ (f ++ a :: z :: (t.reverse ++ [b])).IsChain R ↔ ¬ (f ++ a :: b :: (t ++ [z])).IsChain R
  rw [turnChain sr, List.isChain_append_cons_cons]
  simp [R, Ne.symm ha, Ne.symm hb, Ne.symm hz]

private lemma tip_neighbors_invariant (p : List V) {x : V}
    (hx : ¬Tip (G:=G) p x) (hx' : ∀ y, Tip (G:=G) p y → ¬Near p x y) :
    ∀ {q}, Reach G p q → ∀ y, Near q x y ↔ Near p x y := by
  intro q h
  induction h with
  | refl => exact fun _ => Iff.rfl
  | tail prev s ih =>
    cases s with
    | turn f t a b z az =>
      have tipz : Tip (G:=G) p z := ⟨_, prev, List.getLast?_eq_some_iff.mpr ⟨f ++ a :: b :: t, by simp⟩⟩
      have tipb : Tip (G:=G) p b := ⟨_, prev.tail (Step.turn f t a b z az), List.getLast?_eq_some_iff.mpr ⟨f ++ a :: z :: t.reverse, by simp⟩⟩
      have hxa : x ≠ a := by
        intro e
        subst a
        exact hx' b tipb ((ih b).mp (near_break _ _ _ _))
      exact fun y => (near_turn_iff hxa (fun e => hx (e ▸ tipb)) (fun e => hx (e ▸ tipz))).trans (ih y)

private def Longest (p : List V) : Prop := p.Nodup ∧ p.IsChain G.Adj ∧
  ∀ q : List V, q.Nodup → q.IsChain G.Adj → q.length ≤ p.length

private lemma exists_longest [Fintype V] : ∃ p : List V, Longest (G:=G) p := by
  classical
  let sizes := (Finset.range (Fintype.card V + 1)).filter
    (fun k => ∃ l : List V, l.Nodup ∧ l.IsChain G.Adj ∧ l.length = k)
  have h : sizes.Nonempty := by
    refine ⟨0, Finset.mem_filter.mpr ⟨by simp, [], by simp, by simp, rfl⟩⟩
  obtain ⟨p, nd, ch, len⟩ := (Finset.mem_filter.mp (sizes.max'_mem h)).2
  refine ⟨p, nd, ch, fun q nq cq => ?_⟩
  rw [len]
  exact sizes.le_max' _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
    have := nq.length_le_card; omega), q, nq, cq, rfl⟩)

private lemma Reach.longest {p q : List V} (h : Reach G p q) (hp : Longest (G:=G) p) :
    Longest (G:=G) q :=
  ⟨(Reach.perm h).nodup_iff.mpr hp.1, Reach.chain h hp.2.1, by rw [(Reach.perm h).length_eq]; exact hp.2.2⟩

private lemma longest_mem {q : List V} (h : Longest (G:=G) q) {x z : V}
    (last : q.getLast? = some z) (adj : G.Adj z x) : x ∈ q := by
  by_contra hx
  have nl : (q ++ [x]).Nodup := by simpa [List.nodup_append', *] using h.1
  have hc : (q ++ [x]).IsChain G.Adj := by simpa [List.isChain_append, last, *] using h.2.1
  have := h.2.2 _ nl hc
  simp at this

private lemma neighbor_or_break {p : List V} (hp : Longest (G:=G) p) {x z : V}
    (tz : Tip (G:=G) p z) (az : G.Adj z x) :
    Tip (G:=G) p x ∨ ∃ y, Tip (G:=G) p y ∧ Near p x y := by
  classical
  by_contra! h
  obtain ⟨q, reach, last⟩ := tz
  obtain ⟨s, es⟩ := List.getLast?_eq_some_iff.mp last
  have xmem := longest_mem (Reach.longest reach hp) last az
  rw [es, List.mem_append] at xmem
  have hxz := az.ne.symm
  obtain ⟨f,t,rfl⟩ := List.append_of_mem (xmem.resolve_right (by simp [hxz]))
  have inv := tip_neighbors_invariant p h.1 h.2 reach
  cases t with
  | nil =>
    exact h.2 z ⟨q,reach,last⟩ ((inv z).mp (by simpa [es] using near_break f [] x z))
  | cons b t =>
    have he : q = f ++ x :: b :: (t ++ [z]) := by simp [es]
    have prev := he ▸ reach
    have bt : Tip (G:=G) p b := ⟨_, prev.tail (Step.turn f t x b z az.symm),
      List.getLast?_eq_some_iff.mpr ⟨f ++ x :: z :: t.reverse, by simp⟩⟩
    exact h.2 b bt ((inv b).mp (he ▸ near_break f _ x b))

private lemma near_cons {x y a : V} {l : List V} :
    Near (a :: l) x y ↔ Near l x y ∨ ∃ b ∈ l.head?, (a=x ∧ b=y) ∨ (a=y ∧ b=x) := by
  cases l with
  | nil => simp [Near]
  | cons b l => simp [Near]; tauto

private lemma near_mem_left {x y : V} {l : List V} (h : Near l x y) : x ∈ l := by
  induction l with
  | nil => simp [Near] at h
  | cons a l ih =>
    rcases near_cons.mp h with h | ⟨b, hb, hab | hab⟩
    · exact List.mem_cons_of_mem a (ih h)
    · simp [hab.1]
    · exact List.mem_cons_of_mem a (hab.2 ▸ List.mem_of_mem_head? hb)

private lemma near_head [Fintype V] [DecidableEq V] {x y : V} {l : List V} (hn : x ∉ l)
    (h : Near (x :: l) x y) : y ∈ l.head? := by
  rcases near_cons.mp h with h | ⟨b,hb, h | h⟩
  · exact (hn (near_mem_left h)).elim
  · exact h.2 ▸ hb
  · exact (hn (h.2 ▸ List.mem_of_mem_head? hb)).elim

private noncomputable def nearFin [Fintype V] (l : List V) (x : V) : Finset V :=
  open scoped Classical in Finset.univ.filter fun y => Near l x y

@[simp] private lemma mem_nearFin [Fintype V] {l : List V} {x y : V} : y ∈ nearFin l x ↔ Near l x y := by
  classical simp [nearFin]

private lemma opt_bound (v : Option V) : v.toFinset.card ≤ 1 := by
  cases v <;> simp

private lemma nearFin_small [Fintype V] {l : List V} (hn : l.Nodup) (x : V) : (nearFin l x).card ≤ 2 := by
  classical
  induction l with
  | nil => simp [nearFin, Near]
  | cons a l ih =>
    rcases eq_or_ne x a with rfl|hxa
    · have sub : nearFin (x :: l) x ⊆ l.head?.toFinset := by
        intro y hy
        simpa using near_head hn.notMem (mem_nearFin.mp hy)
      exact (Finset.card_le_card sub).trans ((opt_bound _).trans (by omega))
    cases l with
    | nil => simp [nearFin, Near]
    | cons b t =>
      by_cases exb : x = b
      · subst b
        have sub : nearFin (a :: x :: t) x ⊆ insert a t.head?.toFinset := by
          intro y hy
          rcases near_cons.mp (mem_nearFin.mp hy) with hl|⟨z, hz, h | h⟩
          · exact Finset.mem_insert_of_mem (by simpa using near_head hn.of_cons.notMem hl)
          · exact (hxa h.1.symm).elim
          · simp [h.1]
        have := Finset.card_insert_le a t.head?.toFinset
        have := opt_bound t.head?
        have := Finset.card_le_card sub
        omega
      · apply (Finset.card_le_card (t := nearFin (b :: t) x) _).trans (ih hn.of_cons)
        intro y hy
        rcases near_cons.mp (mem_nearFin.mp hy) with hl|⟨z, hz, h | h⟩
        · exact mem_nearFin.mpr hl
        · exact (hxa h.1.symm).elim
        · simp at hz
          exact (exb (h.2.symm.trans hz.symm)).elim

private def NTip (p : List V) (v : V) : Prop := ∃ z, Tip (G:=G) p z ∧ G.Adj z v

private lemma firstP {P : V → Prop} {l : List V} (h : ∃ x ∈ l, P x) :
    ∃ (f : List V) (x : V) (t : List V), l = f ++ x :: t ∧ P x ∧ ∀ y ∈ f, ¬P y := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    by_cases ha : P a
    · exact ⟨[],a,l,rfl,ha,by simp⟩
    obtain ⟨x,hx,hpx⟩ := h
    have hxl : x ∈ l := (List.mem_cons.mp hx).resolve_left fun e => ha (e ▸ hpx)
    obtain ⟨f,x,t,el,hp,hf⟩ := ih ⟨x,hxl,hpx⟩
    exact ⟨a :: f,x,t,congrArg (a :: ·) el,hp,by simpa using And.intro ha hf⟩

private lemma Reach.keeps_prefix {p f : List V} {x : V} (pref : f ++ [x] <+: p)
    (hf : ∀ y ∈ f, ¬NTip (G:=G) p y) : ∀ {q}, Reach G p q → f ++ [x] <+: q := by
  intro q rq
  induction rq with
  | refl => exact pref
  | tail prev rst ih =>
    cases rst with
    | turn F T u b z az =>
      have htip : Tip (G:=G) p z := ⟨_, prev, List.getLast?_eq_some_iff.mpr ⟨F ++ u :: b :: T, by simp⟩⟩
      have hnot : u ∉ f := fun hu => hf u hu ⟨z, htip, az.symm⟩
      have hpivot : F ++ [u] <+: F ++ u :: b :: (T ++ [z]) := ⟨b :: T ++ [z], by simp⟩
      have hfpre : f <+: F ++ u :: b :: (T ++ [z]) := (List.prefix_append f [x]).trans ih
      have bound : f.length ≤ F.length := by
        by_contra! h
        have hp : F ++ [u] <+: f := List.prefix_of_prefix_length_le hpivot hfpre (by simp; omega)
        exact hnot (hp.subset (by simp))
      have lepre : f ++ [x] <+: F ++ [u] := List.prefix_of_prefix_length_le ih hpivot (by simpa using bound)
      exact lepre.trans ⟨z :: T.reverse ++ [b], by simp⟩

private lemma last_of_append_nonempty {l s : List V} (hs : s ≠ []) : (l ++ s).getLast? = s.getLast? := by
  cases e : s.getLast? with
  | none => simp_all
  | some x => simp [e]

private lemma tip_outside_prefix {p f : List V} {x y : V} (hp : Longest (G:=G) p)
    (pref : f ++ [x] <+: p) (hf : ∀ y ∈ f, ¬NTip (G:=G) p y) (ty : Tip (G:=G) p y) : y ∉ f := by
  obtain ⟨q,rq,last⟩ := ty
  obtain ⟨r,er⟩ := Reach.keeps_prefix pref hf rq
  have eqr : q = f ++ x :: r := by simpa using er.symm
  have nd : (f ++ x :: r).Nodup := eqr ▸ (Reach.longest rq hp).1
  have memr : y ∈ x :: r := List.mem_of_mem_getLast? (by simpa [eqr, last_of_append_nonempty] using last)
  exact fun h => (List.nodup_append'.mp nd).2.2 h memr

private lemma cycle_of_chain {x r : V} {l : List V} (hn : (x :: l).Nodup)
    (hc : (x :: l).IsChain G.Adj) (he : (x :: l).getLast? = some r) (adj : G.Adj r x)
    (len : 3 ≤ (x :: l).length) : ∃ c : G.Walk r r, c.IsCycle ∧ c.support = r :: x :: l := by
  let w := Walk.ofSupport (x :: l) (List.cons_ne_nil _ _) hc
  have hsup := Walk.support_ofSupport (List.cons_ne_nil x l) hc
  have hlast : (x :: l).getLast (List.cons_ne_nil _ _) = r := by
    have h : r ∈ (x :: l).getLast? := he
    exact List.getLast_of_mem_getLast? h
  let q : G.Walk x r := w.copy rfl hlast
  have qs : q.support = x :: l := (Walk.support_copy w (show _ = x from rfl) hlast).trans hsup
  have qp : q.IsPath := by simpa [Walk.isPath_def, qs] using hn
  refine ⟨Walk.cons adj q, Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨by simpa using qp, ?_⟩, by simp [qs]⟩
  have hlen := q.length_support
  rw [qs] at hlen
  simp
  omega

open scoped Classical in
/-- If all degrees are at least two, a single cycle contains a nonempty vertex set R whose
closed neighborhood has size at most three times its size. -/
theorem exists_cycle_small_neighborhood_pos [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (nontriv : G ≠ ⊥) (mindeg : ∀ v, 0 < G.degree v → 2 ≤ G.degree v) : ∃ (r : V) (c : G.Walk r r) (R : Finset V),
    c.IsCycle ∧ R.Nonempty ∧ R ⊆ c.support.toFinset ∧
      (R ∪ R.biUnion (fun v => G.neighborFinset v)).card ≤ 3 * R.card := by
  classical
  obtain ⟨p,hp⟩ := exists_longest (G:=G)
  let R : Finset V := Finset.univ.filter (Tip (G:=G) p)
  have rmem {v : V} : v ∈ R ↔ Tip (G:=G) p v := by simp [R]
  obtain ⟨a,b,ab⟩ := ne_bot_iff_exists_adj.mp nontriv
  have plen : 2 ≤ p.length := hp.2.2 [a,b] (by simp [ab.ne]) (by simp [ab])
  have pne : p ≠ [] := by rintro e; simp [e] at plen
  let z := p.getLast pne
  have last : p.getLast? = some z := List.getLast?_eq_some_getLast pne
  have tz : Tip (G:=G) p z := ⟨p, .refl, last⟩
  have zp : 0 < G.degree z := by
    obtain ⟨s,es⟩ := List.getLast?_eq_some_iff.mp last
    rcases s.eq_nil_or_concat' with h | ⟨u,t,h⟩
    · simp [es, h] at plen
    · apply (G.degree_pos_iff_exists_adj z).2
      have ch : (u ++ t :: z :: []).IsChain G.Adj := by simpa [es, h] using hp.2.1
      exact ⟨t, (List.isChain_append_cons_cons.mp ch).2.1.symm⟩
  have zd := mindeg z zp
  have np : (G.neighborFinset z).Nonempty := Finset.card_pos.mp (by simpa using zp)
  obtain ⟨v,hnbr⟩ := np
  have ev : ∃ v ∈ p, NTip (G:=G) p v := ⟨v, longest_mem hp last ((G.mem_neighborFinset _ _).mp hnbr), z,tz,(G.mem_neighborFinset _ _).mp hnbr⟩
  obtain ⟨f,x,t,ep,hx,hf⟩ := firstP ev
  have pf : f ++ [x] <+: p := ⟨t, by simp [ep]⟩
  obtain ⟨r,tr,adj⟩ := hx
  obtain ⟨q,hreach,hend⟩ := tr
  obtain ⟨l,el⟩ := Reach.keeps_prefix pf hf hreach
  have eq' : q = f ++ x :: l := by simpa using el.symm
  have hl : (x :: l).getLast? = some r := by rwa [eq', last_of_append_nonempty (by simp)] at hend
  have hq : Longest (G:=G) (f ++ x :: l) := eq' ▸ Reach.longest hreach hp
  have hsuf (y : V) (ty : Tip (G:=G) p y) : y ∈ x :: l := by
    obtain ⟨q',rp,hy⟩ := ty
    have yp : y ∈ p := (Reach.perm rp).mem_iff.mp (List.mem_of_mem_getLast? (show y ∈ q'.getLast? from hy))
    have yq := (Reach.perm hreach).mem_iff.mpr yp
    rw [eq', List.mem_append] at yq
    exact yq.resolve_left (tip_outside_prefix hp pf hf ⟨q',rp,hy⟩)
  have len : 3 ≤ (x :: l).length := by
    have sub : insert z (G.neighborFinset z) ⊆ (x :: l).toFinset := by
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl|hy
      · simpa using hsuf z tz
      have ay := (G.mem_neighborFinset _ _).mp hy
      have yq := (Reach.perm hreach).mem_iff.mpr (longest_mem hp last ay)
      rw [eq', List.mem_append] at yq
      exact List.mem_toFinset.mpr (yq.resolve_left fun yf => hf y yf ⟨z,tz,ay⟩)
    have c := Finset.card_le_card sub
    rw [Finset.card_insert_of_notMem (by simp), card_neighborFinset_eq_degree] at c
    have c' := List.toFinset_card_le (x :: l)
    omega
  obtain ⟨c,hcy,hcs⟩ := cycle_of_chain (List.nodup_append'.mp hq.1).2.1 hq.2.1.right_of_append hl adj len
  refine ⟨r,c,R,hcy,⟨z,rmem.mpr tz⟩,fun y hy => ?_,?_⟩
  · simpa only [hcs,List.mem_toFinset,List.mem_cons] using
      (Or.inr (hsuf y (rmem.mp hy)) : y = r ∨ y ∈ x :: l)
  · have sub : R ∪ R.biUnion (fun v => G.neighborFinset v) ⊆ R ∪ R.biUnion (nearFin p) := by
      intro y hy
      rcases Finset.mem_union.mp hy with hy|hy
      · exact Finset.mem_union_left _ hy
      obtain ⟨w,hw,hay⟩ := Finset.mem_biUnion.mp hy
      rcases neighbor_or_break hp (rmem.mp hw) ((G.mem_neighborFinset _ _).mp hay) with ty|⟨v,tv,hn⟩
      · exact Finset.mem_union_left _ (rmem.mpr ty)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨v,rmem.mpr tv,mem_nearFin.mpr hn.symm⟩)
    have b := Finset.card_biUnion_le_card_mul R (nearFin p) 2 (fun v _ => nearFin_small hp.1 v)
    have b' := Finset.card_union_le R (R.biUnion (nearFin p))
    have := Finset.card_le_card sub
    omega

end Erdos184.Posa
