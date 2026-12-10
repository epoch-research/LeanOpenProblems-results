import Submission.EG.TrackCycleScore

/-! # Joining balanced track ends

Label an interior visit by its track, and leave the endpoints unlabelled. The
multisets of arriving and departing (vertex,label) pairs are equal. Matching
equal pairs glues the ends while preserving all interior continuations.
-/

namespace EG184.TrackCycle
open SimpleGraph Finset Equiv
open scoped Classical
variable {V A : Type*}

/-- A bag mapped exactly onto the graph's edge finset has one representative per edge. -/
private theorem edge_reps [Fintype V] (G : SimpleGraph V) (B : Multiset A) (edge : A → Sym2 V)
    (cov : B.map edge = G.edgeFinset.val) :
    ∃ r : G.edgeSet → A, (∀ e, r e ∈ B) ∧ (∀ e, edge (r e) = e.val) ∧ univ.val.map r = B := by
  classical
  have nd : (B.map edge).Nodup := cov ▸ G.edgeFinset.nodup
  have lift (e : G.edgeSet) : ∃ b ∈ B, edge b = e.val := by
    apply Multiset.mem_map.mp
    rw [cov]; exact mem_edgeFinset.mpr e.property
  choose r hr he using lift
  have inj : Function.Injective r := by
    intro i j h
    exact Subtype.ext ((he i).symm.trans ((congrArg edge h).trans (he j)))
  refine ⟨r,hr,he,(Multiset.Nodup.ext (univ.nodup.map inj) (nd.of_map edge)).mpr ?_⟩
  intro b
  constructor
  · intro h
    obtain ⟨e,_,rfl⟩ := Multiset.mem_map.mp h
    exact hr e
  · intro hb
    have mem : edge b ∈ G.edgeFinset.val := cov ▸ Multiset.mem_map_of_mem edge hb
    let e : G.edgeSet := ⟨edge b, mem_edgeFinset.mp mem⟩
    exact Multiset.mem_map.mpr ⟨e,mem_univ _,Multiset.inj_on_of_nodup_map nd _ (hr e) b hb (he e)⟩

/-- Match the fibers, with no nonemptiness requirement on the domain. -/
private theorem glue_keys {E : Type*} [Fintype E] (f g : E → A)
    (eqn : univ.val.map f = univ.val.map g) : ∃ p : Perm E, ∀ e, f e = g (p e) := by
  classical
  have num (k : E → A) (a : A) :
      Fintype.card {e // k e = a} = (univ.val.map k).count a := by
    simp only [Fintype.card_subtype, Finset.card, filter_val, Multiset.count_map, eq_comm (a := a)]
  let e (a : A) : {z // f z = a} ≃ {z // g z = a} :=
    Fintype.equivOfCardEq (by rw [num, num, eqn])
  exact ⟨ofFiberEquiv e, fun z => (ofFiberEquiv_map e z).symm⟩

private abbrev Tagged (V : Type*) := Track V × V × V

private def rows (t : Track V) : Multiset (Tagged V) :=
  (t.arcs : Multiset (V × V)).map fun e => (t,e)

private def bag (F : Multiset (Track V)) := F.bind rows

private theorem mem_bag {F : Multiset (Track V)} {b : Tagged V} :
    b ∈ bag F ↔ b.1 ∈ F ∧ b.2 ∈ b.1.arcs := by
  obtain ⟨s,z⟩ := b
  simp [bag,rows]

private noncomputable def key (t : Track V) (v : V) : V × Option (Track V) :=
  (v, if v = t.src ∨ v = t.dst then none else some t)

private noncomputable def arrive (b : Tagged V) := key b.1 b.2.2
private noncomputable def depart (b : Tagged V) := key b.1 b.2.1

/-- On a single track, the internal visits cancel (also valid for placeholders). -/
private theorem telescope (t : Track V) (k : V → A) :
    k t.src ::ₘ (t.arcs : Multiset (V × V)).map (fun e => k e.2) =
      k t.dst ::ₘ (t.arcs : Multiset (V × V)).map (fun e => k e.1) := by
  obtain ⟨a,L⟩ := t
  induction L generalizing a with
  | nil => rfl
  | cons b L ih =>
    change k a ::ₘ k b ::ₘ ((Track.mk b L).arcs : Multiset (V × V)).map _ =
      k ((b :: L).getLastD a) ::ₘ k a ::ₘ ((Track.mk b L).arcs : Multiset (V × V)).map _
    rw [ih b, List.getLastD_cons]
    exact Multiset.cons_swap ..

private theorem keys_balanced (F : Multiset (Track V)) (hbal : ∀ v, startN F v = endN F v) :
    (bag F).map arrive = (bag F).map depart := by
  classical
  let port (v : V) : V × Option (Track V) := (v,none)
  have src (t : Track V) : key t t.src = port t.src := by simp [key,port]
  have dst (t : Track V) : key t t.dst = port t.dst := by simp [key,port]
  have step (t : Track V) : port t.src ::ₘ (rows t).map arrive = port t.dst ::ₘ (rows t).map depart := by
    simpa only [rows, Multiset.map_map, Function.comp_def, arrive, depart, src, dst] using telescope t (key t)
  have eqn := Multiset.bind_congr (m := F) (fun t _ => step t)
  simp only [Multiset.bind_cons, ← Multiset.map_bind] at eqn
  have bal : F.map Track.src = F.map Track.dst := Multiset.ext.mpr hbal
  have ports := congrArg (Multiset.map port) bal
  simp only [Multiset.map_map, Function.comp_def] at ports
  rw [ports] at eqn
  exact add_left_cancel eqn

private theorem arc_not_dst {t : Track V} {a b : V} (hn : t.vs.Nodup) (hm : (a,b) ∈ t.arcs) :
    a ≠ t.dst := by
  classical
  have nn : t.vs ≠ [] := by simp [Track.vs]
  have hlast : pos t t.dst = t.vs.length - 1 := by
    rw [pos, show t.dst = t.vs.getLast nn from (List.getLast_eq_getLastD nn).symm, List.getLast_eq_getElem]
    exact hn.idxOf_getElem _ _
  obtain ⟨_,hb,hr⟩ := arc_pos hn hm
  have lt : pos t b < t.vs.length := List.idxOf_lt_length_iff.mpr hb
  rintro rfl; omega

private theorem head_unique {t : Track V} {a b c : V} (hn : t.vs.Nodup)
    (hab : (a,b) ∈ t.arcs) (hac : (a,c) ∈ t.arcs) : b = c := by
  classical
  have h := arc_pos hn hab
  exact (List.idxOf_inj h.2.1).mp (h.2.2.trans (arc_pos hn hac).2.2.symm)

/-- Initial tours on the actual edges, switching tracks at most once per track. -/
theorem initial [Fintype V] (G : SimpleGraph V) (x : V → ℕ) (F : Multiset (Track V))
    (hnice : ∀ t ∈ F, t.Nice x) (cov : (arcsOf F).map (fun e => s(e.1,e.2)) = G.edgeFinset.val)
    (bal : ∀ v, startN F v = endN F v) :
    ∃ (T : Tours G) (L : G.edgeSet → Track V), (∀ e, (L e).Nice x) ∧
      (∀ e, (T.tail e,T.head e) ∈ (L e).arcs) ∧
      (univ.filter fun e => L (T.next.symm e) ≠ L e).card ≤ F.card := by
  classical
  let edge (b : Tagged V) := s(b.2.1,b.2.2)
  have covered : (bag F).map edge = G.edgeFinset.val := by
    simpa only [bag, rows, Multiset.map_bind, Multiset.map_map, Function.comp_def, edge, arcsOf] using cov
  obtain ⟨r,hr,he,hbag⟩ := edge_reps G _ _ covered
  let L (e : G.edgeSet) := (r e).1
  let t (e : G.edgeSet) := (r e).2.1
  let h (e : G.edgeSet) := (r e).2.2
  have mem (e : G.edgeSet) : L e ∈ F := (mem_bag.mp (hr e)).1
  have nice (e : G.edgeSet) : (L e).Nice x := hnice _ (mem e)
  have arc (e : G.edgeSet) : (t e,h e) ∈ (L e).arcs := (mem_bag.mp (hr e)).2
  have rep (e : G.edgeSet) : s(t e,h e) = e.val := he e
  have paired := keys_balanced F bal
  rw [← hbag, Multiset.map_map, Multiset.map_map] at paired
  obtain ⟨p,hp⟩ := glue_keys _ _ paired
  have ports (e : G.edgeSet) : key (L e) (h e) = key (L (p e)) (t (p e)) := hp e
  have cont (e : G.edgeSet) : h e = t (p e) := congrArg Prod.fst (ports e)
  let T : Tours G := ⟨t,h,rep,p,cont⟩
  refine ⟨T,L,nice,arc,?_⟩
  let S := univ.filter fun e => L (p.symm e) ≠ L e
  change S.card ≤ F.card
  have starts (e : G.edgeSet) (hs : e ∈ S) : t e = (L e).src := by
    have sw := (mem_filter.mp hs).2
    have eqn := congrArg Prod.snd (ports (p.symm e))
    rw [p.apply_symm_apply] at eqn
    by_contra hsrc
    have hn : ¬(t e = (L e).src ∨ t e = (L e).dst) := not_or.mpr ⟨hsrc,arc_not_dst (nice e).1 (arc e)⟩
    simp only [key, if_neg hn] at eqn
    split at eqn
    · contradiction
    · exact sw (Option.some.inj eqn)
  apply le_trans _ F.toFinset_card_le
  apply card_le_card_of_injOn L (fun e _ => Multiset.mem_toFinset.mpr (mem e))
  intro a ha b hb hl
  have hab : t a = t b := by rw [starts a ha,starts b hb,hl]
  have h₁ : (t b,h a) ∈ (L b).arcs := hl ▸ hab ▸ arc a
  have hh := head_unique (nice b).1 h₁ (arc b)
  exact Subtype.ext (by rw [← rep a, ← rep b, hab, hh])

end EG184.TrackCycle
