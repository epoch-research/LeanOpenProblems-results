import Submission.Obstruction

/-! ## One exceptional vertex via an auxiliary leaf -/

namespace Erdos583
variable {V : Type*} [DecidableEq V] {z : V}

def attach (z : V) (E : Multiset (Sym2 V)) :=
  s(none,some z) ::ₘ E.map (Sym2.map some)

def retract (z : V) (F : Multiset (Sym2 (Option V))) :=
  (F.filter (none ∉ ·)).map (Sym2.map (fun a => a.getD z))

theorem retract_attach (z : V) (E : Multiset (Sym2 V)) : retract z (attach z E) = E := by
  have aux (G : Multiset (Sym2 V)) : retract z (G.map (Sym2.map some)) = G := by
    induction G using Multiset.induction_on with
    | empty => simp [retract]
    | cons e G ih =>
      induction e using Sym2.inductionOn with
      | _ a b => simp [retract] at ih ⊢; exact ih
  simpa [attach,retract] using aux E

omit [DecidableEq V] in
theorem nd_filterMap {L : List (Option V)} (hd : L.Nodup) : (L.filterMap id).Nodup := by
  induction L with
  | nil => simp
  | cons a L ih =>
    obtain ⟨ha,hL⟩ := List.nodup_cons.mp hd
    cases a with
    | none => simpa using ih hL
    | some a => simpa [List.mem_filterMap] using And.intro ha (ih hL)

theorem retract_links (z : V) {L : List (Option V)} (hd : L.Nodup)
    (hz : ∀ a, s(none,a) ∈ links L → a = some z) :
    retract z (links L) = links (L.filterMap id) := by
  induction L with
  | nil => simp [links,retract]
  | cons a L ih =>
    cases L with
    | nil => cases a <;> simp [links,retract]
    | cons b L =>
      have ih' := ih (List.nodup_cons.mp hd).2 (fun u hu => hz u (Multiset.mem_cons_of_mem hu))
      cases a with
      | none => simpa [retract,links] using ih'
      | some a =>
        cases b with
        | some b => simp [retract,links] at ih' ⊢; exact ih'
        | none =>
          cases L with
          | nil => simp [retract,links]
          | cons c L =>
            have ha := hz (some a) (by simp [links])
            have hc := hz c (by simp [links])
            exact ((List.nodup_cons.mp hd).1 (by simp [ha,hc])).elim

theorem Pack.retract_leaf {F : Multiset (Sym2 (Option V))} {r : Multiset (Option V)}
    (d : Pack F r) (hz : ∀ a, s(none,a) ∈ F → a = some z) :
    ∃ t, Pack (retract z F) t ∧ t.card ≤ r.card := by
  induction d with
  | nil => exact ⟨0,by simpa [retract] using (Pack.nil (V := V)),le_rfl⟩
  | @step a b L F r p _ ih =>
    obtain ⟨t,d,h⟩ := ih (fun u hu => hz _ (Multiset.mem_add.mpr (.inr hu)))
    have he := retract_links z p.nd (fun u hu => hz _ (Multiset.mem_add.mpr (.inl hu)))
    have hn := nd_filterMap p.nd
    have hh : retract z (links L + F) = retract z (links L) + retract z F := by
      simp [retract]
    rw [hh,he]
    cases hL : L.filterMap id with
    | nil => exact ⟨_,by simpa [links] using d,by simp; omega⟩
    | cons x K =>
      rw [hL] at hn
      have p' : Line x ((x :: K).getLast (by simp)) (x :: K) :=
        ⟨hn,rfl,List.getLast?_eq_some_getLast (by simp)⟩
      exact ⟨_,Pack.step p' d,by simp; omega⟩

omit [DecidableEq V] in
theorem attached_simple {E : Multiset (Sym2 V)} (hd : Simple E) : Simple (attach z E) := by
  have hi := Sym2.map.injective (Option.some_injective V)
  refine ⟨Multiset.nodup_cons.mpr ⟨?_,Multiset.Nodup.map hi hd.1⟩,?_⟩
  · intro h
    obtain ⟨e,_,h⟩ := Multiset.mem_map.mp h
    have : none ∈ Sym2.map some e := by rw [h]; simp
    simp [Sym2.mem_map] at this
  · intro a ha
    rcases Multiset.mem_cons.mp ha with h|h
    · cases a <;> simp at h
    · obtain ⟨e,he,h⟩ := Multiset.mem_map.mp h
      cases a with
      | none =>
        have : none ∈ Sym2.map some e := by rw [h]; simp
        simp [Sym2.mem_map] at this
      | some a =>
        have : e = s(a,a) := hi h
        exact hd.2 _ (this ▸ he)

theorem attach_deg (E : Multiset (Sym2 V)) (z x : V) :
    deg (attach z E) (some x) = deg E x + if x = z then 1 else 0 := by
  simp only [attach,deg,Multiset.countP_cons,Sym2.mem_iff,Option.some.injEq,
    reduceCtorEq,false_or,Multiset.countP_map,← Multiset.countP_eq_card_filter]
  congr 1
  apply Multiset.countP_congr rfl
  intro e _
  simp [Sym2.mem_map]

theorem Peelable.map {R : V → V → Prop} [DecidableRel R] {S : Finset V} (p : Peelable R S)
    {W : Type*} [DecidableEq W] (i : V ↪ W) (T : W → W → Prop) [DecidableRel T]
    (eq : ∀ a b, T (i a) (i b) ↔ R a b) : Peelable T (S.map i) := by
  have e (x : V) (U : Finset V) : (U.map i).filter (T (i x)) = (U.filter (R x)).map i := by
    rw [Finset.filter_map]
    congr 1
    exact Finset.filter_congr (fun a _ => eq _ _)
  induction p with
  | free h =>
    apply Peelable.free
    intro a ha b hb
    obtain ⟨a,h1,rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨b,h2,rfl⟩ := Finset.mem_map.mp hb
    exact fun hh => h _ h1 _ h2 ((eq a b).mp hh)
  | peel y hy ho hl _ ih =>
    apply Peelable.peel (i y) (Finset.mem_map.mpr ⟨_,hy,rfl⟩)
    · rwa [e,Finset.card_map]
    · rw [e,Finset.card_map]
      rcases hl with hl|hl
      · exact .inl hl
      right
      intro a ha
      obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp ha
      rw [e,Finset.card_map]
      exact hl x hx
    · rwa [e,← Finset.map_insert,← Finset.map_sdiff]

variable [Fintype V]

/-- We can leave a given even vertex out of the peeling order. -/
theorem Peelable.except {E : Multiset (Sym2 V)} (hd : Simple E) (hz : deg E z % 2 = 0)
    {S : Finset V} {R : V → V → Prop} [DecidableRel R]
    (p : Peelable R S) (hh : ∀ x, x ∈ S ↔ x ≠ z ∧ deg E x % 2 = 0)
    (ha : ∀ a b, R a b ↔ s(a,b) ∈ E) :
    ∃ t, Pack E t ∧ t.card ≤ Fintype.card V + 1 := by
  let i : V ↪ Option V := ⟨some, Option.some_injective V⟩
  let F := attach z E
  let T (a b : Option V) := s(a,b) ∈ F
  let : DecidableRel T := fun a b => inferInstanceAs (Decidable (s(a,b) ∈ F))
  have hi := Sym2.map.injective (Option.some_injective V)
  have ht (a b : V) : T (i a) (i b) ↔ R a b := by
    rw [ha]
    change s(some a,some b) ∈ attach z E ↔ _
    simp only [attach,Multiset.mem_cons,Multiset.mem_map]
    constructor
    · rintro (h|⟨e,he,h⟩)
      · simp at h
      · have : e = s(a,b) := hi h
        exact this ▸ he
    · exact fun h => .inr ⟨_,h,rfl⟩
  have hu (a : Option V) : a ∈ S.map i ↔ deg F a % 2 = 0 := by
    cases a with
    | none =>
      have he : deg F none = 1 := by
        simp [deg,F,attach,Multiset.countP_map,Sym2.mem_map]
      simp [i,he]
    | some x =>
      simp [i,hh,F,attach_deg]
      by_cases h : x = z
      · subst x; simp; omega
      · simp [h]
  obtain ⟨r,d,hr⟩ := (p.map i T ht).pack (attached_simple hd) hu (fun _ _ _ _ => Iff.rfl)
  have he (a : Option V) (h : s(none,a) ∈ F) : a = some z := by
    rcases Multiset.mem_cons.mp h with h|h
    · simpa using h
    obtain ⟨e,_,h⟩ := Multiset.mem_map.mp h
    have : none ∈ Sym2.map some e := by rw [h]; simp
    simp [Sym2.mem_map] at this
  obtain ⟨t,dt,ht⟩ := d.retract_leaf he
  rw [Fintype.card_option] at hr
  exact ⟨t,by simpa only [F,retract_attach] using dt,ht.trans hr⟩

open SimpleGraph
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem gallai_of_exception (z : V) (hz : G.degree z % 2 = 0)
    (p : Peelable G.Adj (Finset.univ.filter (fun x => x ≠ z ∧ G.degree x % 2 = 0))) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, ∃ u v, ∃ p : G.Walk u v, p.IsPath ∧ H = p.toSubgraph) ∧
      IsDecomposition G D ∧ D.card ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊ := by
  obtain ⟨t,d,h⟩ := p.except (simple_edges G) (z := z) (by simpa [deg,countP_edges] using hz)
    (fun x => by simp [deg,countP_edges]) (fun _ _ => by simp)
  exact d.solution G h

end Erdos583
