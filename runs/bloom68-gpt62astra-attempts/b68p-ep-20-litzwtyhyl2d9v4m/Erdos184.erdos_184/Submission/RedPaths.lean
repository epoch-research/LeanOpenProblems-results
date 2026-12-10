import Submission.Base

/-! # A bounded-endpoint partition into expanding paths

Sort the incidences by port (vertex and side), then by interval width. In this
single sorted array pair consecutive slots. A transversal of the edges and
the slot pairs orients the edges. We join an arrival to the departure in the
next pair only if they have the same port. This forces strict expansion, and
only near a boundary of the port can there be an unmatched end.
-/

namespace EG184
namespace RedPaths

open scoped Classical
open Function Finset Relation

noncomputable section

/-- There is one selected incidence per edge and one per pair of slots.
The complementary incidences likewise occur once per pair. -/
private theorem orient {A : Type*} [Fintype A]
    (d : A × Bool ≃ Fin (Fintype.card A) × Bool) :
    ∃ b : A → Bool, Bijective (fun a => (d (a, b a)).1) ∧
      Bijective (fun a => (d (a, !(b a))).1) := by
  classical
  let t (a : A) : Finset (Fin (Fintype.card A)) := {(d (a, false)).1, (d (a, true)).1}
  have hall (s : Finset A) : s.card ≤ (s.biUnion t).card := by
    have h : (s ×ˢ (univ : Finset Bool)).card ≤ ((s.biUnion t) ×ˢ (univ : Finset Bool)).card := by
      apply card_le_card_of_injOn d _ d.injective.injOn
      rintro ⟨a, b⟩ hab
      have ha := (mem_product.mp hab).1
      refine mem_product.mpr ⟨mem_biUnion.mpr ⟨a, ha, ?_⟩, mem_univ _⟩
      cases b <;> simp [t]
    simp only [card_product, card_univ, Fintype.card_bool] at h
    omega
  obtain ⟨f, hfi, hf⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).1 hall
  have pick (a : A) : ∃ b : Bool, (d (a,b)).1 = f a := by
    rcases mem_insert.mp (hf a) with h | h
    · exact ⟨false, h.symm⟩
    · exact ⟨true, (mem_singleton.mp h).symm⟩
  choose b hb using pick
  have hfb : Bijective f := (Fintype.bijective_iff_injective_and_card f).2 ⟨hfi, by simp⟩
  refine ⟨b, by simpa only [hb] using hfb, (Fintype.bijective_iff_surjective_and_card _).2 ⟨?_, by simp⟩⟩
  intro i
  obtain ⟨a, ha⟩ := hfb.2 i
  obtain ⟨⟨c,z⟩, hc⟩ := d.surjective (i, !(d (a,b a)).2)
  have hz : z ≠ b c := by
    rintro rfl
    have hi := congrArg Prod.fst hc
    change (d (c, b c)).1 = i at hi
    obtain rfl : c = a := hfi ((hb c).symm.trans (hi.trans ha.symm))
    have hbad := congrArg Prod.snd hc
    change (d (c, b c)).2 = !(d (c, b c)).2 at hbad
    exact (Bool.not_eq_self _).mp hbad.symm
  refine ⟨c, ?_⟩
  change (d (c, !(b c))).1 = i
  rw [← Bool.eq_not_of_ne hz]
  exact congrArg Prod.fst hc

/-- Convert an array position to its pair number and parity. -/
private def slots (m : ℕ) : Fin (m * 2) ≃ Fin m × Bool where
  toFun i := (⟨i.val / 2, by have := i.isLt; omega⟩, decide (i.val % 2 = 1))
  invFun p := ⟨p.1.val * 2 + p.2.toNat, by
    rcases p with ⟨i, b⟩; have := i.isLt; cases b <;> simp; omega⟩
  left_inv i := by
    apply Fin.ext
    simp only
    by_cases h : i.val % 2 = 1 <;> simp [h] <;> omega
  right_inv := by
    rintro ⟨i,b⟩
    cases b <;> simp [Fin.ext_iff]; omega

private structure Layout (A : Type*) [Fintype A] (port : A × Bool → ℕ) (width : A → ℕ) where
  side : A → Bool
  block : A × Bool → Fin (Fintype.card A)
  dep_bij : Bijective fun a => block (a, side a)
  arr_bij : Bijective fun a => block (a, !(side a))
  sorted : ∀ {x y}, block x < block y → port x ≤ port y ∧ (port x = port y → width x.1 < width y.1)

private theorem layout_exists {A : Type*} [Fintype A] (port : A × Bool → ℕ) (width : A → ℕ)
    (hinj : Injective fun x => (port x, width x.1)) : Nonempty (Layout A port width) := by
  let key (x : A × Bool) : ℕ ×ₗ ℕ := toLex (port x, width x.1)
  let : LinearOrder (A × Bool) := LinearOrder.lift' key (toLex.injective.comp hinj)
  let rank := (Fintype.orderIsoFinOfCardEq (A × Bool) (k := Fintype.card A * 2) (by simp)).symm
  let d := rank.toEquiv.trans (slots (Fintype.card A))
  obtain ⟨b, hb, hb'⟩ := orient d
  refine ⟨⟨b, fun x => (d x).1, hb, hb', ?_⟩⟩
  intro x y h
  change (rank x).val / 2 < (rank y).val / 2 at h
  have hr : rank x < rank y := by change (rank x).val < (rank y).val; omega
  have hk : key x < key y := rank.lt_iff_lt.mp hr
  exact Prod.Lex.toLex_lt_toLex'.mp hk

namespace Layout
variable {A : Type*} [Fintype A] {port : A × Bool → ℕ} {width : A → ℕ}
variable (l : Layout A port width)

private abbrev dep (a : A) : A × Bool := (a, l.side a)
private abbrev arr (a : A) : A × Bool := (a, !(l.side a))

/-- Link from the arrival in one pair to the departure in the next. -/
private def Link (a c : A) : Prop :=
  (l.block (l.arr a)).val + 1 = (l.block (l.dep c)).val ∧ port (l.arr a) = port (l.dep c)

private theorem leftUnique : Relator.LeftUnique l.Link := by
  intro x y z h₁ h₂
  exact l.arr_bij.1 (Fin.ext (Nat.add_right_cancel (h₁.1.trans h₂.1.symm)))

private theorem rightUnique : Relator.RightUnique l.Link := by
  intro x y z h₁ h₂
  exact l.dep_bij.1 (Fin.ext (h₁.1.symm.trans h₂.1))

private theorem growth {a c} (h : l.Link a c) : width a < width c :=
  (l.sorted (x := l.arr a) (y := l.dep c) (Fin.lt_def.mpr (Nat.lt_of_succ_le h.1.le))).2 h.2

private def Start (a : A) : Prop := ¬ ∃ c, l.Link c a
private def Stop (a : A) : Prop := ¬ ∃ c, l.Link a c

/-- Two unlinked departures at the same port cannot be more than one block apart. -/
private theorem start_close {a c} (hc : l.Start c) (hp : port (l.dep a) = port (l.dep c)) :
    (l.block (l.dep c)).val ≤ (l.block (l.dep a)).val + 1 := by
  by_contra! h
  let j : Fin (Fintype.card A) := ⟨(l.block (l.dep c)).val - 1, by have := (l.block (l.dep c)).isLt; omega⟩
  obtain ⟨z, hz⟩ := l.arr_bij.2 j
  have hj : (l.block (l.arr z)).val = (l.block (l.dep c)).val - 1 := congrArg Fin.val hz
  have h₁ := (l.sorted (x := l.dep a) (y := l.arr z) (Fin.lt_def.mpr (by omega))).1
  have h₂ := (l.sorted (x := l.arr z) (y := l.dep c) (Fin.lt_def.mpr (by omega))).1
  exact hc ⟨z, by constructor <;> omega⟩

/-- The corresponding statement for unlinked arrivals. -/
private theorem stop_close {a c} (ha : l.Stop a) (hp : port (l.arr a) = port (l.arr c)) :
    (l.block (l.arr c)).val ≤ (l.block (l.arr a)).val + 1 := by
  by_contra! h
  let j : Fin (Fintype.card A) := ⟨(l.block (l.arr a)).val + 1, by have := (l.block (l.arr c)).isLt; omega⟩
  obtain ⟨z, hz⟩ := l.dep_bij.2 j
  have hj : (l.block (l.dep z)).val = (l.block (l.arr a)).val + 1 := congrArg Fin.val hz
  have h₁ := (l.sorted (x := l.arr a) (y := l.dep z) (Fin.lt_def.mpr (by omega))).1
  have h₂ := (l.sorted (x := l.dep z) (y := l.arr c) (Fin.lt_def.mpr (by omega))).1
  exact ha ⟨z, by constructor <;> omega⟩

private theorem reach_start {a c} (h : ReflTransGen l.Link a c) (hc : l.Start c) : a = c := by
  rcases h.cases_tail with he | ⟨z, _, hz⟩
  · exact he.symm
  · exact (hc ⟨z,hz⟩).elim

private theorem reach_stop {a c} (h : ReflTransGen l.Link a c) (ha : l.Stop a) : a = c := by
  rcases h.cases_head with he | ⟨z, hz, _⟩
  · exact he
  · exact (ha ⟨z,hz⟩).elim

private theorem stop_unique {a e f} (he : l.Stop e) (hf : l.Stop f)
    (hae : ReflTransGen l.Link a e) (haf : ReflTransGen l.Link a f) : e = f := by
  rcases ReflTransGen.total_of_right_unique l.rightUnique hae haf with h | h
  · exact l.reach_stop h he
  · exact (l.reach_stop h hf).symm

private theorem exists_stop (a : A) : ∃ e, ReflTransGen l.Link a e ∧ l.Stop e := by
  let s := univ.filter (ReflTransGen l.Link a)
  have hs (x) : x ∈ s ↔ ReflTransGen l.Link a x := by simp [s]
  obtain ⟨e, he, hmax⟩ := s.exists_max_image width ⟨a, (hs a).2 .refl⟩
  refine ⟨e, (hs e).1 he, ?_⟩
  rintro ⟨f,hf⟩
  exact (l.growth hf).not_ge (hmax f ((hs f).2 (((hs e).1 he).tail hf)))

private def finish (a : A) : A := (l.exists_stop a).choose

private theorem finish_eq {a e} (hr : ReflTransGen l.Link a e) (hs : l.Stop e) : l.finish a = e :=
  l.stop_unique (l.exists_stop a).choose_spec.2 hs (l.exists_stop a).choose_spec.1 hr

end Layout

variable {V : Type*} [Fintype V] [LinearOrder V] {E : Edges V}

/-- An edge with its endpoints in canonical order. -/
private abbrev Arc (E : Edges V) := {p : V × V // p.1 < p.2 ∧ s(p.1,p.2) ∈ E}

private abbrev lo (e : Arc E) := e.val.1
private abbrev hi (e : Arc E) := e.val.2
private abbrev edge (e : Arc E) := s(lo e, hi e)

omit [Fintype V] in
private theorem edge_inj : Injective (edge (E := E)) := by
  intro e f he
  apply Subtype.ext
  rcases Sym2.eq_iff.mp he with h | h
  · exact Prod.ext h.1 h.2
  · have he : lo e < hi e := e.property.1
    rw [h.1, h.2] at he
    exact (asymm he f.property.1).elim

omit [Fintype V] in
private theorem edge_present {K : Finset V} (h : On E K) (z : Sym2 V) :
    z ∈ E → ∃ e : Arc E, edge e = z := by
  refine Sym2.inductionOn z ?_
  intro a b hz
  rcases lt_or_gt_of_ne (h _ _ hz).2.2 with hab | hba
  · exact ⟨⟨(a,b), hab, hz⟩, rfl⟩
  · exact ⟨⟨(b,a), hba, by change s(b,a) ∈ E; rw [Sym2.eq_swap]; exact hz⟩, Sym2.eq_swap⟩

private def coord (v : V) : ℕ := ((Fintype.orderIsoFinOfCardEq V rfl).symm v).val

private theorem coord_lt {u v : V} : coord u < coord v ↔ u < v :=
  (Fintype.orderIsoFinOfCardEq V rfl).symm.lt_iff_lt

private theorem coord_inj : Injective (coord (V := V)) :=
  Fin.val_injective.comp (Fintype.orderIsoFinOfCardEq V rfl).symm.injective

private def width (e : Arc E) := coord (hi e) - coord (lo e)
private def vertex (e : Arc E) (b : Bool) := if b then hi e else lo e
private def port (x : Arc E × Bool) := 2 * coord (vertex x.1 x.2) + x.2.toNat

private theorem port_eq {e f : Arc E} {b c : Bool} (hp : port (e,b) = port (f,c)) :
    b = c ∧ vertex e b = vertex f c := by
  cases b <;> cases c <;> simp_all [port, vertex] <;> first | omega | apply coord_inj; omega

private theorem key_inj : Injective (fun x : Arc E × Bool => (port x, width x.1)) := by
  rintro ⟨e,b⟩ ⟨f,c⟩ h
  obtain ⟨rfl,hv⟩ := port_eq (congrArg Prod.fst h)
  have hw : width e = width f := congrArg Prod.snd h
  have he := coord_lt.mpr e.property.1
  have hf := coord_lt.mpr f.property.1
  change coord (lo e) < coord (hi e) at he
  change coord (lo f) < coord (hi f) at hf
  unfold width at hw
  have hends : lo e = lo f ∧ hi e = hi f := by
    cases b with
    | false =>
      change lo e = lo f at hv
      rw [← hv] at hw hf
      exact ⟨hv, coord_inj (by omega)⟩
    | true =>
      change hi e = hi f at hv
      rw [← hv] at hw hf
      exact ⟨coord_inj (by omega), hv⟩
  exact Prod.ext (Subtype.ext (Prod.ext hends.1 hends.2)) rfl

private abbrev Routing (E : Edges V) := Layout (Arc E) port width

/-- A side and a block parity suffice to distinguish the exceptional incidences
at a fixed vertex. -/
private theorem boundary_card {v : V} {T : Finset (Arc E)} {b : Arc E → Bool} {n : ℕ}
    {idx : Arc E → Fin n} (hinj : Injective idx) (hv : ∀ a ∈ T, vertex a (b a) = v)
    (close : ∀ a ∈ T, ∀ c ∈ T, port (a,b a) = port (c,b c) → (idx c).val ≤ (idx a).val + 1) :
    T.card ≤ 4 := by
  let tag (a : Arc E) := (b a, (idx a).val % 2)
  have h : T.card ≤ ((univ : Finset Bool) ×ˢ range 2).card := by
    apply card_le_card_of_injOn tag
    · intro a ha
      exact mem_product.mpr ⟨mem_univ _, mem_range.mpr (Nat.mod_lt _ (by decide))⟩
    · intro a ha c hc h
      have hb : b a = b c := congrArg Prod.fst h
      have hp : port (a,b a) = port (c,b c) := by
        change 2 * coord (vertex a (b a)) + _ = 2 * coord (vertex c (b c)) + _
        rw [hv a ha, hv c hc, hb]
      have h₁ := close a ha c hc hp
      have h₂ := close c hc a ha hp.symm
      have h₃ : (idx a).val % 2 = (idx c).val % 2 := congrArg Prod.snd h
      exact hinj (Fin.ext (by omega))
  simpa using h

namespace Layout
variable (l : Routing E)

private def src (e : Arc E) := vertex e (l.side e)
private def dst (e : Arc E) := vertex e (!(l.side e))

private def startsAt (v : V) := univ.filter (fun e => l.Start e ∧ l.src e = v)
private def stopsAt (v : V) := univ.filter (fun e => l.Stop e ∧ l.dst e = v)

private theorem start_bound (v : V) : (l.startsAt v).card ≤ 4 :=
  boundary_card (v := v) l.dep_bij.1 (fun _ ha => (mem_filter.mp ha).2.2)
    (fun _ _ _ hc hp => l.start_close (mem_filter.mp hc).2.1 hp)

private theorem stop_bound (v : V) : (l.stopsAt v).card ≤ 4 :=
  boundary_card (v := v) l.arr_bij.1 (fun _ ha => (mem_filter.mp ha).2.2)
    (fun _ ha _ _ hp => l.stop_close (mem_filter.mp ha).2.1 hp)

private theorem link_geometry {e f} (h : l.Link e f) :
    l.dst e = l.src f ∧ lo f ≤ lo e ∧ hi e ≤ hi f ∧ (l.dst f < lo e ∨ hi e < l.dst f) := by
  obtain ⟨hs,hv⟩ := port_eq h.2
  refine ⟨hv, ?_⟩
  have hw := l.growth h
  change coord (hi e) - coord (lo e) < coord (hi f) - coord (lo f) at hw
  cases b : l.side f with
  | false =>
    have hl : lo e = lo f := by simpa [hs, b, vertex] using hv
    rw [← hl] at hw
    have hh : hi e < hi f := coord_lt.mp (by omega)
    exact ⟨hl.ge, hh.le, Or.inr (by simpa [dst, b, vertex] using hh)⟩
  | true =>
    have hh : hi e = hi f := by simpa [hs, b, vertex] using hv
    rw [← hh] at hw
    have hl : lo f < lo e := coord_lt.mp (by omega)
    exact ⟨hl.le, hh.le, Or.inl (by simpa [dst, b, vertex] using hl)⟩

private theorem dst_ne_src (e : Arc E) : l.dst e ≠ l.src e := by
  have he : lo e < hi e := e.property.1
  cases b : l.side e <;> simp [dst, src, b, vertex, he.ne, he.ne']

private theorem dst_src_edge (e : Arc E) : s(l.dst e, l.src e) = edge e := by
  cases b : l.side e <;> simp [dst, src, b, vertex, edge, Sym2.eq_swap]

omit [Fintype V] in
private theorem vertex_bounds (e : Arc E) (b : Bool) : lo e ≤ vertex e b ∧ vertex e b ≤ hi e := by
  cases b <;> simp [vertex, e.property.1.le]

/-- The backward vertex list ending (in traversal order) with edge `e`.
Its set of edges is precisely the set of predecessors in the reflexive
transitive closure of the link relation. -/
private structure History (e : Arc E) where
  verts : List V
  root : Arc E
  simple : verts.Nodup
  nontriv : 2 ≤ verts.length
  bounded : ∀ v ∈ verts, lo e ≤ v ∧ v ≤ hi e
  head_eq : verts.head? = some (l.dst e)
  last_eq : verts.getLast? = some (l.src root)
  start : l.Start root
  chain : ReflTransGen l.Link root e
  edges : ∀ z, z ∈ pathEdges verts ↔ ∃ a, edge a = z ∧ ReflTransGen l.Link a e

private def singleHistory (e : Arc E) (hs : l.Start e) : History l e where
  verts := [l.dst e, l.src e]
  root := e
  simple := by simp [l.dst_ne_src e]
  nontriv := by simp
  bounded := by
    intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> exact vertex_bounds e _
  head_eq := rfl
  last_eq := rfl
  start := hs
  chain := .refl
  edges := by
    intro z
    simp only [pathEdges, l.dst_src_edge, insert_empty_eq, mem_singleton]
    constructor
    · rintro rfl; exact ⟨e, rfl, .refl⟩
    · rintro ⟨a, rfl, ha⟩; rw [l.reach_start ha hs]

private def extendHistory {e f : Arc E} (h : l.Link e f) (H : History l e) : History l f := by
  obtain ⟨hend,hl,hh,hfar⟩ := l.link_geometry h
  have fresh : l.dst f ∉ H.verts := by
    intro hm
    have hb := H.bounded _ hm
    rcases hfar with hf | hf
    · exact hf.not_ge hb.1
    · exact hf.not_ge hb.2
  have he : pathEdges (l.dst f :: H.verts) = insert (edge f) (pathEdges H.verts) := by
    obtain ⟨rest,hrest⟩ := List.head?_eq_some_iff.mp H.head_eq
    rw [hrest, pathEdges, hend, l.dst_src_edge]
  refine {
    verts := l.dst f :: H.verts
    root := H.root
    simple := List.nodup_cons.mpr ⟨fresh, H.simple⟩
    nontriv := by simp only [List.length_cons]; have := H.nontriv; omega
    bounded := ?_
    head_eq := rfl
    last_eq := (List.getLast?_cons_of_ne_nil (by
      intro hz; have hh := H.head_eq; simp [hz] at hh)).trans H.last_eq
    start := H.start
    chain := H.chain.tail h
    edges := ?_ }
  · intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact vertex_bounds f _
    · obtain ⟨h₁,h₂⟩ := H.bounded _ hv
      exact ⟨hl.trans h₁, h₂.trans hh⟩
  · intro z
    rw [he, mem_insert, H.edges]
    constructor
    · rintro (rfl | ⟨a,hz,ha⟩)
      · exact ⟨f, rfl, .refl⟩
      · exact ⟨a, hz, ha.tail h⟩
    · rintro ⟨a,hz,ha⟩
      rcases ha.cases_tail with heq | ⟨c,hc,hcf⟩
      · exact Or.inl (heq.symm ▸ hz.symm)
      · obtain rfl : c = e := l.leftUnique hcf h
        exact Or.inr ⟨a, hz, hc⟩

private theorem history_exists (e : Arc E) : Nonempty (History l e) := by
  by_cases hp : ∃ f, l.Link f e
  · obtain ⟨f,hf⟩ := hp
    obtain ⟨H⟩ := history_exists f
    exact ⟨l.extendHistory hf H⟩
  · exact ⟨l.singleHistory e hp⟩
termination_by width e
decreasing_by exact l.growth hf

include l in
private theorem partition {K : Finset V} (h : On E K) :
    ∃ P : PathPartition E, P.paths.card ≤ 100 * K.card ∧
      ∀ v, (P.paths.filter (fun p => endAt v p)).card ≤ 100 := by
  let H (e : Arc E) := Classical.choice (l.history_exists e)
  let T := univ.filter l.Stop
  let S := T.image (fun e => (H e).verts)
  have hS (p) : p ∈ S ↔ ∃ e, l.Stop e ∧ (H e).verts = p := by simp [S,T]
  refine ⟨{ paths := S, simple := ?_, nontriv := ?_, covers := ?_, disj := ?_ }, ?_, ?_⟩
  · intro p hp
    obtain ⟨e,_,rfl⟩ := (hS _).1 hp
    exact (H e).simple
  · intro p hp
    obtain ⟨e,_,rfl⟩ := (hS _).1 hp
    exact (H e).nontriv
  · ext z
    constructor
    · intro hz
      obtain ⟨p,hp,hz⟩ := mem_biUnion.mp hz
      obtain ⟨e,_,rfl⟩ := (hS _).1 hp
      obtain ⟨a,rfl,_⟩ := ((H e).edges _).1 hz
      exact a.property.2
    · intro hz
      obtain ⟨a,rfl⟩ := edge_present h z hz
      obtain ⟨e,hr,he⟩ := l.exists_stop a
      exact mem_biUnion.mpr ⟨_, (hS _).2 ⟨e,he,rfl⟩, ((H e).edges _).2 ⟨a,rfl,hr⟩⟩
  · intro p hp q hq hpq
    obtain ⟨e,he,rfl⟩ := (hS _).1 hp
    obtain ⟨f,hf,rfl⟩ := (hS _).1 hq
    apply disjoint_left.mpr
    intro z hze hzf
    obtain ⟨a,ha,hr⟩ := ((H e).edges z).1 hze
    obtain ⟨b,hb,hs⟩ := ((H f).edges z).1 hzf
    obtain rfl : a = b := edge_inj (ha.trans hb.symm)
    exact hpq (congrArg (fun x => (H x).verts) (l.stop_unique he hf hr hs))
  · have hsub : T ⊆ K.biUnion l.stopsAt := by
      intro e he
      have hk : l.dst e ∈ K := (h (l.dst e) (l.src e) (by rw [l.dst_src_edge]; exact e.property.2)).1
      exact mem_biUnion.mpr ⟨_, hk, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp he).2, rfl⟩⟩
    calc
      S.card ≤ T.card := card_image_le
      _ ≤ (K.biUnion l.stopsAt).card := card_le_card hsub
      _ ≤ K.card * 4 := card_biUnion_le_card_mul _ _ _ (fun v _ => l.stop_bound v)
      _ ≤ 100 * K.card := by omega
  · intro v
    let U := (l.stopsAt v).image (fun e => (H e).verts)
    let W := (l.startsAt v).image (fun a => (H (l.finish a)).verts)
    have hsub : S.filter (endAt v) ⊆ U ∪ W := by
      intro p hp
      obtain ⟨hm,hend⟩ := mem_filter.mp hp
      obtain ⟨e,he,rfl⟩ := (hS _).1 hm
      rcases hend with hhead | hlast
      · have hv := Option.some.inj ((H e).head_eq.symm.trans hhead)
        exact mem_union_left _ (mem_image.mpr ⟨e, mem_filter.mpr ⟨mem_univ _, he, hv⟩, rfl⟩)
      · have hv := Option.some.inj ((H e).last_eq.symm.trans hlast)
        exact mem_union_right _ (mem_image.mpr ⟨(H e).root,
          mem_filter.mpr ⟨mem_univ _, (H e).start, hv⟩,
          congrArg (fun x => (H x).verts) (l.finish_eq (H e).chain he)⟩)
    have hU : U.card ≤ (l.stopsAt v).card := card_image_le
    have hW : W.card ≤ (l.startsAt v).card := card_image_le
    calc
      (S.filter (endAt v)).card ≤ (U ∪ W).card := card_le_card hsub
      _ ≤ U.card + W.card := card_union_le _ _
      _ ≤ 100 := by have := l.stop_bound v; have := l.start_bound v; omega

end Layout
end
end RedPaths

open scoped Classical in
theorem paths_bounded {V : Type*} [Fintype V] [LinearOrder V]
    (E : Edges V) (K : Finset V) (h : On E K) :
    ∃ P : PathPartition E, P.paths.card ≤ 100 * K.card ∧
      ∀ v, (P.paths.filter (fun p => endAt v p)).card ≤ 100 := by
  obtain ⟨l⟩ := RedPaths.layout_exists _ _ (RedPaths.key_inj (E := E))
  exact l.partition h

end EG184
