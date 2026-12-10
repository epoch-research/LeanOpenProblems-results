import Submission.Route

/-! # Interval-monotone routes for graphs of arbitrary parity -/
open SimpleGraph
open scoped Classical
universe u v
set_option maxHeartbeats 1800000
namespace EGPaths

abbrev LocalRouteExists.{w} := ∀ {W : Type w} [Fintype W] [LinearOrder W] (G : SimpleGraph W),
  (∀ w, Even (G.degree w)) → ∃ R : EGBip.Route G, Set.InjOn
    (fun e : R.E ↦ e.val.2) {e | ((R.next e).val.2) ≤ e.val.1}

/-- A partial permutation of the darts of an orientation, with increasing two-step
turns and at most two breaks per vertex and direction. -/
structure NearRoute {W : Type u} [LinearOrder W] (H : SimpleGraph W) (A : Type v) [Fintype A] where
  dart : A → H.Dart
  uniqueDart : ∀ e ∈ H.edgeSet, ∃! a, (dart a).edge = e
  link : A → A → Prop
  succ_unique : ∀ {a b c}, link a b → link a c → b = c
  pred_unique : ∀ {a b c}, link a c → link b c → a = b
  joins : ∀ {a b}, link a b → (dart a).snd = (dart b).fst
  increases : ∀ {a b}, link a b → (dart a).fst < (dart b).snd
  start_bound : ∀ w, (Finset.univ.filter (fun a ↦ (dart a).fst = w ∧ ¬∃ b, link b a)).card ≤ 2
  end_bound : ∀ w, (Finset.univ.filter (fun a ↦ (dart a).snd = w ∧ ¬∃ b, link a b)).card ≤ 2

namespace EvenTwin
variable {W : Type u} [Fintype W] [LinearOrder W] (H : SimpleGraph W)
abbrev Twin (W : Type u) := Bool ×ₗ W
abbrev tm (b : Bool) (w : W) : Twin W := toLex (b,w)
abbrev layer (x : Twin W) := (ofLex x).1
abbrev base (x : Twin W) := (ofLex x).2

/-- Two copies of `H`, with each odd vertex joined to its twin. -/
noncomputable def graph : SimpleGraph (Twin W) where
  Adj x y := (layer x = layer y ∧ H.Adj (base x) (base y)) ∨
    (layer x ≠ layer y ∧ base x = base y ∧ ¬Even (H.degree (base x)))
  symm := ⟨by intro x y h; rcases h with ⟨hl,ha⟩ | ⟨hl,hb,ho⟩
              · exact Or.inl ⟨hl.symm,ha.symm⟩
              · exact Or.inr ⟨hl.symm,hb.symm,hb ▸ ho⟩⟩
  loopless := ⟨by simp⟩

@[simp] lemma graph_real_adj (b : Bool) (x y : W) : (graph H).Adj (tm b x) (tm b y) ↔ H.Adj x y := by
  simp [graph,tm,layer,base]

lemma even (x : Twin W) : Even ((graph H).degree x) := by
  classical
  obtain ⟨b,w⟩ := x
  let E : W ↪ Twin W := ⟨tm b, fun a c h ↦ congrArg base h⟩
  let N := (H.neighborFinset w).map E
  let T : Twin W := tm (!b) w
  have ht : T ∉ N := by
    simp only [N, Finset.mem_map, not_exists, not_and]
    intro z _ he
    have hh : b = !b := congrArg layer he
    exact Bool.not_ne_self _ hh.symm
  have memN (c : Bool) (z : W) : tm c z ∈ N ↔ b = c ∧ H.Adj w z := by
    change tm c z ∈ (H.neighborFinset w).map E ↔ _
    constructor
    · intro hm
      obtain ⟨a,ha,hEq⟩ := Finset.mem_map.mp hm
      have hbc : b = c := congrArg layer hEq
      have haz : a = z := congrArg base hEq
      exact ⟨hbc, haz ▸ ((H.mem_neighborFinset _ _).mp ha)⟩
    · rintro ⟨rfl,ha⟩
      exact Finset.mem_map.mpr ⟨z, (H.mem_neighborFinset _ _).mpr ha,rfl⟩
  have hh : (graph H).neighborFinset (tm b w) = if Even (H.degree w) then N else insert T N := by
    ext y
    obtain ⟨c,z⟩ := y
    change tm c z ∈ (graph H).neighborFinset (tm b w) ↔ _
    rw [mem_neighborFinset]
    change ((b = c ∧ H.Adj w z) ∨ (b ≠ c ∧ w = z ∧ ¬Even (H.degree w))) ↔ tm c z ∈ _
    split_ifs with hx
    · rw [memN]
      simp [hx]
    · rw [Finset.mem_insert, memN]
      change _ ↔ (c,z) = (!b,w) ∨ _
      cases b <;> cases c <;> simp [hx,eq_comm]
  change Even ((graph H).neighborFinset (tm b w)).card
  rw [hh]
  have hc : N.card = H.degree w := Finset.card_map _
  split_ifs with h
  · rwa [hc]
  · rwa [Finset.card_insert_of_notMem ht,hc,Nat.even_add_one]

end EvenTwin
open EvenTwin in
/-- Each vertex has at most two unmatched edges in each direction (the odd twin
edge, if present, and a single wrap in the ordered transition system). -/
theorem exists_nearRoute (LC : LocalRouteExists.{u}) {W : Type u} [Fintype W] [LinearOrder W]
    (H : SimpleGraph W) : ∃ (A : Type u) (_ : Fintype A), Nonempty (NearRoute H A) := by
  classical
  obtain ⟨R,hR⟩ := LC (graph H) (even H)
  let E : Finset (W × W) := Finset.univ.filter fun (x,y) ↦ (tm false x, tm false y) ∈ R.E
  have memE (x y : W) : (x,y) ∈ E ↔ (tm false x,tm false y) ∈ R.E := by simp [E]
  have cover (x y : W) : H.Adj x y ↔ (x,y) ∈ E ∨ (y,x) ∈ E := by
    rw [memE, memE, ← R.covers, graph_real_adj]
  have asymm (x y : W) : (x,y) ∈ E → (y,x) ∉ E := by
    simpa only [memE] using R.asymm (tm false x) (tm false y)
  let d (i : E) : H.Dart := ⟨i.val, (cover _ _).mpr (Or.inl i.property)⟩
  have uniq (e) (he : e ∈ H.edgeSet) : ∃! i : E, (d i).edge = e := by
    cases e using Sym2.ind with | _ x y =>
      obtain h | h := (cover x y).mp (H.mem_edgeSet.mp he)
      · refine ⟨⟨(x,y),h⟩,rfl,?_⟩
        intro i hi
        rcases dart_edge_eq_mk'_iff.mp hi with he | he
        · exact Subtype.ext he
        · exact (asymm _ _ h ((show i.val = (y,x) from he) ▸ i.property)).elim
      · refine ⟨⟨(y,x),h⟩,Sym2.eq_swap,?_⟩
        intro i hi
        rcases dart_edge_eq_mk'_iff.mp hi with he | he
        · exact (asymm _ _ h ((show i.val = (x,y) from he) ▸ i.property)).elim
        · exact Subtype.ext he
  let inc (i : E) : R.E := ⟨(tm false i.val.1,tm false i.val.2), (memE _ _).mp i.property⟩
  have inj : Function.Injective inc := fun i j hij ↦ Subtype.ext (congrArg (fun e : R.E ↦ (base e.val.1,base e.val.2)) hij)
  have rep (e : R.E) (h1 : layer e.val.1 = false) (h2 : layer e.val.2 = false) : ∃ i, inc i = e := by
    have htail : tm false (base e.val.1) = e.val.1 := toLex.injective (Prod.ext h1.symm rfl)
    have hhead : tm false (base e.val.2) = e.val.2 := toLex.injective (Prod.ext h2.symm rfl)
    refine ⟨⟨(base e.val.1,base e.val.2), (memE _ _).mpr (by rw [htail,hhead]; exact e.property)⟩, Subtype.ext (Prod.ext htail hhead)⟩
  let link (a b : E) := R.next (inc a) = inc b ∧ (d a).fst < (d b).snd
  have ob (e : R.E) : (graph H).Adj e.val.1 e.val.2 := (R.covers ..).mpr (Or.inl e.property)
  have fromOther (e : R.E) (w : W) (h : layer e.val.1 = true) (h' : e.val.2 = tm false w) :
      e.val.1 = tm true w := by
    have ha := ob e
    rw [h'] at ha
    rcases ha with ⟨h0,_⟩ | ⟨_,h1,_⟩
    · have : layer e.val.1 = false := h0
      simp_all
    · exact congrArg toLex (Prod.ext h h1)
  have toOther (e : R.E) (w : W) (h : layer e.val.2 = true) (h' : e.val.1 = tm false w) :
      e.val.2 = tm true w := by
    have ha := (ob e).symm
    rw [h'] at ha
    rcases ha with ⟨h0,_⟩ | ⟨_,h1,_⟩
    · have : layer e.val.2 = false := h0
      simp_all
    · exact congrArg toLex (Prod.ext h h1)
  refine ⟨E, inferInstance, ⟨⟨d, uniq, link, fun hab hac ↦ inj (hab.1.symm.trans hac.1),
    fun hac hbc ↦ inj (R.next.injective (hac.1.trans hbc.1.symm)), ?_, fun h ↦ h.2, ?_, ?_⟩⟩⟩
  · intro a b hab
    have hh := R.join' (inc a)
    rw [hab.1] at hh
    exact congrArg base hh.symm
  · intro w
    let p (i : E) := R.next.symm (inc i)
    have pp (i) : R.next (p i) = inc i := R.next.apply_symm_apply _
    have hd (i : E) : (p i).val.2 = tm false (d i).fst := by simpa only [pp] using (R.join' (p i)).symm
    have badp (i : E) (hs : ¬∃ b, link b i) (hr : layer (p i).val.1 = false) :
        (p i) ∈ {e | ((R.next e).val.2) ≤ e.val.1} := by
      obtain ⟨a,ha⟩ := rep (p i) hr (by rw [hd]; rfl)
      have hh : R.next (inc a) = inc i := ha ▸ pp i
      have hle : (d i).snd ≤ (d a).fst := le_of_not_gt (fun h ↦ hs ⟨a,hh,h⟩)
      change ((R.next (p i)).val.2) ≤ (p i).val.1
      rw [pp, ← ha]
      exact Prod.Lex.toLex_le_toLex.mpr (Or.inr ⟨rfl,hle⟩)
    have hk : (Finset.univ.filter (fun a ↦ (d a).fst = w ∧ ¬∃ b, link b a)).card ≤ (Finset.univ : Finset Bool).card := by
      apply Finset.card_le_card_of_injOn (fun i : E ↦ layer (p i).val.1) (fun _ _ ↦ Finset.mem_univ _)
      intro i hi j hj he
      obtain ⟨hi,his⟩ := (Finset.mem_filter.mp hi).2
      obtain ⟨hj,hjs⟩ := (Finset.mem_filter.mp hj).2
      have hi' : (p i).val.2 = tm false w := (hd i).trans (hi ▸ rfl)
      have hj' : (p j).val.2 = tm false w := (hd j).trans (hj ▸ rfl)
      have heq : p i = p j := by
        cases h : layer (p i).val.1
        · exact hR (badp _ his h) (badp _ hjs (he.symm.trans h)) (hi'.trans hj'.symm)
        · exact Subtype.ext (Prod.ext ((fromOther _ _ h hi').trans (fromOther _ _ (he.symm.trans h) hj').symm) (hi'.trans hj'.symm))
      exact inj (R.next.symm.injective heq)
    simpa using hk
  · intro w
    let q (i : E) := R.next (inc i)
    have hd (i : E) : (q i).val.1 = tm false (d i).snd := R.join' (inc i)
    have badq (i : E) (hs : ¬∃ b, link i b) (hr : layer (q i).val.2 = false) :
        (inc i) ∈ {e | ((R.next e).val.2) ≤ e.val.1} := by
      obtain ⟨b,hb⟩ := rep (q i) (by rw [hd]; rfl) hr
      have hle : (d b).snd ≤ (d i).fst := le_of_not_gt (fun h ↦ hs ⟨b,hb.symm,h⟩)
      change ((q i).val.2) ≤ (inc i).val.1
      rw [← hb]
      exact Prod.Lex.toLex_le_toLex.mpr (Or.inr ⟨rfl,hle⟩)
    have hk : (Finset.univ.filter (fun a ↦ (d a).snd = w ∧ ¬∃ b, link a b)).card ≤ (Finset.univ : Finset Bool).card := by
      apply Finset.card_le_card_of_injOn (fun i : E ↦ layer (q i).val.2) (fun _ _ ↦ Finset.mem_univ _)
      intro i hi j hj he
      obtain ⟨hi,his⟩ := (Finset.mem_filter.mp hi).2
      obtain ⟨hj,hjs⟩ := (Finset.mem_filter.mp hj).2
      have hi' : (q i).val.1 = tm false w := (hd i).trans (hi ▸ rfl)
      have hj' : (q j).val.1 = tm false w := (hd j).trans (hj ▸ rfl)
      cases h : layer (q i).val.2
      · exact inj (hR (badq _ his h) (badq _ hjs (he.symm.trans h)) (congrArg (tm false) (hi.trans hj.symm)))
      · apply inj (R.next.injective (Subtype.ext (Prod.ext (hi'.trans hj'.symm) ?_)))
        exact (toOther _ _ h hi').trans (toOther _ _ (he.symm.trans h) hj').symm
    simpa using hk

end EGPaths