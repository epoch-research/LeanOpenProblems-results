import Submission.API
import Submission.PathCounts

/-! # The two-pole path shadow

`Partite` separates different positions even between different paths, so it is enough to
exclude collisions of interior vertices *at the same position*. The routing step for
positive `h` requires that edge labels have distinct ordered endpoint pairs.

This injectivity holds for the initial star and is preserved by the two-pole construction.
-/

namespace TuranReal
open Finset Vec SimpleGraph

namespace Shadow

private abbrev Long (V : Type) (h : ℕ) := Vec V (h+3)

variable {V : Type} {h : ℕ}

private def ends (p : Long V h) := (atN p 1, atN p (h+2))

private def Clash (p q : Long V h) : Prop :=
  ends p = ends q ∨ ∃ i : Fin h, atN p (i.val+2) = atN q (i.val+2)

private theorem partite_ne {j : ℕ} {S : Finset (Vec V j)} (hp : Partite S)
    {p q : Vec V j} (h₁ : p ∈ S) (h₂ : q ∈ S) {i l : ℕ} (hi : i ≤ j) (hl : l ≤ j)
    (hil : i ≠ l) : atN p i ≠ atN q l := by
  let a : Fin (j+1) := ⟨i, by omega⟩
  let b : Fin (j+1) := ⟨l, by omega⟩
  exact (atN_val p a) ▸ (atN_val q b) ▸ hp _ h₁ _ h₂ a b (fun e => hil (congrArg Fin.val e))

/-- A largest pole fiber contains at least the average number of paths. -/
private theorem fixed_poles [Fintype V] [Nonempty V] (S : Finset (Long V h)) :
    ∃ w w' : V, S.card ≤ (Fintype.card V)^2 * (fiber S w w').card := by
  classical
  let f (p : Long V h) := (atN p 0, atN p (h+3))
  obtain ⟨⟨w,w'⟩, _, hm⟩ := exists_max_image (univ : Finset (V × V))
    (fun y => (fiber S y.1 y.2).card) univ_nonempty
  refine ⟨w, w', ?_⟩
  calc
    S.card ≤ (fiber S w w').card * (S.image f).card := card_le_mul_card_image _ _ (by
      rintro ⟨u,v⟩ _
      simpa [fiber, f] using hm (u,v) (mem_univ _))
    _ ≤ (fiber S w w').card * Fintype.card (V × V) := Nat.mul_le_mul_left _ (card_le_univ _)
    _ = _ := by rw [Fintype.card_prod, pow_two, mul_comm]

open Classical in
/-- Fixing an interior vertex fixes the touching ends of a prefix and suffix. Both
pieces have length at most `h+1`, and together they recover the whole path. -/
private theorem mid_hit {S : Finset (Long V h)} {L : ℕ}
    (bd : ∀ s m, 0 < m → m ≤ h+1 → s+m ≤ h+3 → Bounded S s m L)
    (w w' z : V) (i : Fin h) :
    ((fiber S w w').filter (fun q => atN q (i.val+2) = z)).card ≤ L^2 := by
  classical
  let j := h+3
  let k := i.val+2
  have hk : 2 ≤ k ∧ k ≤ h+1 := by dsimp [k]; omega
  let P := fiber (S.image (seg 0 k)) w z
  let T := fiber (S.image (seg k (j-k))) z w'
  have hP : P.card ≤ L := bd 0 k (by omega) hk.2 (by omega) w z
  have hT : T.card ≤ L := bd k (j-k) (by dsimp [j]; omega) (by dsimp [j]; omega)
    (by dsimp [j]; omega) z w'
  calc
    _ ≤ (P ×ˢ T).card := by
      apply card_le_card_of_injOn (fun q => (seg 0 k q, seg k (j-k) q))
      · intro q hq
        obtain ⟨hq,hz⟩ := mem_filter.mp hq
        obtain ⟨hs,hw,hw'⟩ := mem_filter.mp hq
        apply mem_product.mpr
        constructor
        · exact mem_filter.mpr ⟨mem_image_of_mem _ hs, by simpa using hw, by simpa using hz⟩
        · exact mem_filter.mpr ⟨mem_image_of_mem _ hs, by simpa using hz,
            by simpa [show k+(j-k) = h+3 by dsimp [j]; omega] using hw'⟩
      · intro p _ q _ e
        exact eq_of_prefix_suffix (congrArg Prod.fst e) (congrArg Prod.snd e)
    _ = P.card * T.card := card_product ..
    _ ≤ L^2 := by simpa only [pow_two] using Nat.mul_le_mul hP hT

open Classical in
/-- With the poles fixed, a path is determined by its middle segment. -/
private theorem pair_hit {S : Finset (Long V h)} {L : ℕ}
    (bd : Bounded S 1 (h+1) L) (w w' : V) (e : V × V) :
    ((fiber S w w').filter (fun q => ends q = e)).card ≤ L := by
  classical
  refine (card_le_card_of_injOn (t := fiber (S.image (seg 1 (h+1))) e.1 e.2)
    (seg 1 (h+1)) ?_ ?_).trans (bd ..)
  · intro p hp
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    obtain ⟨hs,-,-⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_image_of_mem _ hs, by simpa [ends] using congrArg Prod.fst he,
      by simpa [ends, show 1+(h+1) = h+2 by omega] using congrArg Prod.snd he⟩
  · intro p hp q hq he
    obtain ⟨_,hw,hw'⟩ := mem_filter.mp (mem_filter.mp hp).1
    obtain ⟨_,hu,hu'⟩ := mem_filter.mp (mem_filter.mp hq).1
    funext i
    rw [← atN_val p i, ← atN_val q i]
    by_cases hi : i.val = 0
    · rw [hi, hw, hu]
    by_cases hj : i.val = h+3
    · rw [hj, hw', hu']
    exact atN_eq_of_seg_eq he (by omega) (by have := i.isLt; omega)

open Classical in
private theorem clash_bound {S : Finset (Long V h)} {L : ℕ}
    (bd : ∀ s m, 0 < m → m ≤ h+1 → s+m ≤ h+3 → Bounded S s m L)
    (w w' : V) (p : Long V h) :
    ((fiber S w w').filter (Clash p)).card ≤ L + h * L^2 := by
  classical
  let A := fiber S w w'
  let B := A.filter (fun q => ends q = ends p)
  let D (i : Fin h) := A.filter (fun q => atN q (i.val+2) = atN p (i.val+2))
  have hB : B.card ≤ L := pair_hit (bd 1 (h+1) (by omega) le_rfl (by omega)) w w' _
  have hD : (univ.biUnion D).card ≤ h * L^2 := by
    simpa using card_biUnion_le_card_mul univ D (L^2) (fun i _ => mid_hit bd w w' _ i)
  refine (card_le_card (t := B ∪ univ.biUnion D) ?_).trans
    ((card_union_le ..).trans (Nat.add_le_add hB hD))
  intro q hq
  obtain ⟨hq, he | ⟨i,hi⟩⟩ := mem_filter.mp hq
  · exact mem_union_left _ (mem_filter.mpr ⟨hq,he.symm⟩)
  · exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hq,hi.symm⟩⟩)

open Classical in
/-- Greedily remove a (closed) conflict neighborhood each time a path is selected. -/
private theorem pack {α : Type} (r : α → α → Prop) (refl : ∀ a, r a a)
    (symm : ∀ {a b}, r a b → r b a) (M : ℕ) (A : Finset α)
    (bound : ∀ p ∈ A, (A.filter (r p)).card ≤ M) :
    ∃ T ⊆ A, A.card ≤ M * T.card ∧ (T : Set α).Pairwise (fun p q => ¬r p q) := by
  classical
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with rfl | ⟨p,hp⟩
    · exact ⟨∅, Subset.rfl, by simp, by simp⟩
    let B := A.filter (r p)
    let D := A \ B
    have hpB : p ∈ B := mem_filter.mpr ⟨hp,refl _⟩
    have hpD : p ∉ D := fun h => (mem_sdiff.mp h).2 hpB
    have hD : D ⊂ A := Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset, fun he => hpD (he ▸ hp)⟩
    obtain ⟨T,hT,hcard,hi⟩ := ih D hD (by
      intro q hq
      exact (card_le_card (filter_subset_filter _ sdiff_subset)).trans (bound q (sdiff_subset hq)))
    have hpT : p ∉ T := fun h => hpD (hT h)
    refine ⟨insert p T, insert_subset hp (hT.trans sdiff_subset), ?_, ?_⟩
    · have eq := card_sdiff_add_card_eq_card (filter_subset (r p) A)
      rw [card_insert_of_notMem hpT, Nat.mul_succ]
      exact eq ▸ Nat.add_le_add hcard (bound p hp)
    · intro q hq u hu hne
      rcases mem_insert.mp hq with hqp | hqt
      · subst q
        have hut := (mem_insert.mp hu).resolve_left (Ne.symm hne)
        exact fun hr => (mem_sdiff.mp (hT hut)).2 (mem_filter.mpr ⟨sdiff_subset (hT hut),hr⟩)
      · rcases mem_insert.mp hu with hup | hut
        · subst u
          exact fun hr => (mem_sdiff.mp (hT hqt)).2 (mem_filter.mpr ⟨sdiff_subset (hT hqt),symm hr⟩)
        · exact hi hqt hut hne

private theorem selected (S : Finset (Long V h)) {L : ℕ}
    (bd : ∀ s m, 0 < m → m ≤ h+1 → s+m ≤ h+3 → Bounded S s m L)
    (w w' : V) : ∃ T ⊆ fiber S w w', (fiber S w w').card ≤ (L+h*L^2)*T.card ∧
      (T : Set (Long V h)).Pairwise (fun p q => ¬Clash p q) :=
  pack Clash (fun _ => Or.inl rfl) (by
    rintro p q (he | ⟨i,hi⟩)
    · exact Or.inl he.symm
    · exact Or.inr ⟨i,hi.symm⟩) _ _ (fun p _ => clash_bound bd w w' p)

/- The shadow uses the two endpoint subtypes. The sum tags record the color; partiteness
makes the map forgetting the tags injective. -/

open Classical in
private abbrev Left (T : Finset (Long V h)) := ↥(T.image (fun p => atN p 1))
open Classical in
private abbrev Right (T : Finset (Long V h)) := ↥(T.image (fun p => atN p (h+2)))
private abbrev Vertex (T : Finset (Long V h)) := Left T ⊕ Right T

open Classical in
private def left {T : Finset (Long V h)} (p : T) : Vertex T :=
  .inl ⟨_, mem_image_of_mem (fun q => atN q 1) p.prop⟩
open Classical in
private def right {T : Finset (Long V h)} (p : T) : Vertex T :=
  .inr ⟨_, mem_image_of_mem (fun q => atN q (h+2)) p.prop⟩

private def value {T : Finset (Long V h)} : Vertex T → V := Sum.elim Subtype.val Subtype.val
private def color {T : Finset (Long V h)} : Vertex T → Bool := Sum.elim (fun _ => false) (fun _ => true)

private theorem value_inj {T : Finset (Long V h)} (part : Partite T) :
    Function.Injective (value (T := T)) := by
  classical
  apply Subtype.val_injective.sumElim Subtype.val_injective
  intro a b
  obtain ⟨p,hp,e₁⟩ := mem_image.mp a.prop
  obtain ⟨q,hq,e₂⟩ := mem_image.mp b.prop
  rw [← e₁, ← e₂]
  exact partite_ne part hp hq (by omega) (by omega) (by omega)

private def graph (T : Finset (Long V h)) : SimpleGraph (Vertex T) :=
  fromRel (fun a b => ∃ p : T, left p = a ∧ right p = b)

private theorem vertex_bound [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {T : Finset (Long V h)} {w w' : V} (hw : ∀ p ∈ T, atN p 0 = w ∧ atN p (h+3) = w')
    (walk : ∀ p ∈ T, Walk G p) {D : ℕ} (hmax : ∀ v, G.degree v ≤ D) :
    Fintype.card (Vertex T) ≤ 2*D := by
  classical
  have hL : T.image (fun p => atN p 1) ⊆ G.neighborFinset w := by
    intro a ha
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
    exact (G.mem_neighborFinset _ _).mpr ((hw p hp).1 ▸ walk p hp 0 (by omega))
  have hR : T.image (fun p => atN p (h+2)) ⊆ G.neighborFinset w' := by
    intro b hb
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hb
    exact (G.mem_neighborFinset _ _).mpr ((hw p hp).2 ▸ (walk p hp (h+2) (by omega)).symm)
  rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe, two_mul]
  exact Nat.add_le_add ((card_le_card hL).trans (hmax w)) ((card_le_card hR).trans (hmax w'))

open Classical in
private theorem edge_bound {T : Finset (Long V h)}
    (pack : (T : Set (Long V h)).Pairwise (fun p q => ¬Clash p q)) :
    T.card ≤ (graph T).edgeFinset.card := by
  classical
  let edge (p : T) : (graph T).edgeFinset := ⟨s(left p, right p), by
    apply (graph T).mem_edgeFinset.mpr
    apply (graph T).mem_edgeSet.mpr
    exact (fromRel_adj ..).mpr ⟨Sum.inl_ne_inr, Or.inl ⟨p,rfl,rfl⟩⟩⟩
  have hinj : Function.Injective edge := by
    intro p q he
    apply Subtype.ext
    by_contra h
    rcases Sym2.eq_iff.mp (congrArg Subtype.val he : s(left p, right p) = s(left q, right q)) with
      ⟨e₁,e₂⟩ | ⟨e₁,-⟩
    · exact pack p.prop q.prop h (.inl (Prod.ext (congrArg value e₁) (congrArg value e₂)))
    · exact Sum.inl_ne_inr e₁
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective edge hinj

/-- One global reversal is allowed. `get` always indexes a path in source-to-destination
order, even when that is the reverse of its original order in the supply. -/
private def pos (h : ℕ) (rev : Bool) (i : ℕ) := if rev then h+3-i else i
private def get (rev : Bool) (p : Long V h) (i : ℕ) := atN p (pos h rev i)
private def flip (rev c : Bool) := if rev then !c else c
private def anc (h : ℕ) (c : Bool) := if c then h+2 else 1
private def pol (h : ℕ) (c : Bool) := if c then h+3 else 0

private theorem get_ne {T : Finset (Long V h)} (part : Partite T) (rev : Bool)
    (p q : T) {i j : ℕ} (hi : i ≤ h+3) (hj : j ≤ h+3) (hne : i ≠ j) :
    get rev p.val i ≠ get rev q.val j := by
  apply partite_ne part p.prop q.prop <;> cases rev <;> simp [pos] <;> omega

private theorem get_adj {G : SimpleGraph V} {p : Long V h} (walk : Walk G p)
    (rev : Bool) (i : ℕ) (hi : i < h+3) : G.Adj (get rev p i) (get rev p (i+1)) := by
  cases rev
  · exact walk i hi
  · have ha := (walk (h+3-(i+1)) (by omega)).symm
    rw [show h+3-(i+1)+1 = h+3-i by omega] at ha
    exact ha

private theorem shadow_coloring {T : Finset (Long V h)} {a b : Vertex T}
    (he : (graph T).Adj a b) : color a ≠ color b := by
  rcases ((fromRel_adj ..).mp he).2 with ⟨p,rfl,rfl⟩ | ⟨p,rfl,rfl⟩ <;> simp [color, left, right]

private theorem cover_vertex {T : Finset (Long V h)} (z : Vertex T) (rev c : Bool)
    (hc : color z = flip rev c) : ∃ p : T, get rev p.val (anc h c) = value z := by
  classical
  have hp : ∃ p : T, atN p.val (anc h (color z)) = value z := by
    cases z with
    | inl a => obtain ⟨p,hp,he⟩ := mem_image.mp a.prop; exact ⟨⟨p,hp⟩,he⟩
    | inr a => obtain ⟨p,hp,he⟩ := mem_image.mp a.prop; exact ⟨⟨p,hp⟩,he⟩
  have eq : pos h rev (anc h c) = anc h (flip rev c) := by
    cases c <;> cases rev <;> simp [pos, anc, flip]
  simpa only [get, eq, hc] using hp

private theorem cover_edge {T : Finset (Long V h)} {a b : Vertex T} (he : (graph T).Adj a b)
    (rev : Bool) (hc : color a = flip rev false) :
    ∃ p : T, get rev p.val 1 = value a ∧ get rev p.val (h+2) = value b := by
  rcases ((fromRel_adj ..).mp he).2 with ⟨p,rfl,rfl⟩ | ⟨p,rfl,rfl⟩
  · cases rev
    · exact ⟨p,rfl,rfl⟩
    · contradiction
  · cases rev
    · contradiction
    · exact ⟨p, by simp [get, pos, value, right], by simp [get, pos, value, left]⟩

/-- Lift the copy: each anchor is a shadow vertex, and each edge gets its selected path.
Simplicity of the labeled incidence diagram is used only for injectivity on interiors. -/
private theorem realize (F : Shape) (hc : Coherent F)
    (unique : 0 < h → Function.Injective (fun e : F.E => (F.src e, F.dst e)))
    {G : SimpleGraph V} {T : Finset (Long V h)} (hne : T.Nonempty) (part : Partite T)
    (walk : ∀ p ∈ T, Walk G p) {w w' : V} (hw : ∀ p ∈ T, atN p 0 = w ∧ atN p (h+3) = w')
    (pack : (T : Set (Long V h)).Pairwise (fun p q => ¬Clash p q))
    (copy : Occurs F (graph T)) : Routes F h G := by
  classical
  obtain ⟨f,hf⟩ := copy
  obtain ⟨rev, align⟩ : ∃ rev : Bool, ∀ v, color (f v) = flip rev (F.side v) := by
    rcases hc (fun v => color (f v)) (fun e => shadow_coloring (hf e)) with ha | ha
    · exact ⟨false,ha⟩
    · exact ⟨true,ha⟩
  let a : F.V ↪ V := ⟨fun v => value (f v), (value_inj part).comp f.injective⟩
  have cover (v : F.V) : ∃ p : T, get rev p.val (anc h (F.side v)) = a v :=
    cover_vertex (f v) rev _ (align v)
  have routes (e : F.E) : ∃ p : T, get rev p.val 1 = a (F.src e) ∧
      get rev p.val (h+2) = a (F.dst e) :=
    cover_edge (hf e) rev (by simpa only [F.src_side] using align (F.src e))
  choose r hr using routes
  have rinj (hh : 0 < h) : Function.Injective r := by
    intro e e' he
    apply unique hh
    apply Prod.ext <;> apply a.injective
    · rw [← (hr e).1, ← (hr e').1, he]
    · rw [← (hr e).2, ← (hr e').2, he]
  let u : T := ⟨hne.choose,hne.choose_spec⟩
  let pole (c : Bool) := get rev u.val (pol h c)
  have pole_on (c : Bool) (q : T) : pole c = get rev q.val (pol h c) := by
    have hu := hw u.val u.prop
    have hq := hw q.val q.prop
    cases c <;> cases rev <;> simp [pole, get, pos, pol, hu, hq]
  have pinj : Function.Injective pole := by
    intro b c he
    by_contra hbc
    apply get_ne part rev u u (i := pol h b) (j := pol h c) _ _ _ he <;>
      cases b <;> cases c <;> simp_all [pol]
  let inner (p : F.E × Fin h) := get rev (r p.1).val (p.2.val+2)
  have iinj : Function.Injective inner := by
    rintro ⟨e,i⟩ ⟨e',j⟩ he
    change get rev (r e).val (i.val+2) = get rev (r e').val (j.val+2) at he
    obtain rfl : i = j := by
      apply Fin.ext
      by_contra hn
      exact get_ne part rev (r e) (r e') (by have := i.isLt; omega) (by have := j.isLt; omega)
        (by omega) he
    have pe : r e = r e' := by
      apply Subtype.ext
      by_contra ne
      apply pack (r e).prop (r e').prop ne
      apply Or.inr
      cases rev
      · exact ⟨i,he⟩
      · refine ⟨i.rev, ?_⟩
        have eq : i.rev.val+2 = pos h true (i.val+2) := by simp [Fin.val_rev,pos]; omega
        simpa only [eq, get] using he
    exact Prod.ext (rinj (by have := i.isLt; omega) pe) rfl
  have p_a (c : Bool) (v : F.V) : pole c ≠ a v := by
    obtain ⟨q,hq⟩ := cover v
    rw [← hq]
    apply get_ne part rev u q <;> cases c <;> cases F.side v <;> simp [anc,pol]
  have p_i (c : Bool) (t : F.E × Fin h) : pole c ≠ inner t := by
    have := t.2.isLt
    apply get_ne part rev u (r t.1) <;> cases c <;> simp [pol] <;> omega
  have a_i (v : F.V) (t : F.E × Fin h) : a v ≠ inner t := by
    have := t.2.isLt
    obtain ⟨q,hq⟩ := cover v
    rw [← hq]
    apply get_ne part rev q (r t.1) <;> cases F.side v <;> simp [anc] <;> omega
  let emb : PoleV F h ↪ V := ⟨Sum.elim pole (Sum.elim a inner),
    pinj.sumElim (a.injective.sumElim iinj a_i) (fun c => Sum.rec (p_a c) (p_i c))⟩
  have thread_val (e : F.E) (i : ℕ) (hi : i ≤ h+1) :
      emb (thread F h e i) = get rev (r e).val (i+1) := by
    by_cases hz : i = 0
    · subst i; exact (hr e).1.symm
    by_cases ht : i-1 < h
    · simp only [thread, if_neg hz, dif_pos ht]
      change get rev (r e).val (i-1+2) = _
      rw [show i-1+2 = i+1 by omega]
    · simp only [thread, if_neg hz, dif_neg ht]
      exact (show i+1 = h+2 by omega) ▸ (hr e).2.symm
  refine ⟨emb, ?_, ?_⟩
  · intro v
    change G.Adj (pole (F.side v)) (a v)
    obtain ⟨q,hq⟩ := cover v
    rw [← hq, pole_on _ q]
    cases F.side v
    · exact get_adj (walk _ q.prop) rev 0 (by omega)
    · exact (get_adj (walk _ q.prop) rev (h+2) (by omega)).symm
  · intro e i hi
    rw [thread_val e _ (by omega), thread_val e _ (by omega)]
    exact get_adj (walk _ (r e).prop) rev (i+1) (by omega)

/-- Cancel the factor `n` in the denominator of the average, by using the degree
hypothesis to the power `a = h+2-x`. The remaining power is exactly `1+x`. -/
private theorem density {h n d Q t K : ℕ} {x U C : ℝ} (hn : 0 < n)
    (ha : 1 ≤ (h:ℝ)+2-x) (hC : 1 ≤ C) (hU : (Q:ℝ)*U*(2*(K:ℝ))^(1+x) < C)
    (hd : C*(n:ℝ)^(1/((h:ℝ)+2-x)) ≤ d) (count : d^(h+3) ≤ n*Q*t) :
    U * (2*(K:ℝ)*d)^(1+x) < t := by
  let a : ℝ := (h:ℝ)+2-x
  let b : ℝ := 1+x
  have ha₀ : 0 < a := zero_lt_one.trans_le ha
  have hn₀ : 0 < (n:ℝ) := by exact_mod_cast hn
  have hC₀ : 0 < C := zero_lt_one.trans_le hC
  have hd₀ : 0 < (d:ℝ) := lt_of_lt_of_le (mul_pos hC₀ (Real.rpow_pos_of_pos hn₀ _)) hd
  have hp : (Q:ℝ)*U*(2*(K:ℝ))^b*n < (d:ℝ)^a := calc
    _ < C*n := mul_lt_mul_of_pos_right hU hn₀
    _ ≤ C^a*n := mul_le_mul_of_nonneg_right (Real.self_le_rpow_of_one_le hC ha) hn₀.le
    _ = (C * (n:ℝ)^(1/a))^a := by
      rw [Real.mul_rpow hC₀.le (Real.rpow_nonneg hn₀.le _), one_div, Real.rpow_inv_rpow hn₀.le ha₀.ne']
    _ ≤ (d:ℝ)^a := Real.rpow_le_rpow (by positivity) hd ha₀.le
  apply lt_of_mul_lt_mul_left (a := (n:ℝ)*Q) _ (by positivity)
  calc
    _ = ((Q:ℝ)*U*(2*(K:ℝ))^b*n) * (d:ℝ)^b := by
      rw [Real.mul_rpow (by positivity : 0 ≤ 2*(K:ℝ)) hd₀.le]; dsimp [b]; ring
    _ < (d:ℝ)^a * (d:ℝ)^b := mul_lt_mul_of_pos_right hp (Real.rpow_pos_of_pos hd₀ b)
    _ = (d:ℝ)^(h+3) := by
      rw [← Real.rpow_add hd₀, show a+b = ((h+3:ℕ):ℝ) by dsimp [a,b]; push_cast; ring,
        Real.rpow_natCast]
    _ ≤ _ := by exact_mod_cast count

end Shadow

open Shadow in
/-- The two-pole transfer for simple incidence diagrams. If `h=0`, simplicity is not
needed. For positive `h`, a single shadow edge cannot witness several parallel labels. -/
theorem shadow_transfer (F : Shape) (h : ℕ) (x : ℝ) (hx : 0 ≤ x) (hx' : x < 1)
    (hc : Coherent F) (hu : Upper F x) (hs : CleanSupply F h)
    (hedges : 0 < h → Function.Injective (fun e : F.E => (F.src e, F.dst e))) :
    RegularForces F h (1 / ((h:ℝ)+2-x)) := by
  classical
  intro K
  obtain ⟨U,hU,force⟩ := hu
  obtain ⟨B,L,d₀,supply⟩ := hs K
  let M := L+h*L^2
  let Q := B*M
  let cost : ℝ := (Q:ℝ)*U*(2*(K:ℝ))^(1+x)
  let C : ℝ := d₀+2+cost
  have hc₀ : 0 ≤ cost := by dsimp only [cost]; positivity
  have hC : 1 ≤ C := by dsimp only [C]; linarith [Nat.cast_nonneg (α := ℝ) d₀]
  have ha : 1 ≤ (h:ℝ)+2-x := by linarith [Nat.cast_nonneg (α := ℝ) h]
  have hb : 0 ≤ 1+x := by linarith
  refine ⟨C,zero_lt_one.trans_le hC,?_⟩
  intro V _ G _ d hn hmin hmax hd
  let n := Fintype.card V
  let _ : Nonempty V := Fintype.card_pos_iff.mp hn
  have hn₁ : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hd₀ : d₀ ≤ d := by
    have hCd := (le_mul_of_one_le_right (zero_le_one.trans hC)
      (Real.one_le_rpow hn₁ (by positivity : 0 ≤ 1/((h:ℝ)+2-x)))).trans hd
    exact_mod_cast (show (d₀:ℝ) ≤ (d:ℝ) by dsimp only [C] at hCd; linarith)
  by_contra hfree
  obtain ⟨S,hpart,hwalk,hsz,bd⟩ := supply V G d hn hd₀ hmin hmax hfree
  obtain ⟨w,w',havg⟩ := fixed_poles S
  obtain ⟨T,hT,htsz,pack⟩ := selected S bd w w'
  have sub : T ⊆ S := hT.trans (filter_subset ..)
  have part : Partite T := fun p hp q hq => hpart p (sub hp) q (sub hq)
  have walk : ∀ p ∈ T, Walk G p := fun p hp => hwalk p (sub hp)
  have hw : ∀ p ∈ T, atN p 0 = w ∧ atN p (h+3) = w' := fun p hp => (mem_filter.mp (hT hp)).2
  have count : d^(h+3) ≤ n*Q*T.card := by
    apply Nat.le_of_mul_le_mul_left (c := n) _ hn
    calc
      n*d^(h+3) ≤ B*S.card := hsz
      _ ≤ B*(n^2 * (fiber S w w').card) := Nat.mul_le_mul_left _ havg
      _ ≤ B*(n^2 * (M*T.card)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ htsz)
      _ = n*(n*Q*T.card) := by dsimp [Q]; ring
  have many := density (K := K) hn ha hC (U := U) (Q := Q) (by dsimp only [C,cost]; linarith)
    hd count
  have hne : T.Nonempty := card_pos.mp (by
    exact_mod_cast (lt_of_le_of_lt (by positivity : 0 ≤ U*(2*(K:ℝ)*d)^(1+x)) many))
  have vbd : (Fintype.card (Vertex T) : ℝ) ≤ 2*(K:ℝ)*d := by
    exact_mod_cast ((vertex_bound hw walk hmax).trans_eq (Nat.mul_assoc ..).symm)
  apply hfree (realize F hc hedges hne part walk hw pack (force (Vertex T) (graph T) ?_))
  exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) vbd hb) hU.le).trans_lt
    (many.trans_le (by exact_mod_cast edge_bound pack))

end TuranReal
