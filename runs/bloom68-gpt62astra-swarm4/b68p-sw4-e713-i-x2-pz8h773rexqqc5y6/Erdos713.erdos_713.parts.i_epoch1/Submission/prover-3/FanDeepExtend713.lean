import Submission.FanGuest713
import Submission.FanPoor713
import Submission.FanSpine713

/-!
# Extending an affluent-corner bare copy along deep edges

Both greedy steps use the cardinality of the actual guest label set, without
any assumptions about the ambient graph beyond those on the two corners,
the support degrees and the deep spines. All copies are ordinary copies.
-/

namespace Erdos713.FanDeepExtend
open Finset SimpleGraph Function Erdos713.FanGuest Erdos713.Wire
open scoped Classical

universe u
variable {V : Type u} {N k m t : ℕ}

/- ## Selecting disjoint private blocks around an already fixed drawing -/

/-- Allocate one labelled block per index, preserving every base vertex. A
forbidden set can be taken to be the image of a *total* tentative labelling:
even including the unused placeholder values keeps its size within budget. -/
private theorem drawBlocks {B I A : Type*} [Fintype B] [Fintype I] [Fintype A]
    (base : B ↪ V) (P : I → (A → V) → Prop) (hN : Fintype.card (B ⊕ (I × A)) ≤ N)
    (pick : ∀ i (S : Finset V), S.card ≤ N → ∃ e : A ↪ V, P i e ∧ ∀ a, e a ∉ S) :
    ∃ f : (B ⊕ (I × A)) ↪ V, (∀ b, f (.inl b) = base b) ∧
      ∀ i, P i (fun a => f (.inr (i,a))) := by
  let addr (g : I → A ↪ V) : B ⊕ (I × A) → V := Sum.elim base fun p => g p.1 p.2
  have draw (s : Finset I) : ∃ g : I → A ↪ V,
      (∀ i ∈ s, P i (g i) ∧ ∀ a b, g i a ≠ base b) ∧
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ a b, g i a ≠ g j b := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun i => (pick i ∅ (by simp)).choose, by simp, by simp⟩
    | @insert i s hi ih =>
      obtain ⟨g, hg, hd⟩ := ih
      let S := univ.image (addr g)
      have hS : S.card ≤ N := card_image_le.trans (by simpa only [card_univ] using hN)
      obtain ⟨e, he, hf⟩ := pick i S hS
      have sep₁ (a b) : e a ≠ base b := fun eq => hf a (eq ▸ mem_image_of_mem (addr g) (mem_univ (Sum.inl b : B ⊕ (I × A))))
      have sep₂ (a j b) : e a ≠ g j b := fun eq => hf a (eq ▸ mem_image_of_mem (addr g) (mem_univ (Sum.inr (j,b) : B ⊕ (I × A))))
      refine ⟨Function.update g i e, ?_, ?_⟩
      · intro j hj
        rcases mem_insert.mp hj with rfl | hj
        · simpa only [Function.update_self] using And.intro he sep₁
        · have hji : j ≠ i := fun eq => hi (eq ▸ hj)
          simpa only [Function.update_of_ne hji] using hg j hj
      · intro j hj l hl hjl
        rcases mem_insert.mp hj with rfl | hj
        · rw [Function.update_self, Function.update_of_ne hjl.symm]
          exact fun a b => sep₂ a l b
        rcases mem_insert.mp hl with rfl | hl
        · rw [Function.update_self, Function.update_of_ne hjl]
          exact fun a b => (sep₂ b j a).symm
        have hji : j ≠ i := fun eq => hi (eq ▸ hj)
        have hli : l ≠ i := fun eq => hi (eq ▸ hl)
        rw [Function.update_of_ne hji, Function.update_of_ne hli]
        exact hd j hj l hl hjl
  obtain ⟨g, hg, hd⟩ := draw univ
  have hp : Injective (fun p : I × A => g p.1 p.2) := by
    rintro ⟨i,a⟩ ⟨j,b⟩ eq
    by_cases h : i = j
    · subst j; exact Prod.ext rfl ((g i).injective eq)
    · exact (hd i (mem_univ _) j (mem_univ _) h a b eq).elim
  have hinj : Injective (addr g) := base.injective.sumElim hp fun b p =>
    ((hg p.1 (mem_univ _)).2 p.2 b).symm
  exact ⟨⟨addr g, hinj⟩, fun _ => rfl, fun i => (hg i (mem_univ _)).1⟩

/- ## From the supplied bare copy to a core copy, fixing all bare vertices -/

/-- The inclusion of the original labels in the core. -/
def bareSlot {k m : ℕ} : BareV → CoreV k m
  | .inl p => .inl (.inl p)
  | .inr l => .inr (.inl l)

private abbrev FanSlot (m : ℕ) := Fin m ⊕ Bool

private def coreSlots (k m : ℕ) : CoreV k m ≃ BareV ⊕ (FanIx k × FanSlot m) where
  toFun
    | .inl (.inl p) => .inl (.inl p)
    | .inr (.inl l) => .inl (.inr l)
    | .inl (.inr (i,a)) => .inr (i,.inl a)
    | .inr (.inr (i,b)) => .inr (i,.inr b)
  invFun
    | .inl v => bareSlot v
    | .inr (i,.inl a) => .inl (.inr (i,a))
    | .inr (i,.inr b) => .inr (.inr (i,b))
  left_inv := by rintro ((_|⟨_,_⟩)|(_|⟨_,_⟩)) <;> rfl
  right_inv := by rintro ((_|_)|⟨_,(_|_)⟩) <;> rfl

variable [Fintype V] {D G : SimpleGraph V}

/-- Attach all `Bool × Fin k` fans. The *given* bare copy is held fixed and
all private slots (including both spokes) are disjoint across the two banks. -/
theorem extendCore (hN : Fintype.card (CoreV k m) ≤ N) (c : bare.Copy D)
    (haff : ∀ side : Bool, FanPoor.FanAffluent D (c (.inl (.inl (corner side)))) m N) :
    ∃ q : (core k m).Copy D, ∀ v, q (bareSlot v) = c v := by
  let root (i : FanIx k) := c (.inl (.inl (corner i.1)))
  let P (i : FanIx k) (g : FanSlot m → V) :=
    (∀ b, D.Adj (root i) (g (.inr b))) ∧ ∀ a b, D.Adj (g (.inl a)) (g (.inr b))
  have pick (i : FanIx k) (S : Finset V) (hS : S.card ≤ N) :
      ∃ e : FanSlot m ↪ V, P i e ∧ ∀ a, e a ∉ S := by
    obtain ⟨x,y,hxy,hx,hy,hxS,hyS,z,hz⟩ := FanPoor.rootedFanAvoids_iff_witnesses.mp (haff i.1 S hS)
    let spokes : Bool → V | false => x | true => y
    have hi : Injective spokes := by
      rintro (_|_) (_|_) eq <;> first | rfl | exact (hxy eq).elim | exact (hxy eq.symm).elim
    let e : FanSlot m ↪ V := ⟨Sum.elim z spokes, z.injective.sumElim hi (by
      rintro a (_|_)
      · exact (hz a).1.ne'
      · exact (hz a).2.1.ne')⟩
    refine ⟨e, ⟨?_, ?_⟩, ?_⟩
    · rintro (_|_) <;> first | exact hx | exact hy
    · rintro a (_|_) <;> first | exact (hz a).1.symm | exact (hz a).2.1.symm
    · rintro (a|(_|_)) <;> first | exact (hz a).2.2.2 | exact hxS | exact hyS
  obtain ⟨f, hf, hp⟩ := drawBlocks (V := V) (N := N) ⟨c, c.injective⟩ P
    (by rwa [← Fintype.card_congr (coreSlots k m)]) pick
  let F (v : CoreV k m) := f (coreSlots k m v)
  have hinc : ∀ p l, coreInc p l → D.Adj (F (.inl p)) (F (.inr l)) := by
    rintro (p|⟨i,a⟩) (l|⟨j,b⟩) h
    · change D.Adj (f (.inl (.inl p))) (f (.inl (.inr l)))
      rw [hf,hf]; exact c.toHom.map_adj (show bare.Adj (.inl p) (.inr l) from h)
    · change p = .inl (corner j.1) at h; subst p
      change D.Adj (f (.inl (.inl (.inl (corner j.1))))) _
      rw [hf]; exact (hp j).1 b
    · exact h.elim
    · change i = j at h; subst j
      exact (hp i).2 a b
  let q : (core k m).Copy D := {
    toHom := ⟨F, by
      rintro (p|l) (p'|l') h
      · exact h.elim
      · exact hinc p l' h
      · exact (hinc p' l h).symm
      · exact h.elim⟩
    injective' := f.injective.comp (coreSlots k m).injective }
  exact ⟨q, by rintro (p|l) <;> exact hf _⟩

/- ## Restricting a deep book outside a prescribed vertex set -/

private def reindex {I J : Type*} (j : I ↪ J) : BookV I → BookV J
  | .a => .a | .b => .b | .left i => .left (j i) | .right i => .right (j i)

private def subBook {I J : Type*} (j : I ↪ J) : (book I).Copy (book J) := by
  have hi : Injective (reindex j) := by
    rintro (_|_|i|i) (_|_|i'|i') eq <;> simp_all [reindex]
  have ha {u v : BookV I} (h : bookArc u v) : bookArc (reindex j u) (reindex j v) := by
    cases u <;> cases v <;> simp_all [reindex, bookArc]
  exact ⟨⟨reindex j, fun h => ⟨hi.ne h.1, h.2.imp ha ha⟩⟩, hi⟩

omit [Fintype V] in
/-- Keep both endpoints, avoiding `S` on both interiors of each selected
page. Even if `S` hits different sides on different pages, its vertices spoil
at most `S.card` indices, since the *whole* deep book is injective. -/
theorem thinBook {x y : V} {T : ℕ} (h : FanBook.HasBook G T x y) (S : Finset V)
    (hT : S.card + t ≤ T) :
    ∃ e : (book (Fin t)).Copy G, e .a = x ∧ e .b = y ∧
      ∀ i, e (.left i) ∉ S ∧ e (.right i) ∉ S := by
  obtain ⟨d, dx, dy⟩ := h
  let hit (i : Fin T) : BookV (Fin T) := if d (.left i) ∈ S then .left i else .right i
  have hi : Injective hit := by
    intro i j eq
    dsimp only [hit] at eq
    split_ifs at eq <;> simp_all
  let bad := univ.filter (fun i : Fin T => d (hit i) ∈ S)
  have hb : bad.card ≤ S.card := card_le_card_of_injOn (fun i => d (hit i))
    (fun _ h => (mem_filter.mp h).2) (d.injective.comp hi).injOn
  have enough : Fintype.card (Fin t) ≤ (univ \ bad).card := by
    have h := card_le_card_sdiff_add_card (s := (univ : Finset (Fin T))) (t := bad)
    simp only [card_univ, Fintype.card_fin] at h ⊢; omega
  obtain ⟨j, hj⟩ := Embedding.exists_of_card_le_finset enough
  refine ⟨d.comp (subBook j), dx, dy, ?_⟩
  intro i
  change d (.left (j i)) ∉ S ∧ d (.right (j i)) ∉ S
  have hn : d (hit (j i)) ∉ S := fun hh =>
    (mem_sdiff.mp (hj (Set.mem_range_self i))).2 (mem_filter.mpr ⟨mem_univ _, hh⟩)
  by_cases hl : d (.left (j i)) ∈ S
  · exact (hn (by simpa only [hit, if_pos hl] using hl)).elim
  · exact ⟨hl, by simpa only [hit, if_neg hl] using hn⟩

/- ## Fresh private spines and pages at every marked core line -/

private abbrev BookSlot (t : ℕ) := Option (Fin t ⊕ Fin t)

private def privateLabel : BookSlot t → BookV (Fin t)
  | none => .b | some (.inl i) => .left i | some (.inr i) => .right i

private def fillBook {A : Type*} (x : A) (g : BookSlot t → A) : BookV (Fin t) → A
  | .a => x | .b => g none | .left i => g (some (.inl i)) | .right i => g (some (.inr i))

private def bookSlots (k m t : ℕ) : WV k m t ≃ CoreV k m ⊕ (ML k × BookSlot t) where
  toFun
    | .inl p => .inl (.inl p)
    | .inr (l,.a) => .inl (.inr l)
    | .inr (l,.b) => .inr (l,none)
    | .inr (l,.left i) => .inr (l,some (.inl i))
    | .inr (l,.right i) => .inr (l,some (.inr i))
  invFun
    | .inl (.inl p) => .inl p
    | .inl (.inr l) => .inr (l,.a)
    | .inr (l,b) => .inr (l,privateLabel b)
  left_inv := by rintro (p|⟨l,(_|_|_|_)⟩) <;> rfl
  right_inv := by rintro ((_|_)|⟨_,(_|(_|_))⟩) <;> rfl

/-- Even when there are no extra points in a fan, its spokes are nonisolated
(they see the pin); every original line has a flag incident to it. -/
private lemma mark_incident (l : ML k) : ∃ p : AP k m, coreInc p l := by
  rcases l with (l|⟨f,b⟩) | ⟨i,b⟩
  · obtain ⟨p, hp⟩ := (show ∀ l : NonFano.Line, ∃ p : NonFano.Point, NonFano.flag p l = true by decide) l
    exact ⟨.inl (.inr ⟨(p,l),hp⟩), rfl⟩
  · exact ⟨.inl (.inr f),rfl⟩
  · exact ⟨.inl (.inl (corner i.1)),rfl⟩

/-- Decorate a fixed core copy with an ordinary book at each of its marked
lines. Each spine is an edge of `D`; its page interiors need only lie in `G`. -/
theorem extendBooks (hDG : D ≤ G) (hN : Fintype.card (WV k m t) ≤ N)
    (hdeg : ∀ v ∈ D.support, N + 1 ≤ D.degree v)
    (hdeep : ∀ {x y}, D.Adj x y → FanBook.HasBook G (N+t+2) x y)
    (q : (core k m).Copy D) :
    ∃ e : (W k m t).Copy G, ∀ v, e (coreCopy v) = q v := by
  let P (l : ML k) (g : BookSlot t → V) := ∀ {u v}, (book (Fin t)).Adj u v →
    G.Adj (fillBook (q (.inr l)) g u) (fillBook (q (.inr l)) g v)
  have pick (l : ML k) (S : Finset V) (hS : S.card ≤ N) :
      ∃ f : BookSlot t ↪ V, P l f ∧ ∀ a, f a ∉ S := by
    obtain ⟨p,hp⟩ := mark_incident (m := m) l
    have ha := q.toHom.map_adj (show (core k m).Adj (.inr l) (.inl p) from hp)
    have hlt : S.card < (D.neighborFinset (q (.inr l))).card :=
      (Nat.lt_succ_of_le hS).trans_le (hdeg _ ha.mem_support_left)
    obtain ⟨y,hy,hyS⟩ := exists_mem_notMem_of_card_lt_card hlt
    obtain ⟨d,hx,hy',fresh⟩ := thinBook (t := t) (hdeep ((D.mem_neighborFinset _ _).mp hy)) S (by omega)
    let f : BookSlot t ↪ V := ⟨fun a => d (privateLabel a), d.injective.comp (by
      rintro (_|(_|_)) (_|(_|_)) eq <;> simp_all [privateLabel])⟩
    have fill_eq : fillBook (q (.inr l)) f = d := by
      funext u; cases u <;> first | exact hx.symm | rfl
    refine ⟨f, ?_, ?_⟩
    · dsimp only [P]; rw [fill_eq]; exact fun h => d.toHom.map_adj h
    · rintro (_|(i|i))
      · change d .b ∉ S; rwa [hy']
      · exact (fresh i).1
      · exact (fresh i).2
  obtain ⟨f, hf, hp⟩ := drawBlocks q.toEmbedding P
    (by rwa [← Fintype.card_congr (bookSlots k m t)]) pick
  let pts (p : AP k m) := f (.inl (.inl p))
  let books (l : ML k) := fillBook (f (.inl (.inr l))) (fun a => f (.inr (l,a)))
  have hmap : Sum.elim pts (Function.uncurry books) = (⇑f) ∘ (bookSlots k m t) := by
    funext v; rcases v with p | ⟨l,(_|_|i|i)⟩ <;> rfl
  have hi : Injective (Sum.elim pts (Function.uncurry books)) := hmap ▸ f.injective.comp (bookSlots k m t).injective
  have hinc (p l) (h : coreInc p l) : G.Adj (pts p) (books l .a) := by
    change G.Adj (f (.inl (.inl p))) (f (.inl (.inr l)))
    rw [hf,hf]; exact hDG (q.toHom.map_adj (show (core k m).Adj (.inl p) (.inr l) from h))
  have hbook (l) {u v} (h : (book (Fin t)).Adj u v) : G.Adj (books l u) (books l v) := by
    dsimp only [books]; rw [hf]; exact hp l h
  let e := FanGuest.copyOf pts books hi hinc hbook
  exact ⟨e, by rintro (p|l) <;> exact hf _⟩

/-- Strong form: the new `W` drawing extends the *specified* bare drawing
on every original label, with the two Boolean pins in their given positions. -/
theorem extendCopy (hDG : D ≤ G) (hN : Fintype.card (WV k m t) ≤ N)
    (hdeg : ∀ v ∈ D.support, N + 1 ≤ D.degree v)
    (hdeep : ∀ {x y}, D.Adj x y → FanBook.HasBook G (N+t+2) x y)
    (c : bare.Copy D)
    (haff : ∀ side : Bool, FanPoor.FanAffluent D (c (.inl (.inl (corner side)))) m N) :
    ∃ e : (W k m t).Copy G, ∀ v, e (coreCopy (bareSlot v)) = c v := by
  have hc := Fintype.card_le_of_embedding (coreCopy (k := k) (m := m) (t := t)).toEmbedding
  obtain ⟨q,hq⟩ := extendCore (hc.trans hN) c haff
  obtain ⟨e,he⟩ := extendBooks hDG hN hdeg hdeep q
  exact ⟨e, fun v => (he _).trans (hq v)⟩

/-- The deep-tail interface: no global minimum degree is needed and only the
two designated corners of the actual bare copy need be affluent in `D`. -/
theorem extend (hDG : D ≤ G) (hN : Fintype.card (WV k m t) ≤ N)
    (hdeg : ∀ v ∈ D.support, N + 1 ≤ D.degree v)
    (hdeep : ∀ {x y}, D.Adj x y → FanBook.HasBook G (N+t+2) x y)
    (c : bare.Copy D)
    (haff : ∀ side : Bool, FanPoor.FanAffluent D (c (.inl (.inl (corner side)))) m N) :
    W k m t ⊑ G := by
  obtain ⟨e,-⟩ := extendCopy hDG hN hdeg hdeep c haff
  exact ⟨e⟩

end Erdos713.FanDeepExtend
