import Submission.Counterbase

/-!
# Projection of the private book pin

In a four-fold blow-up of a linear graph, the six pages use up the two fibers
at the ends of the book. This forces each terminal group into a single fiber,
so projecting the hubs of a copy of `H` yields a copy of `F`.
-/

namespace E713

open SimpleGraph

private lemma local_adj (g : GroupId) {s t : Tag} (h : localRel s t) :
    H.Adj (g, s) (g, t) := by
  refine ⟨fun e => ?_, Or.inl (Or.inl ⟨rfl, h⟩)⟩
  have est : s = t := congrArg Prod.snd e
  subst t
  cases s <;> exact h

private lemma flag_adj {p : Pt} {l : Ln} (h : (p, l) ∈ flags) :
    H.Adj (.inl p, .term (pslot p l)) (.inr l, .term (lslot p l)) :=
  ⟨fun e => Sum.inl_ne_inr (congrArg Prod.fst e), Or.inl (Or.inr ⟨h, rfl, rfl⟩)⟩

variable {V : Type*} {B : SimpleGraph V}

private abbrev base (f : H.Copy (blow B)) (g : GroupId) (s : Tag) : V := (f (g, s)).1

private lemma base_adj (f : H.Copy (blow B)) (g : GroupId) {s t : Tag} (h : localRel s t) :
    B.Adj (base f g s) (base f g t) :=
  f.toHom.map_adj (local_adj g h)

/-- An injective labeling can use at most eight vertices over two distinct bases. -/
private lemma two_fiber_bound {α : Type*} (s : Finset α) (f : α → V × Fin 4)
    (hf : Function.Injective f) {u z : V} (huz : u ≠ z)
    (h : ∀ a ∈ s, (f a).1 = u ∨ (f a).1 = z) : s.card ≤ 8 := by
  classical
  let seats := ({u, z} : Finset V) ×ˢ (Finset.univ : Finset (Fin 4))
  have hm : Set.MapsTo f (↑s) (↑seats) := by
    intro a ha
    simpa [seats] using h a ha
  simpa [seats, huz] using Finset.card_le_card_of_injOn f hm hf.injOn

/-- If the other square witness shared the base of `v`, nine distinct tags
would have to fit in the eight seats of the book. -/
private lemma book_separates (hlin : Linear B) (f : H.Copy (blow B)) (g : GroupId) (i : Fin 3) :
    base f g (.v i) ≠ base f g (.w i) := by
  classical
  let q := base f g
  have vz : B.Adj (q (.v i)) (q (.z i)) := base_adj f g rfl
  have fold (j : Fin 6) : q (.b i j) = q (.v i) ∨ q (.a i j) = q (.z i) :=
    hlin (base_adj f g (s := .a i j) (t := .b i j) ⟨rfl, rfl⟩).symm
      (base_adj f g rfl) (base_adj f g rfl) vz
  -- Choose one occupant per page, even if both its diagonals fold.
  let pick (j : Fin 6) : Tag := if q (.b i j) = q (.v i) then .b i j else .a i j
  have pick_base (j : Fin 6) : q (pick j) = q (.v i) ∨ q (pick j) = q (.z i) := by
    dsimp only [pick]
    split
    · exact Or.inl ‹_›
    · exact Or.inr ((fold j).resolve_left ‹_›)
  have pick_tag (j : Fin 6) : pick j = .a i j ∨ pick j = .b i j := by
    dsimp only [pick]
    split <;> simp
  have inj : Function.Injective pick := by
    intro j k e
    rcases pick_tag j with hj | hj <;> rcases pick_tag k with hk | hk <;> simp_all
  let pages := Finset.univ.image pick
  let fixed : Finset Tag := {.v i, .z i, .w i}
  have disj : Disjoint fixed pages := by
    rw [Finset.disjoint_left]
    intro t ht hp
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp
    rcases pick_tag j with hj | hj <;> simp [fixed, hj] at ht
  intro hvw
  have cap : (fixed ∪ pages).card ≤ 8 := by
    refine two_fiber_bound _ (fun t => f (g, t)) ?_ vz.ne ?_
    · intro a b e
      exact congrArg Prod.snd (f.injective e)
    · intro t ht
      rcases Finset.mem_union.mp ht with ht | ht
      · simp only [fixed, Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact Or.inl hvw.symm
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ht
        exact pick_base j
  rw [Finset.card_union_of_disjoint disj] at cap
  simp [fixed, pages, Finset.card_image_of_injective _ inj] at cap

private lemma terminal_base (hlin : Linear B) (f : H.Copy (blow B)) (g : GroupId) (s : Fin 4) :
    base f g (.term s) = base f g (.term 0) := by
  cases s using Fin.cases with
  | zero => rfl
  | succ i =>
    refine Or.resolve_right (hlin ?_ ?_ ?_ ?_) (book_separates hlin f g i)
    · exact base_adj f g (Or.inr rfl)
    · exact base_adj f g (Or.inr rfl)
    · exact base_adj f g (Or.inl rfl)
    · exact base_adj f g (Or.inl rfl)

/-- Four terminals over one base exhaust its clone labels. In particular a hub
in the same fiber must be in this group, regardless of its side in `GroupId`. -/
private lemma hubs_injective (hlin : Linear B) (f : H.Copy (blow B)) :
    Function.Injective (fun g => base f g (.term 0)) := by
  intro g k hgk
  let seat (s : Fin 4) := (f (g, .term s)).2
  have hinj : Function.Injective seat := by
    intro a b hab
    have e : f (g, .term a) = f (g, .term b) := Prod.ext
      ((terminal_base hlin f g a).trans (terminal_base hlin f g b).symm) hab
    exact Tag.term.inj (congrArg Prod.snd (f.injective e))
  obtain ⟨s, hs⟩ := Finite.surjective_of_injective hinj (f (k, .term 0)).2
  have e : f (g, .term s) = f (k, .term 0) :=
    Prod.ext ((terminal_base hlin f g s).trans hgk) hs
  exact congrArg Prod.fst (f.injective e)

private lemma base_inc (hlin : Linear B) (f : H.Copy (blow B)) {g k : GroupId} (h : incRel g k) :
    B.Adj (base f g (.term 0)) (base f k (.term 0)) := by
  cases g with
  | inl p =>
    cases k with
    | inl _ => exact False.elim h
    | inr l =>
      rw [← terminal_base hlin f (.inl p) (pslot p l), ← terminal_base hlin f (.inr l) (lslot p l)]
      exact f.toHom.map_adj (flag_adj h)
  | inr _ => cases k <;> exact False.elim h

/-- Project a copy to the bases of its hubs. This is a copy, not just a graph homomorphism. -/
def pinProjection (hlin : Linear B) (f : H.Copy (blow B)) : F.Copy B where
  toHom := ⟨fun g => base f g (.term 0), fun {_ _} h =>
    h.2.elim (base_inc hlin f) (fun e => (base_inc hlin f e).symm)⟩
  injective' := hubs_injective hlin f

theorem pin_free {V : Type*} (B : SimpleGraph V) (hlin : Linear B) (hf : F.Free B) :
    H.Free (blow B) := by
  rintro ⟨f⟩
  exact hf ⟨pinProjection hlin f⟩

private def tagParity : Tag → Bool
  | .v _ | .w _ | .b _ _ => true
  | _ => false

/-- Reverse the local coloring on the line side, so exterior flags cross colors too. -/
private def bookColor (x : HV) : Bool := x.1.isRight ^^ tagParity x.2

private lemma local_parity_ne {s t : Tag} (h : localRel s t) : tagParity s ≠ tagParity t := by
  cases s <;> cases t <;> simp_all [localRel, tagParity]

private lemma outer_color_ne {a b : HV} (h : outerRel a b) : bookColor a ≠ bookColor b := by
  unfold outerRel at h
  split at h
  · change false ≠ true
    decide
  · exact h.elim

theorem H_isBipartite : H.IsBipartite := by
  have valid {a b : HV} (h : (a.1 = b.1 ∧ localRel a.2 b.2) ∨ outerRel a b) :
      bookColor a ≠ bookColor b := by
    rcases h with ⟨hg, ht⟩ | h
    · simpa only [bookColor, hg, ne_eq, Bool.xor_right_inj] using local_parity_ne ht
    · exact outer_color_ne h
  have c : H.Coloring Bool := Coloring.mk bookColor (fun {_ _} h =>
    h.2.elim valid fun e => (valid e).symm)
  simpa using c.colorable

open scoped Classical in
theorem two_le_H_edgeFinset_card : 2 ≤ H.edgeFinset.card := by
  let g : GroupId := .inl 0
  have hv : H.Adj (g, .term 0) (g, .v 0) := local_adj g (Or.inl rfl)
  have hw : H.Adj (g, .term 0) (g, .w 0) := local_adj g (Or.inl rfl)
  exact Finset.one_lt_card_iff.mpr ⟨_, _, mem_edgeFinset.mpr (H.mem_edgeSet.mpr hv),
    mem_edgeFinset.mpr (H.mem_edgeSet.mpr hw), by simp⟩

/-- Vertex count and relabeling for statements formulated on `Fin n`. -/
theorem card_HV : Fintype.card HV = 735 := by
  rw [Fintype.card_prod, ← Fintype.card_congr Tag.proxyTypeEquiv]
  simp [GroupId, Pt, Ln]

noncomputable abbrev H735 : SimpleGraph (Fin 735) := H.overFin card_HV

noncomputable def H735Iso : H ≃g H735 := H.overFinIso card_HV

theorem pin_free_735 (B : SimpleGraph V) (hlin : Linear B) (hf : F.Free B) : H735.Free (blow B) :=
  (free_congr_left H735Iso).mp (pin_free B hlin hf)

theorem H735_isBipartite : H735.IsBipartite := Colorable.of_hom H735Iso.symm.toHom H_isBipartite

open scoped Classical in
theorem two_le_H735_edgeFinset_card : 2 ≤ H735.edgeFinset.card :=
  H735Iso.card_edgeFinset_eq ▸ two_le_H_edgeFinset_card

end E713
