import Submission.NonFano.NFGeometryDefs

/-! # Parameter counting for good Fano frames

All reconstructions use uniqueness at the particular pair being queried. No
ambient codegree bound (and no uniqueness for pairs involving the diagonal
*line*) is needed.
-/

namespace NonFano.Geo
open Finset SimpleGraph
open scoped Classical

variable {V : Type*} {G : SimpleGraph V}

/-- `w` is the unique common neighbor of the distinct labels `u,v`. Used in
both orientations: as a point join and as a line meet. -/
structure UniqueAt (G : SimpleGraph V) (u v w : V) : Prop where
  uniq : Uniq G u v
  left : G.Adj u w
  right : G.Adj v w

lemma UniqueAt.output_eq {a b t a' b' t' : V} (h : UniqueAt G a b t)
    (h' : UniqueAt G a' b' t') (ea : a = a') (eb : b = b') : t = t' := by
  subst a' b'
  exact h.uniq.eq ⟨h.left,h.right⟩ ⟨h'.left,h'.right⟩

namespace Good
variable {p l p' l' : Fin 7 → V}

lemma incident (h : Good G p l) (i j : Fin 7) (ht : i ∈ fanoRow j := by decide) :
    G.Adj (p i) (l j) := h.2.2.1 i j ht

lemma joinAt (h : Good G p l) (i j k : Fin 7)
    (ht : i ≠ j ∧ i ∈ fanoRow k ∧ j ∈ fanoRow k := by decide) :
    UniqueAt G (p i) (p j) (l k) :=
  ⟨h.2.2.2.1 ht.1, h.incident i k ht.2.1, h.incident j k ht.2.2⟩

lemma meetAt (h : Good G p l) (i j : Fin 6) (k : Fin 7)
    (ht : i ≠ j ∧ k ∈ fanoRow i.castSucc ∧ k ∈ fanoRow j.castSucc := by decide) :
    UniqueAt G (l i.castSucc) (l j.castSucc) (p k) :=
  ⟨h.2.2.2.2 ht.1, (h.incident k _ ht.2.1).symm, (h.incident k _ ht.2.2).symm⟩

private lemma agree_join (h : Good G p l) (h' : Good G p' l') (i j k : Fin 7)
    (ei : p i = p' i) (ej : p j = p' j)
    (ht : i ≠ j ∧ i ∈ fanoRow k ∧ j ∈ fanoRow k := by decide) : l k = l' k :=
  (h.joinAt i j k ht).output_eq (h'.joinAt i j k ht) ei ej

private lemma agree_meet (h : Good G p l) (h' : Good G p' l') (i j : Fin 6) (k : Fin 7)
    (ei : l i.castSucc = l' i.castSucc) (ej : l j.castSucc = l' j.castSucc)
    (ht : i ≠ j ∧ k ∈ fanoRow i.castSucc ∧ k ∈ fanoRow j.castSucc := by decide) : p k = p' k :=
  (h.meetAt i j k ht).output_eq (h'.meetAt i j k ht) ei ej

/-- Ordered base labels determine all fourteen labels of a good frame. -/
theorem eq_of_base (h : Good G p l) (h' : Good G p' l')
    (hA : p 0 = p' 0) (hB : p 1 = p' 1) (hC : p 2 = p' 2) (hD : p 3 = p' 3) :
    p = p' ∧ l = l' := by
  have hAB := h.agree_join h' 0 1 0 hA hB
  have hCD := h.agree_join h' 2 3 1 hC hD
  have hAC := h.agree_join h' 0 2 2 hA hC
  have hBD := h.agree_join h' 1 3 3 hB hD
  have hAD := h.agree_join h' 0 3 4 hA hD
  have hBC := h.agree_join h' 1 2 5 hB hC
  have hX := h.agree_meet h' 0 1 4 hAB hCD
  have hY := h.agree_meet h' 2 3 5 hAC hBD
  have hZ := h.agree_meet h' 4 5 6 hAD hBC
  have hL := h.agree_join h' 4 5 6 hX hY
  constructor <;> funext i <;> fin_cases i <;> assumption

/-- Within an anchor, the three lines `AB,CD,AC` recover the base:
intersect to obtain `A,C`, join `ZA`, intersect to obtain `D`, join `YD`,
then intersect to obtain `B`. -/
theorem eq_of_parameters (h : Good G p l) (h' : Good G p' l')
    (hy : p 5 = p' 5) (hz : p 6 = p' 6)
    (hr : l 0 = l' 0) (hs : l 1 = l' 1) (hc : l 2 = l' 2) : p = p' ∧ l = l' := by
  have hA := h.agree_meet h' 0 2 0 hr hc
  have hC := h.agree_meet h' 1 2 2 hs hc
  have hAD := h.agree_join h' 6 0 4 hz hA
  have hD := h.agree_meet h' 1 4 3 hs hAD
  have hBD := h.agree_join h' 5 3 3 hy hD
  have hB := h.agree_meet h' 0 3 1 hr hBD
  exact h.eq_of_base h' hA hB hC hD

end Good

namespace FrameChart

/-- A common alphabet for *all* pencils. The total map is used only on
neighbors; no injectivity is asserted away from the pencil. -/
structure Pencils (G : SimpleGraph V) (D : ℕ) where
  code : V → V → Fin D
  inj : ∀ {v a b}, G.Adj v a → G.Adj v b → code v a = code v b → a = b

lemma exists_pencils [Fintype V] {D : ℕ} (hD : 0 < D)
    (deg : ∀ x, G.degree x ≤ D) : Nonempty (Pencils G D) := by
  classical
  have exists_emb (v : V) : Nonempty (G.neighborSet v ↪ Fin D) :=
    Function.Embedding.nonempty_of_card_le (by
      simpa only [Fintype.card_fin, G.card_neighborSet_eq_degree] using deg v)
  let e (v : V) := (exists_emb v).some
  refine ⟨⟨fun v a => if h : G.Adj v a then e v ⟨a,h⟩ else ⟨0,hD⟩, ?_⟩⟩
  intro v a b ha hb hab
  simp only [dif_pos ha, dif_pos hb] at hab
  exact congrArg Subtype.val ((e v).injective hab)

/-- Line of the diagonal, with an ordered triple of points on it. -/
abbrev Anchor (G : SimpleGraph V) :=
  Σ L : V, G.neighborSet L × G.neighborSet L × G.neighborSet L

abbrev Anchor.x (a : Anchor G) : V := a.2.1.val
abbrev Anchor.y (a : Anchor G) : V := a.2.2.1.val
abbrev Anchor.z (a : Anchor G) : V := a.2.2.2.val

abbrev Triple (D : ℕ) := Fin D × Fin D × Fin D
abbrev Frame (G : SimpleGraph V) := {q : (Fin 7 → V) × (Fin 7 → V) // Good G q.1 q.2}

namespace Frame
abbrev p (q : Frame G) : Fin 7 → V := q.val.1
abbrev l (q : Frame G) : Fin 7 → V := q.val.2
lemma good (q : Frame G) : Good G q.p q.l := q.property

def anchor (q : Frame G) : Anchor G :=
  ⟨q.l 6, ⟨q.p 4,(q.good.incident 4 6).symm⟩,
    ⟨q.p 5,(q.good.incident 5 6).symm⟩, ⟨q.p 6,(q.good.incident 6 6).symm⟩⟩

def triple {D : ℕ} (q : Frame G) (E : Pencils G D) : Triple D :=
  (E.code (q.p 4) (q.l 0), E.code (q.p 4) (q.l 1), E.code (q.p 5) (q.l 2))

lemma eq_of_anchor_triple {D : ℕ} (E : Pencils G D) {q q' : Frame G}
    (ha : q.anchor = q'.anchor) (ht : q.triple E = q'.triple E) : q = q' := by
  have hx : q.p 4 = q'.p 4 := congrArg Anchor.x ha
  have hy : q.p 5 = q'.p 5 := congrArg Anchor.y ha
  have hz : q.p 6 = q'.p 6 := congrArg Anchor.z ha
  have line (i j : Fin 7) (hi : q.p i = q'.p i)
      (he : E.code (q.p i) (q.l j) = E.code (q'.p i) (q'.l j))
      (hij : i ∈ fanoRow j := by decide) : q.l j = q'.l j :=
    E.inj (q.good.incident i j hij) (hi ▸ q'.good.incident i j hij)
      (by simpa only [hi] using he)
  have hr := line 4 0 hx (congrArg Prod.fst ht)
  have hs := line 4 1 hx (congrArg (fun u => u.2.1) ht)
  have hc := line 5 2 hy (congrArg (fun u => u.2.2) ht)
  obtain ⟨ep,el⟩ := q.good.eq_of_parameters q'.good hy hz hr hs hc
  exact Subtype.ext (Prod.ext ep el)

end Frame

lemma card_frame [Fintype V] : Fintype.card (Frame G) = frames G := Fintype.card_subtype _

lemma card_anchor [Fintype V] {D : ℕ} (deg : ∀ x, G.degree x ≤ D) :
    Fintype.card (Anchor G) ≤ Fintype.card V * D^3 := by
  classical
  calc
    _ = ∑ x, G.degree x ^ 3 := by
      simp only [Anchor, Fintype.card_sigma, Fintype.card_prod, G.card_neighborSet_eq_degree]
      exact sum_congr rfl fun _ _ => by ring
    _ ≤ ∑ _ : V, D^3 := sum_le_sum fun x _ => Nat.pow_le_pow_left (deg x) 3
    _ = _ := by simp

/-- Integer-weighted pigeonhole, followed by the fiberwise injection into
triples. In particular the lower bound counts distinct parameter triples,
not frame witnesses with multiplicity. -/
theorem dense_anchor {n D : ℕ} {G : SimpleGraph (Fin n)} (hD : 0 < D) (hn : 0 < n)
    (deg : ∀ x, G.degree x ≤ D) (E : Pencils G D)
    (peak : (10^15-1)*n*D^6 ≤ 10^15*frames G) :
    ∃ (a : Anchor G) (S : Finset (Triple D)), (10^15-1)*D^3 ≤ 10^15*S.card ∧
      ∀ u ∈ S, ∃ q : Frame G, q.anchor = a ∧ q.triple E = u := by
  classical
  have hpos : 0 < Fintype.card (Frame G) := by
    rw [card_frame]
    by_contra! h
    simp only [Nat.le_zero.mp h, mul_zero, nonpos_iff_eq_zero] at peak
    have : 0 < (10^15-1)*n*D^6 := by positivity
    omega
  let : Nonempty (Anchor G) := (Fintype.card_pos_iff.mp hpos).map Frame.anchor
  have hA : Fintype.card (Anchor G) ≤ n * D^3 := by simpa using card_anchor deg
  have hsum : Fintype.card (Anchor G) • ((10^15-1)*D^3) ≤ ∑ _ : Frame G, (10^15 : ℕ) := by
    calc
      _ ≤ (n * D^3) * ((10^15-1)*D^3) := Nat.mul_le_mul_right _ hA
      _ = (10^15-1)*n*D^6 := by ring
      _ ≤ 10^15*frames G := peak
      _ = _ := by simp [card_frame, Nat.mul_comm]
  obtain ⟨a,ha⟩ := Fintype.exists_le_sum_fiber_of_nsmul_le_sum Frame.anchor hsum
  let U := univ.filter fun q : Frame G => q.anchor = a
  have memU {q : Frame G} : q ∈ U ↔ q.anchor = a := by simp [U]
  let f := fun q : Frame G => q.triple E
  have inj : Set.InjOn f U := fun q hq q' hq' he => Frame.eq_of_anchor_triple E
    ((memU.mp hq).trans (memU.mp hq').symm) he
  refine ⟨a, U.image f, ?_, ?_⟩
  · rw [card_image_of_injOn inj]
    simpa only [U, sum_const, smul_eq_mul, Nat.mul_comm (10^15)] using ha
  · intro u hu
    obtain ⟨q,hq,he⟩ := mem_image.mp hu
    exact ⟨q,memU.mp hq,he⟩

end FrameChart
end NonFano.Geo
