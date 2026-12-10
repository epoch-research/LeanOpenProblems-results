import Submission.E713.PortMatch

/-! # Preselected six-path pins and clean ports

Deleting the unique path (if any) whose interior meets `a` loses **one** path,
not two. The remaining six paths are fixed before either port or the taboo is chosen.
-/

open SimpleGraph Finset
open scoped Classical BigOperators
noncomputable section
namespace E713.Port.LiveProof
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

structure Six (G : SimpleGraph V) (a b c : V) where
  f : Fin 6 → V
  g : Fin 6 → V
  inj : Function.Injective (Sum.elim f g)
  avoid : ∀ i, f i ≠ a ∧ g i ≠ a ∧ f i ≠ b ∧ f i ≠ c ∧ g i ≠ b ∧ g i ≠ c
  path : ∀ i, G.Adj b (f i) ∧ G.Adj (f i) (g i) ∧ G.Adj (g i) c

omit [Fintype V] in
theorem six_nonempty {a b c : V} (h : PathPack G 7 b c) : Nonempty (Six G a b c) := by
  classical
  obtain ⟨f,g,hinj,hp⟩ := h
  obtain ⟨hf,hg,hfg⟩ := Sum.elim_injective.mp hinj
  let J := univ.filter fun i => f i = a ∨ g i = a
  have hJ : J.card ≤ 1 := Finset.card_le_one.mpr (by
    intro i hi j hj
    rcases (mem_filter.mp hi).2 with he|he <;> rcases (mem_filter.mp hj).2 with he'|he'
    · exact hf (he.trans he'.symm)
    · exact (hfg i j (he.trans he'.symm)).elim
    · exact (hfg j i (he'.trans he.symm)).elim
    · exact hg (he.trans he'.symm))
  let K := (univ : Finset (Fin 7)) \ J
  have hK : 6 ≤ K.card := by
    have := card_le_card_sdiff_add_card (s := (univ : Finset (Fin 7))) (t := J)
    change 7 ≤ K.card + J.card at this
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin 6) (β := K) (by simpa using hK)
  let t := fun i => (e i).val
  have ht : Function.Injective t := Subtype.val_injective.comp e.injective
  refine ⟨⟨fun i => f (t i),fun i => g (t i),Sum.elim_injective.mpr
    ⟨hf.comp ht,hg.comp ht,fun i j => hfg (t i) (t j)⟩,?_,fun i => (hp (t i)).2.2.2.2⟩⟩
  intro i
  have hh := (mem_sdiff.mp (e i).property).2
  have havoid : f (t i) ≠ a ∧ g (t i) ≠ a := by simpa [t,J] using hh
  exact ⟨havoid.1,havoid.2,(hp _).1,(hp _).2.1,(hp _).2.2.1,(hp _).2.2.2.1⟩

def pick {a b c : V} (hc : c ∈ Eligible G 7 a b) : Six G a b c :=
  Classical.choice (six_nonempty (a := a) (mem_filter.mp hc).2.2.2)

def Six.labels {a b c : V} (s : Six G a b c) : Finset V :=
  insert c (univ.image s.f ∪ univ.image s.g)

omit [Fintype V] in
theorem Six.card_labels {a b c : V} (s : Six G a b c) : s.labels.card ≤ 13 := by
  have h := card_insert_le c (univ.image s.f ∪ univ.image s.g)
  have := card_union_le (univ.image s.f) (univ.image s.g)
  have hf : (univ.image s.f).card ≤ 6 := card_image_le.trans_eq (by simp)
  have hg : (univ.image s.g).card ≤ 6 := card_image_le.trans_eq (by simp)
  unfold Six.labels
  omega

def bundle (G : SimpleGraph V) (a b c : V) : Finset V :=
  if hc : c ∈ Eligible G 7 a b then (pick hc).labels else ∅

theorem card_bundle (G : SimpleGraph V) (a b c : V) : (bundle G a b c).card ≤ 13 := by
  unfold bundle; split_ifs with h
  · exact (pick h).card_labels
  · simp

def close (G : SimpleGraph V) (t : ℕ) (y : V) : Finset V := insert y (nearF G y t)

@[simp] theorem self_close (t : ℕ) (y : V) : y ∈ close G t y := mem_insert_self ..

theorem C_swap (G : SimpleGraph V) (a b : V) : C G a b = C G b a := by rw [C,C,inter_comm]

theorem close_symm {t : ℕ} {y v : V} : v ∈ close G t y ↔ y ∈ close G t v := by
  simp only [close,mem_insert,nearF,mem_filter,mem_univ,true_and,C_swap G y v]
  rw [eq_comm (a := y), ne_comm (a := y)]

theorem C_le_of_not_close {t : ℕ} {y v : V} (h : v ∉ close G t y) : C G y v ≤ t := by
  have hn : v ≠ y ∧ ¬(y ≠ v ∧ t ≤ C G y v) := by simpa [close,nearF] using h
  exact (lt_of_not_ge (fun H => hn.2 ⟨hn.1.symm,H⟩)).le

def spoiled (G : SimpleGraph V) (t : ℕ) (a b y : V) : Finset V :=
  (Eligible G 7 a b).filter fun c => ¬Disjoint (bundle G a b c) (close G t y)

def ports (G : SimpleGraph V) (t : ℕ) (a b : V) : Finset V :=
  (matchCommon G a b).filter fun y => 4*(spoiled G t a b y).card ≤ (Eligible G 7 a b).card

/-- At most `52*Q` labels fail the one-quarter screen; `Q` bounds the *closed* near sets. -/
theorem many_ports (G : SimpleGraph V) {t Q : ℕ} (hq : ∀ v, (close G t v).card ≤ Q) (a b : V) :
    C G a b ≤ (ports G t a b).card + 52*Q := by
  classical
  let E := Eligible G 7 a b
  let S := matchCommon G a b
  let Y := S \ ports G t a b
  have hy (y : V) (hy : y ∈ Y) : E.card < 4*(spoiled G t a b y).card := by
    obtain ⟨hs,hn⟩ := mem_sdiff.mp hy
    exact lt_of_not_ge fun hh => hn (mem_filter.mpr ⟨hs,hh⟩)
  let bad (c : V) := (bundle G a b c).biUnion (close G t)
  have hs := match_card_swap_le Y E (spoiled G t a b) bad (by
    intro y _ c hc
    obtain ⟨hc,hn⟩ := mem_filter.mp hc
    obtain ⟨v,hv,hw⟩ := not_disjoint_iff.mp hn
    exact ⟨hc,mem_biUnion.mpr ⟨v,hv,close_symm.mp hw⟩⟩)
  have hb (c : V) : (bad c).card ≤ 13*Q :=
    (card_biUnion_le_card_mul _ _ Q (fun v _ => hq v)).trans (Nat.mul_le_mul_right _ (card_bundle ..))
  have hY : Y.card ≤ 52*Q := by
    rcases E.eq_empty_or_nonempty with he | he
    · have hem : Y = ∅ := eq_empty_iff_forall_notMem.mpr (fun y hy' => by
        have h := hy y hy'
        have hsp : spoiled G t a b y = ∅ := by change E.filter _ = ∅; rw [he]; rfl
        simp [he,hsp] at h)
      simp [hem]
    · have hh : Y.card * E.card ≤ 52*Q * E.card := calc
        _ = ∑ _ ∈ Y, E.card := by simp
        _ ≤ ∑ y ∈ Y, 4*(spoiled G t a b y).card := sum_le_sum fun y h => (hy y h).le
        _ = 4 * ∑ y ∈ Y, (spoiled G t a b y).card := (mul_sum ..).symm
        _ ≤ 4 * ∑ c ∈ E, (bad c).card := Nat.mul_le_mul_left 4 hs
        _ ≤ 4 * ∑ _ ∈ E, 13*Q := Nat.mul_le_mul_left 4 (sum_le_sum fun c _ => hb c)
        _ = _ := by simp; ring
      exact Nat.le_of_mul_le_mul_right hh (card_pos.mpr he)
  have hcard := card_le_card_sdiff_add_card (s := S) (t := ports G t a b)
  change C G a b ≤ Y.card + _ at hcard
  omega

/-- Sum of codegrees with the first endpoint confined to a neighborhood; the two
labels `y,w` may coincide. Each counted pair is a dart on the union of neighborhoods. -/
theorem sum_common_hereditary (G : SimpleGraph V) {L hi : ℝ} (hL : 0 ≤ L)
    (hh : HereditaryBound G L) (hd : ∀ v, (G.degree v : ℝ) ≤ hi) (y w : V) :
    (∑ a ∈ G.neighborFinset y, (C G a w : ℝ)) ≤ L*(2*hi)*Real.sqrt (2*hi) := by
  classical
  let S := G.neighborFinset y ∪ G.neighborFinset w
  let P := (G.neighborFinset y).biUnion fun a => (matchCommon G a w).image (Prod.mk a)
  have hP : P.card = ∑ a ∈ G.neighborFinset y, C G a w := by
    rw [Finset.card_biUnion]
    · simp only [card_image_of_injective _ (Prod.mk_right_injective _),card_matchCommon]
    · intro a ha b hb e
      refine disjoint_left.mpr fun p hp hq => e ?_
      obtain ⟨_,_,rfl⟩ := mem_image.mp hp
      obtain ⟨_,_,he⟩ := mem_image.mp hq
      exact (congrArg Prod.fst he).symm
  let H := G.induce (S : Set V)
  have hD : P.card ≤ Darts H := by
    let U := (matchDarts H).image (fun p => ((p.1 : V),(p.2 : V)))
    suffices P ⊆ U from (card_le_card this).trans (card_image_le.trans_eq (card_matchDarts H))
    intro p hp
    obtain ⟨a,ha,hp⟩ := mem_biUnion.mp hp
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hp
    obtain ⟨hac,hwc⟩ := mem_matchCommon.mp hc
    have ha' : a ∈ S := mem_union_left _ ha
    have hc' : c ∈ S := mem_union_right _ ((G.mem_neighborFinset ..).mpr hwc)
    exact mem_image.mpr ⟨(⟨a,ha'⟩,⟨c,hc'⟩),mem_filter.mpr ⟨mem_univ _,hac⟩,rfl⟩
  have hS : (S.card : ℝ) ≤ 2*hi := by
    have h : S.card ≤ G.degree y + G.degree w := card_union_le ..
    have h' : (S.card : ℝ) ≤ G.degree y + G.degree w := by exact_mod_cast h
    linarith [hd y,hd w]
  rw [hP] at hD
  have hhi : 0 ≤ hi := (Nat.cast_nonneg _).trans (hd y)
  calc
    _ ≤ (Darts H : ℝ) := by exact_mod_cast hD
    _ ≤ _ := (hh S).trans (by gcongr)

end E713.Port.LiveProof
