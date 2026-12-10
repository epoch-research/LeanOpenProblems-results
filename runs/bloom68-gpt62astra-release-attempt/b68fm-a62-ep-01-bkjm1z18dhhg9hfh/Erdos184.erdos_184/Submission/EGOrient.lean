import Submission.EGInterfaces

/-!
At each vertex, split the increasing list of neighbors into consecutive pairs.
Match these blocks to original edges by incidence: each block contains two edges,
and each edge occurs in exactly two blocks. The edge matched to a block departs
from that block's vertex.
-/

namespace EG
namespace PairOrientation

open Finset

/-- A perfect matching in a finite incidence system of degree two on both sides. -/
private theorem matchTwo {B T : Type*} [Fintype B] [Fintype T] [DecidableEq T]
    (t : B → Finset T) (hb : ∀ b, (t b).card = 2)
    (ht : ∀ e, (univ.filter fun b => e ∈ t b).card = 2) :
    ∃ m : B ≃ T, ∀ b, m b ∈ t b := by
  classical
  let r (b : B) (e : T) := e ∈ t b
  have hall (s : Finset B) : s.card ≤ (s.biUnion t).card := by
    have hh : s.card * 2 ≤ (s.biUnion t).card * 2 := by
      apply card_mul_le_card_mul r
      · intro b hbs
        have heq : (s.biUnion t).bipartiteAbove r b = t b := by
          ext e
          exact ⟨fun he => (mem_filter.mp he).2,
            fun he => mem_filter.mpr ⟨mem_biUnion.mpr ⟨b, hbs, he⟩, he⟩⟩
        rw [heq, hb]
      · intro e _
        exact (card_le_card (filter_subset_filter (fun b => e ∈ t b) (subset_univ s))).trans
          (ht e).le
    omega
  have hct : univ.card (α := B) * 2 = univ.card (α := T) * 2 := by
    apply card_mul_eq_card_mul r
    · intro b _
      simpa [bipartiteAbove, r, filter_mem_eq_inter] using hb b
    · exact fun e _ => ht e
  simp only [card_univ] at hct
  obtain ⟨f, hf, hm⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, by omega⟩), hm⟩

private abbrev Idx (V : Finset ℕ) (E : Edges) (v : ℕ) := Fin ((neigh E v V).card / 2)
private abbrev Block (V : Finset ℕ) (E : Edges) := (v : V) × Idx V E v

variable {V : Finset ℕ} {E : Edges}

/-- Position of a slot in the sorted neighbor list (positions start at zero). -/
private def pos {n : ℕ} (k : Fin (n / 2)) (i : Fin 2) : Fin n :=
  ⟨2 * k.val + i.val, by have := k.isLt; have := i.isLt; omega⟩

private theorem pos_surj {n : ℕ} (he : Even n) (p : Fin n) :
    ∃ k i, pos k i = p := by
  obtain ⟨m, hm⟩ := he
  have hp := p.isLt
  refine ⟨⟨p.val / 2, by omega⟩, ⟨p.val % 2, by omega⟩, Fin.ext ?_⟩
  change 2 * (p.val / 2) + p.val % 2 = p.val
  omega

private noncomputable def nbr (b : Block V E) (i : Fin 2) : ℕ :=
  (neigh E b.1 V).orderEmbOfFin rfl (pos b.2 i)

private noncomputable def slot (b : Block V E) (i : Fin 2) : E :=
  ⟨s(b.1.val, nbr b i), (mem_filter.mp
    ((neigh E b.1 V).orderEmbOfFin_mem rfl (pos b.2 i))).2⟩

/-- At a fixed vertex, both the block index and the slot in the block are unique. -/
private theorem slot_unique {b c : Block V E} {i j : Fin 2}
    (hv : b.1.val = c.1.val) (he : slot b i = slot c j) : b = c ∧ i = j := by
  rcases b with ⟨v, k⟩
  rcases c with ⟨w, l⟩
  obtain rfl : v = w := Subtype.ext hv
  have hne := Sym2.congr_right.mp (congrArg Subtype.val he)
  have hpos := ((neigh E v V).orderEmbOfFin rfl).injective hne
  have hval := congrArg Fin.val hpos
  change 2 * k.val + i.val = 2 * l.val + j.val at hval
  have := i.isLt
  have := j.isLt
  obtain rfl : k = l := Fin.ext (by omega)
  exact ⟨rfl, Fin.ext (by omega)⟩

private theorem slot_cover (h : Valid V E) (ev : EvenDegrees V E) (v : V) (w : ℕ)
    (e : E) (he : s(v.val, w) = e.val) :
    ∃ (k : Idx V E v) (i : Fin 2), slot (⟨v, k⟩ : Block V E) i = e := by
  have hm : s(v.val, w) ∈ E := he ▸ e.property
  have hw : w ∈ neigh E v V := mem_filter.mpr ⟨(h _ _ hm).2.1, hm⟩
  let ord := (neigh E v V).orderIsoOfFin rfl
  obtain ⟨k, i, hki⟩ := pos_surj (ev v v.property) (ord.symm ⟨w, hw⟩)
  have hn : nbr (⟨v, k⟩ : Block V E) i = w := by
    change (ord (pos k i)).val = w
    rw [hki, ord.apply_symm_apply]
  exact ⟨k, i, Subtype.ext ((congrArg (Sym2.mk v.val) hn).trans he)⟩

private noncomputable def options (b : Block V E) : Finset E := univ.image (slot b)

private theorem mem_options {e : E} {b : Block V E} : e ∈ options b ↔ ∃ i, slot b i = e := by
  simp [options]

private theorem options_card (b : Block V E) : (options b).card = 2 := by
  unfold options
  rw [card_image_of_injective _ (fun _ _ he => (slot_unique rfl he).2)]
  simp

/-- An original edge occurs in precisely one block at each of its two distinct endpoints. -/
private theorem blocks_card (h : Valid V E) (ev : EvenDegrees V E) (e : E) :
    (univ.filter fun b : Block V E => e ∈ options b).card = 2 := by
  obtain ⟨⟨x, y⟩, hxy⟩ := Sym2.mk_surjective e.val
  change s(x, y) = e.val at hxy
  have hm : s(x, y) ∈ E := hxy ▸ e.property
  obtain ⟨hx, hy, hne⟩ := h _ _ hm
  obtain ⟨k, i, hi⟩ := slot_cover h ev ⟨x, hx⟩ y e hxy
  obtain ⟨l, j, hj⟩ := slot_cover h ev ⟨y, hy⟩ x e (Sym2.eq_swap.trans hxy)
  let bx : Block V E := ⟨⟨x, hx⟩, k⟩
  let by' : Block V E := ⟨⟨y, hy⟩, l⟩
  have hs : (univ.filter fun b : Block V E => e ∈ options b) = {bx, by'} := by
    ext b
    simp only [mem_filter, mem_univ, true_and, mem_options, mem_insert, mem_singleton]
    constructor
    · rintro ⟨t, ht⟩
      have hp : s(b.1.val, nbr b t) = s(x, y) := (congrArg Subtype.val ht).trans hxy.symm
      rcases Sym2.eq_iff.mp hp with hh | hh
      · exact Or.inl (slot_unique hh.1 (ht.trans hi.symm)).1
      · exact Or.inr (slot_unique hh.1 (ht.trans hj.symm)).1
    · rintro (rfl | rfl)
      · exact ⟨i, hi⟩
      · exact ⟨j, hj⟩
  rw [hs, card_pair_eq_two_iff]
  exact fun he => hne (congrArg (fun b : Block V E => b.1.val) he)

private def other (i : Fin 2) : Fin 2 := ⟨1 - i.val, by omega⟩

private theorem ne_iff_other (i j : Fin 2) : i ≠ j ↔ i = other j := by
  change (¬ i = j) ↔ i = other j
  simp only [Fin.ext_iff]
  change (¬ i.val = j.val) ↔ i.val = 1 - j.val
  have := i.isLt
  have := j.isLt
  omega

/-- `p b` is the departing slot in `b`; the other slot arrives. -/
private theorem paired_exists (h : Valid V E) (ev : EvenDegrees V E) :
    ∃ (o : Orient E) (p : Block V E → Fin 2),
      (∀ b i, o.src (slot b i) = b.1.val ↔ i = p b) ∧
      (∀ b i, o.dst (slot b i) = b.1.val ↔ i = other (p b)) := by
  obtain ⟨m, hm⟩ := matchTwo options options_card (blocks_card h ev)
  choose p hp using fun b => mem_options.mp (hm b)
  have he (e : E) : slot (m.symm e) (p (m.symm e)) = e :=
    (hp _).trans (m.apply_symm_apply e)
  let o : Orient E := {
    src := fun e => (m.symm e).1.val
    dst := fun e => nbr (m.symm e) (p (m.symm e))
    edge_eq := fun e => congrArg Subtype.val (he e) }
  have hs (b : Block V E) (i : Fin 2) : o.src (slot b i) = b.1.val ↔ i = p b := by
    constructor
    · intro hv
      obtain ⟨hb, hi⟩ := slot_unique hv (he (slot b i))
      exact hi.symm.trans (congrArg p hb)
    · rintro rfl
      change (m.symm (slot b (p b))).1.val = b.1.val
      rw [hp, m.symm_apply_apply]
  refine ⟨o, p, hs, fun b i => ?_⟩
  have hne : b.1.val ≠ nbr b i := (h _ _ (slot b i).property).2.2
  calc
    o.dst (slot b i) = b.1.val ↔ o.src (slot b i) ≠ b.1.val := by
      rcases Sym2.eq_iff.mp (o.edge_eq (slot b i)) with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
        simp [hx, hy, hne.symm]
    _ ↔ i ≠ p b := not_congr (hs b i)
    _ ↔ i = other (p b) := ne_iff_other _ _

private noncomputable def pickNbr (v : V) (p : Block V E → Fin 2) (k : Idx V E v) : ℕ :=
  nbr (⟨v, k⟩ : Block V E) (p ⟨v, k⟩)

/-- Count either incoming or outgoing edges by their blocks, optionally restricting
    the opposite endpoint by `P`. -/
private theorem count_slots (h : Valid V E) (ev : EvenDegrees V E)
    (src dst : E → ℕ) (eqn : ∀ e, s(src e, dst e) = e.val) (p : Block V E → Fin 2)
    (hp : ∀ b i, src (slot b i) = b.1.val ↔ i = p b) (v : V)
    (P : ℕ → Prop) [DecidablePred P] :
    (univ.filter fun e => src e = v.val ∧ P (dst e)).card =
      (univ.filter fun k => P (pickNbr v p k)).card := by
  let b (k : Idx V E v) : Block V E := ⟨v, k⟩
  let f (k : Idx V E v) := slot (b k) (p (b k))
  have hf : Function.Injective f := by
    intro k l he
    have hb := (slot_unique (b := b k) (c := b l) rfl he).1
    exact Fin.ext (congrArg (fun c : Block V E => c.2.val) hb)
  have hs (k) : src (f k) = v.val := (hp (b k) _).mpr rfl
  have hd (k) : dst (f k) = pickNbr v p k := by
    have he := eqn (f k)
    rw [hs] at he
    exact Sym2.congr_right.mp he
  have hset : (univ.filter fun e => src e = v.val ∧ P (dst e)) =
      (univ.filter fun k => P (pickNbr v p k)).image f := by
    ext e
    simp only [mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨hv, hP⟩
      have hed : s(v.val, dst e) = e.val := hv ▸ eqn e
      obtain ⟨k, i, hi⟩ := slot_cover h ev v (dst e) e hed
      obtain rfl : i = p (b k) := (hp (b k) i).mp (hi ▸ hv)
      have hk : f k = e := hi
      exact ⟨k, by rwa [← hd, hk], hk⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨hs k, hd k ▸ hk⟩
  rw [hset, card_image_of_injective _ hf]

/-- All choices in an earlier block precede all choices in a later block. -/
private theorem pickNbr_lt (v : V) (p q : Block V E → Fin 2) {k l : Idx V E v}
    (hkl : k < l) : pickNbr v p k < pickNbr v q l := by
  apply ((neigh E v V).orderEmbOfFin rfl).strictMono
  change 2 * k.val + (p ⟨v, k⟩).val < 2 * l.val + (q ⟨v, l⟩).val
  change k.val < l.val at hkl
  have := (p ⟨v, k⟩).isLt
  omega

/-- At most one block is cut by the strict threshold `u`. -/
private theorem prefix_card_le {n : ℕ} (x y : Fin n → ℕ)
    (hxy : ∀ {i j}, i < j → y i < x j) (u : ℕ) :
    (univ.filter fun k => x k < u).card ≤ (univ.filter fun k => y k < u).card + 1 := by
  let S := univ.filter fun k => x k < u
  let T := univ.filter fun k => y k < u
  have hm {k} (hk : k ∈ S \ T) : x k < u ∧ ¬ y k < u := by simpa [S, T] using hk
  have hle : (S \ T).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    rcases lt_trichotomy i j with hij | hij | hji
    · exact ((hm hi).2 ((hxy hij).trans (hm hj).1)).elim
    · exact hij
    · exact ((hm hj).2 ((hxy hji).trans (hm hi).1)).elim
  change S.card ≤ T.card + 1
  have := card_le_card_sdiff_add_card (s := S) (t := T)
  omega

private theorem paired_balanced (h : Valid V E) (ev : EvenDegrees V E) (o : Orient E)
    (p : Block V E → Fin 2)
    (hs : ∀ b i, o.src (slot b i) = b.1.val ↔ i = p b)
    (hd : ∀ b i, o.dst (slot b i) = b.1.val ↔ i = other (p b)) : Balanced o := by
  let q (b : Block V E) := other (p b)
  have both (v : ℕ) :
      (univ.filter fun e => o.dst e = v).card = (univ.filter fun e => o.src e = v).card ∧
      ∀ u, outPrefix o v u ≤ incPrefix o v u + 1 := by
    by_cases hv : v ∈ V
    · let z : V := ⟨v, hv⟩
      have cout := count_slots h ev o.src o.dst o.edge_eq p hs z
      have cin := count_slots h ev o.dst o.src (fun e => Sym2.eq_swap.trans (o.edge_eq e)) q hd z
      constructor
      · simpa using (cin (fun _ => True)).trans (cout (fun _ => True)).symm
      · intro u
        unfold outPrefix incPrefix
        rw [cout (fun w => w < u), cin (fun w => w < u)]
        exact prefix_card_le _ _ (fun hij => pickNbr_lt z q p hij) u
    · have hm (e : E) := h _ _ (o.edge_eq e ▸ e.property)
      have hn₁ (e : E) : o.src e ≠ v := fun he => hv (he ▸ (hm e).1)
      have hn₂ (e : E) : o.dst e ≠ v := fun he => hv (he ▸ (hm e).2.1)
      simp [hn₁, hn₂, outPrefix, incPrefix]
  exact ⟨fun v => (both v).1, fun v => (both v).2⟩

end PairOrientation

-- Keep the requested `ac` argument: the incidence graph is bipartite even without it.
set_option linter.unusedVariables false in
/-- Orient a graph of even degrees so that each consecutive pair of neighbors
    has one arriving and one departing edge. -/
theorem orient_exists (V : Finset ℕ) (E : Edges) (h : Valid V E) (ev : EvenDegrees V E)
    (A : Set ℕ) (ac : Across A E) : ∃ o : Orient E, Balanced o := by
  obtain ⟨o, p, hs, hd⟩ := PairOrientation.paired_exists h ev
  exact ⟨o, PairOrientation.paired_balanced h ev o p hs hd⟩

end EG
