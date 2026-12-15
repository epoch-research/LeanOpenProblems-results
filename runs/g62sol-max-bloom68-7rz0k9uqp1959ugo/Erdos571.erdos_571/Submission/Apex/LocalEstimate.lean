import Submission.Apex.LocalEstimateFamilies
import Submission.Apex.EnlargedCopy

/-!
# The local estimate for the two-apex enlargement

The edges of an auxiliary bipartite graph are the packed middle paths. A
copy of the connected skeleton in this graph has a single global choice of
orientation. Use it to lift the auxiliary edges and to assign the apices.
-/

namespace Apex

open Finset Function SimpleGraph Erdos571Rooted
open scoped Classical

noncomputable section

set_option autoImplicit false

namespace LocalEstimateAux

private def flip (b c : Bool) : Bool := if b then !c else c

private theorem flip_false (b : Bool) : flip b false = b := by cases b <;> rfl

private theorem flip_injective (b : Bool) : Injective (flip b) := by
  cases b
  · exact injective_id
  · intro u v huv
    simpa [flip] using huv

/-- Two proper Boolean colourings of a connected graph differ by one flip. -/
private theorem exists_flip {V : Type*} {F : SimpleGraph V} (hF : F.Connected)
    (c d : ProperColoring F) : ∃ b : Bool, ∀ v, d.val v = flip b (c.val v) := by
  obtain ⟨v⟩ := hF.nonempty
  have hstep {u w : V} (h : F.Adj u w) : (d.val u = c.val u) ↔ d.val w = c.val w := by
    rw [Bool.eq_not_of_ne (d.property h), Bool.eq_not_of_ne (c.property h)]
    simp
  have hagree (w : V) : (d.val v = c.val v) ↔ d.val w = c.val w := by
    have hw := (reachable_iff_reflTransGen v w).mp (hF v w)
    induction hw with
    | refl => rfl
    | tail _ hadj ih => exact ih.trans (hstep hadj)
  by_cases h : d.val v = c.val v
  · exact ⟨false, fun w ↦ (hagree w).mp h⟩
  · exact ⟨true, fun w ↦ Bool.eq_not_of_ne (fun hw ↦ h ((hagree w).mpr hw))⟩

/-- A connected forbidden graph with an edge cannot use a padding isolate.
If it is a singleton, any nonempty host already contains it. -/
private theorem free_map_of_connected {V U X : Type*} {F : SimpleGraph V} {K : SimpleGraph U}
    [Nonempty U] (hF : F.Connected) (hfree : F.Free K) (e : U ↪ X) : F.Free (K.map e) := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · obtain ⟨u⟩ := ‹Nonempty U›
    exact (hfree ⟨⟨⟨fun _ ↦ u, fun h ↦ (h.ne (Subsingleton.elim _ _)).elim⟩,
      fun _ _ _ ↦ Subsingleton.elim _ _⟩⟩).elim
  · rintro ⟨f⟩
    have hr (v : V) : f v ∈ Set.range e := by
      obtain ⟨w, hw⟩ := hF.preconnected.exists_adj_of_nontrivial v
      obtain ⟨u, _, _, huv, _⟩ := (map_adj e K _ _).mp (f.toHom.map_adj hw)
      exact ⟨u, huv⟩
    let g (v : V) : U := (Equiv.ofInjective e e.injective).symm ⟨f v, hr v⟩
    have hg (v : V) : e (g v) = f v := Equiv.apply_ofInjective_symm e.injective _
    apply hfree
    refine ⟨⟨⟨g, ?_⟩, ?_⟩⟩
    · intro v w hvw
      apply map_adj_apply.mp
      rw [hg, hg]
      exact f.toHom.map_adj hvw
    · intro v w hvw
      exact f.injective ((hg v).symm.trans ((congrArg e hvw).trans (hg w)))

private structure PackedPaths {W : Type*} (G : SimpleGraph W) (k : ℕ) where
  x : W
  y : W
  colour : W → Fin (k+2)
  paths : Finset (List W)
  data : ∀ p ∈ paths, PathFrom G x (k+3) p ∧ p.getLastD x = y ∧ Respects x k colour p
  separated : (paths : Set (List W)).Pairwise (Separated x k)

namespace PackedPaths

variable {W : Type*} {G : SimpleGraph W} {k : ℕ} (T : PackedPaths G k)

private abbrev left (p : List W) : W := coord T.x p 0
private abbrev right (p : List W) : W := coord T.x p (k+1)

private def originals : Finset W := T.paths.image T.left ∪ T.paths.image T.right

private def part (w : W) : Bool := decide (T.colour w = Fin.last (k+1))

private theorem left_part {p : List W} (hp : p ∈ T.paths) : T.part (T.left p) = false := by
  have hc : T.colour (T.left p) = (0 : Fin (k+2)) := (T.data p hp).2.2 0
  have hne : (0 : Fin (k+2)) ≠ Fin.last (k+1) := by
    simp [Fin.ext_iff]
  simp [part, hc, hne]

private theorem right_part {p : List W} (hp : p ∈ T.paths) : T.part (T.right p) = true := by
  have hc : T.colour (T.right p) = Fin.last (k+1) := (T.data p hp).2.2 (Fin.last (k+1))
  simp [part, hc]

private theorem left_ne_right {p q : List W} (hp : p ∈ T.paths) (hq : q ∈ T.paths) :
    T.left p ≠ T.right q := by
  intro he
  have h := congrArg T.part he
  rw [T.left_part hp, T.right_part hq] at h
  contradiction

private theorem end_coord {p : List W} (hp : p ∈ T.paths) : coord T.x p (k+2) = T.y :=
  (last_eq_coord T.x (T.data p hp).1.length_eq).symm.trans (T.data p hp).2.1

private theorem adj_left {p : List W} (hp : p ∈ T.paths) : G.Adj T.x (T.left p) :=
  start_adj_coord (T.data p hp).1 (by omega)

private theorem adj_right {p : List W} (hp : p ∈ T.paths) : G.Adj T.y (T.right p) := by
  rw [← T.end_coord hp]
  exact (coord_step (i := k+1) (T.data p hp).1 (by omega)).symm

private theorem middle_ne_left_apex {p : List W} (hp : p ∈ T.paths) {i : ℕ} (hi : i < k+2) :
    coord T.x p i ≠ T.x := coord_ne_start (T.data p hp).1 (by omega)

private theorem middle_ne_right_apex {p : List W} (hp : p ∈ T.paths) {i : ℕ} (hi : i < k+2) :
    coord T.x p i ≠ T.y := by
  intro he
  have := coord_inj (T.data p hp).1 (by omega) (by omega) (he.trans (T.end_coord hp).symm)
  omega

private theorem apices_ne (hT : T.paths.Nonempty) : T.x ≠ T.y := by
  obtain ⟨p, hp⟩ := hT
  rw [← T.end_coord hp]
  exact (coord_ne_start (T.data p hp).1 (by omega)).symm

private def apices (hxy : T.x ≠ T.y) : Bool ↪ W :=
  ⟨fun b ↦ if b then T.y else T.x, by
    intro b c h
    cases b <;> cases c <;> simp_all⟩

private theorem coord_ne_apex (hxy : T.x ≠ T.y) {p : List W} (hp : p ∈ T.paths)
    {i : ℕ} (hi : i < k+2) (b : Bool) : coord T.x p i ≠ T.apices hxy b := by
  cases b
  · exact T.middle_ne_left_apex hp hi
  · exact T.middle_ne_right_apex hp hi

private theorem original_ne_apex (hxy : T.x ≠ T.y) (u : ↥T.originals) (b : Bool) :
    u.val ≠ T.apices hxy b := by
  rcases mem_union.mp u.property with hu | hu
  · obtain ⟨p, hp, he⟩ := mem_image.mp hu
    rw [← he]
    exact T.coord_ne_apex hxy hp (by omega) b
  · obtain ⟨p, hp, he⟩ := mem_image.mp hu
    rw [← he]
    exact T.coord_ne_apex hxy hp (by omega) b

private theorem adj_apex (hxy : T.x ≠ T.y) (u : ↥T.originals) :
    G.Adj u.val (T.apices hxy (T.part u.val)) := by
  rcases mem_union.mp u.property with hu | hu
  · obtain ⟨p, hp, he⟩ := mem_image.mp hu
    rw [← he, T.left_part hp]
    exact (T.adj_left hp).symm
  · obtain ⟨p, hp, he⟩ := mem_image.mp hu
    rw [← he, T.right_part hp]
    exact (T.adj_right hp).symm

private theorem colour_match {p q : List W} (hp : p ∈ T.paths) (hq : q ∈ T.paths)
    {i j : Fin (k+2)} (he : coord T.x p i.val = coord T.x q j.val) : i = j :=
  ((T.data p hp).2.2 i).symm.trans ((congrArg T.colour he).trans ((T.data q hq).2.2 j))

private theorem inside_ne_original {p : List W} (hp : p ∈ T.paths) (i : Fin k)
    (u : ↥T.originals) : coord T.x p (i.val+1) ≠ u.val := by
  intro he
  have hi := i.isLt
  rcases mem_union.mp u.property with hu | hu
  · obtain ⟨q, hq, hqu⟩ := mem_image.mp hu
    have h := congrArg Fin.val (T.colour_match hp hq (i := i.castSucc.succ) (j := 0)
      (he.trans hqu.symm))
    simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_zero] at h
    omega
  · obtain ⟨q, hq, hqu⟩ := mem_image.mp hu
    have h := congrArg Fin.val (T.colour_match hp hq (i := i.castSucc.succ) (j := Fin.last (k+1))
      (he.trans hqu.symm))
    simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_last] at h
    omega

/-- One undirected edge per selected ordered pair. The positional colours
make the two sides disjoint, so swapping endpoints creates no duplicate. -/
private def auxiliary : SimpleGraph ↥T.originals where
  Adj u v := ∃ p ∈ T.paths,
    (u.val = T.left p ∧ v.val = T.right p) ∨ (u.val = T.right p ∧ v.val = T.left p)
  symm := ⟨by
    rintro _ _ ⟨p, hp, h | h⟩
    · exact ⟨p, hp, Or.inr h.symm⟩
    · exact ⟨p, hp, Or.inl h.symm⟩⟩
  loopless := ⟨by
    rintro _ ⟨p, hp, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩
    · exact T.left_ne_right hp hp (h₁.symm.trans h₂)
    · exact T.left_ne_right hp hp (h₂.symm.trans h₁)⟩

private theorem part_proper {u v : ↥T.originals} (h : T.auxiliary.Adj u v) :
    T.part u.val ≠ T.part v.val := by
  obtain ⟨p, hp, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩ := h
  · rw [h₁, h₂, T.left_part hp, T.right_part hp]
    decide
  · rw [h₁, h₂, T.right_part hp, T.left_part hp]
    decide

private theorem originals_card_le [Fintype W] [DecidableRel G.Adj] {Δ : ℕ}
    (hΔ : ∀ w, G.degree w ≤ Δ) : Fintype.card ↥T.originals ≤ 2*Δ := by
  have hleft : T.paths.image T.left ⊆ G.neighborFinset T.x := by
    intro u hu
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hu
    exact (G.mem_neighborFinset _ _).mpr (T.adj_left hp)
  have hright : T.paths.image T.right ⊆ G.neighborFinset T.y := by
    intro u hu
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hu
    exact (G.mem_neighborFinset _ _).mpr (T.adj_right hp)
  rw [Fintype.card_coe, two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add
    ((card_le_card hleft).trans (by simpa only [G.card_neighborFinset_eq_degree] using hΔ T.x))
    ((card_le_card hright).trans (by simpa only [G.card_neighborFinset_eq_degree] using hΔ T.y)))

private theorem card_le_edges : T.paths.card ≤ T.auxiliary.edgeFinset.card := by
  let L (p : ↥T.paths) : ↥T.originals := ⟨T.left p.val,
    mem_union_left _ (mem_image.mpr ⟨p.val, p.property, rfl⟩)⟩
  let R (p : ↥T.paths) : ↥T.originals := ⟨T.right p.val,
    mem_union_right _ (mem_image.mpr ⟨p.val, p.property, rfl⟩)⟩
  let f (p : ↥T.paths) : ↥T.auxiliary.edgeFinset :=
    ⟨s(L p, R p), mem_edgeFinset.mpr ((mem_edgeSet _).mpr ⟨p.val, p.property, Or.inl ⟨rfl, rfl⟩⟩)⟩
  have hf : Injective f := by
    intro p q h
    rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨h₁, h₂⟩ | ⟨h₁, _⟩
    · by_contra hpq
      exact (T.separated p.property q.property (fun he ↦ hpq (Subtype.ext he))).1
        (Prod.ext (congrArg Subtype.val h₁) (congrArg Subtype.val h₂))
    · exact (T.left_ne_right p.property q.property (congrArg Subtype.val h₁)).elim
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hf

/-- Middle row, reversed if the skeleton's false side goes to the right. -/
private def row (b : Bool) (p : List W) (i : Fin (k+2)) : W :=
  coord T.x p (if b then i.rev else i).val

private theorem row_first (b : Bool) (p : List W) :
    T.row b p 0 = if b then T.right p else T.left p := by
  cases b <;> simp [row, Fin.rev_zero]

private theorem row_last (b : Bool) (p : List W) :
    T.row b p (Fin.last (k+1)) = if b then T.left p else T.right p := by
  cases b <;> simp [row, Fin.rev_last]

private theorem row_injective (b : Bool) {p : List W} (hp : p ∈ T.paths) :
    Injective (T.row b p) := by
  have h : Injective (fun i : Fin (k+2) ↦ coord T.x p i.val) := by
    intro i j he
    have hi := i.isLt
    have hj := j.isLt
    exact Fin.ext (coord_inj (T.data p hp).1 (by omega) (by omega) he)
  cases b
  · exact h
  · exact h.comp Fin.rev_injective

private theorem row_adj (b : Bool) {p : List W} (hp : p ∈ T.paths) (i : Fin (k+1)) :
    G.Adj (T.row b p i.castSucc) (T.row b p i.succ) := by
  cases b
  · exact coord_step (T.data p hp).1 (i := i.val) (by have := i.isLt; omega)
  · simpa [row, Fin.rev_castSucc, Fin.rev_succ] using
      (coord_step (T.data p hp).1 (i := i.rev.val) (by have := i.rev.isLt; omega)).symm

private theorem row_inside (b : Bool) (p : List W) (i : Fin k) :
    T.row b p i.castSucc.succ = coord T.x p ((if b then i.rev else i).val+1) := by
  cases b
  · rfl
  · simp [row, Fin.rev_castSucc, Fin.rev_succ]

private theorem row_inside_disjoint (b : Bool) {p q : List W} (hp : p ∈ T.paths)
    (hq : q ∈ T.paths) (hpq : p ≠ q) (i j : Fin k) :
    T.row b p i.castSucc.succ ≠ T.row b q j.castSucc.succ := by
  intro he
  rw [T.row_inside, T.row_inside] at he
  let i' : Fin k := if b then i.rev else i
  let j' : Fin k := if b then j.rev else j
  have h := T.colour_match hp hq (i := i'.castSucc.succ) (j := j'.castSucc.succ) he
  have hij : i' = j' := Fin.ext (Nat.add_right_cancel (congrArg Fin.val h))
  change coord T.x p (i'.val+1) = coord T.x q (j'.val+1) at he
  exact (T.separated hp hq hpq).2 j' (hij ▸ he)

private theorem lift_copy {V : Type*} [Fintype V] {F : SimpleGraph V} (χ : ProperColoring F)
    (hF : F.Connected) (hT : T.paths.Nonempty) (f : F.Copy T.auxiliary) :
    Nonempty ((BalanceEnlarged F χ k).Copy G) := by
  let old : V ↪ W := ⟨fun v ↦ (f v).val, Subtype.val_injective.comp f.injective⟩
  let side : ProperColoring F := ⟨fun v ↦ T.part (old v), by
    intro v w h
    exact T.part_proper (f.toHom.map_adj h)⟩
  obtain ⟨b, hb⟩ := exists_flip hF χ side
  have hcolour (v : V) : T.part (old v) = flip b (χ.val v) := hb v
  have hrow (e : BalanceOldEdge F χ) : ∃ p ∈ T.paths,
      T.row b p 0 = old e.val.1 ∧ T.row b p (Fin.last (k+1)) = old e.val.2 := by
    obtain ⟨hadj, ha, _⟩ := mem_orientedEdges.mp e.property
    have hs : T.part (old e.val.1) = b := (hcolour _).trans (by rw [ha, flip_false])
    obtain ⟨p, hp, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩ := f.toHom.map_adj hadj
    · have he : b = false := hs.symm.trans ((congrArg T.part h₁).trans (T.left_part hp))
      exact ⟨p, hp, by simpa [T.row_first, he, old] using h₁.symm,
        by simpa [T.row_last, he, old] using h₂.symm⟩
    · have he : b = true := hs.symm.trans ((congrArg T.part h₁).trans (T.right_part hp))
      exact ⟨p, hp, by simpa [T.row_first, he, old] using h₁.symm,
        by simpa [T.row_last, he, old] using h₂.symm⟩
  choose p hp hstart hfinish using hrow
  have hinj : Injective p := by
    intro e e' he
    apply Subtype.ext
    apply Prod.ext <;> apply old.injective
    · rw [← hstart e, ← hstart e', he]
    · rw [← hfinish e, ← hfinish e', he]
  let hxy := T.apices_ne hT
  let apex := (⟨flip b, flip_injective b⟩ : Bool ↪ Bool).trans (T.apices hxy)
  let M : EnlargedModel F χ k G :=
    { old := old
      apex := apex
      apex_ne_old := by
        intro c v he
        exact T.original_ne_apex hxy (f v) (flip b c) he.symm
      short := by
        intro v
        change G.Adj (old v) (T.apices hxy (flip b (χ.val v)))
        rw [← hcolour]
        exact T.adj_apex hxy (f v)
      row := fun e ↦ T.row b (p e)
      row_first := hstart
      row_last := hfinish
      row_adj := fun e ↦ T.row_adj b (hp e)
      inside_injective := by
        rintro ⟨e, i⟩ ⟨e', j⟩ he
        change T.row b (p e) i.castSucc.succ = T.row b (p e') j.castSucc.succ at he
        by_cases hee : e = e'
        · subst e'
          have hij := T.row_injective b (hp e) he
          exact congrArg (Prod.mk e) (Fin.ext (Nat.add_right_cancel (congrArg Fin.val hij)))
        · exact (T.row_inside_disjoint b (hp e) (hp e') (fun h ↦ hee (hinj h)) i j he).elim
      inside_ne_old := by
        intro e i v
        rw [T.row_inside]
        exact T.inside_ne_original (hp e) (if b then i.rev else i) (f v)
      inside_ne_apex := by
        intro e i c
        rw [T.row_inside]
        have hi := (if b then i.rev else i).isLt
        exact T.coord_ne_apex hxy (hp e) (by omega) (flip b c) }
  exact ⟨M.copy⟩

private theorem card_le_extremal {V : Type*} [Fintype V] {F : SimpleGraph V} (χ : ProperColoring F)
    [Fintype W] [DecidableRel G.Adj] {Δ : ℕ} (hΔ : ∀ w, G.degree w ≤ Δ)
    (hF : F.Connected) (hfree : (BalanceEnlarged F χ k).Free G) :
    T.paths.card ≤ extremalNumber (2*Δ) F := by
  rcases T.paths.eq_empty_or_nonempty with hT | hT
  · simp [hT]
  have haux : F.Free T.auxiliary := fun ⟨f⟩ ↦ hfree (T.lift_copy χ hF hT f)
  let : Nonempty ↥T.originals := by
    obtain ⟨p, hp⟩ := hT
    exact ⟨⟨T.left p, mem_union_left _ (mem_image.mpr ⟨p, hp, rfl⟩)⟩⟩
  obtain ⟨e⟩ : Nonempty (↥T.originals ↪ Fin (2*Δ)) :=
    Embedding.nonempty_of_card_le (by simpa only [Fintype.card_fin] using T.originals_card_le hΔ)
  calc
    T.paths.card ≤ T.auxiliary.edgeFinset.card := T.card_le_edges
    _ = (T.auxiliary.map e).edgeFinset.card := (card_edgeFinset_map e T.auxiliary).symm
    _ ≤ extremalNumber (2*Δ) F := by
      simpa only [Fintype.card_fin] using
        card_edgeFinset_le_extremalNumber (free_map_of_connected hF haux e)

end PackedPaths

end LocalEstimateAux

open LocalEstimateAux in
/-- Clean length-`k+3` paths in an enlarged-graph-free host are bounded by
`O(n² · ex(2Δ,F))`, with a constant depending only on `k` and the good-fibre cap. -/
theorem localEstimate {V : Type*} [Fintype V] (F : SimpleGraph V) (χ : ProperColoring F)
    (k B : ℕ) (hF : F.Connected) : LocalEstimate F χ k B := by
  refine ⟨(k+2)^(k+2) * (B + k * (B*B) + 1), by positivity, ?_⟩
  intro W _ _ G _ Δ hΔ hfree Good hcap
  obtain ⟨x, y, c, S, hS, hsep, hbound⟩ := localize G Good k B hcap
  let T : PackedPaths G k := ⟨x, y, c, S, hS, hsep⟩
  exact hbound.trans (Nat.mul_le_mul_left _ (T.card_le_extremal χ hΔ hF hfree))

end

end Apex
