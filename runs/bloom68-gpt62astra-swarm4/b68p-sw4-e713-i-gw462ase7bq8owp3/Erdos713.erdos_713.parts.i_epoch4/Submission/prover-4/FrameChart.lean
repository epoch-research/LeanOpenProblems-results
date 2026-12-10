import Submission.Encoding
import Submission.LatinDefs

/-! # A partial Latin chart from three pencils on a common line -/

open SimpleGraph Finset

namespace E713.Scale

/-- Number of vertices having no common neighbor with `v`. -/
def holes {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) : ℕ :=
  (Finset.univ.filter fun w => ¬ ∃ z, G.Adj v z ∧ G.Adj w z).card

private theorem common_eq {V : Type*} {G : SimpleGraph V} (hsq : SqFree G) {a b p q : V}
    (hab : a ≠ b) (hap : G.Adj a p) (hbp : G.Adj b p) (haq : G.Adj a q) (hbq : G.Adj b q) :
    p = q := (hsq hap hbp.symm hbq haq.symm).resolve_left hab

/-- The row, column and symbol pencils of a set of retained points. All its point and
line labels live in the original graph, not in a bipartite double cover. -/
private structure Frame {V : Type*} (G : SimpleGraph V) (A : Type*) where
  sq : SqFree G
  base : V
  center : Fin 3 ↪ V
  onBase : ∀ i, G.Adj base (center i)
  point : A ↪ V
  offBase : ∀ p, ¬ G.Adj base (point p)
  offStar : ∀ i p, ¬ G.Adj (center i) (point p)
  line : Fin 3 → A → V
  star : ∀ i p, G.Adj (center i) (line i p)
  through : ∀ i p, G.Adj (point p) (line i p)

private theorem copy_of_labels {V : Type*} {G : SimpleGraph V} (P : Fin 7 → V) (L : Fin 8 → V)
    (nd : (List.ofFn P ++ List.ofFn L).Nodup) (inc : ∀ i j, incB i j → G.Adj (P i) (L j)) :
    B ⊑ G := by
  obtain ⟨hp, hl, hd⟩ := List.nodup_append'.mp nd
  refine ⟨⟨⟨Sum.elim P L, ?_⟩, (List.nodup_ofFn.mp hp).sumElim (List.nodup_ofFn.mp hl) ?_⟩⟩
  · rintro (i|j) (k|a) h
    · exact h.elim
    · exact inc i a h
    · exact (inc k j h).symm
    · exact h.elim
  · intro i j e
    exact hd (List.mem_ofFn.mpr ⟨i, rfl⟩) (List.mem_ofFn.mpr ⟨j, e.symm⟩)

namespace Frame
variable {V A : Type*} {G : SimpleGraph V} (F : Frame G A)

private theorem base_ne_line (i : Fin 3) (p : A) : F.base ≠ F.line i p := by
  intro e
  apply F.offBase p
  rw [e]
  exact (F.through i p).symm

private theorem lines_apart {i j : Fin 3} (h : i ≠ j) (p q : A) : F.line i p ≠ F.line j q := by
  intro e
  exact F.base_ne_line i p (common_eq F.sq (F.center.injective.ne h)
    (F.onBase i).symm (F.onBase j).symm (F.star i p) (e ▸ F.star j q))

private theorem pair_inj {i j : Fin 3} (h : i ≠ j) {p q : A}
    (ei : F.line i p = F.line i q) (ej : F.line j p = F.line j q) : p = q := by
  apply F.point.injective
  exact common_eq F.sq (F.lines_apart h p p) (F.through i p).symm (F.through j p).symm
    (ei ▸ (F.through i q).symm) (ej ▸ (F.through j q).symm)

/-- A rectangle with exactly one repeated diagonal would be a split Fano copy. -/
private theorem rectangle (free : B.Free G) {p q t u : A}
    (rp : F.line 0 p = F.line 0 q) (rt : F.line 0 t = F.line 0 u)
    (cp : F.line 1 p = F.line 1 t) (cq : F.line 1 q = F.line 1 u)
    (du : F.line 2 p = F.line 2 u) : F.line 2 q = F.line 2 t := by
  by_contra bad
  have hr : F.line 0 p ≠ F.line 0 t := by
    intro e
    have ept := F.pair_inj (by decide : (0 : Fin 3) ≠ 1) e cp
    have equ := F.pair_inj (by decide : (0 : Fin 3) ≠ 1) (rp.symm.trans (e.trans rt)) cq
    exact bad (equ ▸ ept ▸ du.symm)
  have hc : F.line 1 p ≠ F.line 1 q := by
    intro e
    have epq := F.pair_inj (by decide : (0 : Fin 3) ≠ 1) rp e
    have etu := F.pair_inj (by decide : (0 : Fin 3) ≠ 1) rt (cp.symm.trans (e.trans cq))
    exact bad (epq ▸ etu ▸ du)
  have hdx : F.line 2 p ≠ F.line 2 q := fun e => hc (congrArg _ <|
    F.pair_inj (by decide : (0 : Fin 3) ≠ 2) rp e)
  have hdy : F.line 2 p ≠ F.line 2 t := fun e => hr (congrArg _ <|
    F.pair_inj (by decide : (1 : Fin 3) ≠ 2) cp e)
  let P : Fin 7 → V := ![F.center 0, F.center 1, F.center 2, F.point p, F.point q, F.point t,
    F.point u]
  let L : Fin 8 → V := ![F.base, F.line 0 p, F.line 0 t, F.line 1 p, F.line 1 q, F.line 2 p,
    F.line 2 q, F.line 2 t]
  apply free (copy_of_labels P L ?_ ?_)
  · have cpoint (i : Fin 3) (a : A) : F.center i ≠ F.point a := fun e => F.offBase a (e ▸ F.onBase i)
    have cbase (i : Fin 3) : F.center i ≠ F.base := (F.onBase i).symm.ne
    have pbase (a : A) : F.point a ≠ F.base := fun e => F.offStar 0 a (e ▸ (F.onBase 0).symm)
    have cline (i j : Fin 3) (a : A) : F.center i ≠ F.line j a := fun e =>
      F.offStar i a (e ▸ (F.through j a).symm)
    have pline (a : A) (i : Fin 3) (b : A) : F.point a ≠ F.line i b := fun e =>
      F.offStar i a (e ▸ F.star i b)
    have h01 := F.lines_apart (by decide : (0 : Fin 3) ≠ 1)
    have h02 := F.lines_apart (by decide : (0 : Fin 3) ≠ 2)
    have h12 := F.lines_apart (by decide : (1 : Fin 3) ≠ 2)
    change [F.center 0, F.center 1, F.center 2, F.point p, F.point q, F.point t, F.point u,
      F.base, F.line 0 p, F.line 0 t, F.line 1 p, F.line 1 q, F.line 2 p, F.line 2 q,
      F.line 2 t].Nodup
    simp [List.nodup_cons, F.center.injective.eq_iff, F.point.injective.eq_iff, cpoint, cbase,
      pbase, cline, pline, F.base_ne_line, h01, h02, h12, hr, hc, hdx, hdy, bad]
    grind only
  · have hpq : G.Adj (F.point q) (F.line 0 p) := rp ▸ F.through 0 q
    have htu : G.Adj (F.point u) (F.line 0 t) := rt ▸ F.through 0 u
    have hpt : G.Adj (F.point t) (F.line 1 p) := cp ▸ F.through 1 t
    have hqu : G.Adj (F.point u) (F.line 1 q) := cq ▸ F.through 1 u
    have hpu : G.Adj (F.point u) (F.line 2 p) := du ▸ F.through 2 u
    intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | exfalso; revert hij; decide
      | exact (F.onBase _).symm
      | exact F.star _ _
      | exact F.through _ _
      | assumption

/-- Pad each pencil independently to `Fin m`. The retained points inject into occupied cells. -/
private theorem table [Fintype V] [DecidableRel G.Adj] [Fintype A] {m : ℕ}
    (free : B.Free G) (hd : ∀ i, G.degree (F.center i) ≤ m) :
    ∃ T : Table m, Fintype.card A ≤ T.filled := by
  classical
  let code (i : Fin 3) : G.neighborSet (F.center i) ↪ Fin m :=
    (Function.Embedding.nonempty_of_card_le (by
      simpa only [card_neighborSet_eq_degree, Fintype.card_fin] using hd i)).some
  let f (i : Fin 3) (p : A) : Fin m := code i ⟨F.line i p, F.star i p⟩
  have eqv {i : Fin 3} {p q : A} : f i p = f i q ↔ F.line i p = F.line i q :=
    (code i).injective.eq_iff.trans Subtype.mk_eq_mk
  have inj {i j : Fin 3} (h : i ≠ j) {p q : A} (e : f i p = f i q) (e' : f j p = f j q) :=
    F.pair_inj h (eqv.mp e) (eqv.mp e')
  let T : Table m := {
    cell := fun r c s => ∃ p, f 0 p = r ∧ f 1 p = c ∧ f 2 p = s
    sym_unique := by
      rintro _ _ _ _ ⟨p, rfl, rfl, rfl⟩ ⟨q, h₀, h₁, rfl⟩
      exact congrArg _ (inj (by decide : (0 : Fin 3) ≠ 1) h₀ h₁).symm
    col_unique := by
      rintro _ _ _ _ ⟨p, rfl, rfl, rfl⟩ ⟨q, h₀, rfl, h₂⟩
      exact congrArg _ (inj (by decide : (0 : Fin 3) ≠ 2) h₀ h₂).symm
    row_unique := by
      rintro _ _ _ _ ⟨p, rfl, rfl, rfl⟩ ⟨q, rfl, h₁, h₂⟩
      exact congrArg _ (inj (by decide : (1 : Fin 3) ≠ 2) h₁ h₂).symm
    rect := by
      rintro _ _ _ _ _ _ _ ⟨p, rfl, rfl, rfl⟩ ⟨q, hqp, rfl, rfl⟩
        ⟨t, rfl, htp, rfl⟩ ⟨u, hut, huq, hup⟩
      exact eqv.mpr (F.rectangle free (eqv.mp hqp.symm) (eqv.mp hut.symm)
        (eqv.mp htp.symm) (eqv.mp huq.symm) (eqv.mp hup.symm)) }
  have occ (p : A) : (f 0 p, f 1 p) ∈ T.occupied := by
    simp only [Table.occupied, mem_filter, mem_univ, true_and]
    exact ⟨f 2 p, p, rfl, rfl, rfl⟩
  let g (p : A) : T.occupied := ⟨(f 0 p, f 1 p), occ p⟩
  have hg : Function.Injective g := fun p q e => inj (by decide : (0 : Fin 3) ≠ 1)
    (congrArg (fun x : T.occupied => x.val.1) e) (congrArg (fun x : T.occupied => x.val.2) e)
  exact ⟨T, (Fintype.card_le_of_injective g hg).trans_eq (Fintype.card_coe _)⟩

end Frame

section
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Omit a whole star as well as every hole in its pencil. -/
private def pencilCut (v : V) : Finset V := G.neighborFinset v ∪
  (Finset.univ.filter fun w => ¬ ∃ z, G.Adj v z ∧ G.Adj w z)

private def discarded (C : Fin 3 ↪ V) (l : V) : Finset V :=
  G.neighborFinset l ∪ Finset.univ.biUnion (fun i => pencilCut G (C i))

private theorem chart_on_complement (C : Fin 3 ↪ V) (l : V) {m : ℕ} (hsq : SqFree G)
    (free : B.Free G) (hbase : ∀ i, G.Adj l (C i)) (hd : ∀ i, G.degree (C i) ≤ m) :
    ∃ T : Table m, (discarded G C l)ᶜ.card ≤ T.filled := by
  classical
  -- The centers are in the base neighborhood; the base is in every center neighborhood.
  let S := (discarded G C l)ᶜ
  have good (p : S) : (¬ G.Adj l p.val) ∧ ∀ i, (¬ G.Adj (C i) p.val) ∧
      ∃ z, G.Adj (C i) z ∧ G.Adj p.val z := by
    simpa [S, discarded, pencilCut, not_or] using p.property
  let F : Frame G S := {
    sq := hsq, base := l, center := C, onBase := hbase
    point := ⟨Subtype.val, Subtype.val_injective⟩
    offBase := fun p => (good p).1
    offStar := fun i p => ((good p).2 i).1
    line := fun i p => ((good p).2 i).2.choose
    star := fun i p => ((good p).2 i).2.choose_spec.1
    through := fun i p => ((good p).2 i).2.choose_spec.2 }
  simpa only [Fintype.card_coe] using F.table free hd

/-- Three covered, bounded-degree pencils in a square-free and split-Fano-free graph
supply a padded partial Latin table with the diagonal rectangle law. -/
theorem frameChart (X Y D l : V) {m b : ℕ} (hsq : SqFree G) (hB : B.Free G)
    (hXY : X ≠ Y) (hXD : X ≠ D) (hYD : Y ≠ D)
    (hlX : G.Adj l X) (hlY : G.Adj l Y) (hlD : G.Adj l D)
    (hdX : G.degree X ≤ m) (hdY : G.degree Y ≤ m) (hdD : G.degree D ≤ m) (hdl : G.degree l ≤ m)
    (hbX : holes G X ≤ b) (hbY : holes G Y ≤ b) (hbD : holes G D ≤ b) :
    ∃ T : Table m, Fintype.card V ≤ T.filled + 3 * b + 30 * (m + 1) := by
  let C : Fin 3 ↪ V := ⟨![X, Y, D], List.nodup_ofFn.mp (by
    change [X, Y, D].Nodup
    simp [hXY, hXD, hYD])⟩
  have onBase (i : Fin 3) : G.Adj l (C i) := by fin_cases i <;> assumption
  have deg (i : Fin 3) : G.degree (C i) ≤ m := by fin_cases i <;> assumption
  have cov (i : Fin 3) : holes G (C i) ≤ b := by fin_cases i <;> assumption
  obtain ⟨T, hT⟩ := chart_on_complement G C l hsq hB onBase deg
  have cut (i : Fin 3) : (pencilCut G (C i)).card ≤ m + b :=
    (card_union_le _ _).trans (Nat.add_le_add (deg i) (cov i))
  have hcuts : (univ.biUnion fun i => pencilCut G (C i)).card ≤ 3 * (m + b) := calc
    _ ≤ ∑ i, (pencilCut G (C i)).card := card_biUnion_le
    _ ≤ ∑ _ : Fin 3, (m + b) := sum_le_sum fun i _ => cut i
    _ = _ := by simp
  have loss : (discarded G C l).card ≤ m + 3 * (m + b) :=
    (card_union_le _ _).trans (Nat.add_le_add hdl hcuts)
  have total := card_compl_add_card (discarded G C l)
  exact ⟨T, by omega⟩

end
end E713.Scale
