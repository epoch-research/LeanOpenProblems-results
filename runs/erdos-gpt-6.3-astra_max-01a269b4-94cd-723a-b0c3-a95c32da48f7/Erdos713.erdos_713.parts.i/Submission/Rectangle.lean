import Submission.Route

namespace EP713
open Finset
open scoped Classical
variable {V : Type} {d : Finset V → ℝ} {G : SimpleGraph V}

/-- A positive-rank vertex whose full rank is retained over `A`. -/
private structure RectFresh (d : Finset V → ℝ) (x : V) (A : Finset V) : Prop where
  pos : 0 < d {x}
  rank : d (insert x A) = d {x} + d A

namespace RectFresh
variable {x y : V} {A B C : Finset V}

private lemma cut (h : RectFresh d x B) (D : IsDim d) (hs : A ⊆ B) : RectFresh d x A :=
  ⟨h.pos, by dcalc [h.rank, D.dr1 x hs, D.add1 x A]⟩

private lemma pair (h : RectFresh d x A) (D : IsDim d) (hy : y ∈ A) :
    d {x,y} = d {x} + d {y} :=
  (h.cut D (singleton_subset_iff.mpr hy)).rank

private lemma avoid (h : RectFresh d x A) (hy : y ∈ A) : y ≠ x := by
  rintro rfl
  have e := h.rank
  rw [insert_eq_of_mem hy] at e
  linarith only [e, h.pos]

private lemma rel (h : RectFresh d x B) (D : IsDim d) (hs : A ∪ C ⊆ B) :
    RectFresh (relD d C) x A := by
  have hC := h.cut D (subset_union_right.trans hs)
  exact ⟨by dcalc [hC.rank, h.pos], by dcalc [hC.rank, (h.cut D hs).rank]⟩

/-- Copy a vertex over `A`, retaining its incidences to `A` but making it
independent of the larger set `B`. -/
private lemma clone (h : RectFresh d x A) (R : Room G d) (B : Finset V) (hs : A ⊆ B) :
    ∃ y, RectFresh d y B ∧ ∀ u ∈ A, G.Adj u x → G.Adj u y := by
  obtain ⟨f, hf⟩ := R.replicate A B
  have he : d {f x} = d {x} := by simpa only [image_singleton] using hf.dim {x}
  refine ⟨f x, ⟨by rw [he]; exact h.pos, ?_⟩, ?_⟩
  · have e := hf.fresh1 x
    rw [union_eq_right.mpr hs] at e
    linarith only [he, e, h.rank]
  · intro u hu ha
    simpa only [hf.fix u hu] using hf.adj ha

end RectFresh

/-- A single step with four independent positive-rank vertices contradicts
`NoGrid` when the carriers have rank zero. -/
private lemma rect_forbidden (D : IsDim d) (hg : NoGrid G d)
    {L M x y t c : V} (hLM : L ≠ M) (hzero : d {L,M} = 0)
    (hLx : G.Adj L x) (hMy : G.Adj M y) (htx : G.Adj t x)
    (hty : G.Adj t y) (htc : G.Adj t c)
    (ht : 0 < d {t}) (hx : RectFresh d x {t})
    (hy : RectFresh d y {x,t}) (hc : RectFresh d c {y,x,t}) : False := by
  let r : Route V := ⟨fun i => if i = 0 then x else y, fun _ => t, fun _ => c⟩
  have hcolors : r.colors 1 = {c} := by simp [Route.colors, r]
  have hbody : r.body 1 = {y,x,t} := by
    simp [Route.body, Route.positions, Route.boxes, r, range_add_one]
  have pos (w : V) (hw : w ∈ r.body 1) : 0 < d {w} := by
    simp only [hbody, mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact hy.pos
    · exact hx.pos
    · exact ht
  have hxy : x ≠ y := hy.avoid (by simp)
  have hyx := hy.pair D (y := x) (by simp)
  have hyt := hy.pair D (y := t) (by simp)
  refine hg L M hLM hzero 1 Nat.one_pos r ?_ ?_ ?_
  · constructor
    · intro i hi
      interval_cases i
      · exact hLx
      · exact hMy
    · intro i hi
      interval_cases i
      exact htx
    · intro i hi
      interval_cases i
      exact hty
    · exact fun _ _ => htc
    · intro i j hi hj hp
      interval_cases i <;> interval_cases j <;> simp [r, hxy, hxy.symm] at hp ⊢
    · intros; omega
    · intros; omega
    · intro i j hi hj
      interval_cases i
      · exact htx.ne.symm
      · exact hty.ne.symm
    · intro i j hi hj
      interval_cases i
      · exact hc.avoid (by simp [r])
      · exact hc.avoid (by simp [r])
    · exact fun _ _ _ _ => htc.ne
    · intro w hw
      have hp : 0 < d {w} := by
        rw [Route.support, mem_union] at hw
        rcases hw with hw | hw
        · exact pos w hw
        · rw [hcolors, mem_singleton] at hw
          rw [hw]
          exact hc.pos
      have hw' : w ∉ ({L,M} : Finset V) := by
        intro hm
        exact hp.not_ge ((D.mono (singleton_subset_iff.mpr hm)).trans_eq hzero)
      simpa using hw'
  · constructor
    · intro w hw
      rw [hcolors, mem_singleton] at hw
      rw [hw]
      exact hc.pos
    · intro w hw
      have hwpos := pos w hw
      rw [hcolors]
      rw [hbody] at hw
      dcalc [hwpos, hc.pair D hw]
    · intro w hw hn
      change w ≠ x at hn
      change d {x} < d {w,x}
      simp [hbody, hn] at hw
      rcases hw with rfl | rfl
      · dcalc [hyx, hy.pos]
      · dcalc [hx.rank, ht]
    · intro w hw hn
      change w ≠ y at hn
      change d {y} < d {w,y}
      simp [hbody, hn] at hw
      rcases hw with rfl | rfl
      · dcalc [hyx, hx.pos]
      · dcalc [hyt, ht]
  · rw [Route.boundary, hcolors]
    change d {x,y,c} = d {x} + d {y} + d {c}
    dcalc [hyx, (hc.cut D (A := {y,x}) (by dsub)).rank]

theorem no_rectangle (R : Room G d) (hgrid : ∀ C, NoGrid G (relD d C))
    {x t : V} (hadj : G.Adj t x) (hx : 0 < d {x}) (ht : 0 < d {t}) :
    d {x,t} ≠ d {x} + d {t} := by
  intro h
  have D := R.toIsDim
  -- The three neighbors of x are independent even together with x.
  have htx : RectFresh d t {x} := ⟨ht, by dcalc [h]⟩
  obtain ⟨L, hL, adjL⟩ := htx.clone R {x,t} (by dsub)
  obtain ⟨M, hM, adjM⟩ := htx.clone R {x,t,L} (by dsub)
  have hLM : L ≠ M := hM.avoid (by simp)
  have hLx := (adjL x (by simp) hadj.symm).symm
  have hMx := (adjM x (by simp) hadj.symm).symm
  have hfour : d {x,t,L,M} = d {x} + d {t} + d {L} + d {M} := by
    dcalc [hM.rank, hL.rank, h]
  have hbase : RectFresh d x {t,L,M} :=
    ⟨hx, by dcalc [hfour, D.add1 x {t,L,M}, D.add1 t {L,M}, D.add1 L {M}]⟩
  have ht' : 0 < relD d {L,M} {t} := by
    dcalc [hfour, hbase.rank, D.add1 L {M}, ht]
  -- Copy x twice over all three neighbors.
  obtain ⟨y, hy, adjy⟩ := hbase.clone R {x,t,L,M} (by dsub)
  obtain ⟨c, hc, adjc⟩ := hbase.clone R {y,x,t,L,M} (by dsub)
  exact rect_forbidden (D.rel {L,M}) (hgrid {L,M}) hLM (by simp [relD])
    hLx (adjy M (by simp) hMx) hadj (adjy t (by simp) hadj) (adjc t (by simp) hadj)
    ht' (hbase.rel D (by dsub)) (hy.rel D (by dsub)) (hc.rel D (by dsub))

end EP713
