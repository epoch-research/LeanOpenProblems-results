import Submission.Rank
import Submission.Generic
import Submission.Transfer

/-!
# Independent one-point extension and transfer

`Twin a b` means that the two tuples satisfy exactly the same countably
many tests. To extend a correspondence, we satisfy all tests in the new type
while staying out of sections of insufficient dimension over a finite set of
additional parameters.
-/

namespace EP713.Tower
open Filter Finset
open scoped Classical
variable (T : Tower) {n : ℕ} {a b : Fin n → T.Point}

lemma sat_neg (R : Test n) (a : Fin n → T.Point) : T.Sat (.neg R) a ↔ ¬T.Sat R a := by
  simp only [Sat, eval, mem_compl, uf, Ultrafilter.eventually_not]

private lemma meet_all (x : T.Point) (a : Fin n → T.Point) (S : Finset (Test (n+1)))
    (h : ∀ R ∈ S, T.Sat R (vect x a)) : ∃ Q, T.Sat Q (vect x a) ∧
      ∀ R ∈ S, ∀ i, T.eval i Q ⊆ T.eval i R := by
  induction S using Finset.induction_on with
  | empty => exact ⟨.top _, Eventually.of_forall fun i => by simp [eval], by simp⟩
  | @insert R S _ ih =>
    obtain ⟨Q,hQ,hs⟩ := ih (fun W hW => h _ (mem_insert_of_mem hW))
    refine ⟨.meet R Q, ?_, ?_⟩
    · apply Eventually.mono ((show ∀ᶠ i in uf, _ from h R (mem_insert_self ..)).and hQ)
      exact fun i hi => by simpa only [eval, mem_inter] using hi
    · intro P hP i
      rw [eval]
      rcases mem_insert.mp hP with rfl|hp
      · exact inter_subset_left
      · exact inter_subset_right.trans (hs _ hp i)

private lemma twin_sizes (h : T.Twin a b) (x : T.Point)
    (R : Test (n+1)) (hR : T.Sat R (vect x a)) (r : ℝ) (hr : r < T.sd x a) :
    ∀ᶠ i in uf, (T.q i:ℝ)^r ≤ ((T.near b R i).card : ℝ) := by
  obtain ⟨s,hs,ht⟩ := exists_rat_btwn hr
  have ha : T.Sat (.threshold s R) a := by
    by_contra hn
    have hn' := (T.sat_neg _ _).mpr hn
    apply ht.not_ge
    refine T.sd_le ⟨R,hR,?_⟩
    apply Eventually.mono hn'
    intro i hi
    simp only [eval, mem_compl, mem_filter, mem_univ, true_and, not_le] at hi
    exact hi.le
  apply Eventually.mono ((h _).mp ha)
  intro i hi
  simp only [eval, mem_filter, mem_univ, true_and] at hi
  exact (Real.rpow_le_rpow_of_exponent_le (T.q_gt i).le hs.le).trans hi

lemma extend (h : T.Twin a b) (x : T.Point) (B : Finset T.Point) :
    ∃ y, T.Twin (vect x a) (vect y b) ∧
      T.rank (insert y B) ≥ T.rank B + T.sd x a := by
  let A := {R : Test (n+1) // T.Sat R (vect x a)}
  let D := {R : Test (B.card+1) // ∃ r, r < T.sd x a ∧ T.sizeAtMost (T.near (listing B) R) r}
  let keep := fun R : A => T.near b R.val
  let avoid := fun R : D => T.near (listing B) R.val
  have hs (d : D) : ∃ s, s < T.sd x a ∧ T.sizeAtMost (avoid d) s := d.property
  have hl (S : Finset A) (s : ℝ) (hlt : s < T.sd x a) : ∀ᶠ i in uf,
      ∃ U : Finset (T.Base i), (T.q i:ℝ)^s ≤ U.card ∧ ∀ c ∈ S, U ⊆ keep c i := by
    obtain ⟨Q,hQ,hsub⟩ := T.meet_all x a (S.image Subtype.val) fun R hR => by
      obtain ⟨z,_,rfl⟩ := mem_image.mp hR
      exact z.property
    filter_upwards [T.twin_sizes h x Q hQ s hlt] with i hi
    refine ⟨T.near b Q i, hi, ?_⟩
    intro c hc z hz
    simp only [near, slice, keep, mem_filter, mem_univ, true_and] at *
    exact hsub _ (mem_image_of_mem _ hc) i hz
  obtain ⟨u,hu,hv⟩ := T.generic (T.sd x a) keep avoid hs hl
  have hh (R : Test (n+1)) (hR : T.Sat R (vect x a)) : T.Sat R (vect (T.lift u) b) := by
    rw [T.sat_vect]
    filter_upwards [hu ⟨R,hR⟩, T.atSite_lift u] with i hi hq
    rw [hq]; exact hi
  refine ⟨T.lift u, fun R => ⟨hh R, ?_⟩, ?_⟩
  · exact fun hb => by_contra fun ha => (T.sat_neg R _ |>.mp (hh _ ((T.sat_neg _ _).mpr ha))) hb
  · rw [T.rank_insert]
    refine add_le_add le_rfl ?_
    by_contra! hn
    obtain ⟨r,hr,hlt⟩ := exists_between hn
    obtain ⟨R,hR,hs⟩ := T.sb_of_lt hr
    rw [T.sat_vect] at hR
    obtain ⟨i,hi,hj,he⟩ := (hR.and ((hv ⟨R,r,hlt,hs⟩).and (T.atSite_lift u))).exists
    rw [he] at hi
    exact hj hi

private lemma pred_sd (k : ℕ) (L M : T.Point) (u : Occ → T.Point) (w : T.Point)
    (h : ∀ᶠ i in uf, T.atSite w i ∈ T.pred i k (T.atSite L i) (T.atSite M i)
      (fun o => T.atSite (u o) i)) :
    T.sd w (vect L (vect M (u ∘ occIndex.symm))) ≤ 0 := by
  by_contra! hn
  obtain ⟨r,hr,ht⟩ := exists_between hn
  apply ht.not_ge
  refine T.sd_le ⟨.predicted k, ?_, ?_⟩
  · filter_upwards [h] with i hi
    rw [eval, mem_filter]
    exact ⟨mem_univ _, _, _, _, (fun o => T.atSite (u o) i), by simp only [seven, tuple_vect]; rfl, hi⟩
  · apply Eventually.mono ((T.sparse k r hr).filter_mono Nat.hyperfilter_le_atTop)
    intro i hi
    refine le_trans ?_ (hi (T.atSite L i) (T.atSite M i) (fun o => T.atSite (u o) i))
    apply Nat.cast_le.mpr
    apply card_le_card
    intro z hz
    simp only [near, slice, tuple_vect, eval, mem_filter, mem_univ, true_and, seven] at hz
    replace hz := (Finset.mem_filter.mp hz).2
    obtain ⟨w',l,m,v,h',hw⟩ := hz
    have e0 := congrFun h' 0
    have e1 := congrFun h' 1
    have e2 := congrFun h' 2
    have e3 : (fun o => T.atSite (u o) i) = v := by
      funext o
      have ho := congrFun h' (occIndex o).succ.succ.succ
      simpa only [vect_succ, tuple, Function.comp_apply, occIndex.symm_apply_apply] using ho
    rw [show z = w' from e0, show T.atSite L i = l from e1, show T.atSite M i = m from e2,e3]
    exact hw

theorem rank_locked : Locked T.graph T.rank := by
  apply T.locked_of_guards
  intro k L M u w h
  have hpts : pts (u ∘ occIndex.symm) = bank u := by
    ext z; rw [mem_pts,bank,mem_image]
    simp only [Function.comp_apply, mem_univ, true_and]
    exact (occIndex.symm.surjective.exists (p:=fun a => u a = z)).symm
  have hi := T.rank_insert_pts (vect L (vect M (u ∘ occIndex.symm))) w
  simp only [pts_vect, hpts] at hi
  dsimp only
  rw [hi]
  exact add_le_of_nonpos_right (T.pred_sd k L M u w h)

end EP713.Tower
