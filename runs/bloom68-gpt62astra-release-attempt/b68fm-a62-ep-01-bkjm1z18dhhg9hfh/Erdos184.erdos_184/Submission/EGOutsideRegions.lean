import Submission.EGOutsidePath

/-!
# Separating the remaining terminals

A common vertex of two radius-`r` balls gives a walk of length at most `2*r`,
hence a bookable excursion. When packing stops these balls are disjoint.
Cut a thin layer out of each ball; the interiors and a single exterior region
suffice to cover the remaining edges. Each nonempty interior saves one unit
of weight, accounting for the terminal at its center.
-/

namespace EG.Exterior

open Finset

private noncomputable def ball (S : Finset ℕ) (G : SimpleGraph ℕ) (a i : ℕ) : Finset ℕ :=
  open scoped Classical in S.filter fun x => ∃ w : G.Walk a x, w.length ≤ i

private theorem mem_ball {S : Finset ℕ} {G : SimpleGraph ℕ} {a x i : ℕ} :
    x ∈ ball S G a i ↔ x ∈ S ∧ ∃ w : G.Walk a x, w.length ≤ i := by classical exact mem_filter

private theorem ball_mono (S : Finset ℕ) (G : SimpleGraph ℕ) (a : ℕ) : Monotone (ball S G a) := by
  intro i j hij x hx
  obtain ⟨hx, w, hw⟩ := mem_ball.mp hx
  exact mem_ball.mpr ⟨hx, w, hw.trans hij⟩

private theorem ball_step {S : Finset ℕ} {G : SimpleGraph ℕ} {a x y i : ℕ} (hx : x ∈ ball S G a i)
    (hy : y ∈ S) (he : G.Adj x y) : y ∈ ball S G a (i+1) := by
  obtain ⟨_, w, hw⟩ := mem_ball.mp hx
  exact mem_ball.mpr ⟨hy, w.concat he, by simpa using Nat.succ_le_succ hw⟩

/-- Pigeonhole a thin successive difference of nested sets, without dividing
or paying any additive rounding errors per terminal. -/
private theorem thin_layer {A : ℕ → Finset ℕ} (hA : Monotone A) {r : ℕ} (hr : 0 < r) :
    ∃ i < r, r * (A (i+1) \ A i).card ≤ (A r).card := by
  by_contra! h
  have grow (j : ℕ) (hj : j ≤ r) : j*((A r).card+1) ≤ r*(A j).card := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hstep := h j (by omega)
      have hprev := ih (by omega)
      rw [Nat.succ_mul, ← card_sdiff_add_card_eq_card (hA (Nat.le_succ j)), Nat.mul_add r, Nat.add_comm (r * (A j.succ \ A j).card)]
      exact Nat.add_le_add hprev hstep
  have hbad := grow r le_rfl
  rw [Nat.mul_add_one] at hbad
  omega

/-- Produce a cover in the clean residual vertex set. The bound on weight
only counts vertices of `S` outside the *original* set of terminals. -/
theorem regions (S W : Finset ℕ) (F : Edges) (r : ℕ) (hr : 0 < r)
    (hstop : ¬∃ l, Excursion S W F (2*r+1) l) :
    ∃ M ⊆ S, r*M.card ≤ S.card ∧ ∃ kids : List (Finset ℕ), (∀ K ∈ kids, K ⊆ S) ∧
      (kids.map weight).sum ≤ (S \ W).card ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → s(x,y) ∈ F → x ∈ M ∨ y ∈ M ∨ ∃ K ∈ kids, x ∈ K ∧ y ∈ K := by
  classical
  let T := S ∩ W
  let G := graph S F
  let A := ball S G
  have monoA (a : ℕ) := ball_mono S G a
  have disj : (T : Set ℕ).PairwiseDisjoint (fun a => A a r) := by
    intro a ha b hb hab
    apply disjoint_left.mpr
    intro x hax hbx
    obtain ⟨_, p, hp⟩ := mem_ball.mp hax
    obtain ⟨_, q, hq⟩ := mem_ball.mp hbx
    apply hstop (excursion_of_walk (mem_inter.mp ha).1 (mem_inter.mp ha).2 (mem_inter.mp hb).2 hab
      (p.append q.reverse) ?_)
    simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]; omega
  choose i hi hthin using fun a => thin_layer (monoA a) hr
  let I (a : ℕ) := A a (i a)
  let L (a : ℕ) := A a (i a + 1) \ I a
  let M := T.biUnion L
  let U := T.biUnion I
  let E := S \ U
  let kids := E :: T.toList.map I
  have ballSub (a j : ℕ) : A a j ⊆ S := fun _ hx => (mem_ball.mp hx).1
  have hUS : U ⊆ S := biUnion_subset.mpr fun a _ => ballSub a _
  have hsmall : r*M.card ≤ S.card := calc
    _ ≤ r * ∑ a ∈ T, (L a).card := Nat.mul_le_mul_left _ card_biUnion_le
    _ = ∑ a ∈ T, r*(L a).card := mul_sum ..
    _ ≤ ∑ a ∈ T, (A a r).card := sum_le_sum fun a _ => hthin a
    _ = _ := (card_biUnion disj).symm
    _ ≤ S.card := card_le_card (biUnion_subset.mpr fun a _ => ballSub a r)
  have hI : (T : Set ℕ).PairwiseDisjoint I := fun a ha b hb hab =>
    (disj ha hb hab).mono (monoA a (hi a).le) (monoA b (hi b).le)
  have hcount : (∑ a ∈ T, weight (I a)) + T.card = U.card := calc
    _ = ∑ a ∈ T, (weight (I a) + 1) := by simp [sum_add_distrib]
    _ = ∑ a ∈ T, (I a).card := by
      apply sum_congr rfl
      intro a ha
      have hcenter : a ∈ I a := mem_ball.mpr ⟨(mem_inter.mp ha).1, .nil, Nat.zero_le _⟩
      exact Nat.sub_add_cancel (card_pos.mpr ⟨a, hcenter⟩)
    _ = _ := (card_biUnion hI).symm
  have hkid {a : ℕ} (ha : a ∈ T) : I a ∈ kids :=
    List.mem_cons_of_mem _ (List.mem_map.mpr ⟨a, mem_toList.mpr ha, rfl⟩)
  refine ⟨M, biUnion_subset.mpr (fun a _ => sdiff_subset.trans (ballSub a _)), hsmall, kids, ?_, ?_, ?_⟩
  · intro K hK
    rcases List.mem_cons.mp hK with rfl | hK
    · exact sdiff_subset
    · obtain ⟨a, _, rfl⟩ := List.mem_map.mp hK
      exact ballSub a _
  · change weight E + ((T.toList.map I).map weight).sum ≤ _
    rw [List.map_map, sum_map_toList]
    change E.card - 1 + (∑ a ∈ T, weight (I a)) ≤ _
    have hE : E.card + U.card = S.card := card_sdiff_add_card_eq_card hUS
    have hT : (S \ W).card + T.card = S.card := card_sdiff_add_card_inter ..
    omega
  · intro x hx y hy hne he
    refine or_iff_not_imp_left.mpr fun hxM => or_iff_not_imp_left.mpr fun hyM => ?_
    have hadj : G.Adj x y := ⟨he, hx, hy, hne⟩
    have stay {a v w : ℕ} (ha : a ∈ T) (hv : v ∈ I a) (hw : w ∈ S) (had : G.Adj v w) (hm : w ∉ M) :
        w ∈ I a := by
      by_contra hh
      exact hm (mem_biUnion.mpr ⟨a, ha, mem_sdiff.mpr ⟨ball_step hv hw had, hh⟩⟩)
    by_cases hxu : x ∈ U
    · obtain ⟨a, ha, hax⟩ := mem_biUnion.mp hxu
      exact ⟨I a, hkid ha, hax, stay ha hax hy hadj hyM⟩
    by_cases hyu : y ∈ U
    · obtain ⟨a, ha, hay⟩ := mem_biUnion.mp hyu
      exact ⟨I a, hkid ha, stay ha hay hx hadj.symm hxM, hay⟩
    · exact ⟨E, List.mem_cons_self, mem_sdiff.mpr ⟨hx, hxu⟩, mem_sdiff.mpr ⟨hy, hyu⟩⟩

end EG.Exterior
