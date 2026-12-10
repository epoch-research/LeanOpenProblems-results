import Submission.PDNice

/-! # Common neighborhoods and a terminal core for rich paths

All estimates here concern sets of distinct tuples. In particular, bounding the
multiplicity after pinning a vertex uses proper segment-image fibers, not counts
of parent paths containing a given shorter path.
-/

namespace Erdos571.PDRich

open Finset

variable {V W : Type*}

open Classical in
/-- Number of incidences from `X` to `Y`. -/
noncomputable def mass (X : Finset V) (Y : Finset W) (r : V → W → Prop) : ℕ :=
  ∑ y ∈ Y, (X.filter (r · y)).card

open Classical in
private theorem mass_flip (X : Finset V) (Y : Finset W) (r : V → W → Prop) :
    mass X Y r = ∑ x ∈ X, (Y.filter (r x)).card :=
  (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r).symm

open Classical in
theorem card_pairs [DecidableEq V] [DecidableEq W] (X : Finset V) (Y : Finset W)
    (r : V → W → Prop) : ((X ×ˢ Y).filter fun z ↦ r z.1 z.2).card = mass X Y r := by
  classical
  let E := (X ×ˢ Y).filter fun z ↦ r z.1 z.2
  change E.card = _
  rw [card_eq_sum_card_fiberwise (s := E) (t := Y) (f := Prod.snd)
    (fun p hp ↦ (mem_product.mp (mem_filter.mp hp).1).2)]
  apply sum_congr rfl
  intro y hy
  apply card_bij (fun p _ ↦ p.1)
  · intro p hp
    obtain ⟨hp, h⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨(mem_product.mp (mem_filter.mp hp).1).1, h ▸ (mem_filter.mp hp).2⟩
  · intro p hp q hq he
    exact Prod.ext he ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)
  · intro x hx
    exact ⟨(x,y), by simpa [E, hy] using hx, rfl⟩

/-- A dense bounded rectangle contains `t` left vertices with a common
neighborhood of size at least `N/(2*C*(4*C)^t)`. The choice is deterministic:
prune low right degrees, then average over unused left vertices. -/
theorem common (X : Finset V) (Y : Finset W) (r : V → W → Prop) {D N C : ℕ}
    (hD : 0 < D) (hN : 0 < N) (hX : X.card ≤ D) (hY : Y.card ≤ N)
    (hE : D*N < C * mass X Y r) (t : ℕ) (ht : 4*C*t ≤ D) :
    ∃ U ⊆ X, U.card = t ∧ ∃ T ⊆ Y, N ≤ (2*C*(4*C)^t)*T.card ∧
      ∀ x ∈ U, ∀ y ∈ T, r x y := by
  classical
  let deg (y : W) := (X.filter (r · y)).card
  let Y' := Y.filter fun y ↦ D ≤ 2*C*deg y
  have hs : Y' ⊆ Y := filter_subset _ _
  have bad : 2*C * (∑ y ∈ Y \ Y', deg y) ≤ D*N := calc
    _ = ∑ y ∈ Y \ Y', 2*C*deg y := mul_sum ..
    _ ≤ ∑ _y ∈ Y \ Y', D := sum_le_sum fun y hy ↦ by
      obtain ⟨hy, hn⟩ := mem_sdiff.mp hy
      exact Nat.le_of_not_ge fun h ↦ hn (mem_filter.mpr ⟨hy, h.le⟩)
    _ ≤ D*N := by simpa [mul_comm D] using Nat.mul_le_mul_right D ((card_le_card sdiff_subset).trans hY)
  have good : (∑ y ∈ Y', deg y) ≤ D*Y'.card := calc
    _ ≤ ∑ _y ∈ Y', D := sum_le_sum fun _ _ ↦ (card_filter_le _ _).trans hX
    _ = _ := by simp [mul_comm]
  have decomp : (∑ y ∈ Y \ Y', deg y) + ∑ y ∈ Y', deg y = mass X Y r := sum_sdiff hs
  have init : N ≤ 2*C*Y'.card := by
    have hh := Nat.mul_le_mul_left (2*C) good
    apply Nat.le_of_mul_le_mul_left (c := D) _ hD
    rw [← decomp, Nat.mul_add] at hE
    nlinarith only [bad, hh, hE]
  suffices ∃ U ⊆ X, U.card = t ∧ ∃ T ⊆ Y', N ≤ (2*C*(4*C)^t)*T.card ∧
      ∀ x ∈ U, ∀ y ∈ T, r x y by
    obtain ⟨U,hU,he,T,hT,hn,hr⟩ := this
    exact ⟨U,hU,he,T,hT.trans hs,hn,hr⟩
  induction t with
  | zero => exact ⟨∅, by simp, by simp, Y', Subset.rfl, by simpa using init, by simp⟩
  | succ t ih =>
    rw [Nat.mul_succ] at ht
    obtain ⟨U,hU,hu,T,hT,hn,hr⟩ := ih (by omega)
    let P := X \ U
    have remain (y) (hy : y ∈ T) : D ≤ 4*C*(P.filter (r · y)).card := by
      have hy' := (mem_filter.mp (hT hy)).2
      have h₁ : deg y ≤ (P.filter (r · y)).card + U.card := by
        have hh := card_le_card_sdiff_add_card (s := X.filter (r · y)) (t := U)
        convert hh using 2
        congr 1
        ext a
        simp [P, and_assoc, and_comm]
      have hh := Nat.mul_le_mul_left (2*C) h₁
      rw [hu] at hh
      change D ≤ 2*C*deg y at hy'
      nlinarith only [hy', ht, hh]
    have Tpos : T.Nonempty := card_pos.mp (by by_contra! h; rw [Nat.eq_zero_of_le_zero h, mul_zero] at hn; omega)
    obtain ⟨y,hy⟩ := Tpos
    have Ppos : P.Nonempty := by
      have hh := remain y hy
      by_contra! h
      simp_all
    obtain ⟨x,hx,hm⟩ := exists_max_image P (fun x ↦ (T.filter (r x)).card) Ppos
    let T' := T.filter (r x)
    have h₁ : D*T.card ≤ 4*C*mass P T r := calc
      _ = ∑ _y ∈ T, D := by simp [mul_comm]
      _ ≤ ∑ y ∈ T, 4*C*(P.filter (r · y)).card := sum_le_sum remain
      _ = _ := (mul_sum ..).symm
    have h₂ : mass P T r ≤ D*T'.card := calc
      _ = _ := mass_flip ..
      _ ≤ ∑ _a ∈ P, T'.card := sum_le_sum hm
      _ ≤ _ := by simpa using Nat.mul_le_mul_right T'.card ((card_le_card sdiff_subset).trans hX)
    have rat : T.card ≤ 4*C*T'.card := by
      apply Nat.le_of_mul_le_mul_left (c := D) _ hD
      calc _ ≤ _ := h₁
           _ ≤ 4*C*(D*T'.card) := Nat.mul_le_mul_left _ h₂
           _ = _ := by ring
    obtain ⟨hxX,hxU⟩ := mem_sdiff.mp hx
    refine ⟨insert x U, insert_subset hxX hU, by simp [hxU, hu], T',
      (filter_subset _ _).trans hT, ?_, ?_⟩
    · calc _ ≤ _ := hn
           _ ≤ _ := Nat.mul_le_mul_left _ rat
           _ = _ := by rw [pow_succ]; ring
    · intro a ha b hb
      rcases mem_insert.mp ha with rfl | ha
      · exact (mem_filter.mp hb).2
      · exact hr a ha b (mem_filter.mp hb).1

open Classical in
/-- If the incidence count exceeds the linear peeling budget, two nonempty
subshores survive with minimum degree strictly larger than `k` on both. No
disjointness of the two ambient alphabets is required. -/
theorem core (r : V → W → Prop) (k : ℕ) (X : Finset V) (Y : Finset W)
    (he : k*(X.card + Y.card) < mass X Y r) :
    ∃ S ⊆ X, ∃ T ⊆ Y, S.Nonempty ∧ T.Nonempty ∧
      (∀ z ∈ S, k < (T.filter (r z)).card) ∧ (∀ y ∈ T, k < (S.filter (r · y)).card) := by
  classical
  by_cases hl : ∃ z ∈ X, (Y.filter (r z)).card ≤ k
  · obtain ⟨z,hz,hk⟩ := hl
    have hcard := card_erase_add_one hz
    have hmass : mass (X.erase z) Y r + (Y.filter (r z)).card = mass X Y r := by
      simp only [mass_flip]
      exact sum_erase_add _ _ hz
    have he' : k*((X.erase z).card + Y.card) < mass (X.erase z) Y r := by
      nth_rw 1 [← hcard] at he
      rw [← hmass] at he
      nlinarith only [he, hk]
    obtain ⟨S,hS,T,hT,hh⟩ := core r k (X.erase z) Y he'
    exact ⟨S,hS.trans (erase_subset ..),T,hT,hh⟩
  · by_cases hr : ∃ y ∈ Y, (X.filter (r · y)).card ≤ k
    · obtain ⟨y,hy,hk⟩ := hr
      have hcard := card_erase_add_one hy
      have hmass : mass X (Y.erase y) r + (X.filter (r · y)).card = mass X Y r :=
        sum_erase_add _ _ hy
      have he' : k*(X.card + (Y.erase y).card) < mass X (Y.erase y) r := by
        rw [← hcard, ← hmass] at he
        nlinarith only [he, hk]
      obtain ⟨S,hS,T,hT,hh⟩ := core r k X (Y.erase y) he'
      exact ⟨S,hS,T,hT.trans (erase_subset ..),hh⟩
    · push Not at hl hr
      refine ⟨X,Subset.rfl,Y,Subset.rfl,?_,?_,hl,hr⟩
      · by_contra! h; simp [h, mass_flip] at he
      · by_contra! h; simp [h, mass] at he
termination_by X.card + Y.card
decreasing_by all_goals simp_wf; omega

end Erdos571.PDRich
