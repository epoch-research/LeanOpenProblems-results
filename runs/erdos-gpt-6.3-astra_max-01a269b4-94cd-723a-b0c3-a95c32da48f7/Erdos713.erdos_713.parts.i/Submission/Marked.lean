import Submission.Peel

/-!
# Marked positions

If either side is marked, distribute one unit of weight between the marked
sides. The two positions of any step then have total weight one. A track's
boundary excess pays at least one width per unit of position weight.
-/
namespace EP713
open Finset
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {d : Finset V → ℝ} {L M : V}
    {P : Profile} {x y t c : V} {w : ℝ}

private def Marked (P : Profile) : Prop := P.l ≠ 2 ∨ P.r ≠ 2

private noncomputable def μ (P : Profile) : ℝ :=
  if P.l = 2 then 0 else if P.r = 2 then 1 else 1/2

private lemma marked_turn (hm : Marked P) (i : ℕ) : Marked (P.turn i) := by
  rcases P.turn_alt i with e | e <;> rw [e]
  · exact hm
  · exact Or.comm.mp hm

private lemma μ_bounds (P : Profile) : 0 ≤ μ P ∧ μ P ≤ 1 := by
  unfold μ
  split_ifs <;> norm_num

private lemma μ_zero (h : P.l = 2) : μ P = 0 := if_pos h

private lemma μ_flip (hm : Marked P) : μ P + μ P.flip = 1 := by
  unfold μ
  rw [show P.flip.l = P.r from rfl, show P.flip.r = P.l from rfl]
  rcases hm with h | h <;> simp only [if_neg h] <;> split_ifs <;> norm_num

section
variable {r : Route V} {k : ℕ}

-- Omitting either endpoint from the count gives a bound valid even for
-- the empty track. This lets us count both pivot positions separately.
private lemma Track.omit_end (H : Track G d L M P r k) (B : Balanced P w)
    (h : 0 < k → w * (k + μ P + μ (P.turn k)) ≤ 2 * r.excess d k) :
    w * (k + μ P - μ (P.turn k)) ≤ 2 * r.excess d k ∧
    w * (k - μ P + μ (P.turn k)) ≤ 2 * r.excess d k := by
  rcases Nat.eq_zero_or_pos k with e | hk
  · subst k
    simp [Route.excess_zero r d (H.start.trans B.p)]
  specialize h hk
  constructor
  · linarith only [h, mul_nonneg B.pos.le (μ_bounds (P.turn k)).1]
  · linarith only [h, mul_nonneg B.pos.le (μ_bounds P).1]

/-- The sum of the weights of all positions, doubled, is the number of
steps plus the weights of the two endpoints. -/
private lemma Track.marked_excess (H : Track G d L M P r k) (R : Room G d)
    (hz : d {L,M} = 0) (hne : L ≠ M) (B : Balanced P w) (hm : Marked P) (hk : 0 < k) :
    w * (k + μ P + μ (P.turn k)) ≤ 2 * r.excess d k := by
  have D := R.toIsDim
  induction k using Nat.strong_induction_on generalizing r L M P with
  | h k ih =>
    by_cases h₁ : k = 1
    · subst k
      rw [Nat.cast_one, Profile.turn_one, add_assoc, μ_flip hm]
      linarith only [H.excess_ge R hz hne B hk]
    rcases H.pivot R hz hne B.wide hk with ⟨i,hi,hik,h⟩ | ⟨i,hik,h⟩
    · obtain ⟨j,rfl⟩ : ∃ j, k = i+j := ⟨k-i, by omega⟩
      have hL := ih i hik (H.take D hik.le) hz hne B hm hi
      have hR := ih j (by omega) (H.drop D) (turned_zero hz i) (turned_ne hne i)
        (B.turn i) (marked_turn hm i) (by omega)
      rw [Profile.turn_turn] at hR
      rw [Nat.cast_add]
      linarith only [H.point_excess D B h, hL, hR, mul_nonneg B.pos.le (μ_bounds (P.turn i)).1]
    obtain ⟨j,rfl⟩ : ∃ j, k = i+1+j := ⟨k-(i+1), by omega⟩
    have hL := ih i hik (H.take D hik.le) hz hne B hm
    have hR := ih j (by omega) (H.drop D) (turned_zero hz (i+1)) (turned_ne hne (i+1))
      (B.turn (i+1)) (marked_turn hm (i+1))
    have hs : μ (P.turn i) + μ (P.turn (i+1)) = 1 := by
      rw [Profile.turn_succ]
      exact μ_flip (marked_turn hm i)
    have hp := H.box_excess R hz hne B h
    dsimp only at hp
    rcases hp with hsum | ⟨hi,hz',hpeel,_⟩ | ⟨hj,hz',hpeel,_⟩
    · have hl := ((H.take D hik.le).omit_end B hL).1
      have hr := ((H.drop D).omit_end (B.turn (i+1)) hR).2
      rw [Profile.turn_turn] at hr
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_one]
      linarith only [hsum, hl, hr, congrArg (w * ·) hs]
    · -- Peeling a step on the left drops only a position of weight zero.
      specialize hR (by omega)
      rw [Profile.turn_turn] at hR
      subst i
      rw [Profile.turn_zero, μ_zero hz', zero_add] at hs
      rw [hs] at hR
      simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, μ_zero hz']
      linarith only [hR, hpeel]
    · specialize hL (by omega)
      subst j
      rw [Nat.add_zero] at hz' hpeel ⊢
      rw [μ_zero hz', add_zero] at hs
      rw [hs] at hL
      rw [Nat.cast_add, Nat.cast_one, μ_zero hz']
      linarith only [hL, hpeel]
end

theorem no_marks (R : Room G d) (hz : d {L,M} = 0) (hne : L ≠ M)
    (B : Balanced P w) (H : CellStep G d L M P x y t c) : P.l = 2 ∧ P.r = 2 := by
  by_contra h
  have hm : Marked P := by
    by_cases hl : P.l = 2
    · exact Or.inr (fun hr => h ⟨hl,hr⟩)
    exact Or.inl hl
  obtain ⟨k,hk⟩ := exists_nat_gt (2/w)
  have hp : 0 < k := by
    exact_mod_cast lt_of_le_of_lt (div_nonneg (by norm_num) B.pos.le) hk
  obtain ⟨r,Hr,_⟩ := grow_track R hz B.wide H k
  have hl := Hr.marked_excess R hz hne B hm hp
  linarith only [(div_lt_iff₀ B.pos).mp hk, hl, Hr.excess_le R.toIsDim B,
    mul_nonneg B.pos.le (μ_bounds P).1, mul_nonneg B.pos.le (μ_bounds (P.turn k)).1]

end EP713
