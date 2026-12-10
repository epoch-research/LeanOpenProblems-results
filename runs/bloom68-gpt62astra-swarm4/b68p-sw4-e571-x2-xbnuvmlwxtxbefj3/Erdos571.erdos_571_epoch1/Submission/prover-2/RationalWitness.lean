import Submission.RootSeed
import Submission.RootLaws
import Submission.RootConnected
import Submission.RootEmbedding
import Submission.RootLower
import Submission.GuardedTransfer
import Submission.RationalSteps
import Submission.StarExamples

/-!
# Rational Turán exponents via powers of guarded corridors

`RealizedCounts a b` keeps a connected bipartite rooted wing with `a` nonroots
and `b` edges. The upper bound is uniform in the order of the host but is
allowed to depend on the number of wings. Thus after all corridor operations
we can choose *one* sufficiently large power for the algebraic lower bound.
-/

namespace Erdos571
open SimpleGraph Asymptotics Filter

private def RealizedCounts (a b : ℕ) : Prop :=
  ∃ P : RootTemplate, Fintype.card P.U = a ∧ Fintype.card P.E = b ∧ P.Both ∧
    ∀ t : ℕ, 1 ≤ t → (P.graph t).Connected ∧
      ∃ C : ℝ, ∀ n : ℕ, (extremalNumber n (P.graph t) : ℝ) ≤ C * (n:ℝ)^(2-(a:ℝ)/b)

private theorem seed_counts : RealizedCounts 2 2 := by
  open RootTemplate in
    refine ⟨seedTemplate, seed_cardU, seed_cardE, seed_both, fun t _ ↦ ⟨seed_connected t, ?_⟩⟩
    simpa only [Nat.cast_ofNat, div_self (by norm_num : (2:ℝ) ≠ 0),
      show (2:ℝ)-1=1 by norm_num, Real.rpow_one] using seed_linear t

private theorem corridor_counts (a b k : ℕ) (ha : 0 < a) (hab : a ≤ b) (hk : 1 ≤ k)
    (h : RealizedCounts a b) : RealizedCounts (a+(k-1)*b) (a+k*b) := by
  classical
  obtain ⟨P,hU,hE,hboth,hP⟩ := h
  have hb := ha.trans_le hab
  have he : Nonempty P.E := Fintype.card_pos_iff.1 (hE ▸ hb)
  let law := P.nextLaws k hk
  refine ⟨P.grow k law, ?_, ?_, P.grow_both k hk law hboth he, ?_⟩
  · simp only [RootTemplate.grow_cardU, hU, hE]
  · simp only [RootTemplate.grow_cardE, hU, hE]
  intro t ht
  obtain ⟨hc, C, hC⟩ := hP t ht
  refine ⟨P.grow_connected k hk law t ht hboth hc, ?_⟩
  let x := 1-(a:ℝ)/b
  have hx0 : 0 ≤ x := sub_nonneg.mpr ((div_le_one (by exact_mod_cast hb)).2 (by exact_mod_cast hab))
  have hx1 : x < 1 := sub_lt_self _ (div_pos (by exact_mod_cast ha) (by exact_mod_cast hb))
  have hxold : 1+x = 2-(a:ℝ)/b := by dsimp [x]; ring
  have hxnew : 1 + 1 / ((k:ℝ) + 1 - x) =
      2 - ((a+(k-1)*b:ℕ):ℝ) / ((a+k*b:ℕ):ℝ) := by
    rw [show 1 / ((k:ℝ) + 1 - x) = 1 - ((a+(k-1)*b:ℕ):ℝ) / ((a+k*b:ℕ):ℝ) from
      corridor_step_exponent ha hab hk]; ring
  let iso := P.relGraphIso t
  have hrel : (Densification.relGraph (P.rel t)).Connected := iso.connected_iff.mpr hc
  obtain ⟨D, _, hD⟩ := Corridor.GuardedTransfer.extremalNumber_guardGraph_le
    hk hrel hx0 hx1 (C:=C) (fun n ↦ by rw [extremalNumber_congr_right iso, hxold]; exact hC n)
  refine ⟨D, fun n ↦ ?_⟩
  have hmono := (P.grow_contained k hk law t).extremalNumber_le (n:=n)
  exact (Nat.cast_le.mpr hmono).trans (hxnew ▸ hD n)

/-- Choose the final graph only after the rooted iteration has finished. -/
theorem rationalWitness (α : ℚ) (hα : 1 ≤ α) (hα' : α < 2) :
    ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
      (fun n : ℕ ↦ (extremalNumber n G : ℝ)) =Θ[atTop] (fun n : ℕ ↦ (n:ℝ)^(α:ℝ)) := by
  rcases hα.eq_or_lt with rfl | hgt
  · exact witness_one
  obtain ⟨a,b,ha,hab,⟨P,hU,hE,_,hP⟩,hval⟩ :=
    corridor_count_induction RealizedCounts (by decide : 0 < 2) seed_counts corridor_counts α hgt.le hα'
  have hab' : a < b := hab.lt_of_ne fun h ↦ by
    rw [← h, div_self (by exact_mod_cast (Nat.ne_of_gt ha))] at hval
    linarith
  have hra : (α:ℝ) = 2-(a:ℝ)/b := by rw [hval]; push_cast; rfl
  obtain ⟨t₀,hlo⟩ := P.lower (hU ▸ ha) (by rwa [hU,hE])
  let t := max 1 t₀
  obtain ⟨_,C,hC⟩ := hP t (le_max_left ..)
  apply finWitnessOfBounds (P.graph t) (P.isBipartite t) (α:ℝ)
  · rw [hra]; exact graph_bound_isBigO _ hC
  · simpa only [hra,hU,hE] using hlo t (le_max_right ..)

end Erdos571
