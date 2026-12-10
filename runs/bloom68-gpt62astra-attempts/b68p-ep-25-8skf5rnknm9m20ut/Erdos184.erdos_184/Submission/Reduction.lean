import Submission.BipInit
import Submission.BipSplit
import Submission.PathPack
import Submission.Rotation
import Submission.Clusters
import Submission.Reserve
import Submission.Route
import Submission.Incidence
import Submission.Potential

/-!
# Local reductions

Either some pieces can be charged to vertices which they isolate, or a single cycle
releases a unit of the bounded degree potential. The scale is determined by the order
of a Pósa neighborhood, not the order of the whole graph.
-/
namespace EG184
open Finset

theorem bipartiteBound : BipartiteBound := by
  classical
  obtain ⟨c, init⟩ := bipInit
  refine ⟨c, ?_⟩
  intro V A E h hcut
  obtain ⟨W, hn, hsub, hcost⟩ := init V A E h @hcut
  let F := (W.flatMap cyclicEdges).toFinset
  have hF : Cost F (W.map desc).sum := bipSplit A W hn (by intro x y hxy; exact hcut (hsub hxy))
  have hU := Cost.union (A := E \ F) (B := F) sdiff_disjoint (cost_edges _) hF
  rw [sdiff_union_of_subset hsub] at hU
  exact hU.mono hcost

/-- A paid collection of pieces whose deletion frees a nonempty set of vertices. -/
def VertexStep (c : ℕ) (V : Finset ℕ) (E : Edges) : Prop :=
  ∃ (A : Finset ℕ) (B : Edges), A.Nonempty ∧ A ⊆ V ∧ B ⊆ E ∧ Cost B (c*A.card) ∧
    On (V \ A) (E \ B)

/-- A single cycle whose deletion releases at least a unit of potential. -/
def CycleStep (V : Finset ℕ) (E : Edges) : Prop :=
  ∃ B ⊆ E, B.Nonempty ∧ Cost B 1 ∧ 1 + mass V (E \ B) ≤ mass V E

private lemma peelStep {V A : Finset ℕ} {E : Edges} {c : ℕ} (h : On V E)
    (hne : A.Nonempty) (ha : A ⊆ V) (hd : ∀ x ∈ A, (nbr V E x).card ≤ c) : VertexStep c V E := by
  obtain ⟨B, hB, hc, hcov⟩ := peel h ha hd
  exact ⟨A, B, hne, ha, hB, hc, covered_on h @hcov⟩

/-- The local dichotomy for a graph on a nonempty set of vertices. -/
theorem exists_reduction : ∃ c : ℕ, ∀ V E, On V E → V.Nonempty → VertexStep c V E ∨ CycleStep V E := by
  classical
  obtain ⟨T₁, cluster⟩ := clusterGoal
  obtain ⟨T₂, reserve⟩ := reserveGoal
  obtain ⟨T₃, c, route⟩ := routeGoal bipartiteBound pathBound
  let K := max (2^100) (max T₁ (max T₂ T₃))
  let d := K^100 + 256*c + 2
  refine ⟨d, ?_⟩
  intro V E h hV
  by_cases hdeg : ∀ x ∈ V, 3 ≤ (nbr V E x).card
  · obtain ⟨p,S,T,hn,hl,he,hsne,hsp,hst,htv,hsize,hN⟩ := rotationGoal V E h hV hdeg
    have hsv := hst.trans htv
    let t := Nat.nthRoot 100 T.card
    by_cases hbig : K ≤ t
    · have hK : 2^100 ≤ t := (le_max_left _ _).trans hbig
      have ht6 : 6 ≤ t := le_trans (by decide : 6 ≤ 2^100) hK
      have hKt : max T₁ (max T₂ T₃) ≤ t := (le_max_right _ _).trans hbig
      have h₁ : T₁ ≤ t := (le_max_left _ _).trans hKt
      have h₂ : T₂ ≤ t := ((le_max_left _ _).trans (le_max_right _ _)).trans hKt
      have h₃ : T₃ ≤ t := ((le_max_right _ _).trans (le_max_right _ _)).trans hKt
      have hlo : t^100 ≤ T.card := Nat.pow_nthRoot_le_iff.mpr (.inl (by decide))
      have hhi : T.card ≤ t^101 := calc
        T.card ≤ (t+1)^100 := (Nat.lt_pow_nthRoot_add_one (by decide : 100 ≠ 0) _).le
        _ ≤ (2*t)^100 := Nat.pow_le_pow_left (by omega) _
        _ = 2^100 * t^100 := Nat.mul_pow _ _ _
        _ ≤ t*t^100 := Nat.mul_le_mul_right _ hK
        _ = t^101 := by rw [pow_succ t 100, mul_comm]
      let H := S.filter (fun x => t^98 ≤ (nbr V E x).card)
      have hHS : H ⊆ S := filter_subset _ _
      by_cases hden : T.card ≤ 6*H.card
      · left
        have hHT := hHS.trans hst
        have hloc := on_ind (V := T) h
        obtain ⟨J⟩ := cluster T H (ind T E) t h₁ hlo hhi hloc hHT hden (by
          intro x hx
          rw [local_nbr h (hHT hx) (hN x (hHS hx))]
          exact (mem_filter.mp hx).2)
        have hXT := J.Xsub.trans hHT
        obtain ⟨R⟩ := reserve T J.X J.I J.g (ind T E) t h₂ hlo hhi hloc hXT J.mass J.few J.label
        obtain ⟨B, hB, hcost, hcover⟩ := route T H (ind T E) t h₃ hHT hloc J R
        have hAS := R.Asub.trans (J.Xsub.trans hHS)
        have hbudget := Nat.mul_le_mul_left c R.mass
        have hcoef : c*256 ≤ d := by dsimp [d]; omega
        rw [← Nat.mul_assoc] at hbudget
        have hmass := R.mass
        have hpos := card_pos.mpr (hsne.mono hst)
        refine ⟨R.A, B, card_pos.mp (by omega), hAS.trans hsv, hB.trans (filter_subset _ _),
          hcost.mono (hbudget.trans (Nat.mul_le_mul_right _ hcoef)), covered_on h ?_⟩
        intro a b ha hab
        exact hcover ha <| mem_ind.mpr ⟨hab,hst (hAS ha),hN a (hAS ha) (mem_nbr.mpr ⟨(h hab).2.1,hab⟩)⟩
      · right
        let L := S \ H
        have hL : L ⊆ V := sdiff_subset.trans hsv
        have hsum : L.card + H.card = S.card := card_sdiff_add_card_eq_card hHS
        have hlow : t^99 ≤ L.card := by
          have hpow : 6*t^99 ≤ t^100 := by
            rw [show t^100 = t*t^99 by rw [pow_succ t 99, mul_comm]]
            exact Nat.mul_le_mul_right _ ht6
          omega
        have hgain := mass_step (t := t) (by omega) (F := E \ ce p) sdiff_subset hL hlow (by
          intro x hx
          obtain ⟨hs, hnot⟩ := mem_sdiff.mp hx
          exact ⟨cycle_decreases h hn hl he (List.mem_toFinset.mp (hsp hs)),
            le_of_lt (lt_of_not_ge fun hh => hnot (mem_filter.mpr ⟨hs,hh⟩))⟩)
        exact ⟨ce p, he, cycle_nonempty hl, Cost.cycle p hn hl, hgain⟩
    · left
      have hsmall : T.card < K^100 := (Nat.nthRoot_lt_iff (by decide : 100 ≠ 0)).mp (lt_of_not_ge hbig)
      exact peelStep h hsne hsv fun x hx => (card_le_card (hN x hx)).trans (by dsimp [d]; omega)
  · push Not at hdeg
    obtain ⟨x,hx,hxdeg⟩ := hdeg
    exact Or.inl <| peelStep (A := {x}) h (singleton_nonempty _) (singleton_subset_iff.mpr hx)
      (by simpa [d] using show (nbr V E x).card ≤ d by dsimp [d]; omega)

end EG184
