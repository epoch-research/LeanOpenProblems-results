import Submission.Upper.NegligibilityCounting
import Submission.Upper.LengthCompletion

/-! A uniform heavy-path estimate at one length. The completion constants
use only an upper bound on the previous threshold, never the new threshold. -/
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace Erdos571.Upper
open Finset Function SimpleGraph

/-- The new bundle size and degree cutoff precede the entire threshold
function. In particular they do not depend on `C j` or its collision sum. -/
theorem heavy_length_bound (K T M j ell m : ℕ)
    (hK : 1 ≤ K) (hT : 1 ≤ T) (hM : 1 ≤ M)
    (hj : 2 ≤ j) (hje : j ≤ ell) (hm : 1 ≤ m) :
    ∃ Q d₀ : ℕ, ∀ (C : ℕ → ℕ), C (j - 1) ≤ M →
      ((j - 1) * FPath.collisionConstant C j) * (Q - 1) ≤ C j →
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (d : ℕ),
        d₀ ≤ d → (∀ v, G.degree v ≤ K * d) → (universalGraph ell m).Free G →
        T * heavyCount G C j ≤ n * d ^ j := by
  classical
  let A := 2 * K * T * M
  let B := 2 * T * M * K ^ (j - 1)
  have hA : 1 ≤ A := by
    have : 0 < A := by dsimp [A]; positivity
    omega
  obtain ⟨Q, d₁, X₀, complete⟩ := uniform_length_completion K A j ell m hK hA hj hje hm
  refine ⟨Q, max d₁ (B * X₀), ?_⟩
  intro C hprev hthreshold n G _ d hd hdeg hfree
  by_contra hn
  have hlarge : n * d ^ j < T * heavyCount G C j := Nat.lt_of_not_ge hn
  let H : Finset (FPath G j) := univ.filter (FPath.Heavy C j)
  have hH : H.Nonempty := by
    apply card_pos.mp
    change 0 < heavyCount G C j
    by_contra hh
    have : heavyCount G C j = 0 := by omega
    simp [this] at hlarge
  let second : FPath G j → Fin n := fun p => p.vertex ⟨1, by omega⟩
  obtain ⟨p₀, _, hfiber⟩ := exists_large_fiber H second hH
  let v := second p₀
  let s := H.filter (fun p => second p = v)
  have hfiber' : H.card ≤ n * s.card := by simpa only [Fintype.card_fin] using hfiber
  have hmass : d ^ j < T * s.card := by
    by_contra hh
    have hh' : T * s.card ≤ d ^ j := Nat.le_of_not_gt hh
    have hcontra : T * H.card ≤ n * d ^ j := calc
      _ ≤ T * (n * s.card) := Nat.mul_le_mul_left T hfiber'
      _ = n * (T * s.card) := by ring
      _ ≤ n * d ^ j := Nat.mul_le_mul_left n hh'
    exact (not_le_of_gt hlarge) hcontra
  have hs (p : FPath G j) (hp : p ∈ s) : FPath.Heavy C j p ∧ second p = v := by
    obtain ⟨hpH, hpv⟩ := mem_filter.mp hp
    exact ⟨(mem_filter.mp hpH).2, hpv⟩
  let X := G.neighborFinset v
  let Y := walkTerminals G (j - 1) v
  let R : Fin n → Fin n → Prop := fun x y => ∃ p ∈ s, p.val.start = x ∧ p.val.finish = y
  have hX (p : FPath G j) (hp : p ∈ s) : p.val.start ∈ X := by
    apply (G.mem_neighborFinset v _).mpr
    have hstep := p.val.property (⟨0, by omega⟩ : Fin j)
    change G.Adj p.val.start (second p) at hstep
    rw [(hs p hp).2] at hstep
    exact hstep.symm
  have hY (p : FPath G j) (hp : p ∈ s) : p.val.finish ∈ Y := by
    refine mem_image.mpr ⟨⟨p.val.segment 1 (j - 1) (by omega), (hs p hp).2⟩, mem_univ _, ?_⟩
    simp [FWalk.segment, FWalk.finish, Fin.last, show 1 + (j - 1) = j by omega]
  have hYcard : Y.card ≤ (K * d) ^ (j - 1) := card_walkTerminals_le G _ v _ hdeg
  have hXcard : X.card ≤ K * d := by simpa only [X, SimpleGraph.card_neighborFinset_eq_degree] using hdeg v
  have hcount : s.card ≤ M * (∑ x ∈ X, (Y.filter (R x)).card) := by
    let pairs := (X ×ˢ Y).filter (fun xy => R xy.1 xy.2)
    have hbound : s.card ≤ M * pairs.card :=
      card_le_mul_card_image_of_maps_to
        (f := fun p : FPath G j => (p.val.start, p.val.finish))
        (s := s) (t := pairs)
        (fun p hp => mem_filter.mpr ⟨mem_product.mpr ⟨hX p hp, hY p hp⟩,
          ⟨p, hp, rfl, rfl⟩⟩) M (by
          intro xy _
          apply le_trans (FPath.fixed_second_bound C j hj xy.1 v xy.2 _ ?_) hprev
          intro p hp
          obtain ⟨hps, hends⟩ := mem_filter.mp hp
          exact ⟨(hs p hps).1.1, congrArg Prod.fst hends, (hs p hps).2,
            congrArg Prod.snd hends⟩)
    dsimp only [pairs] at hbound
    rw [Erdos571.Upper.card_relation X Y R] at hbound
    exact hbound
  have hmass' : d ^ j < T * M * (∑ x ∈ X, (Y.filter (R x)).card) := by
    exact hmass.trans_le (by simpa only [mul_assoc] using Nat.mul_le_mul_left T hcount)
  let U := X.filter (fun x => d ^ (j - 1) ≤ A * (Y.filter (R x)).card)
  have hU : d < B * U.card := rich_rows_large X Y R K T M d j hK hT hM
    (by omega) hXcard hYcard hmass'
  have hUlarge : X₀ ≤ U.card := by
    have hBd : B * X₀ ≤ d := (le_max_right _ _).trans hd
    have hh : B * X₀ < B * U.card := hBd.trans_lt hU
    exact (Nat.lt_of_mul_lt_mul_left hh).le
  apply hfree
  apply complete G d v U Y R ((le_max_left _ _).trans hd) hdeg
    (fun x hx => (G.mem_neighborFinset v x).mp (mem_filter.mp hx).1) hUlarge hYcard
    (fun x hx => (mem_filter.mp hx).2)
  intro x _ y _ hxy
  obtain ⟨p, hp, hpx, hpy⟩ := hxy
  obtain ⟨t, hts, hdisj, htcard⟩ := (hs p hp).1.disjoint_bundle hj Q hthreshold
  refine ⟨t, htcard, ?_, hdisj⟩
  intro q hq
  have hq' := (FPath.mem_admissiblePaths _ _ _ _ _).mp (hts hq)
  exact ⟨hq'.2.1.trans hpx, hq'.2.2.trans hpy⟩

end Erdos571.Upper
