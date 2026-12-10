import Submission.LightCount
import Submission.ColorRibbons
import Submission.SelectRibbons
import Submission.RouteRibbons

/-! # Light paths provide a large, routable bipartite trace -/
namespace E571
open Finset

/-- Denominator for the allowed number of discarded simple `(k+2)`-paths. -/
def lossDen (k K : ℕ) := 2 * 2^(k+2) * K^(k+2)

/-- Explicit constant in the light-path trace estimate. -/
def traceCost (k F : ℕ) := 2 * 2^(k+2) * (k+3)^(k+3) * ((k+2)*(F+1)^2)

private lemma fibBound_mono {V : Type*} {k F : ℕ} {T C : Finset (PFrame V (k+2))}
    (h : T ⊆ C) (hF : FibBound k F C) : FibBound k F T := by
  classical
  intro a l hl hk ha x y
  apply (card_le_card _).trans (hF a l hl hk ha x y)
  exact filter_subset_filter _ (image_subset_image h)

open Classical in
/-- Extract a simple trace from a set of clean paths when at most a `1/lossDen` fraction
of all potential paths (bounded using maximum degree) was discarded. -/
theorem light_extract {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k δ K F : ℕ) (hk : 0 < k) (hK : 0 < K) (hδ : 2*(k+3) ≤ δ)
    (hd : ∀v, δ ≤ G.degree v ∧ G.degree v ≤ K*δ) (C : Finset (PFrame V (k+2)))
    (hC : ∀p∈C, IsSP G p)
    (loss : (((univ : Finset (PFrame V (k+2))).filter (IsSP G)) \ C).card * lossDen k K ≤
       Fintype.card V * (K*δ)^(k+2)) (hF : FibBound k F C) :
    ∃ (S T : Finset V) (B : ↥S → ↥T → Prop), S.card ≤ K*δ ∧ T.card ≤ K*δ ∧ Nonempty (Routed G k B) ∧
      δ^(k+2) ≤ traceCost k F * Fintype.card V * Fintype.card {z : ↥S × ↥T // B z.1 z.2} := by
  classical
  let n := Fintype.card V
  let r := k+2
  let P := (univ : Finset (PFrame V (k+2))).filter (IsSP G)
  have sp := SPlower G (k+2) δ hδ (fun v => (hd v).1)
  change n * δ^r ≤ 2^r * P.card at sp
  have hpart : P.card ≤ (P \ C).card + C.card := card_le_card_sdiff_add_card
  change (P \ C).card * (2 * 2^r * K^r) ≤ n * (K*δ)^r at loss
  have hl : 2 * 2^r * (P \ C).card ≤ n * δ^r := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos hK r)
    calc 2*2^r*(P \ C).card*K^r = (P \ C).card*(2*2^r*K^r) := by ac_rfl
      _ ≤ _ := loss
      _ = _ := by rw [mul_pow]; ac_rfl
  have hcc : n * δ^r ≤ (2 * 2^r) * C.card := by
    have ht := sp.trans (Nat.mul_le_mul_left _ hpart)
    rw [mul_add] at ht
    linarith only [ht, hl]
  have hcn : C.Nonempty := by
    have hn : 0 < n := Fintype.card_pos
    have hd' : 0 < δ := by omega
    have hp : 0 < n * δ^r := mul_pos hn (pow_pos hd' _)
    apply card_pos.mp
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he, mul_zero] at hcc
    omega
  obtain ⟨c,x,y,T,hTC,hpaths,hcolor⟩ := color_and_fix (k+2) C hcn (fun p hp => (hC p hp).1)
  obtain ⟨Q,hQT,hsep,hgreedy⟩ := select_ribbons k F hk T (fibBound_mono hTC hF) c x y hpaths
  have hq : Q.Nonempty := by
    apply card_pos.mp; by_contra! he
    rw [Nat.eq_zero_of_le_zero he, mul_zero] at hgreedy
    rw [Nat.eq_zero_of_le_zero hgreedy, mul_zero] at hcolor
    exact (not_le_of_gt (card_pos.mpr hcn)) hcolor
  obtain ⟨S,U,B,hs,hu,hr,hB⟩ := route_ribbons G k (K*δ) hk (fun v => (hd v).2) Q hq c x y
    (fun p hp => ⟨hC p (hTC (hQT hp)), hpaths p (hQT hp)⟩) hsep
  refine ⟨S,U,B,hs,hu,hr,?_⟩
  let e := Fintype.card {z : ↥S × ↥U // B z.1 z.2}
  change Q.card ≤ e at hB
  have hlift : n * δ^r ≤ n * (traceCost k F * n * e) := by
    calc n * δ^r ≤ _ := hcc
      _ ≤ (2*2^r) * ((k+3)^(k+3) * n^2 * T.card) := Nat.mul_le_mul_left _ hcolor
      _ ≤ (2*2^r) * ((k+3)^(k+3) * n^2 * (((k+2)*(F+1)^2) * e)) := by gcongr; exact hgreedy.trans (Nat.mul_le_mul_left _ hB)
      _ = _ := by unfold traceCost; simp only [r,pow_two]; ac_rfl
  exact Nat.le_of_mul_le_mul_left hlift Fintype.card_pos
end E571
