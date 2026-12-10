import Submission.EGPacking
import Submission.EGRouteOneCut

/-!
# Routing a single pair through a spot

Grow a ball from all surviving neighbors of `y` in the available reservoir.
Until the ball hits a surviving neighbor of `x`, the cut estimate gives
uniform additive growth. Paths point back toward `y`, so reaching a new
layer only requires prepending a vertex not in the old ball.
-/

namespace EG
namespace RouteOne

open Finset

private noncomputable def ball (D : Edges) (U Y : Finset ℕ) : ℕ → Finset ℕ
  | 0 => Y
  | k+1 => let L := ball D U Y k; L ∪ frontier D L (U \ L)

private theorem ball_mono (D : Edges) (U Y : Finset ℕ) : Monotone (ball D U Y) :=
  monotone_nat_of_le_succ fun _ => subset_union_left

private theorem ball_sub {D : Edges} {U Y : Finset ℕ} (hY : Y ⊆ U) (k : ℕ) :
    ball D U Y k ⊆ U := by
  induction k with
  | zero => exact hY
  | succ k ih => exact union_subset ih fun _ hw => (mem_sdiff.mp (mem_frontier.mp hw).1).1

/-- Scale the layer sizes by `K` to avoid rounding down `n/K` at every
step. Missing the target for `K+1` steps would give `(K+1)*n ≤ K*n`. -/
private theorem ball_hits {D : Edges} {U X Y : Finset ℕ} {n K : ℕ}
    (hn : 0 < n) (hU : U.card ≤ n) (hY : Y ⊆ U)
    (grow : ∀ L : Finset ℕ, Y ⊆ L → L ⊆ U → Disjoint X L →
      n ≤ K*(frontier D L (U \ L)).card) :
    ∃ w ∈ X, w ∈ ball D U Y (K+1) := by
  apply not_disjoint_iff.mp
  intro hmiss
  have bound (k : ℕ) (hk : k ≤ K+1) : k*n ≤ K*(ball D U Y k).card := by
    induction k with
    | zero => simp
    | succ k ih =>
      let L := ball D U Y k
      have hk' : k ≤ K+1 := by omega
      have hYL : Y ⊆ L := ball_mono D U Y (Nat.zero_le k)
      have hg := grow L hYL (ball_sub hY k) (hmiss.mono_right (ball_mono D U Y hk'))
      have hd : Disjoint L (frontier D L (U \ L)) :=
        disjoint_of_subset_right (fun _ hw => (mem_frontier.mp hw).1) disjoint_sdiff
      change (k+1)*n ≤ K*(L ∪ frontier D L (U \ L)).card
      rw [card_union_of_disjoint hd, Nat.mul_add, Nat.succ_mul]
      exact Nat.add_le_add (ih hk') hg
  have h := (bound (K+1) le_rfl).trans (Nat.mul_le_mul_left K ((card_le_card (ball_sub hY _)).trans hU))
  rw [Nat.succ_mul] at h
  omega

private theorem chain_cons {D : Edges} {a b : ℕ} {t : List ℕ} (hab : s(a,b) ∈ D)
    (ht : ∀ e ∈ chainEdges (b :: t), e ∈ D) : ∀ e ∈ chainEdges (a :: b :: t), e ∈ D :=
  List.forall_mem_cons.mpr ⟨hab, ht⟩

/-- Every reached vertex starts a simple word in its ball, with a fresh
spoke to `y` already attached after the word. -/
private theorem ball_path (D : Edges) (U : Finset ℕ) (y k : ℕ) :
    ∀ w ∈ ball D U (neigh D y U) k, ∃ t : List ℕ,
      (w :: t).Nodup ∧ (∀ v ∈ w :: t, v ∈ ball D U (neigh D y U) k) ∧ t.length ≤ k ∧
      ∀ e ∈ chainEdges ((w :: t) ++ [y]), e ∈ D := by
  induction k with
  | zero =>
    intro w hw
    have he := (mem_neigh.mp hw).2
    refine ⟨[], by simp, by simpa using hw, by simp, ?_⟩
    simpa [chainEdges] using (Sym2.eq_swap ▸ he : s(w,y) ∈ D)
  | succ k ih =>
    intro w hw
    have lift := ball_mono D U (neigh D y U) (Nat.le_succ k)
    rcases mem_union.mp hw with hold | hnew
    · obtain ⟨t, hn, hin, hk, he⟩ := ih w hold
      exact ⟨t, hn, fun v hv => lift (hin v hv), hk.trans (Nat.le_succ k), he⟩
    · obtain ⟨hwout, a, ha, haw⟩ := mem_frontier.mp hnew
      obtain ⟨t, hn, hin, hk, he⟩ := ih a ha
      have hfresh : w ∉ a :: t := fun hm => (mem_sdiff.mp hwout).2 (hin w hm)
      exact ⟨a :: t, List.nodup_cons.mpr ⟨hfresh, hn⟩,
        List.forall_mem_cons.mpr ⟨hw, fun v hv => lift (hin v hv)⟩, by simpa using hk,
        chain_cons (t := t ++ [y]) (Sym2.eq_swap ▸ haw) he⟩

/-- Single-pair routing uses only expansion, terminal degrees and the size
bound on the reservoir. In particular it does not use the guard layer. -/
theorem router_of_expands {V P W : Finset ℕ} {E : Edges} {q : ℕ}
    (hq : 3 ≤ q) (hn : 0 < V.card) (hP : P.card ≤ V.card)
    (hex : Expands E P ((V.card : ℝ) / q)) (hnbr : ∀ x ∈ W, V.card ≤ q * (neigh E x P).card) :
    Router V E P W q := by
  intro x hx y hy _hxy F Z hF hZ hFx hFy
  let U := P \ Z
  let D := E \ F
  let X := neigh D x U
  let Y := neigh D y U
  let K := 4*q^2
  have hX : X ⊆ U := fun _ hw => (mem_neigh.mp hw).1
  have hY : Y ⊆ U := fun _ hw => (mem_neigh.mp hw).1
  have hxlarge : V.card ≤ 2*q*X.card := survivors_large (by omega) (hnbr x hx) hZ hFx
  have hylarge : V.card ≤ 2*q*Y.card := survivors_large (by omega) (hnbr y hy) hZ hFy
  have grow (L : Finset ℕ) (hYL : Y ⊆ L) (hLU : L ⊆ U) (hd : Disjoint X L) :
      V.card ≤ K*(frontier D L (U \ L)).card := by
    have hXL : X ⊆ U \ L := fun _ ha => mem_sdiff.mpr ⟨hX ha, disjoint_left.mp hd ha⟩
    exact frontier_growth hq hn hP hex hLU
      (hylarge.trans (Nat.mul_le_mul_left _ (card_le_card hYL)))
      (hxlarge.trans (Nat.mul_le_mul_left _ (card_le_card hXL))) hZ hF
  have hU : U.card ≤ V.card := (card_le_card sdiff_subset).trans hP
  obtain ⟨w, hwX, hw⟩ := ball_hits hn hU hY grow
  obtain ⟨t, hnd, hin, ht, he⟩ := ball_path D U y (K+1) w hw
  refine ⟨w :: t, List.cons_ne_nil w t, hnd, fun v hv => ball_sub hY _ (hin v hv), ?_,
    chain_cons (t := t ++ [y]) (mem_neigh.mp hwX).2 he⟩
  have hq2 : 0 < q^2 := Nat.pow_pos (by omega)
  dsimp only [K] at ht
  simp only [List.length_cons]
  omega

end RouteOne

set_option linter.unusedVariables false in
/-- The reservoir of a spot routes any single request avoiding the specified
forbidden vertices and spent edges. Validity is not needed for this local estimate. -/
theorem spot_router {V : Finset ℕ} {E : Edges} {A : ℕ} (h : Valid V E) (s : Spot V E A) :
    Router V E s.P s.W s.q := by
  have hq : 3 ≤ s.q := (by decide : 3 ≤ 10^6).trans s.qlarge
  exact RouteOne.router_of_expands hq ((Nat.pow_pos (by omega : 0 < s.q)).trans_le s.room)
    (Finset.card_le_card s.Psub) s.expand s.nbrs

end EG
