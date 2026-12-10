import Submission.EdgeBrick31
import Submission.RollGrid9

/-!
# Edge multiplicity for every realized rolling grid

The local nonvanishing conditions hold on each factor's label capacity. The slow clock
ensures that every label used there belongs to this capacity; in particular the degree
bound is valid for arbitrarily separated endpoint epochs. The exponent is at most the
width of either endpoint, not the width of the union of the two windows.
-/
namespace Erdos66.Roll
open Finset

/-- The five pointwise consequences of layout and local prime realization needed to
control the weights of all finite selection graphs. -/
structure BrickSafe2 (G : Grid9) (M : Model) : Prop where
  k_eq : M.k = G.k
  left_eq : M.left = G.left
  b_eq : M.b = G.buffer
  slope : ∀ c, ∀ i < G.capacity c, (M.slope c i : ZMod (M.p c)) ≠ 0
  sum : ∀ c, ∀ i < G.capacity c, ∀ j < G.capacity c,
    (M.slope c i : ZMod (M.p c)) + M.slope c j ≠ 0

namespace BrickSafe2
variable {G : Grid9} {M : Model} (w : BrickSafe2 G M)

include w

lemma k_dvd (t : ℕ) : M.k t ∣ M.L t := by
  rw [w.k_eq]
  exact G.k_dvd_L_of_close M (by rw [w.b_eq]; exact G.buffer_even) w.left_eq (by omega)

lemma k_le_cap {t c : ℕ} (hc : c ∈ M.wall t) : M.k t ≤ G.capacity c := by
  rw [w.k_eq]
  rw [Model.wall,w.left_eq] at hc
  exact G.local_k_wall (Nat.le_succ t) hc

lemma validSlope (t s : ℕ) : Brick31.ValidSlope M t s := fun c hc i hi j hj =>
  ⟨w.slope c i (hi.trans_le (w.k_le_cap (mem_inter.mp hc).1)),
   w.slope c j (hj.trans_le (w.k_le_cap (mem_inter.mp hc).2))⟩

lemma validSlopeSum (t s : ℕ) : Brick31.ValidSlopeSum M t s := fun c hc i hi j hj =>
  w.sum c i (hi.trans_le (w.k_le_cap (mem_inter.mp hc).1)) j (hj.trans_le (w.k_le_cap (mem_inter.mp hc).2))

lemma buffer (c : ℕ) : 2 ≤ M.b c := by rw [w.b_eq]; exact G.two_le_buffer c

lemma wall_card (t : ℕ) : (M.wall t).card ≤ G.width t := by
  rw [Model.wall,w.left_eq,Nat.card_Ico,Grid9.left]; omega

omit w in
private lemma edges_mono {t s : ℕ} {i j : Key} {E F : Finset (ℕ×ℕ)} (h : E ⊆ F) :
    M.edges t s E i j ≤ M.edges t s F i j := by
  classical
  exact card_le_card (filter_subset_filter _ h)

/-- Uniform weight bound for arbitrary subsets of an epoch-pair graph in the target
stage. One endpoint below stage `v` suffices, in either orientation. -/
lemma any {n v r s : ℕ} {keep : ℕ → ℕ → Prop} {E : Finset (ℕ×ℕ)}
    (hv : r ≤ v ∨ s ≤ v) (hE : E ⊆ M.pairs n r s keep) (i j : Key) :
    M.edges r s E i j ≤ 2^(G.width v) := by
  refine (edges_mono hE).trans <| (M.edges_le_two_pow n r s keep i j (w.k_dvd r) (w.k_dvd s)
    (fun c _ => w.buffer c) (w.validSlope r s) (w.validSlopeSum r s)).trans ?_
  apply Nat.pow_le_pow_right (by decide)
  rcases hv with h | h
  · exact (card_le_card inter_subset_left).trans ((w.wall_card r).trans (G.width_mono h))
  · exact (card_le_card inter_subset_right).trans ((w.wall_card s).trans (G.width_mono h))

/-- If only the pairs kept in `E` avoid hue collisions, their graph still has unit
edge weights. Its parent graph is not required to avoid collisions. -/
lemma good {n r s : ℕ} {keep : ℕ → ℕ → Prop} {E : Finset (ℕ×ℕ)}
    (hE : E ⊆ M.pairs n r s keep) (hgood : ∀ e ∈ E, ¬M.bad n r s e.1 e.2) (i j : Key) :
    M.edges r s E i j ≤ 1 := by
  classical
  let f := fun a b => ¬M.bad n r s a b
  have hE' : E ⊆ M.pairs n r s f := by
    intro e he
    have h := hE he
    simp only [Model.pairs,mem_filter] at h ⊢
    obtain ⟨h1,h2,h3,h4,h5,h6,h7,_⟩ := h
    exact ⟨h1,h2,h3,h4,h5,h6,h7,hgood e he⟩
  refine (edges_mono hE').trans (M.edges_le_one_of_good n r s f i j (w.k_dvd r) (w.k_dvd s)
    (fun c _ => w.buffer c) (w.validSlope r s) ?_)
  intro e he
  simp only [Model.pairs,mem_filter] at he
  exact he.2.2.2.2.2.2.2

end BrickSafe2
end Erdos66.Roll
