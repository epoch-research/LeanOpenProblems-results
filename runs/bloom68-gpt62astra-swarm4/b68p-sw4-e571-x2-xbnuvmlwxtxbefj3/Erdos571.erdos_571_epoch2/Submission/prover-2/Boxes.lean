import FormalConjecturesUtil

/-! # Quantitative extraction of a complete bipartite box

Keep the rows of large degree, then double count their incident `r`-subsets of columns.
The row and column scales are independent; only the column scale has to be large.
-/

namespace Erdos571.Routing

open Finset

universe u v

private theorem sum_le_cutoff {U : Type*} (X : Finset U) (f : U → ℝ) {t M : ℝ}
    (ht : 0 ≤ t) (hM : ∀ x ∈ X, f x ≤ M) :
    ∑ x ∈ X, f x ≤ #X * t + #(X.filter fun x ↦ t ≤ f x) * M := by
  calc
    _ ≤ ∑ x ∈ X, (t + if t ≤ f x then M else 0) := by
      refine sum_le_sum fun x hx ↦ ?_
      split_ifs with h <;> linarith [hM x hx]
    _ = _ := by simp [sum_add_distrib, sum_ite, nsmul_eq_mul]

/-- Explicit box bound. If `r ≤ δ B` and the density in the two scales is at least `4 K δ`,
there are `r` distinct columns with at least `δ (δ/K)^r A` common rows. -/
theorem codegree_box {U : Type u} {V : Type v} (r : ℕ) {K δ A B : ℝ}
    (hK : 0 < K) (hδ : 0 < δ) (hA : 0 < A) (hB : 0 < B) (hr : r ≤ δ * B)
    (X : Finset U) (Y : Finset V) (H : U → V → Prop) [DecidableRel H]
    (hX : (#X : ℝ) ≤ K * A) (hY : (#Y : ℝ) ≤ K * B)
    (hE : 4 * K * δ * A * B ≤ ∑ x ∈ X, (#(Y.filter (H x)) : ℝ)) :
    ∃ S ⊆ Y, #S = r ∧ ∃ X' ⊆ X, δ * (δ / K)^r * A ≤ (#X' : ℝ) ∧
      ∀ x ∈ X', ∀ y ∈ S, H x y := by
  classical
  let N (x : U) := Y.filter (H x)
  let G := X.filter fun x ↦ 2 * δ * B ≤ (#(N x) : ℝ)
  have hG : δ * A < (#G : ℝ) := by
    by_contra! hn
    have hc := sum_le_cutoff X (fun x ↦ (#(N x) : ℝ)) (t := 2 * δ * B) (by positivity)
      (fun x _ ↦ (Nat.cast_le.mpr (card_filter_le Y (H x))).trans hY)
    have h := add_le_add (mul_le_mul_of_nonneg_right hX (by positivity : 0 ≤ 2 * δ * B))
      (mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ K * B))
    nlinarith only [hE.trans (hc.trans h), show 0 < K * δ * A * B by positivity]
  let P := Y.powersetCard r
  let R (x : U) (S : Finset V) := S ⊆ N x
  have hfan (x : U) (hx : x ∈ G) :
      (δ * B)^r / r.factorial ≤ (#(P.bipartiteAbove R x) : ℝ) := by
    have he : P.bipartiteAbove R x = (N x).powersetCard r := by
      ext S
      simp only [P, mem_bipartiteAbove, mem_powersetCard, R]
      exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨h.1.trans (filter_subset _ _), h.2⟩, h.1⟩⟩
    rw [he, card_powersetCard]
    have hdeg : 2 * δ * B ≤ (#(N x) : ℝ) := (mem_filter.mp hx).2
    have hrn : r ≤ #(N x) + 1 := by
      exact_mod_cast (show (r : ℝ) ≤ #(N x) + 1 by nlinarith [mul_pos hδ hB])
    have hb : δ * B ≤ ((#(N x) + 1 - r : ℕ) : ℝ) := by
      rw [Nat.cast_sub hrn, Nat.cast_add, Nat.cast_one]; nlinarith
    exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hb r)
      (Nat.cast_nonneg _)).trans (Nat.pow_le_choose r _)
  have hP : (#P : ℝ) ≤ (K * B)^r / r.factorial := by
    rw [show #P = (#Y).choose r from card_powersetCard r Y]
    exact (Nat.choose_le_pow_div r _).trans (by gcongr)
  suffices hex : ∃ S ∈ P, δ * (δ / K)^r * A ≤ (#(G.bipartiteBelow R S) : ℝ) by
    obtain ⟨S, hS, hc⟩ := hex
    obtain ⟨hSY, hcard⟩ := mem_powersetCard.mp hS
    refine ⟨S, hSY, hcard, G.bipartiteBelow R S, (filter_subset _ _).trans (filter_subset _ _), hc, ?_⟩
    exact fun x hx y hy ↦ (mem_filter.mp ((mem_filter.mp hx).2 hy)).2
  by_contra! hn
  have hd := card_nsmul_le_card_nsmul R hfan (fun S hS ↦ (hn S hS).le)
  simp only [nsmul_eq_mul] at hd
  have hlt : δ * A * ((δ * B)^r / r.factorial) < δ * A * ((δ * B)^r / r.factorial) := calc
    _ < #G * ((δ * B)^r / r.factorial) := mul_lt_mul_of_pos_right hG (by positivity)
    _ ≤ #P * (δ * (δ / K)^r * A) := hd
    _ ≤ ((K * B)^r / r.factorial) * (δ * (δ / K)^r * A) := by gcongr
    _ = _ := by simp only [mul_pow, div_pow]; field_simp
  exact (lt_irrefl _ hlt)

/-- Uniform codegree extraction at separate real scales. In fact `A` need only be positive. -/
theorem exists_codegree_box (r : ℕ) {K η : ℝ} (hK : 0 < K) (hη : 0 < η) :
    ∃ c > (0 : ℝ), ∃ D₀ > (0 : ℝ), ∀ {U : Type u} {V : Type v} {A B : ℝ},
      0 < A → D₀ ≤ B → ∀ (X : Finset U) (Y : Finset V) (H : U → V → Prop) [DecidableRel H],
      (#X : ℝ) ≤ K * A → (#Y : ℝ) ≤ K * B → η * A * B ≤ ∑ x ∈ X, (#(Y.filter (H x)) : ℝ) →
      ∃ S ⊆ Y, #S = r ∧ ∃ X' ⊆ X, c * A ≤ (#X' : ℝ) ∧ ∀ x ∈ X', ∀ y ∈ S, H x y := by
  let δ := η / (4 * K)
  have hδ : 0 < δ := by positivity
  refine ⟨δ * (δ / K)^r, by positivity, ((r : ℝ) + 1) / δ, by positivity, ?_⟩
  intro U V A B hA hscale X Y H _ hX hY hE
  have hB : 0 < B := lt_of_lt_of_le (by positivity) hscale
  have hr := (div_le_iff₀ hδ).mp hscale
  apply codegree_box r hK hδ hA hB (by linarith [mul_comm B δ]) X Y H hX hY
  simpa only [show 4 * K * δ = η by dsimp [δ]; field_simp] using hE

/-- Power scales `A = d^(j-1)`, `B = d`. Both constants are uniform even in `j ≥ 1`. -/
theorem exists_codegree_box_pow (r : ℕ) {K η : ℝ} (hK : 0 < K) (hη : 0 < η) :
    ∃ c > (0 : ℝ), ∃ D₀ > (0 : ℝ), ∀ {U : Type u} {V : Type v} {d : ℝ}, D₀ ≤ d →
      ∀ {j : ℕ}, 1 ≤ j → ∀ (X : Finset U) (Y : Finset V) (H : U → V → Prop) [DecidableRel H],
      (#X : ℝ) ≤ K * d^(j-1) → (#Y : ℝ) ≤ K * d → η * d^j ≤ ∑ x ∈ X, (#(Y.filter (H x)) : ℝ) →
      ∃ S ⊆ Y, #S = r ∧ ∃ X' ⊆ X, c * d^(j-1) ≤ (#X' : ℝ) ∧ ∀ x ∈ X', ∀ y ∈ S, H x y := by
  obtain ⟨c, hc, D₀, hD₀, h⟩ := exists_codegree_box.{u,v} r hK hη
  refine ⟨c, hc, D₀, hD₀, ?_⟩
  intro U V d hd j hj X Y H _ hX hY hE
  apply h (pow_pos (hD₀.trans_le hd) _) hd X Y H hX hY
  simpa only [mul_assoc, ← pow_succ, Nat.sub_add_cancel hj] using hE

end Erdos571.Routing
