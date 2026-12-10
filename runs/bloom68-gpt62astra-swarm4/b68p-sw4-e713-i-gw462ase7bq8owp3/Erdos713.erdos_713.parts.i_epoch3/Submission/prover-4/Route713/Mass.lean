import Submission.Route713.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# From repeated wedges to large clean rows

Charge a discarded wedge either to its low-degree port or to an endpoint in the
center's reference set. Double counting gives the loss at each kind of endpoint.
The remaining mass cannot be supported on too few hubs, since a hub starts at
most `Δ²` two-step walks when all degrees are at most `Δ`.
-/

namespace Route713

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem sum_le_card_mul {α : Type*} (S : Finset α) {f : α → ℕ} {b : ℕ}
    (hf : ∀ x ∈ S, f x ≤ b) : ∑ x ∈ S, f x ≤ S.card * b := by
  simpa only [nsmul_eq_mul, Nat.cast_id] using S.sum_le_card_nsmul f b hf

/-- Reverse the order of a weighted count of memberships `w ∈ T x`. -/
private theorem sum_sum_members (S : Finset V) (T : V → Finset V) (f : V → ℕ) :
    ∑ w : V, ∑ x ∈ S.filter (fun x => w ∈ T x), f x = ∑ x ∈ S, (T x).card * f x := by
  simpa only [bipartiteAbove, bipartiteBelow, filter_univ_mem, sum_const, nsmul_eq_mul,
    Nat.cast_id] using sum_sum_bipartiteAbove_eq_sum_sum_bipartiteBelow (s := univ) (t := S)
      (fun w x => w ∈ T x) (fun _ x => f x)

private theorem sum_sum_inter_neighbors (S : Finset V) (f : V → ℕ) :
    ∑ w : V, ∑ x ∈ S ∩ G.neighborFinset w, f x = ∑ x ∈ S, G.degree x * f x := by
  simpa only [← filter_mem_eq_inter, mem_neighborFinset, G.adj_comm, card_neighborFinset_eq_degree]
    using sum_sum_members S (fun v => G.neighborFinset v) f

private theorem sum_card_inter_neighbors (S : Finset V) :
    ∑ w : V, (S ∩ G.neighborFinset w).card = ∑ x ∈ S, G.degree x := by
  simpa using sum_sum_inter_neighbors G S (fun _ => 1)

/-- Bound all ordered two-step walks from a fixed endpoint. -/
private theorem sum_codegree_le {Δ : ℕ} (hΔ : ∀ v, G.degree v ≤ Δ) (h : V) :
    ∑ w : V, Rect.codegree G h w ≤ G.degree h * Δ := calc
  _ = ∑ x ∈ G.neighborFinset h, G.degree x := sum_card_inter_neighbors G _
  _ ≤ _ := sum_le_card_mul (G.neighborFinset h) (fun x _ => hΔ x)

/-- Each clean row is bounded by the number of two-step walks from its hub. -/
theorem rowMass_le_sq {Δ : ℕ} (hΔ : ∀ v, G.degree v ≤ Δ) (M : ℕ) (U : Finset V)
    (ref : V → Finset V) (h : V) : rowMass G M U ref h ≤ Δ ^ 2 := calc
  _ ≤ ∑ w ∈ ports G M h, Rect.codegree G h w := by
    apply sum_le_sum
    intro w _
    exact card_le_card ((filter_subset ..).trans inter_subset_right)
  _ ≤ ∑ w : V, Rect.codegree G h w := sum_le_sum_of_subset (subset_univ _)
  _ ≤ G.degree h * Δ := sum_codegree_le G hΔ h
  _ ≤ Δ ^ 2 := (Nat.mul_le_mul_right _ (hΔ h)).trans_eq (sq Δ).symm

/-- Count low-port wedges by fixing `w` first: fewer than `k` centers, and at most
`Δ` hub labels at each center. -/
private theorem low_port_loss {Δ : ℕ} (hΔ : ∀ v, G.degree v ≤ Δ) (k : ℕ) :
    (∑ h : V, ∑ w : V, if G.degree w < k then Rect.codegree G w h else 0) ≤
      Fintype.card V * k * Δ := by
  rw [sum_comm, Nat.mul_assoc]
  apply sum_le_card_mul
  intro w _
  by_cases hw : G.degree w < k
  · simpa only [if_pos hw] using (sum_codegree_le G hΔ w).trans (Nat.mul_le_mul_right Δ hw.le)
  · simp [hw]

/-- Charge a referenced first endpoint to `(x,h)`; the other endpoint is any
neighbor of `x`. The same bound applies with the endpoints exchanged. -/
private theorem ref_endpoint_loss {M Δ : ℕ} (hΔ : ∀ v, G.degree v ≤ Δ) {U : Finset V}
    {ref : V → Finset V} (href : ∀ x ∈ U, (ref x).card ≤ M) :
    (∑ h : V, ∑ w : V, ((U.filter fun x => h ∈ ref x) ∩ G.neighborFinset w).card) ≤
      U.card * M * Δ := calc
  _ = ∑ x ∈ U, (ref x).card * G.degree x := by
    simp_rw [sum_card_inter_neighbors, sum_sum_members]
  _ ≤ U.card * (M * Δ) := sum_le_card_mul U (fun x hx => Nat.mul_le_mul (href x hx) (hΔ x))
  _ = _ := (Nat.mul_assoc ..).symm

/-- Cleaning ordered repeated wedges costs at most one low-port loss and two
reference-endpoint losses. No load or support assumptions on `ref` are needed. -/
theorem repeated_le_sum_rowMass_add {M Δ : ℕ} (hΔ : ∀ v, G.degree v ≤ Δ) {U : Finset V}
    {ref : V → Finset V} (href : ∀ x ∈ U, (ref x).card ≤ M) :
    repeated G U ≤ (∑ h : V, rowMass G M U ref h) + Fintype.card V * M ^ 502 * Δ +
      2 * (U.card * M * Δ) := by
  let B (h w : V) := (U.filter fun x => h ∈ ref x) ∩ G.neighborFinset w
  let low (h w : V) := if G.degree w < M ^ 502 then Rect.codegree G w h else 0
  have cover (h w : V) : (U ∩ (G.neighborFinset h ∩ G.neighborFinset w)).card ≤
      (commonClean G U ref h w).card + (B h w).card + (B w h).card := calc
    _ ≤ ((commonClean G U ref h w ∪ B h w) ∪ B w h).card := by
      apply card_le_card
      intro x
      simp only [B, mem_inter, mem_neighborFinset, mem_union, mem_commonClean, mem_filter]
      tauto
    _ ≤ _ := (card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _)
  have pair (h w : V) :
      (if h ≠ w ∧ 2 ≤ Rect.codegree G h w then (U ∩ (G.neighborFinset h ∩ G.neighborFinset w)).card
        else 0) ≤ (if h ≠ w ∧ 2 ≤ Rect.codegree G h w ∧ M ^ 502 ≤ G.degree w then
          (commonClean G U ref h w).card else 0) + low h w + (B h w).card + (B w h).card := by
    by_cases he : h ≠ w ∧ 2 ≤ Rect.codegree G h w
    · rw [if_pos he]
      by_cases hw : M ^ 502 ≤ G.degree w
      · simpa only [if_pos (And.intro he.1 (And.intro he.2 hw)), low,
          if_neg (not_lt_of_ge hw), add_zero] using cover h w
      · have hraw : (U ∩ (G.neighborFinset h ∩ G.neighborFinset w)).card ≤ Rect.codegree G w h :=
          (card_le_card inter_subset_right).trans_eq (Rect.codegree_comm G h w)
        simp only [low, if_pos (Nat.lt_of_not_le hw)]
        omega
    · simp only [if_neg he, Nat.zero_le]
  have hsum : repeated G U ≤ (∑ h : V, rowMass G M U ref h) + (∑ h : V, ∑ w : V, low h w) +
      (∑ h : V, ∑ w : V, (B h w).card) + ∑ h : V, ∑ w : V, (B w h).card := by
    simpa only [repeated, rowMass, ports, sum_filter, sum_add_distrib] using
      (sum_le_sum (s := univ) fun h _ => sum_le_sum (s := univ) fun w _ => pair h w)
  have hl : (∑ h : V, ∑ w : V, low h w) ≤ Fintype.card V * M ^ 502 * Δ := low_port_loss G hΔ _
  have hb : (∑ h : V, ∑ w : V, (B h w).card) ≤ U.card * M * Δ := ref_endpoint_loss G hΔ href
  have swap : (∑ h : V, ∑ w : V, (B w h).card) = ∑ h : V, ∑ w : V, (B h w).card := sum_comm
  omega

/-- After both deletions, at least `M^2044` units of clean row mass remain. -/
theorem le_sum_rowMass_of_repeated {M : ℕ} (hM : 16 ≤ M) (hn : Fintype.card V ≤ M ^ 1024)
    (hΔ : ∀ v, G.degree v ≤ M ^ 513) {U : Finset V} {ref : V → Finset V}
    (href : ∀ x ∈ U, (ref x).card ≤ M) (hr : M ^ 2045 ≤ repeated G U) :
    M ^ 2044 ≤ ∑ h : V, rowMass G M U ref h := by
  have h := repeated_le_sum_rowMass_add G hΔ href
  have hlow : Fintype.card V * M ^ 502 * M ^ 513 ≤ M ^ 2039 := calc
    _ ≤ M ^ 1024 * M ^ 502 * M ^ 513 := by gcongr
    _ = _ := by rw [← pow_add, ← pow_add]
  have hsize := U.card_le_univ.trans hn
  have hbad : U.card * M * M ^ 513 ≤ M ^ 1538 := calc
    _ ≤ M ^ 1024 * M * M ^ 513 := by gcongr
    _ = _ := by rw [← pow_succ, ← pow_add]
  have hpos : 0 < M := by omega
  have h1 : M ^ 2039 ≤ M ^ 2044 := pow_le_pow_right' (a := M) hpos (by decide)
  have h2 : M ^ 1538 ≤ M ^ 2044 := pow_le_pow_right' (a := M) hpos (by decide)
  have hroom : 4 * M ^ 2044 ≤ M ^ 2045 := calc
    _ ≤ M * M ^ 2044 := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by rw [← pow_succ']
  omega

/-- Many distinct hub labels have a large clean row. -/
theorem many_large_rows_of_repeated {M : ℕ} (hM : 16 ≤ M) (hn : Fintype.card V ≤ M ^ 1024)
    (hΔ : ∀ v, G.degree v ≤ M ^ 513) {U : Finset V} {ref : V → Finset V}
    (href : ∀ x ∈ U, (ref x).card ≤ M) (hr : M ^ 2045 ≤ repeated G U) :
    M ^ 1016 ≤ (univ.filter fun h => M ^ 1018 ≤ rowMass G M U ref h).card := by
  let f := rowMass G M U ref
  let H := univ.filter fun h => M ^ 1018 ≤ f h
  let L := univ.filter fun h => ¬ M ^ 1018 ≤ f h
  have htotal : M ^ 2044 ≤ ∑ h : V, f h := le_sum_rowMass_of_repeated G hM hn hΔ href hr
  have hcap (h : V) : f h ≤ M ^ 1026 := calc
    _ ≤ (M ^ 513) ^ 2 := rowMass_le_sq G hΔ M U ref h
    _ = _ := by rw [← pow_mul]
  have high : ∑ h ∈ H, f h ≤ H.card * M ^ 1026 := sum_le_card_mul H (fun h _ => hcap h)
  have small : ∑ h ∈ L, f h ≤ M ^ 2042 := calc
    _ ≤ L.card * M ^ 1018 := sum_le_card_mul L (fun h hh => (Nat.lt_of_not_le (mem_filter.mp hh).2).le)
    _ ≤ M ^ 1024 * M ^ 1018 := Nat.mul_le_mul_right _ (L.card_le_univ.trans hn)
    _ = _ := by rw [← pow_add]
  have split : (∑ h ∈ H, f h) + ∑ h ∈ L, f h = ∑ h : V, f h := sum_filter_add_sum_filter_not _ _ _
  change M ^ 1016 ≤ H.card
  by_contra! hcard
  have hhigh : H.card * M ^ 1026 ≤ M ^ 2042 := calc
    _ ≤ M ^ 1016 * M ^ 1026 := Nat.mul_le_mul_right _ hcard.le
    _ = _ := by rw [← pow_add]
  have hroom : 2 * M ^ 2042 < M ^ 2044 := calc
    _ ≤ M * M ^ 2042 := Nat.mul_le_mul_right _ (by omega)
    _ = M ^ 2043 := by rw [← pow_succ']
    _ < _ := pow_lt_pow_right₀ (by omega : 1 < M) (by decide)
  omega

/-- Forgetting the endpoint restrictions leaves at most `d(x)^2` ordered wedges per center. -/
theorem repeated_le_sum_degree_sq (U : Finset V) : repeated G U ≤ ∑ x ∈ U, G.degree x ^ 2 := calc
  _ ≤ ∑ h : V, ∑ w : V, (U ∩ (G.neighborFinset h ∩ G.neighborFinset w)).card :=
    sum_le_sum fun h _ => sum_le_sum_of_subset (subset_univ _)
  _ = _ := by simp_rw [← inter_assoc, sum_card_inter_neighbors, sum_sum_inter_neighbors, sq]

/-- Changing the center set costs at most the sum of squared degrees of the removed
centers. New centers in `U'` are harmless; no inclusion hypothesis is required. -/
theorem repeated_le_repeated_add_sum_degree_sq (U U' : Finset V) :
    repeated G U ≤ repeated G U' + ∑ x ∈ U \ U', G.degree x ^ 2 := by
  have cut (T : Finset V) : (U ∩ T).card ≤ (U' ∩ T).card + ((U \ U') ∩ T).card := calc
    _ ≤ ((U' ∩ T) ∪ ((U \ U') ∩ T)).card := by
      apply card_le_card
      intro x
      simp only [mem_union, mem_inter, mem_sdiff]
      tauto
    _ ≤ _ := card_union_le ..
  refine le_trans ?_ (Nat.add_le_add_left (repeated_le_sum_degree_sq G (U \ U')) (repeated G U'))
  unfold repeated
  simp_rw [← sum_add_distrib]
  exact sum_le_sum fun h _ => sum_le_sum fun w _ => cut _

/-- In particular each removed center costs at most `Δ²`. This also applies to
deleting at most `n^0.99` centers; the bound uses the actual number removed. -/
theorem repeated_le_repeated_add_card_mul_sq {Δ : ℕ} (hΔ : ∀ v, G.degree v ≤ Δ) (U U' : Finset V) :
    repeated G U ≤ repeated G U' + (U \ U').card * Δ ^ 2 :=
  (repeated_le_repeated_add_sum_degree_sq G U U').trans (Nat.add_le_add_left
    (sum_le_card_mul (U \ U') fun x _ => Nat.pow_le_pow_left (hΔ x) 2) _)

end Route713
