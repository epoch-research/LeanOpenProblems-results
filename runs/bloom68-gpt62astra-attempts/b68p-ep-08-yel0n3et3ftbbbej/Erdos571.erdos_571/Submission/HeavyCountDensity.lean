import Submission.HeavyCountPieces
noncomputable section
open scoped Classical
open Finset
namespace Erdos571.HeavyCount
/-- Retain last vertices having the desired proportion of partners. The discarded
vertices cost at most half of the initial lower bound on pairs. -/
private theorem trim {V : Type} (Y₀ : Finset V) (k : V → ℕ) (s a b n : ℕ)
    (hb : 0 < b) (hrect : Y₀.card * s ≤ b * n) (hpairs : n ≤ a * ∑ y ∈ Y₀, k y) :
    ∃ Y ⊆ Y₀, (∀ y ∈ Y, s ≤ (2 * a * b) * k y) ∧ n ≤ 2 * a * ∑ y ∈ Y, k y := by
  let good (y : V) := s ≤ (2 * a * b) * k y
  let Y := Y₀.filter good
  let bad := Y₀.filter (fun y => ¬good y)
  refine ⟨Y, filter_subset .., fun _ hy => (mem_filter.mp hy).2, ?_⟩
  have hbad : b * (2 * a * ∑ y ∈ bad, k y) ≤ b * n := calc
    _ = ∑ y ∈ bad, (2 * a * b) * k y := by rw [← mul_sum]; ring
    _ ≤ bad.card * s := by
      apply le_trans (sum_le_sum (g := fun _ => s) ?_) (by simp)
      intro y hy
      exact le_of_not_ge (mem_filter.mp hy).2
    _ ≤ Y₀.card * s := Nat.mul_le_mul_right _ (card_le_card (filter_subset ..))
    _ ≤ _ := hrect
  have hcost := Nat.le_of_mul_le_mul_left hbad hb
  have hsplit : (∑ y ∈ Y, k y) + ∑ y ∈ bad, k y = ∑ y ∈ Y₀, k y :=
    sum_filter_add_sum_filter_not Y₀ good k
  rw [← hsplit, mul_add] at hpairs
  rw [mul_assoc] at hcost ⊢
  omega

open Paths
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : ℕ → Finset (List V)}

/-- At fixed first, second and last vertices, deleting the first vertex injects
into the bounded family of proper suffixes between the other two vertices. -/
private theorem card_fixed {i L : ℕ} (hi : 0 < i) (hb : bounded S L (i+1))
    (a w x y : V) (P : Finset (List V))
    (hP : ∀ p ∈ P, p ∈ adm G S (i+1) ∧ p.tail.headD a = w ∧ p.headD a = x ∧ p.getLastD a = y) :
    P.card ≤ L := by
  apply (card_le_card_of_injOn List.tail (t := between (S i) w y) ?_ ?_).trans (hb i hi (by omega) w y)
  · intro p hp
    obtain ⟨ha, hw, _, hy⟩ := hP p hp
    have h := (mem_filter.mp ha).1
    have ht := tail_mem_paths h
    exact mem_filter.mpr ⟨tail_piece hi ha, (head_spec a ht).trans (congrArg some hw),
      (last_spec a ht).trans (congrArg some ((tail_last a h).trans hy))⟩
  · intro p hp q hq he
    have head_eq {r} (hr : r ∈ P) : r.head? = some x := by
      obtain ⟨ha, _, hx, _⟩ := hP r hr
      exact (head_spec a (mem_filter.mp ha).1).trans (congrArg some hx)
    exact tail_inj_at (head_eq hp) (head_eq hq) he

/-- Average at the second vertex, count distinct rich endpoint pairs, and prune
only the last vertices with too few rich partners in the original neighborhood. -/
theorem dense_ends {i K A L T d : ℕ} (hi : 0 < i) (hK : 0 < K)
    (hG : BetweenDegrees G d (K*d)) (hb : bounded S L (i+1)) (a : V)
    (hmany : Fintype.card V * d^(i+1) ≤ A * (heavy G S (i+1) T).card) :
    ∃ w : V, ∃ Y : Finset V, Y.card ≤ (K*d)^i ∧
      (∀ y ∈ Y, (G.neighborFinset w).card ≤ (2 * (A*L) * K^(i+1)) *
        (partners (rich (adm G S (i+1)) T) (G.neighborFinset w) y).card) ∧
      d^(i+1) ≤ 2 * (A*L) * ∑ y ∈ Y, (partners (rich (adm G S (i+1)) T) (G.neighborFinset w) y).card := by
  let H := heavy G S (i+1) T
  let W (w : V) := H.filter (fun p => p.tail.headD a = w)
  have hsum : H.card = ∑ w, (W w).card := card_eq_sum_card_fiberwise
    (f := fun p : List V => p.tail.headD a) (fun _ _ => mem_univ _)
  have hsw : (∑ _w : V, d^(i+1)) ≤ ∑ w : V, A * (W w).card := by
    rw [sum_const, card_univ, Nat.nsmul_eq_mul, ← mul_sum, ← hsum]
    exact hmany
  obtain ⟨w, _, hw⟩ := exists_le_of_sum_le ⟨a, mem_univ a⟩ hsw
  let X := G.neighborFinset w
  let R := rich (adm G S (i+1)) T
  have props {p} (hp : p ∈ W w) : p ∈ adm G S (i+1) ∧ p.tail.headD a = w ∧
      R (p.headD a) (p.getLastD a) := by
    obtain ⟨hh, hw⟩ := mem_filter.mp hp
    obtain ⟨ha, x, y, hx, hy, hr⟩ := mem_filter.mp hh
    exact ⟨ha, hw, by simpa [hx, hy, R] using hr⟩
  -- All the last vertices reached through w come from length-i paths starting at w.
  let Q := (paths G i).filter (fun q => ∃ u ∈ ({w} : Finset V), q.head? = some u)
  let Y₀ := Q.image (fun q => q.getLastD a)
  have hY₀ : Y₀.card ≤ (K*d)^i := card_image_le.trans (by
    simpa [Q] using (card_paths_start (j := i) hG ({w} : Finset V)))
  have target {p} (hp : p ∈ W w) : p.getLastD a ∈ Y₀ := by
    obtain ⟨ha, hw, _⟩ := props hp
    have h := (mem_filter.mp ha).1
    have ht := tail_mem_paths h
    exact mem_image.mpr ⟨p.tail, mem_filter.mpr ⟨ht, w, by simp,
      (head_spec a ht).trans (congrArg some hw)⟩, tail_last a h⟩
  let F (y : V) := (W w).filter (fun p => p.getLastD a = y)
  have hpartition : (W w).card = ∑ y ∈ Y₀, (F y).card :=
    card_eq_sum_card_fiberwise (f := fun p : List V => p.getLastD a) (fun _ => target)
  let k (y : V) := (partners R X y).card
  have hF (y : V) : (F y).card ≤ L * k y := by
    refine card_le_mul_card_image_of_maps_to (f := fun p : List V => p.headD a) (t := partners R X y) ?_ L ?_
    · intro p hp
      obtain ⟨hh, hy⟩ := mem_filter.mp hp
      obtain ⟨ha, hw, hr⟩ := props hh
      exact mem_partners.mpr ⟨(G.mem_neighborFinset w _).mpr (hw ▸ (front_adj a (mem_filter.mp ha).1).symm),
        hy ▸ hr⟩
    · intro x _
      apply card_fixed hi hb a w x y
      intro p hp
      obtain ⟨hf, hx⟩ := mem_filter.mp hp
      obtain ⟨hh, hy⟩ := mem_filter.mp hf
      obtain ⟨ha, hw, _⟩ := props hh
      exact ⟨ha, hw, hx, hy⟩
  have hcount : (W w).card ≤ L * ∑ y ∈ Y₀, k y := by
    rw [hpartition, mul_sum]
    exact sum_le_sum fun y _ => hF y
  have hX : X.card ≤ K*d := (hG w).2
  have hrect : Y₀.card * X.card ≤ K^(i+1) * d^(i+1) := calc
    _ ≤ (K*d)^i * (K*d) := Nat.mul_le_mul hY₀ hX
    _ = _ := by rw [← pow_succ, mul_pow]
  obtain ⟨Y, hY, hkeep, hpairs⟩ := trim Y₀ k X.card (A*L) (K^(i+1)) (d^(i+1))
    (pow_pos hK _) hrect (by rw [mul_assoc]; exact hw.trans (Nat.mul_le_mul_left _ hcount))
  exact ⟨w, Y, (card_le_card hY).trans hY₀, hkeep, hpairs⟩

end Erdos571.HeavyCount
