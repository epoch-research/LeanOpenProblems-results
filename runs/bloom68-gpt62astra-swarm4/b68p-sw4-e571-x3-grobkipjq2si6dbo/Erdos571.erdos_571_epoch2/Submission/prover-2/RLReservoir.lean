import Submission.Trace
import Submission.Rect

/-! # A common endpoint reservoir from many oriented traces

Fix a second vertex `x` by averaging. Use the *observed terminal traces*,
not just their last vertices, as the right side of a rectangle problem.
For any fixed terminal trace, the initial vertex determines the full trace.
Only after extracting the rectangle do we project to its last vertices;
thus the old suffix multiplicity enters the final loss only linearly.
-/

open SimpleGraph Finset

namespace Erdos571.PathCount.RLReservoir

variable {V : Type*} {G : SimpleGraph V} {j : ℕ}

/-- Reciprocal density on neighbors × terminal traces. Padding `K,T` by one
avoids requiring nonzero parameters. -/
def scale (j T K : ℕ) : ℕ := (K+1)^j * (T+1)

/-- Lower bound on the degree scale `d`; no minimum-degree hypothesis on `G`. -/
def threshold (j T m K : ℕ) : ℕ := 4 * scale j T K * m + 1

/-- Reciprocal density of the extracted set of *distinct* endpoints. -/
def denom (j T m K Cprev : ℕ) : ℕ :=
  2 * scale j T K * (4 * scale j T K)^m * (Cprev+1)

theorem denom_pos (j T m K Cprev : ℕ) : 0 < denom j T m K Cprev := by
  unfold denom scale
  positivity

private lemma eq_of_first_suffix {p q : Trace G j} (hj : 0 < j)
    (hf : first p = first q)
    (hs : seg p 1 (j-1) (by omega) = seg q 1 (j-1) (by omega)) : p = q := by
  ext i
  by_cases hi : i.val = 0
  · have he : i = 0 := Fin.ext hi
    exact he ▸ hf
  · exact apply_eq_of_seg_eq _ hs i (by omega) (by omega)

open Classical in
/-- A dense family with endpoint relation `R` and a capped family `good`
of terminal suffixes yields a pole, exactly `m` of its neighbors, and a
large set of distinct tips related to every selected neighbor. No symmetry
of `R`, minimum degree, or additional simplicity assumption is needed. -/
theorem dense_endpoints [Fintype V] [DecidableRel G.Adj] {T m K Cprev d : ℕ}
    (hj : 2 ≤ j) (hn : 0 < Fintype.card V) (hD : ∀ v, G.degree v ≤ K*d)
    (hd : threshold j T m K ≤ d) (U : Finset (Trace G j)) (R : V → V → Prop)
    (good : Trace G (j-1) → Prop) (hmass : Fintype.card V * d^j ≤ T * U.card)
    (hrel : ∀ p ∈ U, R (first p) (last p))
    (hgood : ∀ p ∈ U, good (seg p 1 (j-1) (by omega)))
    (hcap : ∀ x y : V,
      #{b : Trace G (j-1) | good b ∧ first b = x ∧ last b = y} ≤ Cprev) :
    ∃ x : V, ∃ A Y : Finset V, A.card = m ∧ (∀ a ∈ A, G.Adj x a) ∧
      (K*d)^(j-1) ≤ denom j T m K Cprev * Y.card ∧ ∀ a ∈ A, ∀ r ∈ Y, R a r := by
  classical
  let : Nonempty V := Fintype.card_pos_iff.mp hn
  let D := (K+1)*d
  let t := scale j T K
  have hd₀ : 4*t*m+1 ≤ d := hd
  have hdD : d ≤ D := by simp [D, Nat.add_mul]
  have hKD : K*d ≤ D := Nat.mul_le_mul_right _ (Nat.le_succ K)
  have hpos : 0 < D := by omega
  let suffix (p : Trace G j) := seg p 1 (j-1) (by omega)
  have hadj (p : Trace G j) : G.Adj (first (suffix p)) (first p) := by
    rw [show first (suffix p) = _ from first_seg ..]
    exact (p.step ⟨0, by omega⟩).symm
  have hlast (p : Trace G j) : last (suffix p) = last p := by
    rw [show last (suffix p) = _ from last_seg ..]
    apply congrArg p.atPos
    exact Fin.ext (show 1+(j-1) = j by omega)
  obtain ⟨x, _, hx⟩ := exists_le_sum_fiber_of_maps_to_of_nsmul_le_sum
    (s := U) (t := (univ : Finset V)) (f := fun p => first (suffix p))
    (w := fun _ => T) (b := d^j) (fun _ _ => mem_univ _) univ_nonempty
    (by simpa [mul_comm] using hmass)
  let W := U.filter fun p => first (suffix p) = x
  have hW : d^j ≤ T * W.card := by simpa [W, mul_comm] using hx
  let L := G.neighborFinset x
  let B := W.image suffix
  let rel (a : V) (b : Trace G (j-1)) := R a (last b)
  have hBdata (b) (hb : b ∈ B) : first b = x ∧ good b := by
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hb
    exact ⟨(mem_filter.mp hp).2, hgood p (mem_filter.mp hp).1⟩
  have hB : B.card ≤ D^(j-1) := calc
    B.card ≤ #{b : Trace G (j-1) | first b = x} := card_le_card fun b hb =>
      mem_filter.mpr ⟨mem_univ _, (hBdata b hb).1⟩
    _ = Fintype.card (Starts G (j-1) x) := (Fintype.card_subtype _).symm
    _ ≤ _ := starts_card_le (fun v => (hD v).trans hKD) _ _
  have hE : W.card ≤ ∑ b ∈ B, #(bipartiteBelow rel L b) := calc
    W.card = ∑ b ∈ B, #(W.filter fun p => suffix p = b) :=
      card_eq_sum_card_fiberwise (fun _ => mem_image_of_mem suffix)
    _ ≤ _ := by
      apply sum_le_sum; intro b _
      apply card_le_card_of_injOn first
      · intro p hp
        obtain ⟨hpW, he⟩ := mem_filter.mp hp
        obtain ⟨hpU, hx'⟩ := mem_filter.mp hpW
        apply mem_filter.mpr
        constructor
        · exact (G.mem_neighborFinset x _).mpr (hx' ▸ hadj p)
        · change R (first p) (last b)
          rw [← he, hlast]
          exact hrel p hpU
      · intro p hp q hq hpq
        exact eq_of_first_suffix (by omega) hpq ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)
  have hdense : D * D^(j-1) ≤ t * ∑ b ∈ B, #(bipartiteBelow rel L b) := calc
    D * D^(j-1) = (K+1)^j * d^j := by
      rw [← pow_succ', show j-1+1=j by omega]; exact mul_pow _ _ _
    _ ≤ (K+1)^j * ((T+1)*W.card) := Nat.mul_le_mul_left _
      (hW.trans (Nat.mul_le_mul_right _ (Nat.le_succ T)))
    _ = t * W.card := by simp [t, scale, mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_left t hE
  obtain ⟨A, P, hAL, hAm, hPB, hPsize, hAP⟩ :=
    Rect.dense_rectangle L B rel hpos (pow_pos hpos _) ((hD x).trans hKD) hB
      (m := m) (by omega : 4*t*m ≤ D) hdense
  let Y := P.image last
  have hPY : P.card ≤ Cprev * Y.card := by
    apply card_le_mul_card_image P Cprev
    intro y _
    apply (card_le_card ?_).trans (hcap x y)
    intro b hb
    obtain ⟨hbP, hby⟩ := mem_filter.mp hb
    obtain ⟨hbx, hg⟩ := hBdata b (hPB hbP)
    exact mem_filter.mpr ⟨mem_univ _, hg, hbx, hby⟩
  refine ⟨x, A, Y, hAm, fun a ha => (G.mem_neighborFinset x a).mp (hAL ha), ?_, ?_⟩
  · calc (K*d)^(j-1) ≤ D^(j-1) := Nat.pow_le_pow_left hKD _
         _ ≤ 2*t*(4*t)^m * P.card := hPsize
         _ ≤ 2*t*(4*t)^m * ((Cprev+1)*Y.card) := Nat.mul_le_mul_left _
           (hPY.trans (Nat.mul_le_mul_right _ (Nat.le_succ Cprev)))
         _ = _ := by simp [denom, t, mul_assoc]
  · intro a ha r hr
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hr
    exact hAP a ha b hb

open Classical in
/-- Direct version bounding only *distinct observed* terminal traces with each
specified pair of ends, without a predicate on unobserved traces. -/
theorem dense_endpoints_observed [Fintype V] [DecidableRel G.Adj] {T m K Cprev d : ℕ}
    (hj : 2 ≤ j) (hn : 0 < Fintype.card V) (hD : ∀ v, G.degree v ≤ K*d)
    (hd : threshold j T m K ≤ d) (U : Finset (Trace G j)) (R : V → V → Prop)
    (hmass : Fintype.card V * d^j ≤ T * U.card) (hrel : ∀ p ∈ U, R (first p) (last p))
    (hcap : ∀ x y : V, #((U.image (fun p => seg p 1 (j-1) (by omega))).filter
      fun b => first b = x ∧ last b = y) ≤ Cprev) :
    ∃ x : V, ∃ A Y : Finset V, A.card = m ∧ (∀ a ∈ A, G.Adj x a) ∧
      (K*d)^(j-1) ≤ denom j T m K Cprev * Y.card ∧ ∀ a ∈ A, ∀ r ∈ Y, R a r := by
  classical
  let suffix (p : Trace G j) := seg p 1 (j-1) (by omega)
  apply dense_endpoints hj hn hD hd U R (fun b => b ∈ U.image suffix) hmass hrel
      (fun _ h => mem_image_of_mem suffix h)
  intro x y
  apply (card_le_card ?_).trans (hcap x y)
  intro b hb
  simpa only [mem_filter, mem_univ, true_and] using hb

open Classical in
/-- Adapter for a cap given as a subtype cardinality, as in `CleanEnds`.
In a caller importing `Submission.ThetaPacking`, the rich/clean application is
```
  exact dense_endpoints hj hn hD hd U (Rich G B j) (Clean Bprev) hmass hrich hclean
    (cap_of_ends (Clean Bprev) (clean_ends_card_le (G := G) (j-1) Bprev))
```
The only cap in the resulting constant is `pathCap Bprev (j-1)`, independent of `B`. -/
theorem cap_of_ends [Fintype V] {k C : ℕ} (good : Trace G k → Prop)
    (hc : ∀ x y : V, Fintype.card {b : Trace G k // first b = x ∧ last b = y ∧ good b} ≤ C)
    (x y : V) : #{b : Trace G k | good b ∧ first b = x ∧ last b = y} ≤ C := by
  classical
  simpa only [Fintype.card_subtype, and_assoc, and_left_comm, and_comm] using hc x y

end Erdos571.PathCount.RLReservoir
