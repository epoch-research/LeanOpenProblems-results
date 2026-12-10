import Submission.Counting

/-!
# Incidence counts for the dense classes

`highBoundary_card` excludes vertices with too many neighbors in the exterior.
`sum_lowPairs` counts the triples in the dependent-random-choice step, with
*ordered* low-codegree pairs. The two endpoints themselves will be excluded
separately when passing from codegrees to `friends`.
-/

namespace EG184.Classes

noncomputable section

private theorem ed_symm (u v : ℕ) : ed u v = ed v u := Sym2.eq_swap

/-- Double count edges with one specified endpoint on each side. -/
theorem sum_degree_flip (F : Finset Edge) (A B : Finset ℕ) :
    (∑ a ∈ A, (N F B a).card) = ∑ b ∈ B, (N F A b).card := by
  let r := fun a b => ed a b ∈ F
  calc
    _ = ∑ b ∈ B, (Finset.bipartiteBelow r A b).card :=
      Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r
    _ = _ := by
      apply Finset.sum_congr rfl
      intro b _
      exact congrArg Finset.card (Finset.filter_congr (fun a _ => by dsimp [r]; rw [ed_symm a b]))

/-- The part discarded before the greedy extraction begins. -/
def highBoundary (F : Finset Edge) (W X : Finset ℕ) (D : ℕ) : Finset ℕ :=
  W.filter fun w => D < (N F X w).card

/-- If exterior vertices have at most `m / p^64` neighbors in `W`, even with
integer thresholds the high external-degree set has size at most `m / p^48`. -/
theorem highBoundary_card {F : Finset Edge} {W X : Finset ℕ} {m p : ℕ}
    (hp : 0 < p) (hm : 0 < m) (hX : X.card ≤ m)
    (hout : ∀ b ∈ X, (N F W b).card ≤ m / p^64) :
    (highBoundary F W X (m / p^16)).card ≤ m / p^48 := by
  let D := m / p^16
  let H := highBoundary F W X D
  have hsub : H ⊆ W := Finset.filter_subset ..
  have hcount : H.card * (D + 1) ≤ X.card * (m / p^64) := calc
    _ ≤ ∑ w ∈ H, (N F X w).card :=
      H.card_nsmul_le_sum _ _ fun _ hw => (Finset.mem_filter.mp hw).2
    _ = ∑ b ∈ X, (N F H b).card := sum_degree_flip ..
    _ ≤ _ := X.sum_le_card_nsmul _ _ fun b hb =>
      (Finset.card_le_card (Finset.filter_subset_filter _ hsub)).trans (hout b hb)
  have hmD : m ≤ (D + 1) * p^16 := by
    simpa only [Nat.mul_comm (p^16)] using (Nat.lt_mul_div_succ m (pow_pos hp 16)).le
  have hc : H.card ≤ (m / p^64) * p^16 := by
    apply Nat.le_of_mul_le_mul_right _ hm
    calc
      H.card * m ≤ H.card * ((D + 1) * p^16) := Nat.mul_le_mul_left _ hmD
      _ = H.card * (D + 1) * p^16 := (Nat.mul_assoc ..).symm
      _ ≤ (m * (m / p^64)) * p^16 :=
        Nat.mul_le_mul_right _ (hcount.trans (Nat.mul_le_mul_right _ hX))
      _ = _ := by ac_rfl
  apply (Nat.le_div_iff_mul_le (pow_pos hp 48)).mpr
  calc
    H.card * p^48 ≤ (m / p^64 * p^16) * p^48 := Nat.mul_le_mul_right _ hc
    _ = (m / p^64) * p^64 := by rw [Nat.mul_assoc, ← pow_add]
    _ ≤ m := Nat.div_mul_le_self ..

/-- Codegree failures in one row (temporarily ignoring vertex inequality). -/
def lowRow (F : Finset Edge) (W : Finset ℕ) (q : ℕ) (A : Finset ℕ) (x : ℕ) : Finset ℕ :=
  A.filter fun y => (common F W x y).card < q

/-- Ordered pairs failing the codegree threshold. -/
def lowPairs (F : Finset Edge) (W : Finset ℕ) (q : ℕ) (A : Finset ℕ) : Finset (ℕ × ℕ) :=
  (A ×ˢ A).filter fun t => (common F W t.1 t.2).card < q

theorem card_lowPairs (F : Finset Edge) (W : Finset ℕ) (q : ℕ) (A : Finset ℕ) :
    (lowPairs F W q A).card = ∑ x ∈ A, (lowRow F W q A x).card := by
  simp only [lowPairs, lowRow, Finset.card_filter, Finset.sum_product]

/-- Each low pair in `Y` appears in the neighborhood of at most `q` centers. -/
theorem sum_lowPairs (F : Finset Edge) (W Y : Finset ℕ) (q : ℕ) :
    (∑ z ∈ W, (lowPairs F W q (N F Y z)).card) ≤ Y.card^2 * q := by
  let B := lowPairs F W q Y
  let r := fun (z : ℕ) (t : ℕ × ℕ) => ed z t.1 ∈ F ∧ ed z t.2 ∈ F
  have habove (z : ℕ) : lowPairs F W q (N F Y z) = Finset.bipartiteAbove r B z := by
    ext t
    simp only [B, lowPairs, Finset.mem_filter, Finset.mem_product, N,
      Finset.mem_bipartiteAbove, r]
    tauto
  have hbelow (t : ℕ × ℕ) : Finset.bipartiteBelow r W t = common F W t.1 t.2 := by
    ext z
    simp only [Finset.mem_bipartiteBelow, r, common, N, Finset.mem_inter, Finset.mem_filter,
      ed_symm z t.1, ed_symm z t.2]
    tauto
  calc
    _ = ∑ z ∈ W, (Finset.bipartiteAbove r B z).card := by simp_rw [habove]
    _ = ∑ t ∈ B, (Finset.bipartiteBelow r W t).card :=
      Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r
    _ ≤ B.card * q := by
      apply B.sum_le_card_nsmul
      intro t ht
      rw [hbelow]
      exact (Finset.mem_filter.mp ht).2.le
    _ ≤ _ := by
      apply Nat.mul_le_mul_right
      simpa only [Finset.card_product, pow_two] using
        (Finset.card_le_card (Finset.filter_subset _ (Y ×ˢ Y)) : B.card ≤ (Y ×ˢ Y).card)

end
end EG184.Classes
