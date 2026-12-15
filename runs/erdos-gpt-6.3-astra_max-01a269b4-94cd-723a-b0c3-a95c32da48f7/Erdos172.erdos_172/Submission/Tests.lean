import Submission.CouplingDefs

/-!
# Selecting a common path for the tests

Each word and mask gives a table of success probabilities on the box. Changing
masks by a path-dependent permutation preserves their total, and makes any
factor shared by different words lie on the selected path.
-/

namespace Erdos172.Cube
open Grid Avg Finset

namespace Tests

/-- Distinct nodes have coprime factors, whereas a factor greater than one
cannot be coprime to itself. Thus the factor determines the node. -/
private lemma same_node {E : Type} {r : E → ℕ} {n L : ℕ} {ε : ℝ}
    {m : Word E → ℕ → ℕ} (hm : Family n L ε r m)
    {a b : Word E} {i j : ℕ} (hi : i < n) (hj : j < n) (he : m a i = m b j) :
    i = j ∧ Agree r i a b := by
  have hn : ¬ (i ≠ j ∨ ¬ Agree r i a b) := by
    intro h
    have hc := hm.cop a b i j hi hj h
    rw [← he, Nat.coprime_self] at hc
    exact (hm.clean a i hi).1.ne' hc
  simpa only [not_or, not_ne_iff, not_not] using hn

private lemma of_pool {n : ℕ} {box : Finset Lab} {v : Lab → ℕ → ℕ} {x : ℕ}
    (hx : x ∈ pool n box v) : ∃ u ∈ box, ∃ i < n, v u i = x := by
  simpa only [pool, mem_biUnion, row, mem_image, mem_range] using hx

/-- The mask permutation can depend on both the word and the path: reindex
only the mask sum with these two held fixed. Then average over paths and masks. -/
private lemma average {A U M : Type} [Fintype A] [Fintype M] [Nonempty M]
    {box : Finset U} (hb : box.Nonempty) (flip : A → U → Equiv.Perm M)
    (W : A → M → U → ℝ) (hW : ∀ a T, 1 ≤ ∑ u ∈ box, W a T u) :
    ∃ p ∈ box, ∃ R : M, (box.card : ℝ)⁻¹ * Fintype.card A ≤ ∑ a, W a (flip a p R) p := by
  have hword (a : A) : (∑ _ : M, (1 : ℝ)) ≤ ∑ p ∈ box, ∑ R, W a (flip a p R) p := by
    calc
      _ ≤ ∑ T, ∑ p ∈ box, W a T p := sum_le_sum fun T _ ↦ hW a T
      _ = ∑ p ∈ box, ∑ T, W a T p := sum_comm
      _ = _ := sum_congr rfl fun p _ ↦ (Equiv.sum_comp (flip a p) (fun T ↦ W a T p)).symm
  let c := (box.card : ℝ)⁻¹ * Fintype.card A
  have hc : (box.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (card_ne_zero.mpr hb)
  have htotal : (∑ _ ∈ box, ∑ _ : M, c) ≤ ∑ p ∈ box, ∑ R, ∑ a, W a (flip a p R) p := by
    calc
      _ = ∑ _ : A, ∑ _ : M, (1 : ℝ) := by
        rw [sum_comm]
        simp only [c, sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel_left₀ hc, mul_one]
        exact mul_comm _ _
      _ ≤ ∑ a, ∑ p ∈ box, ∑ R, W a (flip a p R) p := sum_le_sum fun a _ ↦ hword a
      _ = ∑ p ∈ box, ∑ a, ∑ R, W a (flip a p R) p := sum_comm
      _ = _ := sum_congr rfl fun _ _ ↦ sum_comm
  obtain ⟨p, hp, hsum⟩ := exists_le_of_sum_le hb htotal
  obtain ⟨R, -, hR⟩ := exists_le_of_sum_le univ_nonempty hsum
  exact ⟨p, hp, R, hR⟩

end Tests

open scoped Classical in
/-- Select one path and a common mask, keeping the CRT progressions for the
individual words and isolating their factors off the selected path. -/
theorem tests {B E M : Type} [Fintype B] [Fintype M] [Nonempty M]
    {l : B → ℕ} {r : E → ℕ} {n L : ℕ} {ε : ℝ}
    {box : Finset Lab} (hb : box.Nonempty) (hL : 0 < L) (s : Mask n box l r M)
    {m : Word E → ℕ → ℕ} (hm : Family n L ε r m)
    {f : Lab → (ℕ → ℕ) → ℕ → Prop} (h : Window n L box f) :
    ∃ p ∈ box, ∃ (R : M) (P : Word B → Finset ℕ) (z : Word B → ℕ),
      (∀ a, row n (m (s.keep p R a)) ⊆ P a) ∧
      (∀ a, (P a).card ≤ box.card * n) ∧
      (∀ a, ∀ x ∈ P a, Clean L ε x) ∧
      (∀ a, ∀ x ∈ P a, ∀ b, ∀ y ∈ P b, x ≠ y → Nat.Coprime x y) ∧
      (∀ a b, a ≠ b → ∀ x ∈ P a \ row n (m (s.keep p R a)), x ∉ P b) ∧
      (∀ a, Nat.ModEq L (z a) 1) ∧
      (box.card : ℝ)⁻¹ * Fintype.card (Word B) ≤
        ∑ a, prob (fun k ↦ f p (m (s.keep p R a))
          (z a + L * volume (P a \ row n (m (s.keep p R a))) * k)) := by
  let v (a : Word B) (T : M) (u : Lab) := m (s.test a T u)
  -- Cleanliness and coprimality hold even across different tests and masks.
  have hclean (a : Word B) (T : M) : ∀ x ∈ pool n box (v a T), Clean L ε x := by
    intro x hx
    obtain ⟨u, -, i, hi, rfl⟩ := Tests.of_pool hx
    exact hm.clean (s.test a T u) i hi
  have hcop (a : Word B) (T : M) (b : Word B) (S : M) :
      ∀ x ∈ pool n box (v a T), ∀ y ∈ pool n box (v b S), x ≠ y → Nat.Coprime x y := by
    intro x hx y hy hxy
    obtain ⟨u, -, i, hi, rfl⟩ := Tests.of_pool hx
    obtain ⟨w, -, j, hj, rfl⟩ := Tests.of_pool hy
    apply hm.cop (s.test a T u) (s.test b S w) i j hi hj
    by_cases hij : i = j
    · subst j
      exact .inr fun hag ↦ hxy (hm.fixed _ _ i hi hag)
    · exact .inl hij
  -- For each word and mask, the window gives a covering test on translates.
  -- CRT converts it into a table of quotient probabilities of total at least one.
  have ht (a : Word B) (T : M) :
      ∃ z : Lab → ℕ, (∀ u ∈ box, Nat.ModEq L (z u) 1) ∧
        1 ≤ ∑ u ∈ box, prob (fun k ↦ f u (v a T u)
          (z u + L * volume (pool n box (v a T) \ row n (v a T u)) * k)) := by
    obtain ⟨U, hU, hd, hwin⟩ := h (v a T)
      (fun i hi ↦ s.low a T (hm.flat i hi))
      (fun i hi u w hs ↦ hm.fixed _ _ i hi (s.fixed a T i hi u w hs))
    refine Avg.testCRT n L hL box hb (v a T) U ?_ (hcop a T a T) ?_ hU ?_
      (fun u ↦ f u (v a T u)) hwin
    · intro x hx
      have hc := hclean a T x hx
      exact ⟨hc.1, hc.2.1⟩
    · intro u _ i hi j hj he
      exact (Tests.same_node hm (mem_range.mp hi) (mem_range.mp hj) he).1
    · -- A shared modulus comes from a common prefix, so the window supplies
      -- precisely the divisibility needed for the two CRT residues to agree.
      intro u hu w hw x hx hy
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      obtain ⟨j, hj, he⟩ := mem_image.mp hy
      have hin := mem_range.mp hi
      have hag := (Tests.same_node hm hin (mem_range.mp hj) he.symm).2
      exact hd i hin u hu w hw (s.reflect a T i hin u hu w hw hag)
  choose z hz hW using ht
  obtain ⟨p, hp, R, hsum⟩ := Tests.average hb s.flip _ hW
  let T (a : Word B) := s.flip a p R
  let P (a : Word B) := pool n box (v a (T a))
  have hkeep (a : Word B) : v a (T a) p = m (s.keep p R a) := congrArg m (s.select p R a)
  refine ⟨p, hp, R, P, fun a ↦ z a (T a) p, ?_, ?_, fun a ↦ hclean a (T a),
    fun a x hx b ↦ hcop a (T a) b (T b) x hx, ?_, fun a ↦ hz a (T a) p hp, ?_⟩
  · intro a
    rw [← hkeep]
    exact subset_biUnion_of_mem (fun u ↦ row n (v a (T a) u)) hp
  · intro a
    exact card_biUnion_le_card_mul box (fun u ↦ row n (v a (T a) u)) n
      (fun _ _ ↦ card_image_le.trans (card_range n).le)
  · -- A factor shared across words forces the path on the first side to
    -- follow p up to its depth. Hence that factor is in the retained row.
    intro a b hab x hx hxb
    obtain ⟨hxa, hout⟩ := mem_sdiff.mp hx
    obtain ⟨u, hu, i, hi, e₁⟩ := Tests.of_pool hxa
    obtain ⟨w, hw, j, hj, e₂⟩ := Tests.of_pool hxb
    have hag := (Tests.same_node hm hi hj (e₁.trans e₂.symm)).2
    have hs := s.separate R p hp a b hab u hu w hw i hi hag
    have he := hm.fixed _ _ i hi (s.fixed a (T a) i hi u p hs)
    apply hout
    rw [← hkeep]
    exact mem_image.mpr ⟨i, mem_range.mpr hi, he.symm.trans e₁⟩
  · simpa only [← hkeep] using hsum

end Erdos172.Cube
