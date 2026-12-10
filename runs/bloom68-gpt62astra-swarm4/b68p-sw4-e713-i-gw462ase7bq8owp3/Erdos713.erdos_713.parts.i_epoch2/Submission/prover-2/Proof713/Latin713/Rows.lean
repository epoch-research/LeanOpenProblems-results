import Submission.Proof713.Latin713.Basic

/-! Completing the densely filled rows of a partial Latin table and normalizing
against a single reference row. The retained cells witness separation, while
`Table.flip` controls the square of each relative permutation. -/

namespace Erdos713.Latin
open Finset
open scoped BigOperators Classical

noncomputable section
variable {X : Type*} [Fintype X]

private lemma overlap_card (A B : Finset X) :
    (A.card : ℝ) + B.card ≤ (Fintype.card X : ℝ) + (A ∩ B).card := by
  exact_mod_cast (calc
    A.card + B.card = (A ∪ B).card + (A ∩ B).card := (card_union_add_card_inter A B).symm
    _ ≤ Fintype.card X + (A ∩ B).card := Nat.add_le_add_right (card_le_univ _) _)

/-- Distinct rows disagree wherever both cells are retained. No smallness
assumption on `θ` is needed for this lower bound. -/
theorem row_sep {θ : ℝ} (R : RowSystem X θ) (p : Equiv.Perm X) (hp : p ∈ R.S)
    (q : Equiv.Perm X) (hq : q ∈ R.S) (hpq : p ≠ q) : 1 - 2 * θ ≤ hd p q := by
  have hn : 0 < (Fintype.card X : ℝ) :=
    Nat.cast_pos.mpr ((card_pos.mpr ⟨p, hp⟩).trans_le R.size_hi)
  have hsub : R.filled p ∩ R.filled q ⊆ univ.filter (fun x => p x ≠ q x) := by
    intro x hx
    obtain ⟨hxp, hxq⟩ := mem_inter.mp hx
    exact mem_filter.mpr ⟨mem_univ _, fun he => hpq (R.latin p hp q hq x hxp hxq he)⟩
  have hcard : ((R.filled p ∩ R.filled q).card : ℝ) ≤
      (hammingDist (fun x => p x) (fun x => q x) : ℝ) := by
    exact_mod_cast card_le_card hsub
  rw [hd, le_div_iff₀ hn]
  linarith only [hcard, overlap_card (R.filled p) (R.filled q), R.full p hp, R.full q hq]

private def holes (T : Table X) (i : X) : ℝ := (Fintype.card X - (T.dom i).card : ℕ)

private lemma holes_eq (T : Table X) (i : X) :
    holes T i = (Fintype.card X : ℝ) - (T.dom i).card :=
  Nat.cast_sub (card_le_univ _)

private def good (T : Table X) (θ : ℝ) : Finset X :=
  univ.filter fun i => holes T i ≤ θ / 16 * (Fintype.card X : ℝ)

private lemma mem_good {T : Table X} {θ : ℝ} {i : X} :
    i ∈ good T θ ↔ holes T i ≤ θ / 16 * (Fintype.card X : ℝ) := by simp [good]

/-- Every discarded row spends at least `(θ / 16) * n` of the total hole budget. -/
private lemma good_size [Nonempty X] (T : Table X) {θ : ℝ} (hθ : 0 < θ)
    (ht : (∑ i, holes T i) ≤ (θ / 100)^2 * (Fintype.card X : ℝ)^2) :
    (1 - θ) * (Fintype.card X : ℝ) ≤ (good T θ).card := by
  let n : ℝ := Fintype.card X
  let G := good T θ
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hcut : 0 < θ / 16 * n := by positivity
  have hbad (i : X) (hi : i ∈ Gᶜ) : θ / 16 * n ≤ holes T i :=
    le_of_lt (lt_of_not_ge fun h => mem_compl.mp hi (mem_good.mpr h))
  have hcount : (Gᶜ.card : ℝ) * (θ / 16 * n) ≤ θ * n * (θ / 16 * n) := calc
    _ = ∑ _i ∈ Gᶜ, θ / 16 * n := by simp
    _ ≤ ∑ i ∈ Gᶜ, holes T i := sum_le_sum hbad
    _ ≤ ∑ i, holes T i := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.cast_nonneg _)
    _ ≤ (θ / 100)^2 * n^2 := ht
    _ ≤ _ := by nlinarith only [sq_nonneg (θ * n)]
  have hc := (mul_le_mul_iff_left₀ hcut).mp hcount
  rw [card_compl, Nat.cast_sub (card_le_univ G)] at hc
  change n - (G.card : ℝ) ≤ θ * n at hc
  change (1 - θ) * n ≤ (G.card : ℝ)
  linarith only [hc]

private lemma good_full {T : Table X} {θ : ℝ} (hθ : 0 ≤ θ) {i : X} (hi : i ∈ good T θ) :
    (1 - θ) * (Fintype.card X : ℝ) ≤ (T.dom i).card := by
  have h := mem_good.mp hi
  rw [holes_eq] at h
  linarith only [h, mul_nonneg hθ (Nat.cast_nonneg (Fintype.card X) : (0 : ℝ) ≤ _)]

private lemma full_inter [Nonempty X] {θ : ℝ} (hθ : θ ≤ 1 / 1000) {A B : Finset X}
    (hA : (1 - θ) * (Fintype.card X : ℝ) ≤ A.card)
    (hB : (1 - θ) * (Fintype.card X : ℝ) ≤ B.card) : (A ∩ B).Nonempty := by
  have hn : 0 < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  apply card_pos.mp
  have hp : 0 < ((A ∩ B).card : ℝ) := by
    linarith only [overlap_card A B, hA, hB, hn, mul_le_mul_of_nonneg_right hθ hn.le]
  exact_mod_cast hp

private lemma exists_completion (T : Table X) (i : X) :
    ∃ p : Equiv.Perm X, ∀ x ∈ T.dom i, p x = T.entry i x := by
  obtain ⟨p, hp⟩ := Equiv.Perm.exists_extending_pair
    (fun x : T.dom i => (x : X)) (fun x : T.dom i => T.entry i x)
    Subtype.val_injective (fun a b hab => Subtype.ext (T.rowInj i a b a.property b.property hab))
  exact ⟨p, fun x hx => hp ⟨x, hx⟩⟩

private def complete (T : Table X) (i : X) : Equiv.Perm X := (exists_completion T i).choose

private lemma complete_on (T : Table X) (i x : X) (hx : x ∈ T.dom i) :
    complete T i x = T.entry i x := (exists_completion T i).choose_spec x hx

private def rel (T : Table X) (i j : X) : Equiv.Perm X := (complete T i)⁻¹ * complete T j

private lemma rel_apply (T : Table X) (i j x : X) :
    complete T i (rel T i j x) = complete T j x := by simp [rel, Equiv.Perm.mul_apply]

/-- A test of `u² = 1` can fail only if `x` or `u x` falls outside `D`.
The second exceptional set is a permutation image of the first. -/
private lemma square_bad (u : Equiv.Perm X) (D : Finset X)
    (h : ∀ x ∈ D, u x ∈ D → u (u x) = x) :
    hammingDist (fun x => (u * u) x) (fun x => (1 : Equiv.Perm X) x) ≤ 2 * Dᶜ.card := by
  let B := Dᶜ ∪ Dᶜ.map u.symm.toEmbedding
  calc
    _ ≤ B.card := by
      apply card_le_card
      intro x hx
      by_contra hxB
      have hxy : x ∈ D ∧ u x ∈ D := by simpa [B, mem_map_equiv, not_or] using hxB
      exact (mem_filter.mp hx).2 (h x hxy.1 hxy.2)
    _ ≤ Dᶜ.card + (Dᶜ.map u.symm.toEmbedding).card := card_union_le _ _
    _ = _ := by rw [card_map, two_mul]

/-- Set `u = πᵢ⁻¹ πⱼ`. The defining equality `πᵢ (u x) = πⱼ x` flips to
`πᵢ x = πⱼ (u x)` if both rows are filled at both points. -/
private lemma rel_square_le (T : Table X) (i j : X) :
    hd (rel T i j * rel T i j) 1 ≤ 2 * (holes T i + holes T j) / (Fintype.card X : ℝ) := by
  let u := rel T i j
  let D := T.dom i ∩ T.dom j
  have fix (x : X) (hx : x ∈ D) (hy : u x ∈ D) : u (u x) = x := by
    obtain ⟨hxi, hxj⟩ := mem_inter.mp hx
    obtain ⟨hyi, hyj⟩ := mem_inter.mp hy
    have he : T.entry i (u x) = T.entry j x := by
      rw [← complete_on T i _ hyi, ← complete_on T j _ hxj]
      exact rel_apply T i j x
    have hf := T.flip i j (u x) x hyi hxi hyj hxj he
    apply (complete T i).injective
    calc complete T i (u (u x)) = complete T j (u x) := rel_apply T i j _
         _ = complete T i x := by rw [complete_on T j _ hyj, complete_on T i _ hxi, hf]
  have hD : (Dᶜ.card : ℝ) ≤ holes T i + holes T j := by
    rw [card_compl, Nat.cast_sub (card_le_univ D), holes_eq, holes_eq]
    linarith only [overlap_card (T.dom i) (T.dom j)]
  unfold hd
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  calc
    _ ≤ 2 * (Dᶜ.card : ℝ) := by exact_mod_cast square_bad u D fix
    _ ≤ _ := by linarith only [hD]

private lemma good_square [Nonempty X] {T : Table X} {θ : ℝ} {i j : X}
    (hi : i ∈ good T θ) (hj : j ∈ good T θ) : hd (rel T i j * rel T i j) 1 ≤ θ / 4 := by
  refine (rel_square_le T i j).trans ((div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).mpr ?_)
  linarith only [mem_good.mp hi, mem_good.mp hj]

private lemma hd_square (u : Equiv.Perm X) : hd (u * u) 1 = hd u u⁻¹ := by
  simpa using hd_mul_left u u u⁻¹

/-- Compare `ab` to `a⁻¹b`, then to its inverse `b⁻¹a`, then to `ba`.
Thus only the three square defects of `a`, `a⁻¹b`, and `b` are charged. -/
private lemma commute_le_squares (a b : Equiv.Perm X) :
    hd (a * b) (b * a) ≤ hd (a * a) 1 + hd ((a⁻¹ * b) * (a⁻¹ * b)) 1 + hd (b * b) 1 := by
  calc
    _ ≤ hd (a * b) (b⁻¹ * a) + hd (b⁻¹ * a) (b * a) := hd_triangle _ _ _
    _ ≤ hd (a * b) (a⁻¹ * b) + hd (a⁻¹ * b) (b⁻¹ * a) + hd (b⁻¹ * a) (b * a) :=
      add_le_add (hd_triangle _ _ _) le_rfl
    _ = _ := by simp only [hd_square, mul_inv_rev, inv_inv, hd_mul_right, hd_comm b⁻¹ b]

private lemma good_commute [Nonempty X] {T : Table X} {θ : ℝ} (hθ : 0 ≤ θ) {r i j : X}
    (hr : r ∈ good T θ) (hi : i ∈ good T θ) (hj : j ∈ good T θ) :
    hd (rel T r i * rel T r j) (rel T r j * rel T r i) ≤ θ := by
  have h := commute_le_squares (rel T r i) (rel T r j)
  rw [show (rel T r i)⁻¹ * rel T r j = rel T i j by simp [rel, mul_assoc]] at h
  linarith only [h, good_square hr hi, good_square hi hj, good_square hr hj, hθ]

private lemma rel_col (T : Table X) (r i j x : X) (hi : x ∈ T.dom i) (hj : x ∈ T.dom j)
    (h : rel T r i x = rel T r j x) : i = j := by
  apply T.colInj i j x hi hj
  simpa only [rel_apply, complete_on T i x hi, complete_on T j x hj] using
    congrArg (complete T r) h

/-- A table with total hole density at most `(θ / 100)²` gives a row system
at tolerance `θ`. Its rows are the good completions, left-normalized by the
inverse completion of one good row. Their original domains are retained. -/
theorem table_to_rows [Nonempty X] (T : Table X) {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ ≤ 1 / 1000)
    (hholes : (∑ i, ((Fintype.card X - (T.dom i).card : ℕ) : ℝ)) ≤
      (θ / 100)^2 * (Fintype.card X : ℝ)^2) : Nonempty (RowSystem X θ) := by
  let G := good T θ
  have hsize : (1 - θ) * (Fintype.card X : ℝ) ≤ G.card := good_size T hθ0 hholes
  have hn : 0 < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hpos : (0 : ℝ) < G.card :=
    (mul_pos (by linarith only [hθ] : 0 < 1 - θ) hn).trans_le hsize
  obtain ⟨r, hr⟩ := card_pos.mp (Nat.cast_pos.mp hpos)
  let _ : Nonempty (↥G) := ⟨⟨r, hr⟩⟩
  -- The map to normalized permutations does not identify any good rows:
  -- they have a common retained column, where column injectivity applies.
  let e : ↥G ↪ Equiv.Perm X := ⟨fun i => rel T r i.val, by
    intro i j hij
    obtain ⟨x, hx⟩ := full_inter hθ (good_full hθ0.le i.property) (good_full hθ0.le j.property)
    obtain ⟨hxi, hxj⟩ := mem_inter.mp hx
    exact Subtype.ext (rel_col T r i j x hxi hxj (congrArg (fun p : Equiv.Perm X => p x) hij))⟩
  let row := Function.invFun e
  have row_e (i : ↥G) : row (e i) = i := Function.leftInverse_invFun e.injective i
  refine ⟨{
    S := univ.map e
    filled := fun p => T.dom (row p)
    size_lo := by simpa using hsize
    size_hi := by simpa using card_le_univ G
    full := ?_
    latin := ?_
    invol := ?_
    commute := ?_
  }⟩
  · intro s hs
    obtain ⟨i, _, rfl⟩ := mem_map.mp hs
    rw [row_e]
    exact good_full hθ0.le i.property
  · intro s hs t ht x hxs hxt heq
    obtain ⟨i, _, rfl⟩ := mem_map.mp hs
    obtain ⟨j, _, rfl⟩ := mem_map.mp ht
    rw [row_e] at hxs hxt
    exact congrArg e (Subtype.ext (rel_col T r i j x hxs hxt heq))
  · intro s hs
    obtain ⟨i, _, rfl⟩ := mem_map.mp hs
    exact (good_square hr i.property).trans (by linarith only [hθ0])
  · intro s hs t ht
    obtain ⟨i, _, rfl⟩ := mem_map.mp hs
    obtain ⟨j, _, rfl⟩ := mem_map.mp ht
    exact good_commute hθ0.le hr i.property j.property

end
end Erdos713.Latin
