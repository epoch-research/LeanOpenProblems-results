import Submission.CapQuotient

/-!
# Preparation under a hereditary three-halves bound

We first bound the number of edges meeting `X` using induced subgraphs on `X`
together with one block of at most `X.card` vertices. This lets us isolate the
high-degree vertices cheaply. Spanning peeling then supplies the lower degree
bound without changing the ambient order.
-/

namespace Cap713
open SimpleGraph Finset Filter

namespace Prepare

open scoped Classical in
/-- The unordered edges of `G` with at least one endpoint in `X`. -/
noncomputable def touchingEdges {V : Type*} [Fintype V] (G : SimpleGraph V)
    (X : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e ↦ ∃ x ∈ X, x ∈ e

@[simp] theorem mem_touchingEdges {V : Type*} [Fintype V] {G : SimpleGraph V}
    {X : Finset V} {e : Sym2 V} :
    e ∈ touchingEdges G X ↔ e ∈ G.edgeSet ∧ ∃ x ∈ X, x ∈ e := by
  simp [touchingEdges]

private lemma three_halves (m : ℕ) : (m : ℝ) ^ (3 / 2 : ℝ) = m * Real.sqrt m := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
    Real.rpow_add_of_nonneg (by positivity) (by norm_num) (by norm_num),
    Real.rpow_one, ← Real.sqrt_eq_rpow]

open scoped Classical in
private lemma inside_bound {n : ℕ} {W : Type*} {G : SimpleGraph (Fin n)}
    {F : SimpleGraph W} {C : ℝ}
    (hC : ∀ m : ℕ, (extremalNumber m F : ℝ) ≤ C * (m : ℝ) ^ (3 / 2 : ℝ))
    (hf : F.Free G) (S : Finset (Fin n)) :
    ((G.edgeFinset.filter fun e ↦ e.toFinset ⊆ S).card : ℝ) ≤
      C * S.card * Real.sqrt S.card := by
  have hi : F.Free (G.induce (S : Set (Fin n))) := fun hc ↦ hf (hc.trans ⟨Copy.induce G _⟩)
  have he := card_edgeFinset_le_extremalNumber hi
  rw [show Fintype.card (S : Set (Fin n)) = S.card from Fintype.card_coe S] at he
  rw [card_filter_edgeFinset_toFinset_subset]
  exact (Nat.cast_le.mpr he).trans (by simpa only [three_halves, mul_assoc] using hC S.card)

/-- The fibers of `x ↦ x / u` on `Fin n` are consecutive blocks of size at most `u`. -/
private def blockAt (n u k : ℕ) : Finset (Fin n) :=
  univ.filter fun x ↦ x.val / u = k

private lemma card_blockAt_le (n k : ℕ) {u : ℕ} (hu : 0 < u) : (blockAt n u k).card ≤ u := by
  calc
    _ ≤ (range u).card := by
      apply card_le_card_of_injOn (fun x : Fin n ↦ x.val % u)
      · exact fun x _ ↦ mem_range.mpr (Nat.mod_lt _ hu)
      · intro x hx y hy hxy
        have hx' : x.val / u = k := (mem_filter.mp hx).2
        have hy' : y.val / u = k := (mem_filter.mp hy).2
        change x.val % u = y.val % u at hxy
        apply Fin.ext
        calc
          _ = u * (x.val / u) + x.val % u := (Nat.div_add_mod _ _).symm
          _ = u * (y.val / u) + y.val % u := by rw [hx', hy', hxy]
          _ = _ := Nat.div_add_mod _ _
    _ = u := card_range _

/-- Hereditary interpolation: even counting *all* unordered edges touching `X`,
including its internal edges, the cost is at most `8 C n √|X|`. No restriction
`|X| ≤ n/2` is needed. -/
theorem card_touchingEdges_le {W : Type*} {F : SimpleGraph W} {C : ℝ} (hC : 0 < C)
    (hbound : ∀ m : ℕ, (extremalNumber m F : ℝ) ≤ C * (m : ℝ) ^ (3 / 2 : ℝ))
    {n : ℕ} (G : SimpleGraph (Fin n)) (hf : F.Free G) (X : Finset (Fin n)) :
    ((touchingEdges G X).card : ℝ) ≤ 8 * C * n * Real.sqrt X.card := by
  classical
  by_cases hX : X = ∅
  · simp [hX, touchingEdges]
  let u := X.card
  have hu : 0 < u := card_pos.mpr (nonempty_iff_ne_empty.mpr hX)
  have hun : u ≤ n := by simpa only [Fintype.card_fin] using X.card_le_univ
  let S := fun k ↦ X ∪ blockAt n u k
  let E := fun k ↦ G.edgeFinset.filter fun e ↦ e.toFinset ⊆ S k
  have cover : touchingEdges G X ⊆ (range (n / u + 1)).biUnion E := by
    intro e he
    obtain ⟨hG, x, hx, hxe⟩ := mem_touchingEdges.mp he
    obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp hxe
    refine mem_biUnion.mpr ⟨y.val / u, mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right y.isLt.le)), mem_filter.mpr ⟨mem_edgeFinset.mpr hG, ?_⟩⟩
    rw [Sym2.toFinset_mk_eq, Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨mem_union_left _ hx, mem_union_right _ (mem_filter.mpr ⟨mem_univ _, rfl⟩)⟩
  have piece (k : ℕ) : ((E k).card : ℝ) ≤ 4 * C * u * Real.sqrt u := by
    have hs : (S k).card ≤ 2 * u := by
      rw [two_mul]
      exact (card_union_le ..).trans (Nat.add_le_add_left (card_blockAt_le n k hu) u)
    have hs' : ((S k).card : ℝ) ≤ 2 * (u : ℝ) := by exact_mod_cast hs
    have hroot : Real.sqrt (S k).card ≤ 2 * Real.sqrt u := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      linarith
    calc
      ((E k).card : ℝ) ≤ C * (S k).card * Real.sqrt (S k).card := inside_bound hbound hf _
      _ ≤ C * (2 * (u : ℝ)) * (2 * Real.sqrt u) := by gcongr
      _ = _ := by ring
  have count : (n / u + 1) * u ≤ 2 * n := by
    rw [Nat.add_mul, Nat.one_mul, two_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self n u) hun
  calc
    ((touchingEdges G X).card : ℝ) ≤ ∑ k ∈ range (n / u + 1), ((E k).card : ℝ) := by
      exact_mod_cast (card_le_card cover).trans card_biUnion_le
    _ ≤ ∑ _k ∈ range (n / u + 1), 4 * C * u * Real.sqrt u := sum_le_sum fun k _ ↦ piece k
    _ = 4 * C * (((n / u + 1 : ℕ) : ℝ) * u) * Real.sqrt u := by simp; ring
    _ ≤ 4 * C * (2 * n) * Real.sqrt u := by
      apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact_mod_cast count
    _ = _ := by dsimp [u]; ring

private lemma delete_touching_adj {V : Type*} [Fintype V] {G : SimpleGraph V}
    {X : Finset V} {v w : V} :
    (G.deleteEdges (touchingEdges G X)).Adj v w ↔ G.Adj v w ∧ v ∉ X ∧ w ∉ X := by
  simp only [deleteEdges_adj, mem_coe, mem_touchingEdges, mem_edgeSet, Sym2.mem_iff]
  constructor
  · rintro ⟨hadj, h⟩
    exact ⟨hadj, fun hv ↦ h ⟨hadj, v, hv, Or.inl rfl⟩, fun hw ↦ h ⟨hadj, w, hw, Or.inr rfl⟩⟩
  · rintro ⟨hadj, hv, hw⟩
    refine ⟨hadj, ?_⟩
    rintro ⟨_, x, hx, rfl | rfl⟩
    · exact hv hx
    · exact hw hx

open scoped Classical in
private lemma card_after_delete {n : ℕ} (G : SimpleGraph (Fin n)) (X : Finset (Fin n)) :
    (G.deleteEdges (touchingEdges G X)).edgeFinset.card + (touchingEdges G X).card =
      G.edgeFinset.card := by
  rw [edgeFinset_deleteEdges]
  exact card_sdiff_add_card_eq_card fun e he ↦ mem_edgeFinset.mpr (mem_touchingEdges.mp he).1

open scoped Classical in
/-- Handshaking bounds the number of vertices above the upper cutoff. -/
private lemma high_card {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) (X : Finset (Fin n))
    {b C : ℝ} (hx : ∀ v ∈ X, b * Real.sqrt n ≤ G.degree v)
    (he : (G.edgeFinset.card : ℝ) ≤ C * (n : ℝ) ^ (3 / 2 : ℝ)) :
    b * X.card ≤ 2 * C * n := by
  rw [three_halves] at he
  apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr (show (0 : ℝ) < n by exact_mod_cast hn))
  calc
    b * X.card * Real.sqrt n = ∑ _v ∈ X, b * Real.sqrt n := by simp; ring
    _ ≤ ∑ v ∈ X, (G.degree v : ℝ) := sum_le_sum hx
    _ ≤ ∑ v, (G.degree v : ℝ) := sum_le_univ_sum_of_nonneg fun _ ↦ by positivity
    _ = 2 * (G.edgeFinset.card : ℝ) := by exact_mod_cast G.sum_degrees_eq_twice_card_edges
    _ ≤ _ := by linarith only [he]

open scoped Classical in
/-- Round a real lower threshold up. The cost per vertex is at most `q`, not
`q+1`, since the integer peeling lemma only charges `⌈q⌉₊ - 1`. -/
private lemma peel_real {n : ℕ} (Z : SimpleGraph (Fin n)) {q : ℝ} (hq : 0 < q) :
    ∃ Y : SimpleGraph (Fin n), Y ≤ Z ∧ RetainsOnSupport Y Z ∧
      (∀ v, 0 < Y.degree v → q ≤ (Y.degree v : ℝ)) ∧
      (Z.edgeFinset.card : ℝ) ≤ Y.edgeFinset.card + q * n := by
  obtain ⟨Y, hYZ, hret, hdeg, hcost⟩ := exists_spanning_active_core Z ⌈q⌉₊
  refine ⟨Y, hYZ, hret, fun v hv ↦ Nat.ceil_le.mp (hdeg v hv), ?_⟩
  have hround : ((⌈q⌉₊ - 1 : ℕ) : ℝ) ≤ q := by
    rw [Nat.cast_sub (Nat.ceil_pos.mpr hq), Nat.cast_one]
    linarith only [Nat.ceil_lt_add_one hq.le]
  have hs : Nat.card Z.support ≤ n := by
    simpa only [Nat.card_fin] using Nat.card_le_card_of_injective
      (Subtype.val : Z.support → Fin n) Subtype.val_injective
  calc
    (Z.edgeFinset.card : ℝ) ≤ Y.edgeFinset.card + ((⌈q⌉₊ - 1 : ℕ) : ℝ) * Nat.card Z.support := by
      exact_mod_cast hcost
    _ ≤ _ := add_le_add_right (mul_le_mul hround (Nat.cast_le.mpr hs) (by positivity) hq.le) _

open scoped Classical in
/-- Quantitative spanning preparation at every positive order. The choice
`b = 2 C / δ²` makes the high-degree set have size at most `δ² n`; its edges
cost at most `8 C δ n^(3/2)`, and peeling costs at most `a n^(3/2)` more.
Every edge between vertices of the final support is retained. -/
theorem spanning_core {W : Type*} {F : SimpleGraph W} {C : ℝ} (hC : 0 < C)
    (hbound : ∀ m : ℕ, (extremalNumber m F : ℝ) ≤ C * (m : ℝ) ^ (3 / 2 : ℝ))
    {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) {n : ℕ} (hn : 0 < n)
    (G : SimpleGraph (Fin n)) (hf : F.Free G) :
    ∃ Y : SimpleGraph (Fin n), Y ≤ G ∧ RetainsOnSupport Y G ∧
      (G.edgeFinset.card : ℝ) - (8 * C * δ + a) * (n : ℝ) ^ (3 / 2 : ℝ) ≤ Y.edgeFinset.card ∧
      (∀ v, (Y.degree v : ℝ) ≤ (2 * C / δ ^ 2) * Real.sqrt n) ∧
      (∀ v, 0 < Y.degree v → a * Real.sqrt n ≤ (Y.degree v : ℝ)) := by
  let b := 2 * C / δ ^ 2
  have hb : 0 < b := by dsimp [b]; positivity
  let X := univ.filter fun v ↦ b * Real.sqrt n < (G.degree v : ℝ)
  have he : (G.edgeFinset.card : ℝ) ≤ C * (n : ℝ) ^ (3 / 2 : ℝ) := by
    apply le_trans _ (hbound n)
    exact_mod_cast (by simpa only [Fintype.card_fin] using card_edgeFinset_le_extremalNumber hf :
      G.edgeFinset.card ≤ extremalNumber n F)
  have hu : (X.card : ℝ) ≤ δ ^ 2 * n := by
    apply (mul_le_mul_iff_right₀ hb).mp
    calc
      b * X.card ≤ 2 * C * n := high_card hn G X (fun v hv ↦ (mem_filter.mp hv).2.le) he
      _ = b * (δ ^ 2 * n) := by rw [← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hδ.ne')]
  have hroot : Real.sqrt X.card ≤ δ * Real.sqrt n := by
    simpa only [Real.sqrt_mul (sq_nonneg δ), Real.sqrt_sq hδ.le] using Real.sqrt_le_sqrt hu
  have hhigh : ((touchingEdges G X).card : ℝ) ≤ 8 * C * δ * (n : ℝ) ^ (3 / 2 : ℝ) := by
    calc
      _ ≤ 8 * C * n * Real.sqrt X.card := card_touchingEdges_le hC hbound G hf X
      _ ≤ 8 * C * n * (δ * Real.sqrt n) := by gcongr
      _ = _ := by rw [three_halves]; ring
  let Z := G.deleteEdges (touchingEdges G X)
  have hZG : Z ≤ G := G.deleteEdges_le _
  have outside {v : Fin n} (hv : v ∈ Z.support) : v ∉ X := by
    obtain ⟨w, hw⟩ := (Z.mem_support).mp hv
    exact (delete_touching_adj.mp hw).2.1
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨Y, hYZ, hret, hlow, hcost⟩ := peel_real Z (mul_pos ha (Real.sqrt_pos.mpr hn'))
  refine ⟨Y, hYZ.trans hZG, ?_, ?_, ?_, hlow⟩
  · intro v w hv hw hadj
    exact hret hv hw (delete_touching_adj.mpr
      ⟨hadj, outside (support_mono hYZ hv), outside (support_mono hYZ hw)⟩)
  · have hsplit : (Z.edgeFinset.card : ℝ) + (touchingEdges G X).card = G.edgeFinset.card := by
      exact_mod_cast card_after_delete G X
    rw [three_halves] at hhigh ⊢
    simp only [edgeFinset_card, ← Nat.card_eq_fintype_card] at hsplit hcost ⊢
    linarith only [hhigh, hsplit, hcost]
  · intro v
    by_cases hv : v ∈ Y.support
    · have hnot := outside (support_mono hYZ hv)
      have hle : (G.degree v : ℝ) ≤ b * Real.sqrt n :=
        le_of_not_gt fun h ↦ hnot (mem_filter.mpr ⟨mem_univ _, h⟩)
      exact (Nat.cast_le.mpr (degree_le_of_le (hYZ.trans hZG))).trans hle
    · rw [(Y.degree_eq_zero_iff_notMem_support v).mpr hv, Nat.cast_zero]
      exact mul_nonneg hb.le (Real.sqrt_nonneg _)

end Prepare

open scoped Classical in
/-- General fixed-template preparation. The constants do not depend on `n` or
on the host graph: one may take `a = ζ/2` and `b = 2 C / (ζ/(16 C))²`.
Degrees are relative to the original order `n`, including isolated vertices. -/
theorem general_preparation {W : Type*} {F : SimpleGraph W} {C : ℝ} (hC : 0 < C)
    (hbound : ∀ m : ℕ, (extremalNumber m F : ℝ) ≤ C * (m : ℝ) ^ (3 / 2 : ℝ))
    {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n), F.Free G →
      ∃ Y : SimpleGraph (Fin n), Y ≤ G ∧
        (G.edgeFinset.card : ℝ) - ζ * (n : ℝ) ^ (3 / 2 : ℝ) ≤ Y.edgeFinset.card ∧
        (∀ v, (Y.degree v : ℝ) ≤ b * Real.sqrt n) ∧
        (∀ v, 0 < Y.degree v → a * Real.sqrt n ≤ (Y.degree v : ℝ)) := by
  let δ := ζ / (16 * C)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have ha : 0 < ζ / 2 := by positivity
  have hsplit : 8 * C * δ + ζ / 2 = ζ := by dsimp [δ]; field_simp; ring
  refine ⟨ζ / 2, 2 * C / δ ^ 2, ha, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn G hf
  obtain ⟨Y, hYG, _, he, hu, hl⟩ := Prepare.spanning_core hC hbound ha hδ hn G hf
  exact ⟨Y, hYG, hsplit ▸ he, hu, hl⟩

end Cap713
