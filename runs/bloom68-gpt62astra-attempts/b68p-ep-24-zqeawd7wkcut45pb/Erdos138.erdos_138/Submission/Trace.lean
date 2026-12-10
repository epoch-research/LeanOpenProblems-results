import FormalConjecturesUtil

/-!
# Polynomial bounds for traces of cut tags and quadratic floors

We count joint outcomes of affine weak comparisons using Sauer--Shelah. If a
set of comparisons is shattered, its normals are linearly independent: for any
putative relation, realize the two complementary sign patterns of its coefficients
and subtract the two parameter vectors. This also handles points *on* cuts.

For torus traces we first reduce start and step modulo one. Testing all cuts
translated by the possible integer parts suffices: the extra cut at zero recovers
the integer part itself. For quadratic floors the tests are the integer thresholds
in the range of each bounded quadratic, linear in its three coefficients.
-/

namespace E138

/-- The cut points already passed at the fractional part of `x`, including equality. -/
noncomputable def cutTag (C : Finset ℝ) (x : ℝ) : Finset ℝ := C.filter (· ≤ Int.fract x)

private theorem shattered_card_le {ι : Type*} [DecidableEq ι] {d : ℕ}
    (v : ι → Fin d → ℝ) (u : ι → ℝ) (T : Finset (Finset ι))
    (hT : ∀ t ∈ T, ∃ x : Fin d → ℝ, ∀ i, i ∈ t ↔ u i ≤ v i ⬝ᵥ x)
    (s : Finset ι) (hs : T.Shatters s) : s.card ≤ d := by
  classical
  have realize (p : ι → Prop) : ∃ x : Fin d → ℝ, ∀ i ∈ s, u i ≤ v i ⬝ᵥ x ↔ p i := by
    obtain ⟨t, ht, he⟩ := hs (s.filter_subset p)
    obtain ⟨x, hx⟩ := hT t ht
    exact ⟨x, fun i hi => by simpa [hi, hx i] using (Finset.ext_iff.mp he i)⟩
  have hind : LinearIndepOn ℝ v (↑s : Set ι) := by
    apply linearIndepOn_finset_iff.mpr
    intro c hc
    obtain ⟨x, hx⟩ := realize (fun i => 0 < c i)
    obtain ⟨y, hy⟩ := realize (fun i => c i ≤ 0)
    have hpos (i : ι) (hi : i ∈ s) (hci : c i ≠ 0) :
        0 < c i * ((v i ⬝ᵥ x) - (v i ⬝ᵥ y)) := by
      rcases lt_or_gt_of_ne hci with hn | hp
      · have h₁ := lt_of_not_ge (mt (hx i hi).mp (not_lt_of_ge hn.le))
        exact mul_pos_of_neg_of_neg hn (sub_neg.mpr (h₁.trans_le ((hy i hi).mpr hn.le)))
      · have h₂ := lt_of_not_ge (mt (hy i hi).mp (not_le_of_gt hp))
        exact mul_pos hp (sub_pos.mpr (h₂.trans_le ((hx i hi).mpr hp)))
    have hn (i : ι) (hi : i ∈ s) : 0 ≤ c i * ((v i ⬝ᵥ x) - (v i ⬝ᵥ y)) := by
      by_cases hci : c i = 0
      · simp [hci]
      · exact (hpos i hi hci).le
    have he := congrArg (fun w : Fin d → ℝ => w ⬝ᵥ (x - y)) hc
    simp only [sum_dotProduct, smul_dotProduct, smul_eq_mul, zero_dotProduct] at he
    simp only [dotProduct_sub] at he
    intro i hi
    by_contra hci
    exact (hpos i hi hci).ne' ((Finset.sum_eq_zero_iff_of_nonneg hn).mp he i hi)
  simpa using LinearIndependent.fintype_card_le_finrank hind

private theorem sum_choose_le (m k : ℕ) :
    (∑ i ∈ Finset.range (k + 1), m.choose i) ≤ (m + 1) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    calc
      _ ≤ (m + 1) ^ k + (m + 1) ^ k * m := by
        apply Nat.add_le_add ih
        apply (Nat.choose_le_pow _ _).trans
        rw [pow_succ]
        gcongr
        omega
      _ = _ := by ring

/-- Passing to any output determined by the affine comparisons costs no more traces. -/
private theorem affine_cover {ι σ β : Type*} [Fintype ι] [Nonempty β] {d : ℕ}
    (v : ι → Fin d → ℝ) (u : ι → ℝ) (param : σ → Fin d → ℝ) (out : σ → β)
    (det : ∀ a b, (∀ i, u i ≤ v i ⬝ᵥ param a ↔ u i ≤ v i ⬝ᵥ param b) → out a = out b) :
    ∃ S : Finset β, S.card ≤ (Fintype.card ι + 1) ^ d ∧ ∀ a, out a ∈ S := by
  classical
  let hits (a : σ) := Finset.univ.filter (fun i => u i ≤ v i ⬝ᵥ param a)
  let T : Finset (Finset ι) := Finset.univ.filter (fun t => ∃ a, hits a = t)
  have hT (t : Finset ι) (ht : t ∈ T) : ∃ x : Fin d → ℝ, ∀ i, i ∈ t ↔ u i ≤ v i ⬝ᵥ x := by
    obtain ⟨a, rfl⟩ := (Finset.mem_filter.mp ht).2
    exact ⟨param a, fun i => by simp [hits]⟩
  have hd : T.vcDim ≤ d :=
    Finset.sup_le fun s hs => shattered_card_le v u T hT s (Finset.mem_shatterer.mp hs)
  have hcard : T.card ≤ (Fintype.card ι + 1) ^ d := calc
    T.card ≤ T.shatterer.card := T.card_le_card_shatterer
    _ ≤ ∑ k ∈ Finset.Iic T.vcDim, (Fintype.card ι).choose k := T.card_shatterer_le_sum_vcDim
    _ ≤ (Fintype.card ι + 1) ^ T.vcDim := by rw [← Nat.range_succ_eq_Iic]; exact sum_choose_le _ _
    _ ≤ _ := Nat.pow_le_pow_right (by omega) hd
  have hf : out.FactorsThrough hits := by
    intro a b hab
    apply det
    intro i
    simpa [hits] using (Finset.ext_iff.mp hab i)
  obtain ⟨decode, he⟩ := (Function.factorsThrough_iff out).mp hf
  refine ⟨T.image decode, Finset.card_image_le.trans hcard, fun a => ?_⟩
  exact Finset.mem_image.mpr ⟨hits a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, rfl⟩,
    (congrFun he a).symm⟩

private theorem floor_eq_of_tests (I : Finset ℤ) {x y : ℝ} (hx : ⌊x⌋ ∈ I) (hy : ⌊y⌋ ∈ I)
    (h : ∀ n ∈ I, (n : ℝ) ≤ x ↔ (n : ℝ) ≤ y) : ⌊x⌋ = ⌊y⌋ :=
  le_antisymm (Int.le_floor.mpr ((h _ hx).mp (Int.floor_le _)))
    (Int.le_floor.mpr ((h _ hy).mpr (Int.floor_le _)))

private theorem fract_ap_repr (a b : ℝ) (n : ℕ) :
    Int.fract (a + (n : ℝ) * b) = Int.fract (Int.fract a + (n : ℝ) * Int.fract b) := by
  rw [← Int.fract_add_intCast (Int.fract a + (n : ℝ) * Int.fract b) (⌊a⌋ + (n : ℤ) * ⌊b⌋)]
  congr 1
  push_cast
  simp only [Int.fract]
  ring

private theorem ap_repr_floor_mem {l : ℕ} (a b : ℝ) (i : Fin l) :
    ⌊Int.fract a + (i.val : ℝ) * Int.fract b⌋ ∈ Finset.Icc (0 : ℤ) l := by
  refine Finset.mem_Icc.mpr ⟨Int.floor_nonneg.mpr ?_, Int.floor_le_iff.mpr ?_⟩
  · exact add_nonneg (Int.fract_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (Int.fract_nonneg _))
  · have hi : (i.val : ℝ) ≤ l := by exact_mod_cast i.isLt.le
    have hm : (i.val : ℝ) * Int.fract b ≤ i.val := by
      simpa using mul_le_mul_of_nonneg_left (Int.fract_lt_one b).le (Nat.cast_nonneg i.val)
    push_cast
    linarith [Int.fract_lt_one a]

private theorem cutTag_eq_of_tests (C : Finset ℝ) (I : Finset ℤ) {x y : ℝ}
    (hx : ⌊x⌋ ∈ I) (hy : ⌊y⌋ ∈ I)
    (h : ∀ n ∈ I, ∀ c ∈ insert 0 C, (n : ℝ) + c ≤ x ↔ (n : ℝ) + c ≤ y) :
    cutTag C x = cutTag C y := by
  have hf := floor_eq_of_tests I hx hy fun n hn => by
    simpa using h n hn 0 (Finset.mem_insert_self _ _)
  ext c
  simp only [cutTag, Finset.mem_filter]
  by_cases hc : c ∈ C
  · simp only [hc, true_and, Int.fract, ← hf, le_sub_iff_add_le]
    simpa only [add_comm] using h ⌊x⌋ hx c (Finset.mem_insert_of_mem hc)
  · simp [hc]

/-- All scalar torus AP traces of a fixed set of cuts fit into a single finite set,
with quadratic dependence on the number of cuts and quartic dependence on length. -/
theorem exists_cutTag_traces (C : Finset ℝ) (l : ℕ) :
    ∃ S : Finset (Fin l → Finset ℝ), S.card ≤ ((C.card + 1) * (l + 1) ^ 2) ^ 2 ∧
      ∀ a b : ℝ, (fun i : Fin l => cutTag C (a + (i.val : ℝ) * b)) ∈ S := by
  classical
  let I := Finset.Icc (0 : ℤ) (l : ℤ)
  let D := insert 0 C
  let τ := Fin l × ↥I × ↥D
  let v (q : τ) : Fin 2 → ℝ := ![1, (q.1.val : ℝ)]
  let u (q : τ) : ℝ := (q.2.1.val : ℝ) + q.2.2.val
  let param (p : ℝ × ℝ) : Fin 2 → ℝ := ![Int.fract p.1, Int.fract p.2]
  let r (p : ℝ × ℝ) (i : Fin l) := Int.fract p.1 + (i.val : ℝ) * Int.fract p.2
  let out (p : ℝ × ℝ) (i : Fin l) := cutTag C (r p i)
  have det (p q : ℝ × ℝ)
      (h : ∀ j, u j ≤ v j ⬝ᵥ param p ↔ u j ≤ v j ⬝ᵥ param q) : out p = out q := by
    funext i
    apply cutTag_eq_of_tests C I (ap_repr_floor_mem p.1 p.2 i) (ap_repr_floor_mem q.1 q.2 i)
    intro n hn c hc
    simpa [u, v, param] using h (i, ⟨n, hn⟩, ⟨c, hc⟩)
  obtain ⟨S, hS, hmem⟩ := affine_cover v u param out det
  have hI : I.card = l + 1 := by
    dsimp only [I]
    rw [Int.card_Icc]
    omega
  have hm : Fintype.card τ + 1 ≤ (C.card + 1) * (l + 1) ^ 2 := by
    simp only [τ, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, hI, D]
    calc
      _ ≤ l * ((l + 1) * (C.card + 1)) + 1 := by
        gcongr
        exact Finset.card_insert_le 0 C
      _ ≤ _ := by ring_nf; omega
  refine ⟨S, hS.trans (Nat.pow_le_pow_left hm _), fun a b => ?_⟩
  have he : (fun i : Fin l => cutTag C (a + (i.val : ℝ) * b)) = out (a, b) := by
    funext i
    change cutTag C (a + (i.val : ℝ) * b) = cutTag C (Int.fract a + (i.val : ℝ) * Int.fract b)
    unfold cutTag
    rw [fract_ap_repr a b i.val]
  rw [he]
  exact hmem (a, b)

private theorem quadratic_abs_bound {A B E : ℝ} (P l : ℕ) (i : Fin l)
    (hA : |A| ≤ (P : ℝ)) (hB : |B| ≤ (P : ℝ)) (hE : |E| ≤ (P : ℝ)) :
    |A + B * (i.val : ℝ) + E * (i.val : ℝ) ^ 2| ≤ (P : ℝ) * ((l : ℝ) + 1) ^ 2 := by
  have hi : (i.val : ℝ) ≤ l := by exact_mod_cast i.isLt.le
  calc
    _ ≤ |A + B * (i.val : ℝ)| + |E * (i.val : ℝ) ^ 2| := abs_add_le ..
    _ ≤ |A| + |B * (i.val : ℝ)| + |E * (i.val : ℝ) ^ 2| := add_le_add_left (abs_add_le ..) _
    _ = |A| + |B| * (i.val : ℝ) + |E| * (i.val : ℝ) ^ 2 := by simp [abs_mul]
    _ ≤ (P : ℝ) + (P : ℝ) * l + (P : ℝ) * (l : ℝ) ^ 2 := by gcongr
    _ ≤ _ := by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) P) (Nat.cast_nonneg (α := ℝ) l)]

/-- All floor traces of quadratics with coefficients in `[-P,P]` fit into a
single finite set, with cubic dependence on `P` and ninth-power dependence on length. -/
theorem exists_quadraticFloor_traces (P l : ℕ) :
    ∃ S : Finset (Fin l → ℤ), S.card ≤ (2 * (P + 1) * (l + 1) ^ 3) ^ 3 ∧
      ∀ A B E : ℝ, |A| ≤ (P : ℝ) → |B| ≤ (P : ℝ) → |E| ≤ (P : ℝ) →
        (fun i : Fin l => ⌊A + B * (i.val : ℝ) + E * (i.val : ℝ) ^ 2⌋) ∈ S := by
  classical
  let K := P * (l + 1) ^ 2
  let I := Finset.Icc (-(K : ℤ)) (K : ℤ)
  let τ := Fin l × ↥I
  let W := {p : Fin 3 → ℝ // ∀ j, |p j| ≤ (P : ℝ)}
  let v (q : τ) : Fin 3 → ℝ := ![1, (q.1.val : ℝ), (q.1.val : ℝ) ^ 2]
  let u (q : τ) := (q.2.val : ℝ)
  let r (p : W) (i : Fin l) := p.1 0 + p.1 1 * (i.val : ℝ) + p.1 2 * (i.val : ℝ) ^ 2
  let out (p : W) (i : Fin l) := ⌊r p i⌋
  have hr (p : W) (i : Fin l) : ⌊r p i⌋ ∈ I := by
    have h := abs_le.mp (quadratic_abs_bound P l i (p.2 0) (p.2 1) (p.2 2))
    refine Finset.mem_Icc.mpr ⟨Int.le_floor.mpr ?_, Int.floor_le_iff.mpr ?_⟩
    · simpa [K, r] using h.1
    · simpa [K, r] using h.2.trans_lt (lt_add_one _)
  have det (p q : W) (h : ∀ j, u j ≤ v j ⬝ᵥ p.1 ↔ u j ≤ v j ⬝ᵥ q.1) : out p = out q := by
    funext i
    apply floor_eq_of_tests I (hr p i) (hr q i)
    intro n hn
    simpa [r, v, u, dotProduct, Fin.sum_univ_three, mul_comm] using h (i, ⟨n, hn⟩)
  obtain ⟨S, hS, hmem⟩ := affine_cover v u (fun p : W => p.1) out det
  have hI : I.card = 2 * K + 1 := by
    dsimp only [I]
    rw [Int.card_Icc]
    omega
  have hm : Fintype.card τ + 1 ≤ 2 * (P + 1) * (l + 1) ^ 3 := by
    simp only [τ, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, hI, K]
    ring_nf
    omega
  refine ⟨S, hS.trans (Nat.pow_le_pow_left hm _), fun A B E hA hB hE => ?_⟩
  let p : W := ⟨![A, B, E], fun j => by fin_cases j <;> assumption⟩
  exact hmem p

end E138
