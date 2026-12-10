import Submission.Erdos713.BoolRect
/-! Rectangular partial Latin tables and exact accounting for their holes after padding. -/
namespace Erdos713.BoolNet
noncomputable section
open Finset Function
open scoped Classical

universe u v w

/-- A rectangular array of cells labelled in a third finite set; only the entries in
`good` are used. -/
structure RectTable (R : Type u) (C : Type v) (T : Type w) where
  val : R → C → T
  good : Finset (R × C)
  row_inj : ∀ {i j k}, (i,j) ∈ good → (i,k) ∈ good → val i j = val i k → j = k
  col_inj : ∀ {i j k}, (i,j) ∈ good → (k,j) ∈ good → val i j = val k j → i = k
  swap : ∀ {i i' j j'}, (i,j) ∈ good → (i',j') ∈ good → (i,j') ∈ good → (i',j) ∈ good →
    val i j = val i' j' → val i j' = val i' j

/-- Holes in a packed table are exactly the complement of its good-cell set. -/
theorem PartialLatin.holes_eq_count {X : Type*} [Fintype X] (t : PartialLatin X) :
    t.holes = ((univ.filter fun p : X × X ↦ ¬t.filled p.1 p.2).card : ℝ) /
        (Fintype.card X : ℝ)^2 := by
  simp only [PartialLatin.holes, avg, miss, ←sum_div, div_div, pow_two]
  congr 1
  rw [← Fintype.sum_prod_type' (fun i j ↦ if t.filled i j then (0:ℝ) else 1)]
  simpa only [ite_not] using Finset.sum_boole (R := ℝ) (fun p : X × X ↦ ¬ t.filled p.1 p.2) univ

/-- Embed rows, columns, and symbols in the same finite type. All good entries
retain their labels and multiplicity. -/
theorem RectTable.pad {R C T X : Type*} [Fintype X] [Nonempty R] [Nonempty C]
    (t : RectTable R C T) (eR : R ↪ X) (eC : C ↪ X) (eT : T ↪ X) :
    ∃ A : PartialLatin X, A.holes =
      (((Fintype.card X)^2 - t.good.card : ℕ) : ℝ) / (Fintype.card X : ℝ)^2 := by
  let g := t.good.map (eR.prodMap eC)
  let ir := Function.invFun eR
  let ic := Function.invFun eC
  have hR : LeftInverse ir eR := leftInverse_invFun eR.injective
  have hC : LeftInverse ic eC := leftInverse_invFun eC.injective
  have hp {i j : X} (h : (i,j) ∈ g) :
      (ir i, ic j) ∈ t.good ∧ eR (ir i) = i ∧ eC (ic j) = j := by
    obtain ⟨⟨r,c⟩, hrc, he⟩ := Finset.mem_map.mp h
    change (eR r, eC c) = (i,j) at he
    cases he
    simp only [hR r, hC c, hrc, and_self]
  let A : PartialLatin X := {
    val := fun i j ↦ eT (t.val (ir i) (ic j))
    filled := fun i j ↦ (i,j) ∈ g
    row_inj := by
      intro i j k hj hk hv
      rw [← (hp hj).2.2, ← (hp hk).2.2]
      exact congrArg eC (t.row_inj (hp hj).1 (hp hk).1 (eT.injective hv))
    col_inj := by
      intro i j k hi hk hv
      rw [← (hp hi).2.1, ← (hp hk).2.1]
      exact congrArg eR (t.col_inj (hp hi).1 (hp hk).1 (eT.injective hv))
    swap := by
      intro i i' j j' h1 h2 h3 h4 heq
      exact congrArg eT (t.swap (hp h1).1 (hp h2).1 (hp h3).1 (hp h4).1 (eT.injective heq)) }
  refine ⟨A, ?_⟩
  rw [PartialLatin.holes_eq_count]
  congr 2
  calc
    _ = (univ \ g).card := by apply congrArg Finset.card; ext p; simp [A]
    _ = _ := by rw [card_sdiff_of_subset (subset_univ g)]; simp [g, pow_two]

private noncomputable def embFin {n : ℕ} {Y : Type*} [Fintype Y] (h : Fintype.card Y ≤ n) : Y ↪ Fin n :=
  (Fintype.equivFin Y).toEmbedding.trans (Fin.castLEEmb h)

/-- Padding with empty cells loses exactly the deficit relative to the proposed square size. -/
theorem RectTable.pad_fin {R C T : Type*} [Fintype R] [Fintype C] [Fintype T] [Nonempty R]
    [Nonempty C] (t : RectTable R C T) {n : ℕ}
    (hr : Fintype.card R ≤ n) (hc : Fintype.card C ≤ n) (ht : Fintype.card T ≤ n) :
    ∃ A : PartialLatin (Fin n), A.holes = ((n^2 - t.good.card : ℕ) : ℝ) / (n : ℝ)^2 := by
  simpa only [Fintype.card_fin] using t.pad (embFin hr) (embFin hc) (embFin ht)


/-- Quantitative padding for an almost-full, almost-square array. -/
theorem RectLatin.pad {R C T : Type*} [Fintype R] [Fintype C] [Fintype T] [Nonempty R]
    [Nonempty C] [Nonempty T] (r : RectLatin R C T) (q : ℝ) (hq : 10^35 ≤ q)
    (hr : (Fintype.card R : ℝ) ∈ Set.Icc ((1-1/10^30)*q) ((1+1/10^30)*q))
    (hc : (Fintype.card C : ℝ) ∈ Set.Icc ((1-1/10^30)*q) ((1+1/10^30)*q))
    (ht : (Fintype.card T : ℝ) ∈ Set.Icc ((1-1/10^30)*q) ((1+1/10^30)*q))
    (hb : ((univ.filter fun rc : R × C ↦ ¬r.filled rc.1 rc.2).card : ℝ) ≤ q^2 / 10^29) :
    ∃ m : ℕ, 0 < m ∧ (1-1/100)*q ≤ m ∧ (m : ℝ) ≤ (1+1/100)*q ∧
      ∃ L : PartialLatin (Fin m), L.holes ≤ (1 : ℝ)/10^26 := by
  let t : RectTable R C T := {
    val := r.val
    good := univ.filter fun p : R × C ↦ r.filled p.1 p.2
    row_inj := by intro i j k hi hk he; exact r.row_inj (mem_filter.mp hi).2 (mem_filter.mp hk).2 he
    col_inj := by intro i j k hi hk he; exact r.col_inj (mem_filter.mp hi).2 (mem_filter.mp hk).2 he
    swap := by
      intro i i' j j' a b c d he
      exact r.swap (mem_filter.mp a).2 (mem_filter.mp b).2 (mem_filter.mp c).2 (mem_filter.mp d).2 he }
  let m := max (Fintype.card R) (max (Fintype.card C) (Fintype.card T))
  have hR : Fintype.card R ≤ m := le_max_left ..
  have hC : Fintype.card C ≤ m := le_trans (le_max_left ..) (le_max_right ..)
  have hT : Fintype.card T ≤ m := le_trans (le_max_right ..) (le_max_right ..)
  have hm : 0 < m := Fintype.card_pos.trans_le hR
  have hq' : 0 ≤ q := le_trans (by norm_num) hq
  have hmL : (1-1/10^30)*q ≤ (m : ℝ) := le_trans hr.1 (by exact_mod_cast hR)
  have hmU : (m : ℝ) ≤ (1+1/10^30)*q := by
    simp only [m, Nat.cast_max, max_le_iff]
    exact ⟨hr.2, hc.2, ht.2⟩
  obtain ⟨L, hL⟩ := t.pad_fin hR hC hT
  refine ⟨m, hm, le_trans ?_ hmL, le_trans hmU ?_, L, ?_⟩
  · exact mul_le_mul_of_nonneg_right (by norm_num) hq'
  · exact mul_le_mul_of_nonneg_right (by norm_num) hq'
  · have hs := @card_filter_add_card_filter_not (R × C) univ
        (fun rc ↦ r.filled rc.1 rc.2) _ _
    change t.good.card + _ = _ at hs
    simp only [Finset.card_univ, Fintype.card_prod] at hs
    have hnm : t.good.card ≤ m^2 := by
      simpa only [sq] using le_trans (show t.good.card ≤ Fintype.card R * Fintype.card C by omega)
        (Nat.mul_le_mul hR hC)
    have hip : (t.good.card : ℝ) + ((univ.filter fun rc : R × C ↦ ¬r.filled rc.1 rc.2).card : ℝ)
        = Fintype.card R * Fintype.card C := by exact_mod_cast hs
    have hlow0 : (0 : ℝ) ≤ (1-1/10^30)*q := mul_nonneg (by norm_num) hq'
    have hmr0 : (0 : ℝ) < m := by exact_mod_cast hm
    have hlow1 := mul_le_mul hr.1 hc.1 hlow0 (show (0 : ℝ) ≤ Fintype.card R by positivity)
    have hlow2 := mul_self_le_mul_self hlow0 hmL
    have hupp := mul_self_le_mul_self hmr0.le hmU
    rw [hL, Nat.cast_sub hnm, Nat.cast_pow]
    apply (div_le_iff₀ (sq_pos_of_pos hmr0)).2
    nlinarith [sq_nonneg q]

end
end Erdos713.BoolNet
