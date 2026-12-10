import Submission.Erdos713.SmallBooks

/-! # Simultaneous preparation for quotient pruning and integral lifting

The precision and room parameter are fixed **before** the bag size is selected.
The quotient is carried by the subtype of a finite subset in the host; no
allocation of cells outside that subtype is needed.
-/
open Finset SimpleGraph
open scoped BigOperators Classical
namespace Lac713.Stability
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Plane-order input with dense carrier cells in the integer form used for lifting. -/
def Bigs (G : SimpleGraph V) (K t q : ℕ) (δ : ℝ) : Prop :=
  ∃ I : Finset V, ∃ C : I → Finset V, ∃ Q : SimpleGraph I, ∃ _ : DecidableRel Q.Adj,
    (∀ ⦃i j x⦄, x ∈ C i → x ∈ C j → i=j) ∧
    (∀ i, t ≤ (C i).card + t/K) ∧
    (∀ i j, Q.Adj i j → (((C i) ×ˢ (C j)).filter fun z => ¬G.Adj z.1 z.2).card ≤ (t/K)^2) ∧
    (1-δ)*(q:ℝ)^2 ≤ Fintype.card I ∧ (Fintype.card I:ℝ) ≤ (1+δ)*(q:ℝ)^2 ∧
    (∀ i, (Q.degree i:ℝ) ≤ (1+δ)*q) ∧
    (1-δ)*(Fintype.card I:ℝ)*q ≤ ((∑ i, Q.degree i : ℕ):ℝ) ∧
    (pairDefect Q 1:ℝ) ≤ δ*(Fintype.card I:ℝ)^2

private lemma card_missing_product (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    ((A ×ˢ B).filter fun z => ¬G.Adj z.1 z.2).card = ∑ x ∈ A, (B.filter fun y => ¬G.Adj x y).card := by
  simp only [Finset.card_filter, Finset.sum_product]

/-- Enlarge `M` in advance to accommodate any positive error and any integer divisor. -/
theorem bigs_scales (K : ℕ) {δ : ℝ} (hδ : 0<δ) :
    ∃ M₀ : ℕ, 10000≤M₀ ∧ ∀ M : ℕ, M₀≤M → 32000 ≤ δ*(M:ℝ) ∧ 256*(K:ℝ)^2 ≤ M := by
  obtain ⟨m,hm⟩ := exists_nat_ge (max (32000/δ) (256*(K:ℝ)^2))
  refine ⟨max 10000 m, le_max_left _ _, ?_⟩
  intro M hM
  have hm' : (m:ℝ) ≤ M := by exact_mod_cast ((le_max_right _ _).trans hM : m ≤ M)
  have := max_le_iff.mp (hm.trans hm')
  exact ⟨by simpa [mul_comm δ] using (div_le_iff₀ hδ).mp this.1, this.2⟩

/-- Integer room and missing-edge bounds in every cell, with all quotient errors at most `δ`. -/
theorem bigs_of_bags (G : SimpleGraph V) {K t q M : ℕ} {δ : ℝ} (hk : 0<K) (hd : K∣t)
    (hM : 10000≤M) (hδ : 32000≤δ*(M:ℝ)) (hK : 256*(K:ℝ)^2 ≤ M) (h : Bags G M t q) :
    Bigs G K t q δ := by
  classical
  let e : ℝ := (M:ℝ)⁻¹
  have hMR : (10000:ℝ)≤M := by exact_mod_cast hM
  have hMp : 0<(M:ℝ) := by linarith only [hMR]
  have hkp : 0<(K:ℝ) := by exact_mod_cast hk
  have hku : 1≤(K:ℝ) := by exact_mod_cast hk
  have he : 0≤e := inv_nonneg.mpr hMp.le
  have hs : 32000*e≤δ := (mul_inv_le_iff₀ hMp).mpr hδ
  have hco : 64*e≤1 := (mul_inv_le_iff₀ hMp).mpr (by linarith only [hMR])
  have hK' : 256*e*((K:ℝ)^2)≤1 := by
    rw [show 256*e*(K:ℝ)^2=(256*(K:ℝ)^2)*(M:ℝ)⁻¹ by dsimp[e]; ring]
    exact (mul_inv_le_iff₀ hMp).mpr (by simpa only [one_mul] using hK)
  have hKr : 16*e*(K:ℝ) ≤ 1 := by
    apply le_trans _ hK'
    have hkn : 0 ≤ (K:ℝ)^2 - K := by nlinarith only [mul_nonneg hkp.le (sub_nonneg.mpr hku)]
    nlinarith only [mul_nonneg he hkn, mul_nonneg he hkp.le]
  obtain ⟨I,C,Q,instQ,hsep,-,hlo,hhi,hquot,hdeg,hrect⟩ := h
  refine ⟨I,C,Q,instQ,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i j x hxi hxj
    by_contra hij
    exact (Finset.disjoint_left.mp (hsep hij) hxi hxj)
  · intro i
    have h' : (1-16*e)*(t:ℝ) ≤ (C i).card := hlo i
    have hkr' := (le_div_iff₀ hkp).mpr hKr
    have hvol := mul_le_mul_of_nonneg_right hkr' (Nat.cast_nonneg (α:=ℝ) t)
    rw [show 1/(K:ℝ)*(t:ℝ)=(t:ℝ)/K by ring] at hvol
    have hc : (t:ℝ) ≤ (C i).card+(t:ℝ)/K := by linarith only [h',hvol]
    exact_mod_cast ((Nat.cast_div hd hkp.ne') ▸ hc : (t:ℝ)≤(C i).card+((t/K:ℕ):ℝ))
  · intro i j hij
    -- The materialized product uses Classical.propDecidable, irrespective of local instances.
    let dG : DecidableRel G.Adj := Classical.decRel _
    have hb (j : I) : ((C j).card:ℝ) ≤ 2*t := (hhi j).trans <|
      mul_le_mul_of_nonneg_right (by dsimp only [e] at hco; linarith only [hco]) (Nat.cast_nonneg _)
    have hh := rect_nonedges_le G (C i) (C j) (hrect i j hij)
    have hcast : ((∑ x ∈ C i, ((C j).filter fun y => ¬G.Adj x y).card : ℕ):ℝ) ≤ 256*e*(t:ℝ)^2 := by
      apply hh.trans
      calc
        _ ≤ 64*e*(2*t)*(2*t) := by gcongr <;> apply hb
        _ = _ := by ring
    have hle : 256*e*(t:ℝ)^2 ≤ ((t:ℝ)/K)^2 := by
      rw [div_pow, le_div_iff₀ (sq_pos_of_pos hkp)]
      convert mul_le_mul_of_nonneg_right hK' (sq_nonneg (t:ℝ)) using 1 <;> ring
    have hc := hcast.trans hle
    rw [← Nat.cast_div hd hkp.ne'] at hc
    rw [card_missing_product]
    exact_mod_cast hc
  · exact (mul_le_mul_of_nonneg_right (by dsimp only [e] at hs he; linarith only [hs,he]) (sq_nonneg _)).trans hquot.sizeLo
  · exact hquot.sizeHi.trans (mul_le_mul_of_nonneg_right (by dsimp only [e] at hs he; linarith only [hs,he]) (sq_nonneg _))
  · intro i
    exact (hdeg i).trans (mul_le_mul_of_nonneg_right (by dsimp only [e] at hs he; linarith only [hs,he]) (Nat.cast_nonneg _))
  · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by dsimp only [e] at hs he; linarith only [hs,he]) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)).trans hquot.volLo
  · exact hquot.codegL1.trans (mul_le_mul_of_nonneg_right (by dsimp only [e] at hs he; linarith only [hs,he]) (sq_nonneg _))

/-- Choose a book tolerance independent of all succeeding host sizes. The `t`-divisibility
modulus is fixed before `t`; in particular the lower bound for `q` imposes no congruence
restriction on `q`. -/
theorem bigs_of_small_books (K : ℕ) (hk : 0<K) {δ : ℝ} (hδ : 0<δ) :
    ∃ M : ℕ, 10000≤M ∧ ∃ ν : ℝ, 0<ν ∧ ν = ((M:ℝ)⁻¹)^200/2 ∧
    ∃ T : ℕ, ∀ t : ℕ, T≤t → K∣t → M^20∣t →
      ∃ q₀ : ℕ, ∀ q : ℕ, q₀≤q → ∀ (G : SimpleGraph (Fin (t*q^2))) [DecidableRel G.Adj],
      (∀ x y, G.Adj x y → ∀ {r : ℕ} (B : LinkBook G x y r), B.Strict → (r:ℝ) ≤ (2+ν)*t) →
      (1-ν)*(Fintype.card (Fin (t*q^2)):ℝ)*((t:ℝ)*q) ≤ degSum G → Bigs G K t q δ := by
  obtain ⟨M,hM,h⟩ := bigs_scales K hδ
  obtain ⟨hd,hK⟩ := h M le_rfl
  obtain ⟨ν,hν,hνe,T,hT⟩ := bags_of_small_books M hM
  refine ⟨M,hM,ν,hν,hνe,T,?_⟩
  intro t ht hdiv hdivM
  obtain ⟨q₀,hq₀⟩ := hT t ht hdivM
  refine ⟨q₀,?_⟩
  intro q hq G _ books vol
  exact bigs_of_bags G hk hdiv hM hd hK (hq₀ q hq G books vol)

end Lac713.Stability
