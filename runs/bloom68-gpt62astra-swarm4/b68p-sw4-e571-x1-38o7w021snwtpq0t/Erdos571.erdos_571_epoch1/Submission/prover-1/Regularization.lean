import Submission.RegPrune

/-! A density increment version of the Erdős–Simonovits almost-regular subgraph reduction. -/
namespace Erdos571.Reg
open Finset
open scoped BigOperators
variable {V : Type*}

lemma exists_subset_avg (S : Finset V) (f : V → ℝ) (k : ℕ) (hk : k ≤ S.card) :
    ∃ X ⊆ S, X.card = k ∧ (k : ℝ) * (∑ x ∈ S, f x) ≤ S.card * (∑ x ∈ X, f x) := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases hk.eq_or_lt with h | h
    · exact ⟨S, Subset.rfl, h.symm, by rw [h]⟩
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a, ha, hmin⟩ := S.exists_min_image f hne
    let B := S.erase a
    have hBc : B.card + 1 = S.card := Finset.card_erase_add_one ha
    have hBcr : (B.card : ℝ) + 1 = S.card := by exact_mod_cast hBc
    obtain ⟨X,hXB,hXk,hX⟩ := ih B (Finset.erase_ssubset ha) (show k ≤ B.card by omega)
    have hbound : (k : ℝ) * f a ≤ ∑ x ∈ X, f x := by
      have hx := Finset.sum_le_sum (s := X) (fun x hx => hmin x (Finset.erase_subset a S (hXB hx)))
      simpa [hXk] using hx
    have hscore : (∑ x ∈ B, f x) + f a = ∑ x ∈ S, f x := Finset.sum_erase_add S f ha
    exact ⟨X, hXB.trans (Finset.erase_subset _ _), hXk,
      by rw [← hscore, ← hBcr, mul_add, add_mul, one_mul]; linarith⟩

theorem cnt_mono (w : V → V → ℝ) (hn : ∀ x y, 0 ≤ w x y) {A B S T : Finset V}
    (hAS : A ⊆ S) (hBT : B ⊆ T) : cnt w A B ≤ cnt w S T := by
  calc cnt w A B ≤ cnt w A T := sum_le_sum (fun x _ => deg_mono w hn hBT x)
       _ ≤ cnt w S T := sum_le_sum_of_subset_of_nonneg hAS (fun x _ _ => deg_nonneg w hn T x)

lemma cnt_tail (w : V → V → ℝ) (hs : ∀ x y, w x y = w y x) (hn : ∀ x y, 0 ≤ w x y)
    (S X : Finset V) {ε M : ℝ} (he : 0 ≤ ε) (hM : 0 ≤ M)
    (hXS : X ⊆ S) (hd : ∀ Z ⊆ S, cnt w Z Z ≤ M * Z.card ^ (1+ε)) :
    cnt w X S ≤ S.card * (M * (2:ℝ) ^ (1+ε)) * X.card ^ ε := by
  classical
  by_cases hX : X = ∅
  · subst X
    simp only [cnt, sum_empty]
    positivity
  have hk : 0 < X.card := card_pos.mpr (nonempty_iff_ne_empty.mpr hX)
  have hkr : 0 < (X.card : ℝ) := by positivity
  obtain ⟨B,hBS,hBc,hB⟩ := exists_subset_avg S (deg w X) X.card (card_le_card hXS)
  change (X.card : ℝ) * cnt w S X ≤ S.card * cnt w B X at hB
  rw [cnt_comm w hs S X] at hB
  have hUB := hd (B ∪ X) (union_subset hBS hXS)
  have hC : ((B ∪ X).card : ℝ) ≤ 2 * X.card := by
    have := card_union_le B X
    rw [hBc] at this
    exact_mod_cast (show (B∪X).card ≤ 2*X.card by omega)
  have hBX : cnt w B X ≤ M * ((2:ℝ) * X.card) ^ (1+ε) := calc
    _ ≤ cnt w (B∪X) (B∪X) := cnt_mono w hn subset_union_left subset_union_right
    _ ≤ _ := hUB.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) hC (by linarith)) hM)
  apply (le_of_mul_le_mul_left (a:= (X.card : ℝ)) · hkr)
  calc
    (X.card : ℝ) * cnt w X S ≤ S.card * cnt w B X := hB
    _ ≤ S.card * (M * ((2:ℝ) * X.card) ^ (1+ε)) := by gcongr
    _ = _ := by
      rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg _), Real.rpow_add hkr, Real.rpow_one]
      ring

private lemma split_div (M s z : ℝ) (hs : s ≠ 0) : M / 8 * z = M * (s*z) / (8*s) := by
  field_simp

private lemma eight_cancel (v u n : ℝ) (hu : u ≠ 0) (hn : n ≠ 0) :
    v / (u*n) = 8 / u * (v/(8*n)) := by field_simp

theorem regularize_weighted (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ {V : Type*} (w : V → V → ℝ) (_hs : ∀ x y, w x y = w y x)
      (_hn : ∀ x y, 0 ≤ w x y) (U : Finset V) (C : ℝ) (_hC : 0 ≤ C),
      C * U.card ^ (1+ε) < cnt w U U →
      ∃ T ⊆ U, T.Nonempty ∧ ∃ d : ℝ, C / 8 * T.card ^ ε < d ∧
        ∀ x ∈ T, d ≤ deg w T x ∧ deg w T x ≤ K*d := by
  classical
  let F : ℝ := (2:ℝ) ^ (1+ε)
  have hF : 0 < F := Real.rpow_pos_of_pos (by norm_num) _
  let u : ℝ := (4*F) ^ (-1/ε)
  have hu : 0 < u := Real.rpow_pos_of_pos (by positivity) _
  have hue : u^ε * (4*F) = 1 := by
    dsimp [u]
    rw [← Real.rpow_mul (by positivity), div_mul_cancel₀ _ hε.ne', Real.rpow_neg_one,
      inv_mul_cancel₀ (by positivity)]
  refine ⟨8/u, by positivity, ?_⟩
  intro V w hs hn U C hC hden
  let score : Finset V → ℝ := fun Z => cnt w Z Z / (Z.card : ℝ) ^ (1+ε)
  have hUn : 0 < U.card := by
    by_contra! h
    have he : U = ∅ := card_eq_zero.mp (by omega)
    rw [he] at hden
    simp [cnt, Real.zero_rpow (show 1+ε ≠ 0 by linarith)] at hden
  have hCU : C < score U := (lt_div_iff₀ (Real.rpow_pos_of_pos (by positivity) _)).mpr hden
  obtain ⟨S,hSUP,hmax⟩ := U.powerset.exists_max_image score (powerset_nonempty U)
  have hSU : S ⊆ U := mem_powerset.mp hSUP
  let M := score S
  have hCM : C < M := hCU.trans_le (hmax U (mem_powerset_self _))
  have hMp : 0 < M := hC.trans_lt hCM
  have hSn : 0 < S.card := by
    by_contra! h
    have he : S = ∅ := card_eq_zero.mp (by omega)
    simp [M,score,he,cnt] at hMp
  have hSr : 0 < (S.card : ℝ) := by positivity
  have hcnt : cnt w S S = M * S.card ^ (1+ε) := ((div_eq_iff (Real.rpow_pos_of_pos hSr _).ne').mp rfl)
  have hV : 0 < cnt w S S := hcnt ▸ mul_pos hMp (Real.rpow_pos_of_pos hSr _)
  have hd : ∀ Z ⊆ S, cnt w Z Z ≤ M * Z.card ^ (1+ε) := by
    intro Z hZS
    rcases eq_empty_or_nonempty Z with rfl | hZ
    · rw [cnt,sum_empty]
      exact mul_nonneg hMp.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    · have hz := card_pos.mpr hZ
      exact (div_le_iff₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hz) _)).mp
        (hmax Z (mem_powerset.mpr (hZS.trans hSU)))
  let vol := cnt w S S
  let n : ℝ := S.card
  let bound := vol / (u*n)
  let X := S.filter (fun x => bound < deg w S x)
  have hX : X ⊆ S := filter_subset _ _
  have hXmass : X.card * bound ≤ vol := calc
    _ = ∑ _ ∈ X, bound := by simp
    _ ≤ cnt w X S := sum_le_sum (fun _ hx => (mem_filter.mp hx).2.le)
    _ ≤ vol := cnt_mono w hn hX Subset.rfl
  have hn' : 0 < n := hSr
  have hsize : (X.card : ℝ) ≤ u*n := by
    apply (le_of_mul_le_mul_right (a:=vol) · hV)
    dsimp only [bound] at hXmass
    rw [← mul_div_assoc, div_le_iff₀ (mul_pos hu hn')] at hXmass
    linarith only [hXmass]
  have htail : cnt w X S ≤ vol/4 := calc
    _ ≤ S.card * (M * F) * X.card ^ ε := cnt_tail w hs hn S X hε.le hMp.le hX hd
    _ ≤ n * (M*F) * (u*n) ^ ε := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) hsize hε.le) (mul_nonneg hn'.le (mul_nonneg hMp.le hF.le))
    _ = vol/4 := by
      rw [Real.mul_rpow hu.le hn'.le]
      dsimp only [vol]
      rw [hcnt, Real.rpow_add hSr, Real.rpow_one]
      dsimp only [n] at *
      linear_combination (norm := ring_nf) (S.card : ℝ) * M * (S.card : ℝ)^ε / 4 * hue
  have hloss := loss_le w hs hn hX
  change vol - _ ≤ _ at hloss
  let d := vol / (8*n)
  have hsn : ((S\X).card : ℝ) ≤ n := Nat.cast_le.mpr (card_le_card sdiff_subset)
  have hpr : 2 * d * (S\X).card < cnt w (S\X) (S\X) := by
    have hdpos : 0 < d := div_pos hV (mul_pos (by norm_num) hn')
    have ht : 2*d*n = vol/4 := by dsimp only [d]; field_simp [hn'.ne']; ring
    have ht' : 2*d*(S\X).card ≤ 2*d*n := mul_le_mul_of_nonneg_left hsn (mul_nonneg (by norm_num) hdpos.le)
    linarith only [ht,ht',hloss,htail,hV]
  obtain ⟨T,hT,hTne,hlo⟩ := exists_pruned w hs hn (S\X) d hpr
  have hTS : T ⊆ S := hT.trans sdiff_subset
  refine ⟨T,hTS.trans hSU,hTne,d,?_,fun x hx => ⟨hlo x hx,?_⟩⟩
  · have hTn : (T.card : ℝ) ≤ n := Nat.cast_le.mpr (card_le_card hTS)
    calc
      C / 8 * T.card ^ ε ≤ C / 8 * n ^ ε := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg _) hTn hε.le) (div_nonneg hC (by norm_num))
      _ < M / 8 * n ^ ε := mul_lt_mul_of_pos_right
        (div_lt_div_of_pos_right hCM (by norm_num)) (Real.rpow_pos_of_pos hn' _)
      _ = d := by
        dsimp only [d,vol,n]
        rw [hcnt,Real.rpow_add hSr,Real.rpow_one]
        exact split_div _ _ _ hSr.ne'
  · have hnX : x ∉ X := (mem_sdiff.mp (hT hx)).2
    have hb : deg w S x ≤ bound := by
      by_contra! hh
      exact hnX (mem_filter.mpr ⟨hTS hx,hh⟩)
    exact (deg_mono w hn hTS x).trans (hb.trans_eq (eight_cancel _ _ _ hu.ne' hn'.ne'))

open scoped Classical in
theorem regularize (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (C : ℝ) (_hC : 0 ≤ C), 4*C*(Fintype.card V : ℝ)^(1+ε) < G.edgeFinset.card →
      ∃ T : Finset V, T.Nonempty ∧ ∃ d : ℝ, C * T.card^ε < d ∧ ∀ x : T,
        d ≤ (G.induce (T : Set V)).degree x ∧ ((G.induce (T : Set V)).degree x : ℝ) ≤ K*d := by
  obtain ⟨K,hK,h_reg⟩ := regularize_weighted ε hε
  refine ⟨K,hK,?_⟩
  intro V _ G _ C hC hG
  have hscore : (8*C) * ((Finset.univ : Finset V).card : ℝ) ^ (1+ε) <
      cnt (wt G) Finset.univ Finset.univ := by
    rw [cnt_univ,card_univ]
    linarith only [hG]
  obtain ⟨T,_,hnT,d,hlo,hdeg⟩ := h_reg (wt G) (wt_symm G) (wt_nonneg G) _ _
    (show 0 ≤ 8*C by positivity) hscore
  refine ⟨T,hnT,d,?_,fun x => ?_⟩
  · linarith only [hlo]
  · simpa only [deg_wt_eq G T x] using hdeg x x.2

open SimpleGraph in
open scoped Classical in
theorem extremal_upper_of_regular (ε : ℝ) (hε : 0 < ε) {W : Type*} (H : SimpleGraph W)
    (hyp : ∀ K : ℝ, 0 < K → ∃ C : ℝ, 0 ≤ C ∧
      ∀ {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (d : ℝ), H.Free G → (∀ v, d ≤ G.degree v ∧ (G.degree v : ℝ) ≤ K*d) →
        d ≤ C*(Fintype.card V : ℝ)^ε) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ n : ℕ, (extremalNumber n H : ℝ) ≤ C₀*(n:ℝ)^(1+ε) := by
  obtain ⟨K,hK,hreg⟩ := regularize ε hε
  obtain ⟨C,hC,hypC⟩ := hyp K hK
  refine ⟨4*C, mul_nonneg (by norm_num) hC, fun n => ?_⟩
  rw [← Fintype.card_fin n]
  apply (extremalNumber_le_iff_of_nonneg H (by positivity)).mpr
  intro G _ hfree
  by_contra! hden
  obtain ⟨T,hT,d,hd,hdeg⟩ := hreg G C hC hden
  have : Nonempty T := Finset.nonempty_coe_sort.mpr hT
  have hfree' : H.Free (G.induce (T : Set (Fin n))) := fun h =>
    hfree (h.trans ⟨(Embedding.induce (T : Set (Fin n))).toCopy⟩)
  have hl := hypC _ d hfree' hdeg
  change d ≤ C * (Fintype.card T : ℝ)^ε at hl
  rw [Fintype.card_coe] at hl
  exact hd.not_ge hl

end Erdos571.Reg
