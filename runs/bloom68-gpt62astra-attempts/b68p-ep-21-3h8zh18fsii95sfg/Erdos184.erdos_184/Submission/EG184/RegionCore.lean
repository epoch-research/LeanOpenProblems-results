import Submission.EG184.RegionLayer

/-!
# Extracting an expanding core

Use `2 h |U| log₂ |U|` as the budget for *oriented* internal incidences. When
splitting a bad cut, its smaller shore has size at most half the original size,
so the drop in budget covers both orientations of the cut. A smallest part
with more incidences than its budget therefore has no bad cut.
-/

open SimpleGraph

namespace EG184

variable {V : Type*}

private theorem log_split {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a * Real.logb 2 a + b * Real.logb 2 b + min a b ≤ (a+b) * Real.logb 2 (a+b) := by
  have aux {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : x ≤ y) :
      x * Real.logb 2 x + y * Real.logb 2 y + x ≤ (x+y) * Real.logb 2 (x+y) := by
    have hx' := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
      (mul_pos (by norm_num : (0:ℝ) < 2) hx) (show 2*x ≤ x+y by linarith)
    rw [Real.logb_mul (by norm_num) hx.ne', Real.logb_self_eq_one (by norm_num)] at hx'
    have hy' := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) hy (show y ≤ x+y by linarith)
    linarith only [mul_le_mul_of_nonneg_left hx' hx.le, mul_le_mul_of_nonneg_left hy' hy.le]
  rcases le_total a b with hab | hba
  · simpa only [min_eq_left hab] using aux ha hb hab
  · rw [min_eq_right hba, add_comm a b, add_comm (a * _)]
    exact aux hb ha hba

private theorem cut_self_eq_zero_of_small (G : SimpleGraph V) {s : Finset V} (hs : s.card ≤ 1) :
    cut G s s = 0 := by
  classical
  apply Finset.card_filter_eq_zero_iff.mpr
  intro ⟨x,y⟩ h he
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp h
  have hxy : x = y := Finset.card_le_one_iff.mp hs hx hy
  exact G.irrefl (hxy ▸ he)

/-- A vertex set whose internal incidence count exceeds the splitting budget
contains a nontrivial `h`-expanding set. -/
theorem exists_expanding_core (G : SimpleGraph V) (U : Finset V) {h : ℝ} (hh : 0 ≤ h)
    (hU : 2*h*U.card*Real.logb 2 U.card < cut G U U) :
    ∃ K ⊆ U, 2 ≤ K.card ∧ h+1 ≤ (K.card : ℝ) ∧ ExpOn G K h := by
  classical
  let F := U.powerset.filter fun s ↦ 2*h*s.card*Real.logb 2 s.card < cut G s s
  have memF (s : Finset V) : s ∈ F ↔ s ⊆ U ∧ 2*h*s.card*Real.logb 2 s.card < cut G s s := by
    simp [F]
  obtain ⟨K,hKF,hmin⟩ := F.exists_min_image Finset.card ⟨U, (memF U).mpr ⟨fun _ h ↦ h,hU⟩⟩
  obtain ⟨hKU,hK⟩ := (memF K).mp hKF
  have hadd {s : Finset V} (hs : s ⊆ K) (hlt : s.card < K.card) :
      (cut G s s : ℝ) ≤ 2*h*s.card*Real.logb 2 s.card := by
    by_contra! hgt
    exact hlt.not_ge (hmin s ((memF s).mpr ⟨hs.trans hKU,hgt⟩))
  have hK2 : 2 ≤ K.card := by
    by_contra! hlt
    rw [cut_self_eq_zero_of_small G (by omega : K.card ≤ 1), Nat.cast_zero] at hK
    exact hK.not_ge (mul_nonneg (by positivity) (div_nonneg (Real.log_natCast_nonneg _) (Real.log_nonneg (by norm_num))))
  have he : ExpOn G K h := by
    intro a ha
    let b := K \ a
    by_contra! hbad
    change (cut G a b : ℝ) < h * (min a.card b.card : ℕ) at hbad
    have hpos : 0 < min a.card b.card := by
      by_contra! h0
      rw [Nat.le_zero.mp h0] at hbad
      simp at hbad
      exact (Nat.cast_nonneg (α := ℝ) _).not_gt hbad
    obtain ⟨hpa,hpb⟩ := lt_min_iff.mp hpos
    have hab : b.card + a.card = K.card := Finset.card_sdiff_add_card_eq_card ha
    have h1 := hadd ha (by omega)
    have h2 := hadd (s := b) Finset.sdiff_subset (show b.card < K.card by omega)
    have hcuts : cut G K K = cut G a a + cut G b b + 2 * cut G a b := by
      calc
        cut G K K = cut G b K + cut G a K := cut_split_left G ha K
        _ = _ := by
          rw [cut_split_right G ha b, cut_split_right G ha a]
          change cut G b b + cut G b a + (cut G a b + cut G a a) = _
          rw [cut_comm G b a]; omega
    have hcuts' : (cut G K K : ℝ) = cut G a a + cut G b b + 2 * cut G a b := by exact_mod_cast hcuts
    have hab' : (a.card : ℝ) + b.card = K.card := by exact_mod_cast (by omega : a.card + b.card = K.card)
    have hbudget := log_split (show (0:ℝ) < a.card by exact_mod_cast hpa)
      (show (0:ℝ) < b.card by exact_mod_cast hpb)
    rw [hab'] at hbudget
    rw [Nat.cast_min] at hbad
    linarith only [mul_le_mul_of_nonneg_left hbudget (show 0 ≤ 2*h by positivity),
      hcuts', h1, h2, hbad, hK]
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (by omega : 0 < K.card)
  have hxK : {x} ⊆ K := Finset.singleton_subset_iff.mpr hx
  have hcut := he {x} hxK
  have hc := Finset.card_sdiff_add_card_eq_card hxK
  rw [Finset.card_singleton] at hc hcut
  rw [min_eq_left (by omega), Nat.cast_one, mul_one, cut_singleton] at hcut
  have hdeg : h ≤ ((K \ {x}).card : ℝ) := hcut.trans (by exact_mod_cast card_nb_le G x _)
  refine ⟨K,hKU,hK2,?_,he⟩
  calc h+1 ≤ ((K \ {x}).card : ℝ) + 1 := by linarith only [hdeg]
       _ = K.card := by exact_mod_cast hc

open Classical in
theorem cut_univ_univ [Fintype V] (G : SimpleGraph V) :
    cut G Finset.univ Finset.univ = 2 * G.edgeFinset.card := by
  classical
  simpa only [cut_eq_sum_nb, nb, ← G.neighborFinset_eq_filter, G.card_neighborFinset_eq_degree]
    using G.sum_degrees_eq_twice_card_edges

open Classical in
/-- Dense input at the logarithmic threshold has a nontrivial expanding core
at rate `n/(log n)^10`. -/
theorem exists_dense_core [Fintype V] (G : SimpleGraph V) {n : ℕ} (hn : Fintype.card V = n)
    (hL : 4 < Real.log n) (hd : (n:ℝ)^2 ≤ G.edgeFinset.card * (Real.log n)^8) :
    ∃ K : Finset V, 2 ≤ K.card ∧ (n:ℝ) / (Real.log n)^10 + 1 ≤ K.card ∧
      ExpOn G K ((n:ℝ) / (Real.log n)^10) := by
  classical
  let L := Real.log n
  have hL0 : 0 < L := lt_trans (by norm_num) hL
  have hn0 : 0 < n := by by_contra! hz; norm_num [Nat.le_zero.mp hz] at hL
  have hc : 4 * ((n:ℝ)/L^10) * n * L < (G.edgeFinset.card : ℝ) := by
    calc
      _ = ((n:ℝ)^2/L^8) * (4/L) := by field_simp
      _ < ((n:ℝ)^2/L^8) * 1 := by gcongr; exact (div_lt_one hL0).mpr hL
      _ ≤ G.edgeFinset.card := by rw [mul_one]; exact (div_le_iff₀ (by positivity)).mpr hd
  have hlogb : Real.logb 2 n ≤ 2*L := by
    apply (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).mpr
    have htwo : (1:ℝ) ≤ 2 * Real.log 2 := by linarith only [Real.log_two_gt_d9]
    linarith only [mul_le_mul_of_nonneg_left htwo hL0.le]
  obtain ⟨K,_,hsize,hlarge,he⟩ := exists_expanding_core G Finset.univ
    (h := (n:ℝ)/L^10) (by positivity) (by
      rw [Finset.card_univ, hn, cut_univ_univ, Nat.cast_mul, Nat.cast_ofNat]
      calc
        2*((n:ℝ)/L^10)*n*Real.logb 2 n ≤ 2*((n:ℝ)/L^10)*n*(2*L) := by gcongr
        _ = 4*((n:ℝ)/L^10)*n*L := by ring
        _ < _ := by linarith only [hc, Nat.cast_nonneg (α := ℝ) G.edgeFinset.card])
  exact ⟨K,hsize,hlarge,he⟩

end EG184
