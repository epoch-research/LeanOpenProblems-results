import FormalConjecturesUtil

/-! Finite almost-regularization at the exponent 3/2. -/

namespace Erdos713.BoolNet

open Finset
open scoped BigOperators Classical

/-- Some fixed-cardinality subset retains at least its fair share of any real weight. -/
theorem exists_subset_card_average {α : Type*} (S : Finset α) (k : ℕ)
    (hk : k ≤ S.card) (w : α → ℝ) :
    ∃ T ⊆ S, T.card = k ∧
      (k:ℝ) * (∑ x ∈ S, w x) ≤ (S.card:ℝ) * ∑ x ∈ T, w x := by
  classical
  obtain ⟨T,hT,hmax⟩ := (S.powersetCard k).exists_max_image (fun T ↦ ∑ x ∈ T, w x)
    (powersetCard_nonempty.mpr hk)
  obtain ⟨hTS,hTk⟩ := mem_powersetCard.mp hT
  refine ⟨T,hTS,hTk,?_⟩
  have hex (x) (hx : x ∈ S \ T) (y) (hy : y ∈ T) : w x ≤ w y := by
    obtain ⟨hxs,hxt⟩ := mem_sdiff.mp hx
    have hxe : x ∉ T.erase y := fun h ↦ hxt (erase_subset _ _ h)
    have hz := hmax (insert x (T.erase y)) (mem_powersetCard.mpr
      ⟨insert_subset hxs ((erase_subset _ _).trans hTS), by
        rw [card_insert_of_notMem hxe, ← hTk]; exact card_erase_add_one hy⟩)
    rw [sum_insert hxe] at hz
    linarith [sum_erase_add T w hy]
  have hf (x) (hx : x ∈ S \ T) : (T.card:ℝ) * w x ≤ ∑ y ∈ T, w y := by
    simpa using (sum_le_sum (fun y hy ↦ hex x hx y hy))
  have hcross := sum_le_sum hf
  rw [← mul_sum] at hcross
  simp only [sum_const, nsmul_eq_mul] at hcross
  have hcard : ((S \ T).card:ℝ) + T.card = S.card := by
    exact_mod_cast card_sdiff_add_card_eq_card hTS
  rw [← hTk, ← sum_sdiff (f := w) hTS, ← hcard]
  linarith

/-- Real-valued number of neighbors in a given vertex set. -/
noncomputable def degreeIn {α : Type*} (G : SimpleGraph α) (s : Finset α) (v : α) : ℝ :=
  ∑ w ∈ s, if G.Adj v w then 1 else 0

/-- Number of oriented edges with initial vertex in `s` and terminal vertex in `t`. -/
noncomputable def cutCount {α : Type*} (G : SimpleGraph α) (s t : Finset α) : ℝ :=
  ∑ v ∈ s, degreeIn G t v

/-- Internal edge count with both orientations. -/
noncomputable abbrev arcCount {α : Type*} (G : SimpleGraph α) (s : Finset α) : ℝ := cutCount G s s

variable {α : Type*} (G : SimpleGraph α)

lemma degreeIn_nonneg (s : Finset α) (v : α) : 0 ≤ degreeIn G s v :=
  sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num

lemma degreeIn_le_card (s : Finset α) (v : α) : degreeIn G s v ≤ s.card := by
  classical
  calc
    _ ≤ ∑ _w ∈ s, (1:ℝ) := sum_le_sum fun _ _ ↦ by split_ifs <;> norm_num
    _ = _ := by simp

lemma degreeIn_mono {s t : Finset α} (hst : s ⊆ t) (v : α) : degreeIn G s v ≤ degreeIn G t v :=
  sum_le_sum_of_subset_of_nonneg hst fun _ _ _ ↦ by split_ifs <;> norm_num

lemma cutCount_nonneg (s t : Finset α) : 0 ≤ cutCount G s t :=
  sum_nonneg fun v _ ↦ degreeIn_nonneg G t v

lemma cutCount_symm (s t : Finset α) : cutCount G s t = cutCount G t s := by
  classical
  unfold cutCount degreeIn
  rw [sum_comm]
  exact sum_congr rfl fun v hv ↦ sum_congr rfl fun w hw ↦ by rw [G.adj_comm]

lemma cutCount_mono {s s' t t' : Finset α} (hs : s ⊆ s') (ht : t ⊆ t') :
    cutCount G s t ≤ cutCount G s' t' := by
  calc
    _ ≤ cutCount G s t' := sum_le_sum fun v _ ↦ degreeIn_mono G ht v
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs fun v _ _ ↦ degreeIn_nonneg G t' v

lemma arcCount_le_card_sq (s : Finset α) : arcCount G s ≤ (s.card:ℝ)^2 := by
  calc
    _ ≤ ∑ _v ∈ s, (s.card:ℝ) := sum_le_sum fun v _ ↦ degreeIn_le_card G s v
    _ = _ := by simp [sq]

lemma arcCount_sdiff (s h : Finset α) (hsub : h ⊆ s) :
    arcCount G s ≤ arcCount G (s \ h) + 2 * cutCount G h s := by
  classical
  have h1 : cutCount G (s \ h) s + cutCount G h s = arcCount G s :=
    sum_sdiff hsub
  have h2 : arcCount G (s \ h) + cutCount G h (s \ h) = cutCount G s (s \ h) :=
    sum_sdiff hsub
  rw [cutCount_symm G (s \ h) s] at h1
  have h3 := cutCount_mono G (s := h) (s' := h) (t := s \ h) (t' := s) Subset.rfl sdiff_subset
  linarith

lemma arcCount_erase [DecidableEq α] (s : Finset α) (v : α) (hv : v ∈ s) :
    arcCount G (s.erase v) + 2 * degreeIn G s v = arcCount G s := by
  classical
  have h1 : cutCount G (s.erase v) s + degreeIn G s v = arcCount G s :=
    sum_erase_add s _ hv
  have h2 : arcCount G (s.erase v) + degreeIn G (s.erase v) v = cutCount G s (s.erase v) :=
    sum_erase_add s _ hv
  have hz : degreeIn G (s.erase v) v = degreeIn G s v := sum_erase s (by simp : (if G.Adj v v then (1:ℝ) else 0) = 0)
  rw [hz] at h2
  rw [cutCount_symm G (s.erase v) s] at h1
  linarith

lemma degreeIn_eq_card (s : Finset α) (v : α) :
    degreeIn G s v = ((s.filter fun w ↦ G.Adj v w).card:ℝ) := by
  classical
  simp [degreeIn, sum_boole]

lemma arcCount_univ [Fintype α] :
    arcCount G (univ : Finset α) = 2 * (G.edgeFinset.card:ℝ) := by
  classical
  have h (v : α) : degreeIn G (univ:Finset α) v = (G.degree v : ℝ) := by
    rw [degreeIn_eq_card, ← G.neighborFinset_eq_filter, G.card_neighborFinset_eq_degree]
  simp_rw [arcCount, cutCount, h]
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

private lemma high_cut_numerics {h m u p e : ℝ} (hh : 0 < h) (_hm : 0 < m)
    (hu : 0 ≤ u) (_hp : 0 ≤ p) (he : 0 ≤ e) (hs : 8192*h ≤ m)
    (havg : h*u ≤ m*p) (hmax : p^4*m^5 ≤ e^4*(2*h)^5) : 4*u ≤ e := by
  have hpow := pow_le_pow_left₀ (mul_nonneg hh.le hu) havg 4
  have hmul := calc
    (4*u)^4 * (32*h^5) = (h*u)^4*(8192*h) := by ring
    _ ≤ (m*p)^4*m := mul_le_mul hpow hs (by positivity) (by positivity)
    _ = p^4*m^5 := by ring
    _ ≤ e^4*(2*h)^5 := hmax
    _ = e^4*(32*h^5) := by ring
  exact le_of_pow_le_pow_left₀ (n := 4) (by norm_num) he
    ((mul_le_mul_iff_left₀ (by positivity : 0 < 32*h^5)).mp hmul)

private lemma sqrt_dense_pow {n m e c : ℝ} (hn : 0 < n) (hm : 0 < m)
    (hmn : m ≤ n) (hc : 0 < c) (he : 0 < e) (hesize : e ≤ m^2)
    (h : (c*n*√n)^4*m^5 ≤ e^4*n^5) : c^4*n ≤ m^3 ∧ c*√m ≤ e/m := by
  have rform (x : ℝ) (hx : 0 ≤ x) : (c*x*√x)^4 = c^4*x^6 := by
    calc
      _ = c^4*x^4*((√x)^2)^2 := by ring
      _ = _ := by rw [Real.sq_sqrt hx]; ring
  rw [rform n hn.le] at h
  have h1 : c^4*n*m^5 ≤ e^4 := (mul_le_mul_iff_left₀ (pow_pos hn 5)).mp (by linarith)
  have h2 := pow_le_pow_left₀ he.le hesize 4
  have h3 : c^4*n ≤ m^3 := (mul_le_mul_iff_left₀ (pow_pos hm 5)).mp (by linarith)
  refine ⟨h3, (le_div_iff₀ hm).mpr ?_⟩
  rw [mul_right_comm]
  apply le_of_pow_le_pow_left₀ (n := 4) (by norm_num) he.le
  rw [rform m hm.le]
  calc
    _ = (c^4*m)*m^5 := by ring
    _ ≤ (c^4*n)*m^5 := by gcongr
    _ ≤ _ := h1

/-- A dense finite set has a polynomial-sized induced subset with uniformly comparable degrees.
The input uses the oriented edge count; `arcCount_univ` gives the usual edge-count form. -/
theorem regularize_dense_set (S : Finset α) (hnS : S.Nonempty) (c : ℝ) (hc : 0 < c)
    (hden : c * (S.card:ℝ) * √(S.card:ℝ) ≤ arcCount G S) :
    ∃ U ⊆ S, ∃ d : ℝ, U.Nonempty ∧ c * √(U.card:ℝ) ≤ d ∧
      c^4 * (S.card:ℝ) ≤ (32768 * (U.card:ℝ))^3 ∧
      ∀ v ∈ U, d/8 ≤ degreeIn G U v ∧ degreeIn G U v ≤ 8192*d := by
  classical
  let sD (A : Finset α) := (arcCount G A)^4 / (A.card:ℝ)^5
  obtain ⟨W,hWS0,hWmax⟩ := S.powerset.exists_max_image sD
    ⟨S, mem_powerset.mpr Subset.rfl⟩
  have hWS : W ⊆ S := mem_powerset.mp hWS0
  let n : ℝ := S.card
  let m : ℝ := W.card
  let e := arcCount G W
  let d := e / m
  have hn : 0 < n := by dsimp [n]; exact_mod_cast card_pos.mpr hnS
  have hposS : 0 < arcCount G S := lt_of_lt_of_le (mul_pos (mul_pos hc hn) (Real.sqrt_pos.mpr hn)) hden
  have hsd : 0 < sD S := div_pos (pow_pos hposS 4) (pow_pos hn 5)
  have hwd := hsd.trans_le (hWmax S (mem_powerset.mpr Subset.rfl))
  have hm : 0 < m := by
    by_contra! bad
    have hm0 : m = 0 := le_antisymm bad (by dsimp [m]; positivity)
    simp [sD, show (W.card:ℝ) = 0 from hm0] at hwd
  have he : 0 < e := by
    rcases eq_or_lt_of_le (cutCount_nonneg G W W) with h|h
    · simp [sD, ← h] at hwd
    · exact h
  have hd : 0 < d := div_pos he hm
  have hdE : d*m = e := div_mul_cancel₀ _ hm.ne'
  have hmq (A : Finset α) (hA : A ⊆ S) : (arcCount G A)^4*m^5 ≤ e^4*(A.card:ℝ)^5 := by
    by_cases hA0 : A = ∅
    · simp [hA0,arcCount,cutCount]
    · exact (div_le_div_iff₀ (pow_pos (by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr hA0)) 5)
        (pow_pos hm 5)).mp (hWmax A (mem_powerset.mpr hA))
  have hac : c^4*n ≤ m^3 ∧ c*√m ≤ d := sqrt_dense_pow hn hm (by dsimp [m,n]; exact_mod_cast card_le_card hWS)
    hc he (arcCount_le_card_sq G W) ((mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity : 0 ≤ c*n*√n) hden 4) (pow_nonneg hm.le 5)).trans
      (hmq S Subset.rfl))
  let H := W.filter (fun v ↦ 8192*d < degreeIn G W v)
  have hHW : H ⊆ W := filter_subset ..
  have hcut : 4 * cutCount G H W ≤ e := by
    by_cases Hnone : H = ∅
    · simpa [Hnone,cutCount] using he.le
    let h : ℝ := H.card
    have hpos : 0 < h := by dsimp [h]; exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr Hnone)
    have hsmall : 8192*h ≤ m := by
      apply (mul_le_mul_iff_left₀ hd).mp
      calc
        _ = ∑ _ ∈ H, (8192*d) := by simp [h]; ring
        _ ≤ cutCount G H W := sum_le_sum fun v hv ↦ (mem_filter.mp hv).2.le
        _ ≤ e := cutCount_mono G hHW Subset.rfl
        _ = _ := by linarith only [hdE]
    obtain ⟨Z,hZW,hcard,hZ⟩ := exists_subset_card_average W H.card (card_le_card hHW) (degreeIn G H)
    let P := H ∪ Z
    have hPW : P ⊆ W := union_subset hHW hZW
    have hPsize : (P.card:ℝ) ≤ 2*h := by
      have := card_union_le H Z
      rw [hcard] at this
      dsimp [P,h]; exact_mod_cast (by omega : (H ∪ Z).card ≤ 2 * H.card)
    have havg : h * cutCount G H W ≤ m * arcCount G P := by
      rw [cutCount_symm G H W]
      exact hZ.trans (mul_le_mul_of_nonneg_left
        (cutCount_mono G (show Z ⊆ P from subset_union_right) (show H ⊆ P from subset_union_left)) hm.le)
    exact high_cut_numerics hpos hm (cutCount_nonneg G H W) (cutCount_nonneg G P P) he.le hsmall havg
      ((hmq P (hPW.trans hWS)).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hPsize 5) (pow_nonneg he.le 4)))
  let T := W \ H
  have hTW : T ⊆ W := sdiff_subset
  have htlarge : e / 2 ≤ arcCount G T := by
    have h := arcCount_sdiff G W H hHW
    change e ≤ arcCount G T + 2 * cutCount G H W at h
    linarith
  have hmaxDeg {v} (hv : v ∈ T) : degreeIn G W v ≤ 8192*d := by
    obtain ⟨hw,hn⟩ := mem_sdiff.mp hv
    by_contra! hbad
    exact hn (mem_filter.mpr ⟨hw,hbad⟩)
  let score (A : Finset α) := arcCount G A - d*(A.card:ℝ)/4
  obtain ⟨U,hu0,hopt⟩ := T.powerset.exists_max_image score ⟨T,mem_powerset.mpr Subset.rfl⟩
  have huT : U ⊆ T := mem_powerset.mp hu0
  have huW := huT.trans hTW
  have hUsc : e / 4 ≤ score U := by
    refine le_trans ?_ (hopt T (mem_powerset.mpr Subset.rfl))
    have ht : (T.card:ℝ) ≤ m := by dsimp [m]; exact_mod_cast card_le_card hTW
    dsimp [score]
    have := mul_le_mul_of_nonneg_left ht hd.le
    linarith
  have harc : e/4 ≤ arcCount G U := by
    have h := hUsc
    dsimp [score] at h
    linarith [show 0 ≤ d * (U.card:ℝ) by positivity]
  have hUne : U.Nonempty := by
    by_contra! h
    simp [h,arcCount,cutCount] at harc
    linarith
  have hub (v) (hv : v ∈ U) : degreeIn G U v ≤ 8192*d :=
    (degreeIn_mono G huW v).trans (hmaxDeg (huT hv))
  have hcardU : m ≤ 32768*(U.card:ℝ) := by
    have hbig := sum_le_sum hub
    simp only [sum_const, nsmul_eq_mul] at hbig
    change arcCount G U ≤ (U.card:ℝ) * (8192*d) at hbig
    apply (mul_le_mul_iff_left₀ hd).mp
    linarith
  refine ⟨U,huW.trans hWS,d,hUne,(mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (by dsimp [m]; exact_mod_cast card_le_card huW)) hc.le).trans hac.2,
    hac.1.trans (pow_le_pow_left₀ hm.le hcardU 3),fun v hv ↦ ⟨?_,hub v hv⟩⟩
  have h := hopt (U.erase v) (mem_powerset.mpr ((erase_subset _ _).trans huT))
  dsimp [score] at h
  have hcard : ((U.erase v).card:ℝ) + 1 = U.card := by exact_mod_cast card_erase_add_one hv
  have her := arcCount_erase G U v hv
  nlinarith only [her, h, congrArg (fun x : ℝ ↦ d*x) hcard]

lemma degreeIn_induce (s : Finset α) (v : s) :
    degreeIn G s v = ((G.induce (s : Set α)).degree v:ℝ) := by
  classical
  calc
    _ = ∑ w : s, if G.Adj v.val w.val then (1:ℝ) else 0 :=
      sum_subtype s (fun _ ↦ Iff.rfl) _
    _ = _ := by
      rw [sum_boole, ← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
      rfl

/-- Ordinary graph version of `regularize_dense_set`. The degree scale `d` is within a
fixed factor of every degree, and `|U|` is at least a fixed multiple of `n^(1/3)`. -/
theorem almost_regular_induced {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 0 < n) (c : ℝ)
    (hc : 0 < c) (hdense : c * n * √(n:ℝ) ≤ 2 * (G.edgeFinset.card:ℝ)) :
    ∃ U : Finset (Fin n), ∃ d : ℝ, U.Nonempty ∧ c * √(U.card:ℝ) ≤ d ∧
      c^4 * n ≤ (32768 * (U.card:ℝ))^3 ∧
      ∀ v : U, d/8 ≤ ((G.induce (U : Set (Fin n))).degree v:ℝ) ∧
        ((G.induce (U : Set (Fin n))).degree v:ℝ) ≤ 8192*d := by
  classical
  let _ : NeZero n := ⟨hn.ne'⟩
  obtain ⟨U,-,d,hUne,hsize,hpoly,hdeg⟩ := regularize_dense_set G univ univ_nonempty c hc (by
    simpa only [Finset.card_univ, Fintype.card_fin, arcCount_univ] using hdense)
  refine ⟨U,d,hUne,hsize,by simpa only [Finset.card_univ, Fintype.card_fin] using hpoly,fun v ↦ ?_⟩
  rw [← degreeIn_induce]
  exact hdeg v v.prop

end Erdos713.BoolNet
