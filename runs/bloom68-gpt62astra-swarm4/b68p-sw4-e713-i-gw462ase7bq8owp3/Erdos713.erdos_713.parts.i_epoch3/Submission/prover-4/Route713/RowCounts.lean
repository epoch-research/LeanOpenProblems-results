import Submission.Route713.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! # Counts of rows with many neighbors in a prescribed set

Count the incidences from `R` first by their endpoint in `R`, then by the row `z`.
After discarding rows below the threshold, use the rectangle bound in the heavy
case and the maximum degree bound in the light case.
-/

namespace Route713

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The row incidences on `Z` count exactly the ordered edges from `R` to `Z`. -/
theorem sum_card_near_eq_edgeCount (R Z : Finset V) :
    ∑ z ∈ Z, (near G R z).card = Rect.edgeCount G R Z := by
  rw [Rect.edgeCount_eq_sum]
  refine sum_congr rfl fun z _ => congrArg Finset.card ?_
  ext w
  simp only [mem_near, mem_filter, G.adj_comm z w]

/-- Over all rows, each vertex in `R` contributes its full degree. -/
theorem sum_card_near_eq_sum_degree (R : Finset V) :
    ∑ z : V, (near G R z).card = ∑ w ∈ R, G.degree w := by
  rw [sum_card_near_eq_edgeCount, Rect.edgeCount_comm, ← sum_card_near_eq_edgeCount]
  simp only [near, ← G.neighborFinset_eq_filter, card_neighborFinset_eq_degree]

/-- No single row can contribute more incidences than its degree. -/
theorem card_near_le_degree (R : Finset V) (z : V) : (near G R z).card ≤ G.degree z :=
  card_le_card fun w hw => (G.mem_neighborFinset z w).2 ((mem_near G).1 hw).2

/-- A uniform lower degree bound on `R` gives a lower bound on total row mass. -/
theorem card_mul_le_sum_card_near {R : Finset V} {δ : ℕ} (hδ : ∀ w ∈ R, δ ≤ G.degree w) :
    R.card * δ ≤ ∑ z : V, (near G R z).card := by
  rw [sum_card_near_eq_sum_degree]
  simpa only [nsmul_eq_mul, Nat.cast_id] using R.card_nsmul_le_sum (G.degree ·) δ hδ

/-- Discarding rows with fewer than `t` incidences costs at most `|V| * t`. -/
theorem sum_card_near_le_edgeCount_add (R : Finset V) (t : ℕ) :
    ∑ z : V, (near G R z).card ≤
      Rect.edgeCount G R (univ.filter fun z => t ≤ (near G R z).card) + Fintype.card V * t := by
  let f (z : V) := (near G R z).card
  let L := univ.filter fun z => ¬ t ≤ f z
  have hL : ∑ z ∈ L, f z ≤ Fintype.card V * t := calc
    _ ≤ L.card * t := by
      simpa only [nsmul_eq_mul, Nat.cast_id] using
        L.sum_le_card_nsmul f t (fun z hz => (lt_of_not_ge (mem_filter.mp hz).2).le)
    _ ≤ _ := Nat.mul_le_mul_right _ L.card_le_univ
  calc
    _ = (∑ z ∈ univ.filter (fun z => t ≤ f z), f z) + ∑ z ∈ L, f z :=
      (sum_filter_add_sum_filter_not univ (fun z => t ≤ f z) f).symm
    _ ≤ _ := add_le_add (sum_card_near_eq_edgeCount G R _).le hL

/-- For both choices `(a,b)` of row-size and incidence exponents, the loss
`|V| * M^b` is at most `|R| * M^501`. At least that much mass also survives. -/
private theorem retained_mass {M a b : ℕ} (hM : 16 ≤ M) (hn : Fintype.card V ≤ M ^ 1024)
    {R : Finset V} (hδ : ∀ w ∈ R, M ^ 502 ≤ G.degree w) (hR : M ^ a ≤ R.card)
    (hab : 1024 + b ≤ a + 501) :
    R.card * M ^ 501 ≤ Rect.edgeCount G R (univ.filter fun z => M ^ b ≤ (near G R z).card) := by
  have hloss : Fintype.card V * M ^ b ≤ R.card * M ^ 501 := calc
    _ ≤ M ^ 1024 * M ^ b := Nat.mul_le_mul_right _ hn
    _ = M ^ (1024 + b) := (pow_add ..).symm
    _ ≤ M ^ (a + 501) := pow_le_pow_right' (by omega : 1 ≤ M) hab
    _ = M ^ a * M ^ 501 := pow_add ..
    _ ≤ _ := Nat.mul_le_mul_right _ hR
  have htwice : R.card * M ^ 501 + R.card * M ^ 501 ≤ R.card * M ^ 502 := calc
    _ = R.card * M ^ 501 * 2 := (mul_two _).symm
    _ ≤ R.card * M ^ 501 * M := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by rw [pow_succ M 501, mul_assoc]
  have htotal := (card_mul_le_sum_card_near G hδ).trans (sum_card_near_le_edgeCount_add G R (M ^ b))
  omega

/-- Cancel `r²` if `q ≤ r`, or `r` if `r ≤ q`, in the rectangle inequality. -/
private theorem heavy_size_of_sq {M r q : ℕ} (hM : 0 < M) (hr : M ^ 756 ≤ r)
    (hs : (r * M ^ 501) ^ 2 ≤ M * (max r q) ^ 2 * min r q) : M ^ 867 ≤ q := by
  have hrpos : 0 < r := (pow_pos hM _).trans_le hr
  rcases le_total q r with hqr | hrq
  · rw [max_eq_left hqr, min_eq_right hqr] at hs
    have hc : (M ^ 501) ^ 2 ≤ M * q := by
      apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hrpos)).mp
      calc
        r ^ 2 * (M ^ 501) ^ 2 = (r * M ^ 501) ^ 2 := (mul_pow ..).symm
        _ ≤ _ := hs
        _ = _ := by ac_rfl
    apply (mul_le_mul_iff_right₀ hM).mp
    refine le_trans ?_ hc
    rw [← pow_succ', ← pow_mul]
    exact pow_le_pow_right₀ hM (by decide)
  · rw [max_eq_right hrq, min_eq_left hrq, mul_pow] at hs
    have hc : r * (M ^ 501) ^ 2 ≤ M * q ^ 2 := by
      apply (mul_le_mul_iff_left₀ hrpos).mp
      calc
        r * (M ^ 501) ^ 2 * r = r ^ 2 * (M ^ 501) ^ 2 := by rw [sq r]; ac_rfl
        _ ≤ _ := hs
    have hsq : (M ^ 867) ^ 2 ≤ q ^ 2 := by
      apply (mul_le_mul_iff_right₀ hM).mp
      calc
        M * (M ^ 867) ^ 2 ≤ M ^ 756 * (M ^ 501) ^ 2 := by
          rw [← pow_mul, ← pow_succ', ← pow_mul, ← pow_add]
          exact pow_le_pow_right₀ hM (by decide)
        _ ≤ r * (M ^ 501) ^ 2 := Nat.mul_le_mul_right _ hr
        _ ≤ _ := hc
    exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp hsq

/-- A heavy row set yields at least `M^867` vertices incident to `M²` of its members.
No upper degree bound is needed in this case. -/
theorem heavy_row_count {M : ℕ} (hM : 16 ≤ M) (hn : Fintype.card V ≤ M ^ 1024)
    (hrect : Rect.RectBound G (M : ℝ)) {R : Finset V} (hδ : ∀ w ∈ R, M ^ 502 ≤ G.degree w)
    (hR : M ^ 756 ≤ R.card) :
    M ^ 867 ≤ (univ.filter fun z => M ^ 2 ≤ (near G R z).card).card := by
  let Q := univ.filter fun z => M ^ 2 ≤ (near G R z).card
  have hE : R.card * M ^ 501 ≤ Rect.edgeCount G R Q := retained_mass G hM hn hδ hR (by decide)
  have hsq : (Rect.edgeCount G R Q) ^ 2 ≤ M * (max R.card Q.card) ^ 2 * min R.card Q.card := by
    exact_mod_cast hrect R Q
  exact heavy_size_of_sq (by omega) hR ((Nat.pow_le_pow_left hE 2).trans hsq)

/-- The exceptional vertices at a fixed hub number at most `M^701`: the division
in the rectangle tail estimate contributes precisely `M^(1 + 3*513 - 2*420) = M^700`. -/
theorem exceptional_card_le_pow701 {M : ℕ} (hM : 16 ≤ M) (hrect : Rect.RectBound G (M : ℝ))
    (hΔ : ∀ z, G.degree z ≤ M ^ 513) (h : V) :
    (Rect.exceptional G h (M ^ 420 : ℕ)).card ≤ M ^ 701 := by
  have hm : 1 < (M : ℝ) := by exact_mod_cast (show 1 < M by omega)
  have hm0 : 0 < (M : ℝ) := zero_lt_one.trans hm
  have hlarge : (M : ℝ) * (M : ℝ) ^ 513 < ((M : ℝ) ^ 420) ^ 2 := by
    rw [← pow_succ', ← pow_mul]
    exact pow_lt_pow_right₀ hm (by decide)
  have hdiv : (M : ℝ) * ((M : ℝ) ^ 513) ^ 3 / ((M : ℝ) ^ 420) ^ 2 = (M : ℝ) ^ 700 := by
    apply (div_eq_iff (by positivity)).2
    ring
  rw [Nat.cast_pow M 420]
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_pow M 701]
  calc
    _ ≤ _ := Rect.exceptional_card_le G hrect hm0.le (by positivity) hlarge
      (fun z => by exact_mod_cast hΔ z) h
    _ = (M : ℝ) ^ 513 + (M : ℝ) ^ 700 := by rw [hdiv]
    _ ≤ (M : ℝ) ^ 700 + (M : ℝ) ^ 700 := add_le_add_left (pow_le_pow_right₀ hm.le (by decide)) _
    _ = 2 * (M : ℝ) ^ 700 := (two_mul _).symm
    _ ≤ (M : ℝ) * (M : ℝ) ^ 700 := by gcongr; exact_mod_cast (show 2 ≤ M by omega)
    _ = _ := (pow_succ' (M : ℝ) 700).symm

/-- For a light row set, many vertices have `M^440` incidences even after
removing the hub itself and all its exceptional vertices. -/
theorem light_row_count {M : ℕ} (hM : 16 ≤ M) (hn : Fintype.card V ≤ M ^ 1024)
    (hΔ : ∀ z, G.degree z ≤ M ^ 513) (hrect : Rect.RectBound G (M : ℝ))
    {R : Finset V} (hδ : ∀ w ∈ R, M ^ 502 ≤ G.degree w) (hR : M ^ 1005 ≤ R.card) (h : V) :
    M ^ 867 ≤ (univ.filter fun z => z ≠ h ∧ z ∉ Rect.exceptional G h (M ^ 420 : ℕ) ∧
      M ^ 440 ≤ (near G R z).card).card := by
  let Q := univ.filter fun z => M ^ 440 ≤ (near G R z).card
  let B := insert h (Rect.exceptional G h (M ^ 420 : ℕ))
  have hpos : 0 < M := by omega
  -- Pay for each surviving row at the maximum degree before deleting `B`.
  have hQ : M ^ 993 ≤ Q.card := by
    apply (mul_le_mul_iff_left₀ (pow_pos hpos 513)).mp
    calc
      M ^ 993 * M ^ 513 = M ^ 1005 * M ^ 501 := by rw [← pow_add, ← pow_add]
      _ ≤ R.card * M ^ 501 := Nat.mul_le_mul_right _ hR
      _ ≤ Rect.edgeCount G R Q := retained_mass G hM hn hδ hR (by decide)
      _ = ∑ z ∈ Q, (near G R z).card := (sum_card_near_eq_edgeCount G R Q).symm
      _ ≤ Q.card * M ^ 513 := by
        simpa only [nsmul_eq_mul, Nat.cast_id] using Q.sum_le_card_nsmul
          (fun z => (near G R z).card) _ (fun z _ => (card_near_le_degree G R z).trans (hΔ z))
  have hB : B.card ≤ M ^ 701 + 1 := (card_insert_le ..).trans
    (Nat.add_le_add_right (exceptional_card_le_pow701 G hM hrect hΔ h) 1)
  have hroom : M ^ 867 + (M ^ 701 + 1) ≤ M ^ 993 := calc
    _ ≤ M ^ 867 + (M ^ 867 + M ^ 867) := Nat.add_le_add_left
      (Nat.add_le_add (pow_le_pow_right' (a := M) hpos (by decide)) (Nat.pow_pos hpos)) _
    _ = 3 * M ^ 867 := by ring
    _ ≤ M * M ^ 867 := Nat.mul_le_mul_right _ (by omega)
    _ = M ^ (867 + 1) := (pow_succ' M 867).symm
    _ ≤ _ := pow_le_pow_right' (a := M) hpos (by decide)
  have hsets : Q \ B = univ.filter (fun z => z ≠ h ∧ z ∉ Rect.exceptional G h (M ^ 420 : ℕ) ∧
      M ^ 440 ≤ (near G R z).card) := by
    ext z
    simp only [Q, B, mem_sdiff, mem_filter, mem_univ, true_and, mem_insert, not_or]
    tauto
  rw [← hsets]
  have hd := card_le_card_sdiff_add_card (s := Q) (t := B)
  omega

end Route713
