import Submission.E773.Base

/-!
# Strong columns from finite Wigner ray incidences

All counts are on the actual grid `j ∈ range D` (no frequency separation
or continuum measure assumptions). The only arithmetic input concerning rows
is the one-dimensional linear-returns estimate, isolated as a callback.
-/

noncomputable section
namespace E773.WigPop
open Finset

/-- Number of grid indices in the union of the possible small-denominator windows. -/
def gridCap (Q R : ℕ) : ℕ := (Q+1) * (4*Q+1) * (2*(R+1)+1)

private lemma card_intBox (n : ℕ) : (intBox n).card = 2*n+1 := by
  rw [intBox, Int.card_Icc]
  omega

/-- A set of grid frequencies in `[0,1)`, each within `R` grid steps of a
small-denominator rational translate of the same grid frequency, has polynomial
size, independently of the grid length. Numerators need not be reduced. -/
theorem card_rational_grid {D Q R c : ℕ} {J : Finset ℕ} (hc : c < D) (hJ : J ⊆ range D)
    (hnear : ∀ j ∈ J, ∃ q : ℕ, 1 ≤ q ∧ q ≤ Q ∧ ∃ a : ℤ,
      |((j:ℝ)/D - (c:ℝ)/D) - (a:ℝ)/q| ≤ (R:ℝ)/D) :
    J.card ≤ gridCap Q R := by
  classical
  have hD : (0:ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  by_cases hRD : D ≤ R
  · have hcard := (card_le_card hJ).trans_eq (card_range D)
    have hq : 0 < (Q+1)*(4*Q+1) := by positivity
    exact hcard.trans (hRD.trans ((show R ≤ 2*(R+1)+1 by omega).trans
      (Nat.le_mul_of_pos_left _ hq)))
  let base (q : ℕ) (a : ℤ) := ⌊(c:ℝ) + (D:ℝ)*((a:ℝ)/q)⌋
  let keys := (range (Q+1) ×ˢ intBox (2*Q)) ×ˢ intBox (R+1)
  let readKey (s : (ℕ × ℤ) × ℤ) := (base s.1.1 s.1.2 + s.2).toNat
  have hsub : J ⊆ keys.image readKey := by
    intro j hj
    obtain ⟨q,hq,hqQ,a,ha⟩ := hnear j hj
    have hjD : (j:ℝ) ≤ D := by exact_mod_cast (mem_range.mp (hJ hj)).le
    have hcD : (c:ℝ) ≤ D := by exact_mod_cast hc.le
    have hq' : (0:ℝ) < q := by exact_mod_cast hq
    have hr : (R:ℝ)/D ≤ 1 := (div_le_one hD).mpr (by exact_mod_cast (le_of_lt (lt_of_not_ge hRD)))
    have hj1 := (div_le_one hD).mpr hjD
    have hc1 := (div_le_one hD).mpr hcD
    have hj0 : 0 ≤ (j:ℝ)/D := by positivity
    have hc0 : 0 ≤ (c:ℝ)/D := by positivity
    obtain ⟨hneg,hpos⟩ := abs_le.mp (ha.trans hr)
    have ha₁ : (-2:ℝ) * q ≤ a := (le_div_iff₀ hq').mp (by linarith)
    have ha₂ : (a:ℝ) ≤ 2*q := (div_le_iff₀ hq').mp (by linarith)
    have haB : a ∈ intBox (2*Q) := by
      have hqQ' : (q:ℝ) ≤ Q := by exact_mod_cast hqQ
      have hlo : -((2*Q:ℕ):ℝ) ≤ a := by push_cast; linarith
      have hhi : (a:ℝ) ≤ ((2*Q:ℕ):ℝ) := by push_cast; linarith
      exact mem_Icc.mpr ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
    let t := (c:ℝ) + (D:ℝ)*((a:ℝ)/q)
    have habs : |(j:ℝ)-t| ≤ R := by
      calc
        _ = |(((j:ℝ)/D - (c:ℝ)/D) - (a:ℝ)/q) * D| := by
          congr 1
          simp only [sub_mul, div_mul_cancel₀ _ hD.ne', t]
          ring
        _ = |((j:ℝ)/D - (c:ℝ)/D) - (a:ℝ)/q| * D := by rw [abs_mul, abs_of_pos hD]
        _ ≤ ((R:ℝ)/D)*D := mul_le_mul_of_nonneg_right ha hD.le
        _ = R := div_mul_cancel₀ _ hD.ne'
    obtain ⟨hlo,hhi⟩ := abs_le.mp habs
    have hf : ((base q a:ℤ):ℝ) ≤ t := Int.floor_le t
    have hf' : t < ((base q a:ℤ):ℝ) + 1 := Int.lt_floor_add_one t
    let s := (j:ℤ)-base q a
    have hs : s ∈ intBox (R+1) := by
      have h₁ : -((R+1:ℕ):ℝ) ≤ (j:ℝ) - ((base q a:ℤ):ℝ) := by push_cast; linarith
      have h₂ : (j:ℝ) - ((base q a:ℤ):ℝ) ≤ ((R+1:ℕ):ℝ) := by push_cast; linarith
      exact mem_Icc.mpr ⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩
    refine mem_image.mpr ⟨((q,a),s),mem_product.mpr ⟨mem_product.mpr ⟨mem_range.mpr (show q < Q+1 by omega),haB⟩,hs⟩,?_⟩
    simp [readKey, s]
  calc
    J.card ≤ (keys.image readKey).card := card_le_card hsub
    _ ≤ keys.card := card_image_le
    _ = gridCap Q R := by simp only [keys, card_product, card_range, card_intBox, gridCap]; ring


open scoped Classical in
/-- Actual row neighbors of a column. -/
def neighbors {ι κ : Type*} (S : Finset ι) (hit : ι → κ → Prop) (j : κ) :=
  S.filter (fun x => hit x j)

open scoped Classical in
/-- Common rows, on the original (not duplicated) row set. -/
def common {ι κ : Type*} (S : Finset ι) (hit : ι → κ → Prop) (c j : κ) :=
  S.filter (fun x => hit x c ∧ hit x j)

open scoped Classical in
private lemma sum_degrees {ι κ : Type*} (S : Finset ι) (J : Finset κ) (hit : ι → κ → Prop) :
    ∑ j ∈ J, (neighbors S hit j).card = ∑ x ∈ S, (J.filter (hit x)).card := by
  classical
  simp only [neighbors, card_filter]
  exact sum_comm

open scoped Classical in
private lemma second_count {ι κ : Type*} (S : Finset ι) (J : Finset κ) (hit : ι → κ → Prop) :
    ∑ x ∈ S, (J.filter (hit x)).card ^ 2 = ∑ c ∈ J, ∑ j ∈ J, (common S hit c j).card := by
  classical
  calc
    _ = ∑ x ∈ S, ∑ c ∈ J, ∑ j ∈ J, (if hit x c ∧ hit x j then 1 else 0) := by
      apply sum_congr rfl
      intro x _
      rw [sq, card_filter, Finset.sum_mul_sum]
      apply sum_congr rfl
      intro c _
      apply sum_congr rfl
      intro j _
      by_cases hc : hit x c <;> by_cases hj : hit x j <;> simp [hc, hj]
    _ = ∑ c ∈ J, ∑ x ∈ S, ∑ j ∈ J, (if hit x c ∧ hit x j then 1 else 0) := sum_comm
    _ = _ := by
      simp only [common, card_filter]
      exact sum_congr rfl fun _ _ => sum_comm

open scoped Classical in
/-- **Thin slice by a second moment.** If every column of `J` has degree at
least `#S/(2K)` and for each center at most `A` columns share `#S/(8K²)`
rows with it, then `#J ≤ 8K² A`. No restriction on individual row degrees. -/
theorem card_of_codegrees {ι κ : Type*} (S : Finset ι) (J : Finset κ) (hit : ι → κ → Prop)
    {K A : ℕ} (hS : S.Nonempty)
    (hdeg : ∀ j ∈ J, S.card ≤ 2*K*(neighbors S hit j).card)
    (hclose : ∀ c ∈ J, (J.filter (fun j => S.card ≤ 8*K^2*(common S hit c j).card)).card ≤ A) :
    J.card ≤ 8*K^2*A := by
  classical
  by_cases hp : J.card = 0
  · simp [hp]
  have hm := card_pos.mpr hS
  have hp' : 0 < J.card := Nat.pos_of_ne_zero hp
  let d x := (J.filter (hit x)).card
  let co c j := (common S hit c j).card
  let Z := 8*K^2
  have hinc : J.card*S.card ≤ 2*K*∑ x ∈ S, d x := calc
    _ = ∑ _j ∈ J, S.card := by simp
    _ ≤ ∑ j ∈ J, 2*K*(neighbors S hit j).card := sum_le_sum hdeg
    _ = _ := by rw [← Finset.mul_sum, sum_degrees]
  have hrow (c : κ) (hc : c ∈ J) : Z*(∑ j ∈ J, co c j) ≤ (J.card+Z*A)*S.card := calc
    _ = ∑ j ∈ J, Z*co c j := Finset.mul_sum ..
    _ ≤ ∑ j ∈ J, (S.card + (if S.card ≤ Z*co c j then 1 else 0)*(Z*S.card)) := by
      apply sum_le_sum
      intro j _
      by_cases h : S.card ≤ Z*co c j
      · simp only [if_pos h, one_mul]
        have hcnt : co c j ≤ S.card := card_filter_le ..
        exact (Nat.mul_le_mul_left Z hcnt).trans (by omega)
      · simp only [if_neg h, zero_mul, add_zero]
        omega
    _ ≤ (J.card+Z*A)*S.card := by
      rw [sum_add_distrib, ← Finset.sum_mul, sum_boole]
      have h : (J.filter (fun j => S.card ≤ Z*co c j)).card ≤ A := hclose c hc
      simp only [sum_const, nsmul_eq_mul, Nat.cast_id]
      calc
        _ ≤ J.card*S.card + A*(Z*S.card) := Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _
        _ = _ := by ring
  have hpair : Z*(∑ x ∈ S, d x ^ 2) ≤ J.card*((J.card+Z*A)*S.card) := calc
    _ = ∑ c ∈ J, Z*∑ j ∈ J, co c j := by
      rw [show (∑ x ∈ S, d x^2) = ∑ c ∈ J, ∑ j ∈ J, co c j from second_count S J hit, Finset.mul_sum]
    _ ≤ ∑ _c ∈ J, (J.card+Z*A)*S.card := sum_le_sum hrow
    _ = _ := by simp
  have hcs : (∑ x ∈ S, d x)^2 ≤ S.card*(∑ x ∈ S, d x^2) := sq_sum_le_card_mul_sum_sq
  have htotal : (S.card^2*J.card)*(2*J.card) ≤ (S.card^2*J.card)*(J.card+Z*A) := calc
    _ = 2*(J.card*S.card)^2 := by ring
    _ ≤ 2*(2*K*(∑ x ∈ S, d x))^2 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hinc 2)
    _ = (8*K^2)*(∑ x ∈ S, d x)^2 := by ring
    _ ≤ (8*K^2)*(S.card*(∑ x ∈ S, d x^2)) := Nat.mul_le_mul_left _ hcs
    _ = S.card*(Z*(∑ x ∈ S, d x^2)) := by dsimp only [Z]; ring
    _ ≤ S.card*(J.card*((J.card+Z*A)*S.card)) := Nat.mul_le_mul_left _ hpair
    _ = _ := by ring
  have h := Nat.le_of_mul_le_mul_left htotal (by positivity)
  change J.card ≤ Z*A
  omega

/-- The actual ray incidence. The witness is a signed integer, not a grid residue. -/
def Hit (D : ℕ) (θ : ℤ → ℝ) (u : ℝ) (x h : ℤ) (j : ℕ) : Prop :=
  ∃ a : ℤ, |(x:ℝ)*((j:ℝ)/D) - (h:ℝ)*θ x - (a:ℝ)| ≤ u

/-- The precise fragment of linear returns used here. The conclusion concerns
`β` itself (with an unrestricted signed numerator), not just `q * β` mod 1. -/
def ReturnsAt (X L Q : ℕ) (z r : ℝ) : Prop :=
  ∀ (T : Finset ℤ), T ⊆ intBox X → X ≤ L*T.card → ∀ β : ℝ,
    (∀ x ∈ T, ∃ a : ℤ, |(x:ℝ)*β - (a:ℝ)| ≤ z) →
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ Q ∧ ∃ a : ℤ, |β - (a:ℝ)/q| ≤ r

open scoped Classical in
/-- Popular grid indices for a single column label. -/
def popular {ι κ : Type*} (S : Finset ι) (J : Finset κ) (hit : ι → κ → Prop) (K : ℕ) :=
  J.filter (fun j => S.card ≤ 2*K*(neighbors S hit j).card)

private lemma cancel_ray {D : ℕ} {θ : ℤ → ℝ} {u : ℝ} {x h : ℤ} {c j : ℕ}
    (hj : Hit D θ u x h j) (hc : Hit D θ u x h c) :
    ∃ a : ℤ, |(x:ℝ)*((j:ℝ)/D - (c:ℝ)/D) - (a:ℝ)| ≤ 2*u := by
  obtain ⟨aj,hj⟩ := hj
  obtain ⟨ac,hc⟩ := hc
  refine ⟨aj-ac,?_⟩
  calc
    _ = |((x:ℝ)*((j:ℝ)/D) - (h:ℝ)*θ x - aj) - ((x:ℝ)*((c:ℝ)/D) - (h:ℝ)*θ x - ac)| := by
      rw [Int.cast_sub]; congr 1; ring
    _ ≤ _ := (abs_sub ..).trans ((add_le_add hj hc).trans_eq (by ring))

/-- Uniform per-label thin-slice bound. `L=8K³` covers even the loss from
`X` to `#S`. Only pairs of *actual popular* grid points are tested. -/
theorem card_popular_ray {X D K Q R : ℕ} {θ : ℤ → ℝ} {u r : ℝ} {S : Finset ℤ}
    (hS : S.Nonempty) (hbox : S ⊆ intBox X) (hdens : X ≤ K*S.card)
    (hrec : ReturnsAt X (8*K^3) Q (2*u) r) (hr : r ≤ (R:ℝ)/D) (h : ℤ) :
    (popular S (range D) (fun x j => Hit D θ u x h j) K).card ≤ 8*K^2*gridCap Q R := by
  classical
  let edge (x : ℤ) (j : ℕ) := Hit D θ u x h j
  let J := popular S (range D) edge K
  apply card_of_codegrees S J edge hS (fun j hj => (mem_filter.mp hj).2)
  intro c hc
  have hjD : J ⊆ range D := filter_subset _ _
  apply card_rational_grid (mem_range.mp (hjD hc)) ((filter_subset _ _).trans hjD)
  intro j hj
  let T := common S edge c j
  have hco : S.card ≤ 8*K^2*T.card := (mem_filter.mp hj).2
  have hT : X ≤ (8*K^3)*T.card := calc
    X ≤ K*S.card := hdens
    _ ≤ K*(8*K^2*T.card) := Nat.mul_le_mul_left _ hco
    _ = _ := by ring
  obtain ⟨q,hq,hqQ,a,ha⟩ := hrec T ((filter_subset _ _).trans hbox) hT ((j:ℝ)/D - (c:ℝ)/D) (by
    intro x hx
    have b : edge x c ∧ edge x j := (mem_filter.mp hx).2
    exact cancel_ray b.2 b.1)
  exact ⟨q,hq,hqQ,a,ha.trans hr⟩

open scoped Classical in
private lemma sum_weighted_degrees {ι κ : Type*} (S : Finset ι) (F : Finset κ)
    (hit : ι → κ → Prop) (μ : κ → ℝ) :
    (∑ x ∈ S, ∑ a ∈ F with hit x a, μ a) = ∑ a ∈ F, ((neighbors S hit a).card:ℝ)*μ a := by
  classical
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [neighbors, ← sum_boole, Finset.sum_mul]
  apply sum_congr rfl
  intro x _
  by_cases h : hit x a <;> simp [h]

open scoped Classical in
/-- At least `1/(2K)` total weight belongs to columns of degree `≥ #S/(2K)`. -/
theorem popular_mass {ι κ : Type*} (S : Finset ι) (F : Finset κ) (hit : ι → κ → Prop)
    (μ : κ → ℝ) {K : ℕ} (hK : 0 < K) (hS : S.Nonempty) (hμ : ∀ a ∈ F, 0 ≤ μ a)
    (htot : ∑ a ∈ F, μ a ≤ 1) (hrow : ∀ x ∈ S, 1/(K:ℝ) ≤ ∑ a ∈ F with hit x a, μ a) :
    1/(2*(K:ℝ)) ≤ ∑ a ∈ popular S F hit K, μ a := by
  classical
  let m : ℝ := S.card
  have hm : 0 < m := by dsimp only [m]; exact_mod_cast card_pos.mpr hS
  have hk : (0:ℝ) < K := by exact_mod_cast hK
  let g a : ℝ := (neighbors S hit a).card
  have hlo : m/K ≤ ∑ a ∈ F, g a*μ a := calc
    _ = ∑ _x ∈ S, 1/(K:ℝ) := by simp [m, div_eq_mul_inv]
    _ ≤ ∑ x ∈ S, ∑ a ∈ F with hit x a, μ a := sum_le_sum hrow
    _ = _ := sum_weighted_degrees S F hit μ
  have hhi : ∑ a ∈ F, g a*μ a ≤ m/(2*K)*(∑ a ∈ F, μ a) + m*(∑ a ∈ popular S F hit K, μ a) := by
    simp only [popular, sum_filter, Finset.mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro a ha
    by_cases h : S.card ≤ 2*K*(neighbors S hit a).card
    · simp only [if_pos h]
      have hdeg : g a ≤ m := by dsimp only [g, m, neighbors]; exact_mod_cast card_filter_le S (fun x => hit x a)
      exact (mul_le_mul_of_nonneg_right hdeg (hμ a ha)).trans
        (le_add_of_nonneg_left (mul_nonneg (by positivity) (hμ a ha)))
    · simp only [if_neg h, mul_zero, add_zero]
      have hd : 2*(K:ℝ)*g a ≤ m := by dsimp only [g, m]; exact_mod_cast le_of_not_ge h
      apply mul_le_mul_of_nonneg_right _ (hμ a ha)
      exact (le_div_iff₀ (by positivity)).mpr (by linarith)
  have he := (hlo.trans hhi).trans (add_le_add_left
    (mul_le_mul_of_nonneg_left htot (show 0 ≤ m/(2*K) by positivity)) _)
  apply (mul_le_mul_iff_right₀ hm).mp
  calc
    m * (1/(2*(K:ℝ))) = m/K - m/(2*K) := by field_simp; ring
    _ ≤ m * (∑ a ∈ popular S F hit K, μ a) := by linarith

open scoped Classical in
/-- Removing rows of degree less than `#T/(4K)` leaves `#S/(4K)` rows. -/
theorem rich_rows {ι κ : Type*} (S : Finset ι) (T : Finset κ) (hit : ι → κ → Prop)
    {K : ℕ} (hT : T.Nonempty) (hdeg : ∀ h ∈ T, S.card ≤ 2*K*(neighbors S hit h).card) :
    S.card ≤ 4*K*(S.filter (fun x => T.card ≤ 4*K*(T.filter (hit x)).card)).card := by
  classical
  let d x := (T.filter (hit x)).card
  let E := S.filter (fun x => T.card ≤ 4*K*d x)
  have hinc : T.card*S.card ≤ 2*K*(∑ x ∈ S, d x) := calc
    _ = ∑ _h ∈ T, S.card := by simp
    _ ≤ ∑ h ∈ T, 2*K*(neighbors S hit h).card := sum_le_sum hdeg
    _ = _ := by rw [← Finset.mul_sum, sum_degrees]
  have hcap : 4*K*(∑ x ∈ S, d x) ≤ T.card*(S.card+4*K*E.card) := calc
    _ = ∑ x ∈ S, 4*K*d x := Finset.mul_sum ..
    _ ≤ ∑ x ∈ S, (T.card + (if T.card ≤ 4*K*d x then 1 else 0)*(4*K*T.card)) := by
      apply sum_le_sum
      intro x _
      by_cases h : T.card ≤ 4*K*d x
      · simp only [if_pos h, one_mul]
        have hd : d x ≤ T.card := card_filter_le ..
        exact (Nat.mul_le_mul_left (4*K) hd).trans (by omega)
      · simp only [if_neg h, zero_mul, add_zero]
        omega
    _ = T.card*(S.card+4*K*E.card) := by
      rw [sum_add_distrib, ← Finset.sum_mul, sum_boole]
      simp only [sum_const, nsmul_eq_mul, Nat.cast_id, E]
      ring
  have hc : T.card*(2*S.card) ≤ T.card*(S.card+4*K*E.card) := calc
    _ = 2*(T.card*S.card) := by ring
    _ ≤ 2*(2*K*(∑ x ∈ S, d x)) := Nat.mul_le_mul_left 2 hinc
    _ = 4*K*(∑ x ∈ S, d x) := by ring
    _ ≤ _ := hcap
  have := Nat.le_of_mul_le_mul_left hc (card_pos.mpr hT)
  change S.card ≤ 4*K*E.card
  omega

open scoped Classical in
/-- A choice of a single strong grid index on each of many distinct labels.
Both degree bounds refer to this same choice, not to a union of frequencies. -/
structure Selection {ι κ : Type*} (S : Finset ι) (H : Finset κ) (D K B : ℕ)
    (hit : ι → κ × ℕ → Prop) (μ : κ × ℕ → ℝ) where
  cols : Finset κ
  index : κ → ℕ
  rows : Finset ι
  cols_sub : cols ⊆ H
  rows_sub : rows ⊆ S
  many_cols : D ≤ 4*K*B*cols.card
  many_rows : S.card ≤ 4*K*rows.card
  grid : ∀ h ∈ cols, index h < D
  strong : ∀ h ∈ cols, 1/(20*(K:ℝ)*B*D) ≤ μ (h,index h)
  popular_col : ∀ h ∈ cols, S.card ≤ 2*K*(S.filter (fun x => hit x (h,index h))).card
  rich_row : ∀ x ∈ rows, cols.card ≤ 4*K*(cols.filter (fun h => hit x (h,index h))).card

open scoped Classical in
/-- Weighted strong-column extraction assuming a proved per-label popular-slice
cap `B`. The bound `#H ≤ 5D` costs only a constant; the full grid has `D*#H`
points and *no* lower bound on individual grid weights is assumed. -/
theorem extract_weighted {ι κ : Type*} (S : Finset ι) (H : Finset κ) (hit : ι → κ × ℕ → Prop)
    (μ : κ × ℕ → ℝ) {D K B : ℕ} (hD : 0 < D) (hK : 0 < K) (hB : 0 < B)
    (hS : S.Nonempty) (hH : H.card ≤ 5*D)
    (hμ : ∀ p ∈ H ×ˢ range D, 0 ≤ μ p) (hcap : ∀ p ∈ H ×ˢ range D, μ p ≤ 1/(D:ℝ))
    (htot : ∑ p ∈ H ×ˢ range D, μ p ≤ 1)
    (hrow : ∀ x ∈ S, 1/(K:ℝ) ≤ ∑ p ∈ H ×ˢ range D with hit x p, μ p)
    (hthin : ∀ h ∈ H, (popular S (range D) (fun x j => hit x (h,j)) K).card ≤ B) :
    Nonempty (Selection S H D K B hit μ) := by
  classical
  let P h := popular S (range D) (fun x j => hit x (h,j)) K
  let t : ℝ := 1/(20*(K:ℝ)*B*D)
  let good (h : κ) := ∃ j ∈ P h, t ≤ μ (h,j)
  let T := H.filter good
  have hk : (0:ℝ) < K := by exact_mod_cast hK
  have hd : (0:ℝ) < D := by exact_mod_cast hD
  have hb : (0:ℝ) < B := by exact_mod_cast hB
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have low : 1/(2*(K:ℝ)) ≤ ∑ h ∈ H, ∑ j ∈ P h, μ (h,j) := by
    apply (popular_mass S (H ×ˢ range D) hit μ hK hS hμ htot hrow).trans_eq
    unfold P popular
    rw [sum_filter, sum_product]
    apply sum_congr rfl
    intro h _
    rw [sum_filter]
    apply sum_congr rfl
    intro j _
    dsimp only [neighbors]
    rfl
  have cell (h : κ) (hh : h ∈ H) : ∑ j ∈ P h, μ (h,j) ≤
      (B:ℝ)*t + (if good h then 1 else 0)*((B:ℝ)/D) := by
    have hp : ∀ j ∈ P h, j ∈ range D := fun j hj => (mem_filter.mp hj).1
    have hc : ((P h).card:ℝ) ≤ B := by exact_mod_cast hthin h hh
    by_cases hg : good h
    · simp only [if_pos hg, one_mul]
      calc
        _ ≤ ((P h).card:ℝ)*(1/(D:ℝ)) := by
          simpa only [nsmul_eq_mul] using sum_le_card_nsmul (P h) (fun j => μ (h,j)) _
            (fun j hj => hcap (h,j) (mem_product.mpr ⟨hh,hp j hj⟩))
        _ ≤ (B:ℝ)*(1/(D:ℝ)) := mul_le_mul_of_nonneg_right hc (by positivity)
        _ ≤ _ := by rw [mul_one_div]; exact le_add_of_nonneg_left (mul_nonneg hb.le ht)
    · simp only [if_neg hg, zero_mul, add_zero]
      calc
        _ ≤ ((P h).card:ℝ)*t := by
          simpa only [nsmul_eq_mul] using sum_le_card_nsmul (P h) (fun j => μ (h,j)) t
            (fun j hj => le_of_not_ge (fun hge => hg ⟨j,hj,hge⟩))
        _ ≤ _ := mul_le_mul_of_nonneg_right hc ht
  have pub : 1/(2*(K:ℝ)) ≤ (H.card:ℝ)*((B:ℝ)*t) + (T.card:ℝ)*((B:ℝ)/D) := by
    have h := low.trans (sum_le_sum cell)
    simpa only [sum_add_distrib, ← Finset.sum_mul, sum_const, nsmul_eq_mul, Nat.cast_id, mul_assoc, T, ← sum_boole good H] using h
  have weak : (H.card:ℝ)*((B:ℝ)*t) ≤ 1/(4*(K:ℝ)) := calc
    _ ≤ (5*(D:ℝ))*((B:ℝ)*t) := mul_le_mul_of_nonneg_right (by exact_mod_cast hH) (mul_nonneg hb.le ht)
    _ = _ := by dsimp only [t]; field_simp; ring
  have hlo := pub.trans (add_le_add_left weak _)
  have hcountR : (D:ℝ) ≤ 4*(K:ℝ)*B*(T.card:ℝ) := by
    field_simp at hlo
    nlinarith only [hlo]
  have hcount : D ≤ 4*K*B*T.card := by exact_mod_cast hcountR
  have hT : T.Nonempty := by
    apply card_pos.mp
    by_contra! hempty
    simp [Nat.eq_zero_of_le_zero hempty] at hcount
    omega
  let j (h : κ) := if hg : good h then Classical.choose hg else 0
  have hj (h : κ) (hh : h ∈ T) : j h ∈ P h ∧ t ≤ μ (h,j h) := by
    have hg : good h := (mem_filter.mp hh).2
    simpa only [j, dif_pos hg] using Classical.choose_spec hg
  let edge (x : ι) (h : κ) := hit x (h,j h)
  have hdeg (h : κ) (hh : h ∈ T) : S.card ≤ 2*K*(neighbors S edge h).card :=
    (mem_filter.mp (hj h hh).1).2
  let E := S.filter (fun x => T.card ≤ 4*K*(T.filter (edge x)).card)
  refine ⟨⟨T,j,E,filter_subset _ _,filter_subset _ _,hcount,rich_rows S T edge hT hdeg,?_,?_,hdeg,?_⟩⟩
  · exact fun h hh => mem_range.mp (mem_filter.mp (hj h hh).1).1
  · exact fun h hh => (hj h hh).2
  · exact fun x hx => (mem_filter.mp hx).2

/-- Inverse density of a sufficiently large common row set. -/
def returnLoss (K : ℕ) := 8*K^3

/-- Upper bound for the number of popular frequencies in each slice. -/
def sliceCap (K Q R : ℕ) := 8*K^2*gridCap Q R

/-- The ray instantiation of `Selection`; use `w.rowCols x` for the pin's original columns. -/
abbrev RaySelection (S : Finset ℤ) (N D K B : ℕ) (θ : ℤ → ℝ) (u : ℝ) (μ : ℤ × ℕ → ℝ) :=
  Selection S (intBox (2*N)) D K B (fun x p => Hit D θ u x p.1 p.2) μ

namespace Selection
variable {ι κ : Type*} {S : Finset ι} {H : Finset κ} {D K B : ℕ}
  {hit : ι → κ × ℕ → Prop} {μ : κ × ℕ → ℝ} (w : Selection S H D K B hit μ)

open scoped Classical in
/-- The actual strong columns seen by a row at the selected frequencies. -/
def rowCols (x : ι) : Finset κ := w.cols.filter (fun h => hit x (h,w.index h))

lemma rowCols_sub (x : ι) : w.rowCols x ⊆ H := by
  classical
  exact (filter_subset _ _).trans w.cols_sub

lemma mem_rowCols {x : ι} {h : κ} : h ∈ w.rowCols x ↔ h ∈ w.cols ∧ hit x (h,w.index h) := by
  classical
  exact mem_filter

lemma pin_rows {X : ℕ} (hdens : X ≤ K*S.card) : X ≤ 4*K^2*w.rows.card := calc
  _ ≤ K*S.card := hdens
  _ ≤ K*(4*K*w.rows.card) := Nat.mul_le_mul_left _ w.many_rows
  _ = _ := by ring

lemma pin_degree {N : ℕ} (hND : N ≤ D) {x : ι} (hx : x ∈ w.rows) :
    N ≤ 16*K^2*B*(w.rowCols x).card := calc
  _ ≤ 4*K*B*w.cols.card := hND.trans w.many_cols
  _ ≤ 4*K*B*(4*K*(w.rowCols x).card) := Nat.mul_le_mul_left _ (w.rich_row x hx)
  _ = _ := by ring

/-- With the Wigner normalization `μ = norm² / D`, the selected entries have
large *original* height. No smoothness, Fourier or row-energy bound is used. -/
lemma strong_height {h : κ} (hh : h ∈ w.cols) {a : ℝ} (ha : 0 ≤ a)
    (hw : μ (h,w.index h) = a^2/(D:ℝ)) (hD : 0 < D) (hK : 0 < K) (hB : 0 < B) :
    1/(20*(K:ℝ)*B) ≤ a := by
  have hd : (0:ℝ) < D := by exact_mod_cast hD
  have hk : (1:ℝ) ≤ K := by exact_mod_cast hK
  have hb : (1:ℝ) ≤ B := by exact_mod_cast hB
  let s : ℝ := 1/(20*(K:ℝ)*B)
  have hs1 : s ≤ 1 := by
    have hkb : (1:ℝ)*1 ≤ (K:ℝ)*B := mul_le_mul hk hb (by norm_num) (by positivity)
    apply (div_le_one (by positivity : (0:ℝ) < 20*(K:ℝ)*B)).mpr
    linarith
  have hs0 : 0 ≤ s := by dsimp [s]; positivity
  have ham := w.strong h hh
  rw [hw, ← div_div] at ham
  have hsq : s ≤ a^2 := (div_le_div_iff_of_pos_right hd).mp ham
  exact (sq_le_sq₀ hs0 ha).mp ((show s^2 ≤ s by nlinarith only [mul_nonneg hs0 (sub_nonneg.mpr hs1)]).trans hsq)

end Selection

open scoped Classical in
/-- **Finite ray popularity endpoint**, with flexible arithmetic budgets. All
weighted hypotheses are on the true grid product, as in the Fejér row bound.
`ReturnsAt` is invoked only on common incidences and can be supplied by any
signed linear-returns theorem. Neither `R ≤ D` nor a coprimality or separation
hypothesis is needed. -/
theorem extract_ray {N X D K Q R : ℕ} (S : Finset ℤ) (θ : ℤ → ℝ) (u : ℝ) (μ : ℤ × ℕ → ℝ)
    {r : ℝ} (hX : 0 < X) (hD : 0 < D) (hK : 0 < K) (hND : N ≤ D)
    (hbox : S ⊆ intBox X) (hdens : X ≤ K*S.card)
    (hμ : ∀ p ∈ intBox (2*N) ×ˢ range D, 0 ≤ μ p)
    (hcap : ∀ p ∈ intBox (2*N) ×ˢ range D, μ p ≤ 1/(D:ℝ))
    (htot : ∑ p ∈ intBox (2*N) ×ˢ range D, μ p ≤ 1)
    (hrow : ∀ x ∈ S, 1/(K:ℝ) ≤ ∑ p ∈ intBox (2*N) ×ˢ range D with Hit D θ u x p.1 p.2, μ p)
    (hrec : ReturnsAt X (returnLoss K) Q (2*u) r) (hr : r ≤ (R:ℝ)/D) :
    Nonempty (RaySelection S N D K (sliceCap K Q R) θ u μ) := by
  have hS : S.Nonempty := by
    apply card_pos.mp
    by_contra! hempty
    simp [Nat.eq_zero_of_le_zero hempty] at hdens
    omega
  have hB : 0 < sliceCap K Q R := by dsimp [sliceCap, gridCap]; positivity
  have hH : (intBox (2*N)).card ≤ 5*D := by rw [card_intBox]; omega
  exact extract_weighted S _ _ μ hD hK hB hS hH hμ hcap htot hrow
    (fun h _ => card_popular_ray hS hbox hdens hrec hr h)

/-- Difference radius in grid steps, at the normalization `D ≤ KN`, `N ≤ XY`, `u ≤ K/Y`. -/
theorem return_grid_radius {X D Y K N L : ℕ} {u : ℝ} (hX : 0 < X) (hD : 0 < D) (hY : 0 < Y)
    (hD' : D ≤ K*N) (hN : N ≤ X*Y) (hu : u ≤ (K:ℝ)/Y) :
    (L:ℝ)*(2*u)/X ≤ ((2*L*K^2:ℕ):ℝ)/D := by
  have hx : (0:ℝ) < X := by exact_mod_cast hX
  have hd : (0:ℝ) < D := by exact_mod_cast hD
  have hy : (0:ℝ) < Y := by exact_mod_cast hY
  have hdx : (D:ℝ) ≤ (K:ℝ)*(X*Y) := by exact_mod_cast hD'.trans (Nat.mul_le_mul_left _ hN)
  have hdu : u*D ≤ (K:ℝ)^2*X := calc
    _ ≤ ((K:ℝ)/Y)*D := mul_le_mul_of_nonneg_right hu hd.le
    _ ≤ ((K:ℝ)/Y)*(K*(X*Y)) := mul_le_mul_of_nonneg_left hdx (by positivity)
    _ = _ := by field_simp
  apply (div_le_div_iff₀ hx hd).mpr
  push_cast
  nlinarith only [mul_le_mul_of_nonneg_left hdu (show (0:ℝ) ≤ 2*(L:ℝ) by positivity)]

/-- Scaled signed-linear return interface (definitionally `E773.Pin.ReturnAt`). -/
def ScaledReturn (T : Finset ℤ) (X Q : ℕ) : Prop :=
  ∀ β z : ℝ, 0 ≤ z → z*(Q:ℝ) ≤ 1/16 →
    (∀ x ∈ T, ∃ a : ℤ, |(x:ℝ)*β - (a:ℝ)| ≤ z) →
    ∃ q : ℕ, ∃ a : ℤ, 0 < q ∧ q ≤ Q ∧ |β - (a:ℝ)/q| * X ≤ Q*z

lemma returnsAt_of_scaled {X L Q : ℕ} {z : ℝ} (hX : 0 < X) (hz : 0 ≤ z) (hsmall : z*(Q:ℝ) ≤ 1/16)
    (hrec : ∀ T ⊆ intBox X, X ≤ L*T.card → ScaledReturn T X Q) :
    ReturnsAt X L Q z ((Q:ℝ)*z/X) := by
  intro T hT hden β hhit
  obtain ⟨q,a,hq,hqQ,ha⟩ := hrec T hT hden β z hz hsmall hhit
  exact ⟨q,hq,hqQ,a,(le_div_iff₀ (by exact_mod_cast hX : (0:ℝ) < X)).mpr ha⟩

/-- Convenient budgets for the scaled linear-returns theorem. -/
def pinDen (K : ℕ) := 32*returnLoss K

def pinRadius (K : ℕ) := 2*pinDen K*K^2

def pinSlice (K : ℕ) := sliceCap K (pinDen K) (pinRadius K)

lemma pinSlice_pos {K : ℕ} (hK : 0 < K) : 0 < pinSlice K := by
  dsimp only [pinSlice, sliceCap, gridCap]; positivity

/-- Checked loss: slice size `O(K^13)`, independent of `D,N,X,Y`. Thus the
per-row column loss is `O(K^15)` and the original height loss is `O(K^14)`. -/
theorem pinSlice_le {K : ℕ} (hK : 0 < K) : pinSlice K ≤ 10^10*K^13 := by
  have hden : pinDen K = 256*K^3 := by unfold pinDen returnLoss; ring
  have hrad : pinRadius K = 512*K^5 := by rw [pinRadius, hden]; ring
  have h₃ : 0 < K^3 := by positivity
  have h₅ : 0 < K^5 := by positivity
  calc
    pinSlice K = 8*K^2*((256*K^3+1)*(4*(256*K^3)+1)*(2*(512*K^5+1)+1)) := by
      rw [pinSlice, sliceCap, gridCap, hden, hrad]
    _ ≤ 8*K^2*((257*K^3)*(1025*K^3)*(1027*K^5)) := by gcongr <;> omega
    _ = (8*257*1025*1027)*K^13 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by norm_num)

open scoped Classical in
/-- Endpoint with explicit polynomial budgets. With `X ≍ N/Y` enlarged so
`N ≤ XY`, `N ≤ D ≤ KN` and `u ≤ K/Y`, all arithmetic requirements reduce to
polynomial thresholds on `X,Y`. The callback is exactly the scaled dense-set
return conclusion; e.g. `Pin.returnAt_of_dense` supplies it when `8*returnLoss K ≤ X`. -/
theorem extract_normalized {N X Y D K : ℕ} (S : Finset ℤ) (θ : ℤ → ℝ) (u : ℝ) (μ : ℤ × ℕ → ℝ)
    (hX : 0 < X) (hY : 0 < Y) (hD : 0 < D) (hK : 0 < K) (hND : N ≤ D)
    (hD' : D ≤ K*N) (hN : N ≤ X*Y) (hu : 0 ≤ u) (hu' : u ≤ (K:ℝ)/Y) (hs : 32*pinDen K*K ≤ Y)
    (hbox : S ⊆ intBox X) (hdens : X ≤ K*S.card)
    (hμ : ∀ p ∈ intBox (2*N) ×ˢ range D, 0 ≤ μ p)
    (hcap : ∀ p ∈ intBox (2*N) ×ˢ range D, μ p ≤ 1/(D:ℝ))
    (htot : ∑ p ∈ intBox (2*N) ×ˢ range D, μ p ≤ 1)
    (hrow : ∀ x ∈ S, 1/(K:ℝ) ≤ ∑ p ∈ intBox (2*N) ×ˢ range D with Hit D θ u x p.1 p.2, μ p)
    (hrec : ∀ T ⊆ intBox X, X ≤ returnLoss K*T.card → ScaledReturn T X (pinDen K)) :
    Nonempty (RaySelection S N D K (pinSlice K) θ u μ) := by
  have hy : (0:ℝ) < Y := by exact_mod_cast hY
  have hz : 2*u*(pinDen K:ℝ) ≤ 1/16 := calc
    _ ≤ 2*((K:ℝ)/Y)*(pinDen K:ℝ) := by gcongr
    _ = (2*(pinDen K:ℝ)*K)/Y := by ring
    _ ≤ _ := by
      apply (div_le_iff₀ hy).mpr
      have hs' : 32*(pinDen K:ℝ)*K ≤ Y := by exact_mod_cast hs
      linarith
  exact extract_ray S θ u μ hX hD hK hND hbox hdens hμ hcap htot hrow
    (returnsAt_of_scaled hX (by positivity) hz hrec) (return_grid_radius hX hD hY hD' hN hu')

/-- Specialize `F` to the original normalized Wigner transform. -/
def gridWeight (D : ℕ) (F : ℤ → ℝ → ℂ) (p : ℤ × ℕ) : ℝ := ‖F p.1 ((p.2:ℝ)/D)‖^2 / D

open scoped Classical in
/-- Expanded pin-input form. `T` consists of distinct *integer* labels, `j` is
chosen once (independently of the row), and `C x` consists of original columns. -/
theorem pin_columns {N X D K B : ℕ} {S : Finset ℤ} {θ : ℤ → ℝ} {u : ℝ} {F : ℤ → ℝ → ℂ}
    (hw : Nonempty (RaySelection S N D K B θ u (gridWeight D F)))
    (hD : 0 < D) (hK : 0 < K) (hB : 0 < B) (hND : N ≤ D) (hdens : X ≤ K*S.card) :
    ∃ T E : Finset ℤ, ∃ j : ℤ → ℕ, ∃ C : ℤ → Finset ℤ,
      T ⊆ intBox (2*N) ∧ E ⊆ S ∧ N ≤ 4*K*B*T.card ∧ X ≤ 4*K^2*E.card ∧
      (∀ h ∈ T, j h < D ∧ 1/(20*(K:ℝ)*B) ≤ ‖F h (((j h:ℕ):ℝ)/D)‖ ∧
        S.card ≤ 2*K*(S.filter (fun x => Hit D θ u x h (j h))).card) ∧
      (∀ x, C x ⊆ T) ∧ (∀ x ∈ E, N ≤ 16*K^2*B*(C x).card) ∧
      ∀ x ∈ E, ∀ h ∈ C x, ∃ a : ℤ, |(x:ℝ)*(((j h:ℕ):ℝ)/D) - (h:ℝ)*θ x - (a:ℝ)| ≤ u := by
  obtain ⟨w⟩ := hw
  refine ⟨w.cols,w.rows,w.index,w.rowCols,w.cols_sub,w.rows_sub,hND.trans w.many_cols,
    w.pin_rows hdens,?_,fun _ => filter_subset _ _,fun _ hx => w.pin_degree hND hx,?_⟩
  · intro h hh
    exact ⟨w.grid h hh,w.strong_height hh (norm_nonneg _) rfl hD hK hB,w.popular_col h hh⟩
  · exact fun _ _ _ hh => (w.mem_rowCols.mp hh).2

end E773.WigPop
