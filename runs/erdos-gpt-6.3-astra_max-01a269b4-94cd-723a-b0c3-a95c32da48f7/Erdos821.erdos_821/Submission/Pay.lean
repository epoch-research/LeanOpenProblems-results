import Submission.Charge

/-! Paying for the interacting components of a pinned correlation. -/

noncomputable section
namespace E821.Band
open Finset
open scoped ComplexConjugate

/- If the parameter of an endpoint is below `v`, allow a larger payment by
its partner when many primes interact. Both choices sum to `4^a` over the
subsets of `a` changed primes. -/
private def share (v t : ℝ) (a i : ℕ) : ℝ := if v ≤ t then 2^a else 3^i

private lemma share_nn (v t : ℝ) (a i : ℕ) : 0 ≤ share v t a i := by
  unfold share
  split <;> positivity

/- The loss `3/2` is needed only for a parameter below `v`. Since `v² ≤ t*u`,
the opposite endpoint then supplies the reciprocal factor `2/3`. -/
private def slack (v t : ℝ) : ℝ := if v ≤ t then 2/3 else 3/2

private lemma share_power {v t : ℝ} (hv : 1 ≤ v) (hv' : v ≤ 2) (ht : 1/2 ≤ t)
    {a i : ℕ} (hi : i ≤ a) :
    (v * (33/32))^i ≤ slack v t ^ a * (share v t a i * t^i) := by
  have ht₀ : 0 ≤ t := by linarith
  unfold slack share
  split
  · rw [← mul_assoc, ← mul_pow]
    calc
      _ ≤ (2/3 * 2 * t)^i := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ ≤ _ := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hi) (by positivity)
  · calc
      _ ≤ (3/2 * (3 * t))^i := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ ≤ _ := by
        rw [mul_pow, mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hi) (by positivity)

private lemma share_product {v t u : ℝ} (hv : 1 ≤ v) (hv' : v ≤ 2)
    (ht : 1/2 ≤ t) (hu : 1/2 ≤ u) (htu : v^2 ≤ t*u) {a i j : ℕ} (hi : i ≤ a) (hj : j ≤ a) :
    (v * (33/32))^i * (v * (33/32))^j ≤
      (share v t a i * t^i) * (share v u a j * u^j) := by
  have hs : slack v t * slack v u ≤ 1 := by
    unfold slack
    split_ifs with h₁ h₂ <;> norm_num
    have h : t * u < v * v := by gcongr <;> linarith
    nlinarith
  have hs₀ (z : ℝ) : 0 ≤ slack v z := by unfold slack; split <;> norm_num
  have ht₀ : 0 ≤ t := by linarith
  have hu₀ : 0 ≤ u := by linarith
  have hx := share_nn v t a i
  have hy := share_nn v u a j
  refine (mul_le_mul (share_power hv hv' ht hi) (share_power hv hv' hu hj)
    (by positivity) (mul_nonneg (pow_nonneg (hs₀ _) _) (by positivity))).trans ?_
  rw [mul_mul_mul_comm, ← mul_pow]
  exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (mul_nonneg (hs₀ _) (hs₀ _)) hs)

variable (b : Band) {E D W V : Finset b.Pr}

/-- Only primes of `E ∩ V` can contribute zeros not also counted in `D`. -/
private lemma denom_le {v : ℝ} (hv : 1 ≤ v) (h : E \ V ⊆ D) (y : b.Res) :
    v^E.card * (33/32:ℝ)^Law.zeros (0:b.Res) E y ≤
      v^(E \ V).card * (v * (33/32))^(E ∩ V).card * (9/8:ℝ)^Law.zeros (0:b.Res) D y := by
  have hz : Law.zeros (0:b.Res) E y ≤ (E ∩ V).card + Law.zeros (0:b.Res) D y := by
    unfold Law.zeros
    have hsub : (E.filter fun p => y p = (0:b.Res) p) ⊆
        (E ∩ V) ∪ (D.filter fun p => y p = (0:b.Res) p) := by
      intro p hp
      obtain ⟨he, hy⟩ := mem_filter.mp hp
      by_cases hpv : p ∈ V
      · exact mem_union_left _ (mem_inter.mpr ⟨he, hpv⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨h (mem_sdiff.mpr ⟨he, hpv⟩), hy⟩)
    exact (card_le_card hsub).trans (card_union_le _ _)
  calc
    _ ≤ v^E.card * (33/32:ℝ)^((E ∩ V).card + Law.zeros (0:b.Res) D y) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hz) (by positivity)
    _ ≤ _ := by
      rw [← card_sdiff_add_card_inter E V, pow_add, pow_add, mul_pow, ← mul_assoc,
        mul_assoc (v^(E \ V).card)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity)

/-- The degrees off the pins agree, so `v² ≤ t*u` pays for those coordinates. -/
private lemma denom_product {v t u : ℝ} (hv : 1 ≤ v) (hv' : v ≤ 2)
    (ht : 1/2 ≤ t) (hu : 1/2 ≤ u) (htu : v^2 ≤ t*u) {a : ℕ} (hW : W.card = a) (hV : V.card = a)
    (hm : E \ V = D \ W) (x y : b.Res) :
    (v^E.card * (33/32:ℝ)^Law.zeros (0:b.Res) E y) *
      (v^D.card * (33/32:ℝ)^Law.zeros (0:b.Res) D x) ≤
    (share v t a (E ∩ V).card * b.dent t E x) * (share v u a (D ∩ W).card * b.dent u D y) := by
  have he : E \ V ⊆ D := by rw [hm]; exact sdiff_subset
  have hd : D \ W ⊆ E := by rw [← hm]; exact sdiff_subset
  have hi : (E ∩ V).card ≤ a := (card_le_card inter_subset_right).trans_eq hV
  have hj : (D ∩ W).card ≤ a := (card_le_card inter_subset_right).trans_eq hW
  have hc := pow_le_pow_left₀ (sq_nonneg _) htu (D \ W).card
  rw [sq, mul_pow, mul_pow] at hc
  have ht₀ : 0 ≤ t := by linarith
  have hu₀ : 0 ≤ u := by linarith
  refine (mul_le_mul (b.denom_le hv he y) (b.denom_le hv hd x) (by positivity)
    (by positivity)).trans ?_
  calc
    _ = (v^(D \ W).card * v^(D \ W).card) *
        ((v * (33/32))^(E ∩ V).card * (v * (33/32))^(D ∩ W).card) *
        ((9/8:ℝ)^Law.zeros (0:b.Res) E x * (9/8:ℝ)^Law.zeros (0:b.Res) D y) := by
          rw [hm]; ac_rfl
    _ ≤ (t^(D \ W).card * u^(D \ W).card) *
        ((share v t a (E ∩ V).card * t^(E ∩ V).card) * (share v u a (D ∩ W).card * u^(D ∩ W).card)) *
        ((9/8:ℝ)^Law.zeros (0:b.Res) E x * (9/8:ℝ)^Law.zeros (0:b.Res) D y) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hc (share_product hv hv' ht hu htu hi hj)
            (by positivity) (by positivity)) (by positivity)
    _ = _ := by
      rw [dent, dent, ← card_sdiff_add_card_inter E V, ← card_sdiff_add_card_inter D W,
        hm, pow_add, pow_add]
      ac_rfl

private def price (t K v : ℝ) (E V : Finset b.Pr) (x y : b.Res) :=
  b.tilt K E V * b.dent t E x / (v^E.card * (33/32:ℝ)^Law.zeros (0:b.Res) E y)

private lemma price_nn {K v t : ℝ} (hk : 1 ≤ K) (hv : 1 ≤ v) (ht : 1/2 ≤ t)
    (E V : Finset b.Pr) (x y : b.Res) : 0 ≤ b.price t K v E V x y := by
  have ht₀ : 0 ≤ t := by linarith
  unfold price tilt dent
  split <;> positivity

private lemma price_product {K v t u : ℝ} (hk : 1 ≤ K) (hv : 1 ≤ v) (hv' : v ≤ 2)
    (ht : 1/2 ≤ t) (hu : 1/2 ≤ u) (htu : v^2 ≤ t*u) {a : ℕ} (hW : W.card = a) (hV : V.card = a)
    (hm : E \ V = D \ W) (hi : ¬(Disjoint E V ∧ Disjoint D W)) (x y : b.Res) :
    1 ≤ (share v u a (D ∩ W).card * b.price t K v E V x y) *
      (share v t a (E ∩ V).card * b.price u K v D W y x) := by
  have hk₀ : 0 < K := zero_lt_one.trans_le hk
  have hk' : 1 ≤ b.tilt K E V * b.tilt K D W := by
    unfold tilt
    split_ifs with he hd
    · exact (hi ⟨he, hd⟩).elim
    · rw [inv_mul_cancel₀ hk₀.ne']
    · rw [mul_inv_cancel₀ hk₀.ne']
    · exact one_le_mul_of_one_le_of_one_le hk hk
  rw [price, price, ← mul_div_assoc, ← mul_div_assoc, div_mul_div_comm, one_le_div (by positivity)]
  have h := b.denom_product hv hv' ht hu htu hW hV hm x y
  exact (le_mul_of_one_le_left (by positivity) hk').trans ((mul_le_mul_of_nonneg_left h
    (zero_le_one.trans hk')).trans_eq (by ac_rfl))

private lemma weighted_young {X Y : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) (hxy : 1 ≤ X*Y)
    (r s : ℝ) : r * s ≤ X * r^2 + Y * s^2 := by
  have h : (r*s)^2 ≤ (X * r^2) * (Y * s^2) := by
    rw [mul_mul_mul_comm, mul_pow]
    exact le_mul_of_one_le_left (by positivity) hxy
  have := two_mul_le_add_of_sq_le_mul (by positivity) (by positivity) h
  linarith [show 0 ≤ X * r^2 + Y * s^2 by positivity]

private lemma r_shift (δ : b.Res) (f : b.Res → ℝ) :
    b.q.r (fun x => f (x + δ)) = b.q.r f := by
  unfold Law.r
  refine Fintype.sum_equiv (Equiv.addRight δ) _ _ fun x => ?_
  rw [b.q_w, b.q_w]
  rfl

private lemma zeros_put {S : Finset b.Pr} (h : Disjoint E S) (x y : b.Res) :
    Law.zeros (0:b.Res) E (Law.put S x y) = Law.zeros (0:b.Res) E x := by
  apply congrArg Finset.card
  refine filter_congr fun p hp => ?_
  simp only [Law.put, if_neg (disjoint_left.mp h hp)]

private def portion (t K v : ℝ) (V : Finset b.Pr) (δ : b.Res) (f : b.Res → ℂ) (E : Finset b.Pr) :=
  b.q.r fun x => b.tax K v E V x δ * (b.dent t E x * ‖b.q.part E f x‖^2)

private lemma portion_nn {K v t : ℝ} (hk : 1 ≤ K) (hv : 1 ≤ v) (ht : 1/2 ≤ t)
    (V : Finset b.Pr) (δ : b.Res) (f : b.Res → ℂ) (E : Finset b.Pr) :
    0 ≤ b.portion t K v V δ f E := by
  have ht₀ : 0 ≤ t := by linarith
  refine b.q.nonneg fun x => mul_nonneg (b.tax_nn (zero_le_one.trans hk) (zero_le_one.trans hv)
    E V x δ) ?_
  unfold dent
  positivity

/-- The first pin and the part of the second outside `E` have mean one
against the remaining integrand. -/
private lemma pin_portion (h : Disjoint W V) (he : Disjoint E W)
    (t K v : ℝ) (δ : b.Res) (f : b.Res → ℂ) :
    b.q.r (fun x => b.pin W x * b.pin V (x+δ) *
      (b.price t K v E V x (x+δ) * ‖b.q.part E f x‖^2)) = b.portion t K v V δ f E := by
  let H (x : b.Res) := b.tax K v E V x δ * (b.dent t E x * ‖b.q.part E f x‖^2)
  have hs : Disjoint E (W ∪ (V \ E)) := disjoint_union_right.mpr ⟨he, disjoint_sdiff⟩
  calc
    _ = b.q.r (fun x => b.pin W x * b.pin (V \ E) (x+δ) * H x) := by
      congr 1
      funext x
      have hp : b.pin V (x+δ) = b.pin (V \ E) (x+δ) * b.pin (V ∩ E) (x+δ) := by
        rw [← Pins.pin_union b (disjoint_sdiff_inter V E), sdiff_union_inter]
      rw [hp]
      simp only [H, tax, price, div_eq_mul_inv]
      ac_rfl
    _ = _ := by
      refine Pins.r_pin_mul_pin b δ H (h.mono_right sdiff_subset) ?_
      intro x y
      simp only [H, tax, dent, Pins.put_add, Pins.pin_put b (hs.mono_left inter_subset_right),
        b.zeros_put hs, Pins.part_put_disjoint b hs]

/-- Both endpoints are charged against the same two pins before integration.
The coefficient of each endpoint depends on the other endpoint's support. -/
private lemma pair_part_le (δ : b.Res) (F G : b.Res → ℂ) {K v t u : ℝ}
    (hk : 1 ≤ K) (hv : 1 ≤ v) (hv' : v ≤ 2) (ht : 1/2 ≤ t) (hu : 1/2 ≤ u) (htu : v^2 ≤ t*u)
    {a : ℕ} (hW : W.card = a) (hV : V.card = a) (h : Disjoint W V)
    (he : Disjoint E W) (hd : Disjoint D V)
    (hm : E \ V = D \ W) (hi : ¬(Disjoint E V ∧ Disjoint D W)) :
    ‖b.pair W V δ (b.q.part E F) (b.q.part D G)‖ ≤
      share v u a (D ∩ W).card * b.portion t K v V δ F E +
      share v t a (E ∩ V).card * b.portion u K v W (-δ) G D := by
  have hF := b.pin_portion h he t K v δ F
  have hG := b.pin_portion h.symm hd u K v (-δ) G
  rw [← b.r_shift δ] at hG
  simp only [add_neg_cancel_right, mul_comm (b.pin V _)] at hG
  unfold pair
  refine (b.q.norm_c _).trans ?_
  rw [← hF, ← hG, ← Law.r_mul, ← Law.r_mul, ← Law.r_add]
  refine b.q.mono fun x => ?_
  have hp := mul_nonneg (b.pin_nn W x) (b.pin_nn V (x+δ))
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp, norm_mul, Complex.norm_conj]
  have hy := weighted_young
    (mul_nonneg (share_nn v u a (D ∩ W).card) (b.price_nn hk hv ht E V x (x+δ)))
    (mul_nonneg (share_nn v t a (E ∩ V).card) (b.price_nn hk hv hu D W (x+δ) x))
    (b.price_product hk hv hv' ht hu htu hW hV hm hi x (x+δ))
    ‖b.q.part E F x‖ ‖b.q.part D G (x+δ)‖
  exact (mul_le_mul_of_nonneg_left hy hp).trans_eq (by ring)

/-- For a fixed common support `C`, the partners are indexed by subsets of `W`. -/
private def allocation (v t : ℝ) (W C D : Finset b.Pr) :=
  if D \ W = C then share v t W.card (D ∩ W).card else 0

private lemma allocation_nn (v t : ℝ) (W C D : Finset b.Pr) : 0 ≤ b.allocation v t W C D := by
  unfold allocation
  split
  · exact share_nn _ _ _ _
  · exact le_rfl

private lemma sum_allocation (v t : ℝ) (W C : Finset b.Pr) :
    ∑ D, b.allocation v t W C D ≤ (4:ℝ)^W.card := by
  let U := univ.filter fun D : Finset b.Pr => D \ W = C
  have hinj : Set.InjOn (fun D => D ∩ W) (↑U : Set (Finset b.Pr)) := by
    intro D hD E hE he
    change D ∩ W = E ∩ W at he
    rw [← sdiff_union_inter D W, ← sdiff_union_inter E W, (mem_filter.mp hD).2,
      (mem_filter.mp hE).2, he]
  have hsub : U.image (fun D => D ∩ W) ⊆ W.powerset := by
    intro T hT
    obtain ⟨D, _, rfl⟩ := mem_image.mp hT
    exact mem_powerset.mpr inter_subset_right
  calc
    _ = ∑ I ∈ U.image (fun D => D ∩ W), share v t W.card I.card := by
      rw [sum_image hinj]
      simp only [allocation, U, sum_filter]
    _ ≤ ∑ I ∈ W.powerset, share v t W.card I.card :=
      sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => share_nn _ _ _ _
    _ = _ := by
      by_cases h : v ≤ t
      · simp only [share, if_pos h, sum_const, card_powerset, nsmul_eq_mul, Nat.cast_pow,
          Nat.cast_ofNat, ← mul_pow]
        norm_num
      · simpa [share, h, show (1:ℝ) + 3 = 4 by norm_num] using
          (prod_one_add (f := fun _ => (3:ℝ)) W).symm

private lemma sum_allocated (v t : ℝ) (W V : Finset b.Pr) (P : Finset b.Pr → ℝ)
    (hP : ∀ E, 0 ≤ P E) :
    ∑ E, ∑ D, b.allocation v t W (E \ V) D * P E ≤ (4:ℝ)^W.card * ∑ E, P E := by
  rw [mul_sum]
  refine sum_le_sum fun E _ => ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (b.sum_allocation v t W _) (hP E)

private lemma cut_part_zero {ι : Type} [Fintype ι] (l : ℕ) (s : b.Labels ι) (A : Finset ι)
    (f : b.Res → ℂ) (h : ¬ Disjoint E (b.primes s A)) : b.q.part E (b.cut l s f) = 0 :=
  b.profile_disj l (fun _ => f) s (fun he => h (he.mono_right (Pins.primes_subset_active b s A)))

private lemma error_sum (W V : Finset b.Pr) (δ : b.Res) (F G : b.Res → ℂ) :
    b.pair W V δ F G - b.free δ F G =
      ∑ E : Finset b.Pr, ∑ D : Finset b.Pr,
        (b.pair W V δ (b.q.part E F) (b.q.part D G) - b.free δ (b.q.part E F) (b.q.part D G)) := by
  rw [sum_comm]
  conv_lhs => rw [b.q.eq_sum_part F, b.q.eq_sum_part G]
  simp only [pair, free, Finset.sum_apply, map_sum, mul_sum, sum_mul, Law.c_sum, sum_sub_distrib]

/-- Diagonal components cancel, and off-diagonal ones only survive if they
agree off the pins and interact with at least one of them. -/
private lemma part_error_le (δ : b.Res) (F G : b.Res → ℂ) {K v t u : ℝ}
    (hk : 1 ≤ K) (hv : 1 ≤ v) (hv' : v ≤ 2) (ht : 1/2 ≤ t) (hu : 1/2 ≤ u) (htu : v^2 ≤ t*u)
    {a : ℕ} (hW : W.card = a) (hV : V.card = a) (h : Disjoint W V)
    (hF : ¬ Disjoint E W → b.q.part E F = 0) (hG : ¬ Disjoint D V → b.q.part D G = 0) :
    ‖b.pair W V δ (b.q.part E F) (b.q.part D G) - b.free δ (b.q.part E F) (b.q.part D G)‖ ≤
      b.allocation v u W (E \ V) D * b.portion t K v V δ F E +
      b.allocation v t V (D \ W) E * b.portion u K v W (-δ) G D := by
  by_cases hne : b.pair W V δ (b.q.part E F) (b.q.part D G) -
      b.free δ (b.q.part E F) (b.q.part D G) = 0
  · rw [hne, norm_zero]
    exact add_nonneg
      (mul_nonneg (b.allocation_nn _ _ _ _ _) (b.portion_nn hk hv ht _ _ _ _))
      (mul_nonneg (b.allocation_nn _ _ _ _ _) (b.portion_nn hk hv hu _ _ _ _))
  have he : Disjoint E W := by
    by_contra h'
    exact hne (by simp [hF h', pair, free])
  have hd : Disjoint D V := by
    by_contra h'
    exact hne (by simp [hG h', pair, free])
  have hed : E ≠ D := by
    rintro rfl
    have h₀ := disjoint_union_right.mpr ⟨he, hd⟩
    exact hne (sub_eq_zero.mpr (Pins.pair_part_eq_free b δ F G h h₀ h₀))
  rw [Pins.free_part_eq_zero b δ F G hed, sub_zero] at hne ⊢
  have hm : E \ V = D \ W := by
    by_contra h'
    exact hne (Pins.pair_part_eq_zero b δ F G he hd h')
  have hi : ¬(Disjoint E V ∧ Disjoint D W) := by
    rintro ⟨hev, hdw⟩
    rw [sdiff_eq_self_of_disjoint hev, sdiff_eq_self_of_disjoint hdw] at hm
    exact hed hm
  rw [allocation, if_pos hm.symm, allocation, if_pos hm, hW, hV]
  exact b.pair_part_le δ F G hk hv hv' ht hu htu hW hV h he hd hm hi

/-- The two endpoint payments control the cost of replacing the pinned
correlation of the cuts by the free correlation. -/
theorem pair_payment {ι : Type} [Fintype ι] [DecidableEq ι] {l : ℕ} {s z : b.Labels ι}
    {A : Finset ι} (hc : b.cool l A s z) (δ : b.Res) (f g : b.Res → ℂ) {K v t u : ℝ}
    (hk : 1 ≤ K) (hv : 1 ≤ v) (hv' : v ≤ 2) (ht : 1/2 ≤ t) (hu : 1/2 ≤ u) (htu : v^2 ≤ t*u) :
    let W := b.primes s A
    let V := b.primes z A
    let F := b.cut l s f
    let G := b.cut l z g
    ‖b.pair W V δ F G - b.free δ F G‖ ≤
      (4:ℝ)^A.card * (b.payment t K v V δ F + b.payment u K v W (-δ) G) := by
  intro W V F G
  have hW : W.card = A.card := card_image_of_injective A hc.1.1
  have hV : V.card = A.card := card_image_of_injective A hc.2.1.1
  have h : Disjoint W V := hc.2.2.1.mono_right (Pins.primes_subset_active b z A)
  let P := b.portion t K v V δ F
  let Q := b.portion u K v W (-δ) G
  rw [b.error_sum, mul_add]
  calc
    _ ≤ ∑ E : Finset b.Pr, ∑ D : Finset b.Pr,
        (b.allocation v u W (E \ V) D * P E + b.allocation v t V (D \ W) E * Q D) := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun E _ => ?_)
      refine (norm_sum_le _ _).trans (sum_le_sum fun D _ => ?_)
      exact b.part_error_le δ F G hk hv hv' ht hu htu hW hV h
        (b.cut_part_zero l s A f) (b.cut_part_zero l z A g)
    _ ≤ _ := by
      simp only [sum_add_distrib]
      refine add_le_add ?_ ?_
      · rw [← hW]
        exact b.sum_allocated v u W V P (b.portion_nn hk hv ht V δ F)
      · rw [sum_comm, ← hV]
        exact b.sum_allocated v t V W Q (b.portion_nn hk hv hu W (-δ) G)

end E821.Band
