import Submission.Cuts

/-! # Improving cuts by moving vertices from a second neighborhood -/

open SimpleGraph Finset
namespace Erdos23
noncomputable section

variable {V : Type} [Fintype V] (G : SimpleGraph V)

omit [Fintype V] in
lemma a_nonneg (x y : V) : 0 ≤ a G x y := by
  classical
  unfold a; split <;> norm_num

lemma d_nonneg (x : V) : 0 ≤ d G x := sum_nonneg (fun y _ => a_nonneg G x y)

lemma q_nonneg (x : V) : 0 ≤ q G x :=
  sum_nonneg (fun y _ => mul_nonneg (a_nonneg G x y) (d_nonneg G y))

lemma sum_a_right (x : V) : ∑ y, a G y x = d G x :=
  sum_congr rfl (fun y _ => a_symm G y x)

/-- Number of common neighbors. -/
def co (x y : V) : ℝ := ∑ v, a G x v * a G y v

lemma sum_co (y : V) : ∑ x, co G x y = q G y := by
  unfold co q
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [← sum_mul, sum_a_right, mul_comm]

lemma a_mul_co (h : G.CliqueFree 3) (x y : V) : a G x y * co G x y = 0 := by
  simp only [co, mul_sum, ← mul_assoc, triangle G h, sum_const_zero]

/-- A general variation formula. Vary the original fractional signs only at the
neighbors of `z`. The second-order term vanishes in a triangle-free graph. -/
lemma vary_neigh (h : G.CliqueFree 3) (z : V) (f r : V → ℝ) :
    loss G (fun y => f y - 2 * (r y * a G z y)) =
      loss G f - 4 * ∑ y, r y * a G z y * (∑ v, a G y v * f v) := by
  have eq : (∑ y, ∑ v, r v * a G z v * (a G y v * f y)) =
      ∑ y, r y * a G z y * (∑ v, a G y v * f v) := by
    rw [sum_comm]
    simp only [mul_sum]
    exact sum_congr rfl fun y _ => sum_congr rfl fun v _ => by rw [a_symm G v y]
  calc
    _ = loss G f - 2 * (∑ y, r y * a G z y * (∑ v, a G y v * f v)) -
        2 * (∑ y, ∑ v, r v * a G z v * (a G y v * f y)) := by
      simp only [loss, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun y _ => sum_congr rfl fun v _ => ?_
      linarith only [congrArg (fun t => r y * r v * t) (triangle G h z y v)]
    _ = _ := by rw [eq]; ring

/-- Change a fraction `b y` of each vertex in the second neighborhood but not
in the first, putting it on the same side as the first neighborhood. -/
def twoSigns (x z : V) (b : V → ℝ) (y : V) : ℝ :=
  1 - 2 * a G x y - 2 * ((1 - a G x y) * b y * a G z y)

omit [Fintype V] in
lemma twoSigns_bounds (x z : V) (b : V → ℝ) (hb : ∀ y, 0 ≤ b y ∧ b y ≤ 1) (y : V) :
    -1 ≤ twoSigns G x z b y ∧ twoSigns G x z b y ≤ 1 := by
  classical
  by_cases hx : G.Adj x y <;> by_cases hz : G.Adj z y <;>
    norm_num [twoSigns, a, hx, hz]
  constructor <;> linarith [hb y]

lemma two_loss (h : G.CliqueFree 3) (x z : V) (b : V → ℝ) :
    loss G (twoSigns G x z b) =
      4 * (edges G - q G x - ∑ y, (1 - a G x y) * b y * a G z y *
        (d G y - 2 * co G x y)) := by
  have eq (y : V) : (∑ v, a G y v * (1 - 2 * a G x v)) = d G y - 2 * co G x y := by
    simp only [d, co, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun v _ => by ring
  unfold twoSigns
  rw [
    vary_neigh G h z (fun y => 1 - 2 * a G x y) (fun y => (1 - a G x y) * b y),
    neigh_loss G h]
  simp_rw [eq]
  ring

/-- Loss improvement available from removing high-overlap vertices from
consideration when making the second move. -/
def excess (y : V) : ℝ := ∑ x, max (2 * co G x y - d G y) 0

lemma excess_nonneg (y : V) : 0 ≤ excess G y := sum_nonneg fun _ _ => le_max_right _ _

/-- Probability of moving a vertex, before discarding unprofitable moves. -/
def rate (k : ℝ) (y : V) : ℝ := min (d G y) k / d G y

lemma rate_bounds (k : ℝ) (hk : 0 ≤ k) (y : V) :
    0 ≤ rate G k y ∧ rate G k y ≤ 1 := by
  have h := d_nonneg G y
  obtain h'|h' := h.eq_or_lt
  · simp [rate, ← h']
  · exact ⟨div_nonneg (le_min h hk) h, (div_le_iff₀ h').mpr (by simp)⟩

lemma rate_mul (k : ℝ) (hk : 0 ≤ k) (y : V) : rate G k y * d G y = min (d G y) k := by
  obtain h|h := (d_nonneg G y).eq_or_lt
  · simp [rate, ← h, hk]
  · exact div_mul_cancel₀ _ h.ne'

def response (k : ℝ) (x y : V) : ℝ :=
  if 2 * co G x y ≤ d G y then rate G k y else 0

lemma resp_bounds (k : ℝ) (hk : 0 ≤ k) (x y : V) :
    0 ≤ response G k x y ∧ response G k x y ≤ 1 := by
  unfold response; split
  · exact rate_bounds G k hk y
  · norm_num

lemma response_mul (h : G.CliqueFree 3) (k : ℝ) (hk : 0 ≤ k) (x y : V) :
    (1 - a G x y) * response G k x y * d G y * (d G y - 2 * co G x y) =
      min (d G y) k * ((1 - a G x y) * d G y - 2 * co G x y + max (2 * co G x y - d G y) 0) := by
  have eq := a_mul_co G h x y
  unfold response; split
  next hi =>
    rw [max_eq_right (by linarith : 2 * co G x y - d G y ≤ 0), mul_assoc _ (rate G k y), rate_mul G k hk]
    linarith only [congrArg (fun t => min (d G y) k * t) eq]
  next hi =>
    have hx : a G x y = 0 := (mul_eq_zero.mp eq).resolve_right (by linarith [d_nonneg G y])
    rw [max_eq_left (by linarith : 0 ≤ 2 * co G x y - d G y), hx]
    ring

def gain (k : ℝ) (x : V) : ℝ := ∑ y, min (d G y) k *
  ((1 - a G x y) * d G y - 2 * co G x y + max (2 * co G x y - d G y) 0)

lemma sum_two_loss (h : G.CliqueFree 3) (k : ℝ) (hk : 0 ≤ k) (x : V) :
    ∑ z, loss G (twoSigns G x z (response G k x)) =
      4 * ((Fintype.card V : ℝ) * (edges G - q G x) - gain G k x) := by
  simp_rw [two_loss G h]
  rw [← mul_sum, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, sum_comm]
  congr 2
  unfold gain
  refine sum_congr rfl fun y _ => ?_
  rw [← sum_mul, ← mul_sum, sum_a_right, response_mul G h k hk]

lemma sum_gain (k : ℝ) : ∑ x, gain G k x = ∑ y, min (d G y) k *
    (((Fintype.card V : ℝ) - d G y) * d G y - 2 * q G y + excess G y) := by
  unfold gain excess
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [← mul_sum, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, sum_sub_distrib,
    sum_co, sum_a_right, sum_const, card_univ, nsmul_eq_mul, mul_one]

lemma scalar_improvement (n t q' e : ℝ) (hn : 0 ≤ n) (hq : 0 ≤ q') :
    n^2 / 2 * t - n^3 / 18 + n / 3 * (t^2 - q') +
      (3 * n / 8 * (t - n / 3)^2 + min t (n / 6) * e) ≤
    n * t^2 + min t (n / 6) * ((n - t) * t - 2 * q' + e) := by
  rcases le_total t (n / 6) with h|h
  · rw [min_eq_left h]
    have h₁ := mul_nonneg (sub_nonneg.mpr h) (add_nonneg (sq_nonneg t) (by linarith : 0 ≤ 2 * q'))
    have h₂ := mul_nonneg hn (sq_nonneg (9 * t - n))
    linarith only [h₁, h₂]
  · rw [min_eq_right h]
    linarith only [mul_nonneg hn (sq_nonneg (t - n / 3))]

/-- The degree and neighborhood-overlap corrections to the `N²/18` bound,
multiplied by `N²`. -/
def correction : ℝ :=
  let n : ℝ := Fintype.card V
  ∑ y, (3 * n / 8 * (d G y - n / 3)^2 + min (d G y) (n / 6) * excess G y)

lemma correction_nonneg : 0 ≤ correction G := by
  apply sum_nonneg
  intro y _
  have ht := d_nonneg G y
  have he := excess_nonneg G y
  positivity

lemma correction_le :
    let n : ℝ := Fintype.card V
    n^2 * edges G - n^4 / 18 + correction G ≤
      n * (∑ y, d G y ^ 2) + ∑ x, gain G (n / 6) x := by
  let n : ℝ := Fintype.card V
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hh := sum_le_sum (s := univ) fun y _ =>
    scalar_improvement n (d G y) (q G y) (excess G y) hn (q_nonneg G y)
  rw [sum_add_distrib, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_d, sum_const,
    card_univ, nsmul_eq_mul, ← mul_sum, sum_sub_distrib, sum_q, sub_self, mul_zero, add_zero] at hh
  conv_rhs at hh => rw [sum_add_distrib, ← mul_sum, ← sum_gain G (n / 6)]
  change n^2 * edges G - n^4 / 18 + correction G ≤ _
  have e : n^2 / 2 * (2 * edges G) - (Fintype.card V : ℝ) * (n^3 / 18) =
      n^2 * edges G - n^4 / 18 := by change _ - n * _ = _; ring
  rw [e] at hh
  exact hh

lemma two_neighborhood_average (h : G.CliqueFree 3) :
    let n : ℝ := Fintype.card V
    (∑ x, ∑ z, loss G (twoSigns G x z (response G (n / 6) x))) ≤
      4 * (n^4 / 18 - correction G) := by
  let n : ℝ := Fintype.card V
  have ht : 0 ≤ n / 6 := by unfold n; positivity
  change (∑ x, ∑ z, loss G (twoSigns G x z (response G (n / 6) x))) ≤ 4 * (n^4 / 18 - correction G)
  simp_rw [sum_two_loss G h _ ht]
  rw [← mul_sum, sum_sub_distrib, ← mul_sum, sum_sub_distrib, sum_const, card_univ,
    nsmul_eq_mul, sum_q]
  have hh : n^2 * edges G - n^4 / 18 + correction G ≤
      n * (∑ y, d G y ^ 2) + ∑ x, gain G (n / 6) x := correction_le G
  change 4 * (n * (n * edges G - _) - _) ≤ _
  linarith only [hh]

/-- A bipartite subgraph obtained by first choosing two neighborhoods and then
rounding the signs on the second one. -/
theorem of_two_neighborhoods (h : G.CliqueFree 3) (k : ℕ)
    (hk : (Fintype.card V : ℝ)^4 / 18 - correction G ≤ (Fintype.card V : ℝ)^2 * k) :
    CanDelete G k := by
  cases isEmpty_or_nonempty V with
  | inl hV =>
    apply sparse
    have h' := sum_d G
    simp at h'
    rw [h']; positivity
  | inr hV =>
    let n : ℝ := Fintype.card V
    have hk' : 0 ≤ n / 6 := by unfold n; positivity
    by_contra hn
    have hl (x z : V) : 4 * (k : ℝ) < loss G (twoSigns G x z (response G (n / 6) x)) :=
      lt_of_not_ge fun hle => hn (canDelete_of_loss G k _
        (twoSigns_bounds G x z _ (resp_bounds G _ hk' x)) hle)
    have hh := sum_lt_sum_of_nonempty (s := univ) univ_nonempty fun x _ =>
      sum_lt_sum_of_nonempty (s := univ) univ_nonempty fun z _ => hl x z
    simp only [sum_const, card_univ, nsmul_eq_mul] at hh
    have hi := hh.trans_le (two_neighborhood_average G h)
    linarith only [hi, hk]

theorem universal (h : G.CliqueFree 3) (k : ℕ) (hk : Fintype.card V ^ 2 ≤ 18 * k) :
    CanDelete G k := by
  apply of_two_neighborhoods G h
  have h' : (Fintype.card V : ℝ)^2 ≤ 18 * k := by exact_mod_cast hk
  linarith only [mul_le_mul_of_nonneg_left h' (sq_nonneg (Fintype.card V : ℝ)),
    correction_nonneg G]

end
end Erdos23
