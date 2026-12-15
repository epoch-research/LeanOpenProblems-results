import Submission.PlaneDef

/-! Counting projections with five uniquely determined joins. -/

namespace EP713
open SimpleGraph Finset
open scoped Classical
variable {V : Type} [Fintype V]

namespace TreeCount
noncomputable section

private abbrev Tuple (V : Type) := V × V × V × V × V × V

/-- Tree homomorphisms, in the order used by `Spot`. -/
private def trees (R : SimpleGraph V) : Finset (Tuple V) :=
  univ.filter fun ⟨L, M, x, c, t, y⟩ =>
    R.Adj t c ∧ (R.Adj t x ∧ R.Adj x L) ∧ (R.Adj t y ∧ R.Adj y M)

/-- Two successive neighbor choices. With `f = id` these form an arm of the tree. -/
private def two (R : SimpleGraph V) (t : V) (f : V → V) : Finset (Σ _ : V, V) :=
  (R.neighborFinset t).sigma fun x => R.neighborFinset (f x)

private lemma two_bound {q : ℕ} {R : SimpleGraph V} (hr : ∀ v, R.degree v ≤ q)
    (t : V) (f : V → V) : #(two R t f) ≤ q^2 := by
  simp only [two, card_sigma, card_neighborFinset_eq_degree, pow_two]
  calc
    _ ≤ #(R.neighborFinset t) • q := sum_le_card_nsmul _ _ _ (fun _ _ => hr _)
    _ ≤ _ := by
      rw [smul_eq_mul, card_neighborFinset_eq_degree]
      exact Nat.mul_le_mul_right _ (hr t)

/-- Count all arms instead by their middle vertex. -/
private lemma arm_sum (R : SimpleGraph V) :
    ∑ t, #(two R t id) = ∑ x, R.degree x ^ 2 := by
  simp only [two, card_sigma, id_eq, card_neighborFinset_eq_degree]
  simp only [neighborFinset_eq_filter, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro x _
  have h : univ.filter (fun t => R.Adj t x) = R.neighborFinset x := by
    ext t
    simp only [mem_filter, mem_univ, true_and, mem_neighborFinset, R.adj_comm t x]
  rw [← sum_filter, h, sum_const, smul_eq_mul, card_neighborFinset_eq_degree, pow_two]

/-- Fixing `t` leaves a neighbor `c` and two independent arms. -/
private lemma count (R : SimpleGraph V) :
    #(trees R) = ∑ t, R.degree t * #(two R t id)^2 := by
  let S : Finset (Σ _ : V, V × (Σ _ : V, V) × (Σ _ : V, V)) :=
    univ.sigma fun t => R.neighborFinset t ×ˢ (two R t id ×ˢ two R t id)
  calc
    _ = #S := by
      refine card_bij' (fun ⟨L, M, x, c, t, y⟩ _ => ⟨t, c, ⟨x, L⟩, ⟨y, M⟩⟩)
        (fun ⟨t, c, ⟨x, L⟩, ⟨y, M⟩⟩ _ => (L, M, x, c, t, y)) ?_ ?_ ?_ ?_
      · rintro ⟨L, M, x, c, t, y⟩ hz
        simpa only [trees, S, two, id_eq, mem_filter, mem_univ, mem_sigma, mem_product,
          mem_neighborFinset] using hz
      · rintro ⟨t, c, ⟨x, L⟩, ⟨y, M⟩⟩ hz
        simpa only [trees, S, two, id_eq, mem_filter, mem_univ, mem_sigma, mem_product,
          mem_neighborFinset] using hz
      · rintro ⟨L, M, x, c, t, y⟩ _; rfl
      · rintro ⟨t, c, ⟨x, L⟩, ⟨y, M⟩⟩ _; rfl
    _ = _ := by simp only [S, card_sigma, card_product, card_neighborFinset_eq_degree, pow_two]

/-- The correction term `2*r^3*(a^2-b)` sums to zero for degrees `a` and
arm counts `b`. The linear term thus charges five times the degree deficit. -/
private lemma pointwise {a b r : ℝ} (ha : 0 ≤ a) (har : a ≤ r) (hbr : b ≤ r^2) :
    5*r^4*a - 4*r^5 ≤ a*b^2 + 2*r^3*(a^2-b) := by
  have hr := ha.trans har
  linarith only [mul_nonneg ha (sq_nonneg (b-r^2)),
    mul_nonneg (show 0 ≤ 2*r^2 by positivity)
      (mul_nonneg (sub_nonneg.mpr har) (sub_nonneg.mpr hbr)),
    mul_nonneg (show 0 ≤ 2*r^3 by positivity) (sq_nonneg (a-r))]

private lemma lower {q : ℕ} (R : SimpleGraph V) (hc : Fintype.card V = q^2)
    {d : ℝ} (hr : ∀ v, R.degree v ≤ q)
    (he : (1-d) * (q:ℝ)^3 ≤ 2 * R.edgeFinset.card) :
    (1-5*d) * (q:ℝ)^7 ≤ #(trees R) := by
  have hsum : (1-d) * (q:ℝ)^3 ≤ ∑ t, (R.degree t : ℝ) := by
    rw [← Nat.cast_sum, R.sum_degrees_eq_twice_card_edges, Nat.cast_mul, Nat.cast_ofNat]
    exact he
  have harms : ∑ t, (#(two R t id) : ℝ) = ∑ x, (R.degree x : ℝ)^2 := by
    exact_mod_cast arm_sum R
  have hp (t : V) := pointwise (a := (R.degree t : ℝ)) (b := (#(two R t id) : ℝ))
    (r := (q:ℝ)) (by positivity) (by exact_mod_cast hr t) (by exact_mod_cast two_bound hr t id)
  have hs := sum_le_sum (s := univ) fun t _ => hp t
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, card_univ,
    nsmul_eq_mul, hc, Nat.cast_pow, harms, sub_self, mul_zero, add_zero] at hs
  rw [count, Nat.cast_sum]
  simp only [Nat.cast_mul, Nat.cast_pow]
  linarith only [hs, mul_le_mul_of_nonneg_left hsum (show 0 ≤ 5*(q:ℝ)^4 by positivity)]

private abbrev Triple (V : Type) := V × V × V

/-- Besides repeated joins, allow the diagonal wedges `(a,a,x)`. -/
private def bad (R : SimpleGraph V) : Finset (Triple V) :=
  crowd R ∪ (univ.sigma fun a => R.neighborFinset a).image fun z => (z.1, z.1, z.2)

private lemma bad_of_not_join {R : SimpleGraph V} {a b x : V}
    (ha : R.Adj a x) (hb : R.Adj b x) (hn : ¬ Join R a b x) : (a, b, x) ∈ bad R := by
  apply mem_union.mpr
  by_cases hab : a = b
  · subst b
    right
    exact mem_image.mpr ⟨⟨a, x⟩, mem_sigma.mpr ⟨mem_univ _, (R.mem_neighborFinset _ _).mpr ha⟩, rfl⟩
  · left
    refine mem_filter.mpr ⟨mem_univ _, hab, ha, hb, ?_⟩
    by_contra h
    exact hn ⟨hab, ha, hb, fun y hay hby => not_not.mp fun hne => h ⟨y, hne, hay, hby⟩⟩

private lemma bad_bound {q : ℕ} {R : SimpleGraph V} (hc : Fintype.card V = q^2)
    (hr : ∀ v, R.degree v ≤ q) : #(bad R) ≤ #(crowd R) + q^3 := by
  refine (card_union_le _ _).trans (Nat.add_le_add le_rfl (card_image_le.trans ?_))
  simp only [card_sigma, card_neighborFinset_eq_degree]
  calc
    _ ≤ #(univ : Finset V) • q := sum_le_card_nsmul _ _ _ (fun _ _ => hr _)
    _ = _ := by rw [smul_eq_mul, card_univ, hc, pow_succ q 2]

/-- Complete a bad wedge `w` by three neighbor choices, then put the six
vertices in the required order using `out`. -/
private def grow (R : SimpleGraph V) (f g : Triple V → V) (h : Triple V → V → V)
    (out : Triple V → V → V → V → Tuple V) : Finset (Tuple V) :=
  ((bad R).sigma fun w => R.neighborFinset (f w) ×ˢ two R (g w) (h w)).image
    fun z => out z.1 z.2.1 z.2.2.1 z.2.2.2

private lemma mem_grow {R : SimpleGraph V} {f g : Triple V → V} {h : Triple V → V → V}
    {out : Triple V → V → V → V → Tuple V} (w : Triple V) (u v s : V)
    (hw : w ∈ bad R) (hu : R.Adj (f w) u) (hv : R.Adj (g w) v) (hs : R.Adj (h w v) s) :
    out w u v s ∈ grow R f g h out := by
  refine mem_image.mpr ⟨⟨w, u, v, s⟩, ?_, rfl⟩
  simp only [two, mem_sigma, mem_product, mem_neighborFinset]
  exact ⟨hw, hu, hv, hs⟩

private lemma grow_bound {q : ℕ} {R : SimpleGraph V} (hr : ∀ v, R.degree v ≤ q)
    (f g : Triple V → V) (h : Triple V → V → V) (out : Triple V → V → V → V → Tuple V) :
    #(grow R f g h out) ≤ #(bad R) * q^3 := by
  refine card_image_le.trans ?_
  rw [card_sigma]
  calc
    _ ≤ #(bad R) • q^3 := by
      apply sum_le_card_nsmul
      intro w _
      rw [card_product, card_neighborFinset_eq_degree, show q^3 = q * q^2 by ring]
      exact Nat.mul_le_mul (hr _) (two_bound hr _ _)
    _ = _ := by rw [smul_eq_mul]

private def spots (R : SimpleGraph V) : Finset (Tuple V) :=
  univ.filter fun z => Spot R z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2

/-- In each of the five possible failures, grow the tree from that wedge. -/
private lemma cover {q : ℕ} {R : SimpleGraph V} (hr : ∀ v, R.degree v ≤ q) :
    #(trees R) ≤ #(spots R) + 5 * (#(bad R) * q^3) := by
  let LX := grow R (fun w => w.2.1) (fun w => w.2.1) (fun _ => id)
    (fun w c y M => (w.1, M, w.2.2, c, w.2.1, y))
  let MY := grow R (fun w => w.2.1) (fun w => w.2.1) (fun _ => id)
    (fun w c x L => (L, w.1, x, c, w.2.1, w.2.2))
  let XC := grow R (fun w => w.1) (fun w => w.2.2) (fun _ => id)
    (fun w L y M => (L, M, w.1, w.2.1, w.2.2, y))
  let YC := grow R (fun w => w.1) (fun w => w.2.2) (fun _ => id)
    (fun w M x L => (L, M, x, w.2.1, w.2.2, w.1))
  let XY := grow R (fun w => w.1) (fun w => w.2.1) (fun w _ => w.2.2)
    (fun w L M c => (L, M, w.1, c, w.2.2, w.2.1))
  have hsub : trees R ⊆ spots R ∪ LX ∪ MY ∪ XC ∪ YC ∪ XY := by
    rintro ⟨L, M, x, c, t, y⟩ hz
    obtain ⟨htc, ⟨htx, hxL⟩, hty, hyM⟩ := (mem_filter.mp hz).2
    simp only [mem_union]
    by_cases hxy : Join R x y t
    case neg =>
      right
      exact mem_grow (x, y, t) L M c (bad_of_not_join htx.symm hty.symm hxy) hxL hyM htc
    left
    by_cases hyc : Join R y c t
    case neg =>
      right
      exact mem_grow (y, c, t) M x L (bad_of_not_join hty.symm htc.symm hyc) hyM htx hxL
    left
    by_cases hxc : Join R x c t
    case neg =>
      right
      exact mem_grow (x, c, t) L y M (bad_of_not_join htx.symm htc.symm hxc) hxL hty hyM
    left
    by_cases hmy : Join R M t y
    case neg =>
      right
      exact mem_grow (M, t, y) c x L (bad_of_not_join hyM.symm hty hmy) htc htx hxL
    left
    by_cases hlx : Join R L t x
    case neg =>
      right
      exact mem_grow (L, t, x) c y M (bad_of_not_join hxL.symm htx hlx) htc hty hyM
    left
    exact mem_filter.mpr ⟨mem_univ _, hlx, hmy, hxc, hyc, hxy⟩
  let b := #(bad R) * q^3
  have add {S : Finset (Tuple V)} {n : ℕ} (f g h out) (hs : #S ≤ n) :
      #(S ∪ grow R f g h out) ≤ n + b :=
    (card_union_le _ _).trans (Nat.add_le_add hs (grow_bound hr f g h out))
  calc
    _ ≤ #(spots R ∪ LX ∪ MY ∪ XC ∪ YC ∪ XY) := card_le_card hsub
    _ ≤ #(spots R) + b + b + b + b + b := by
      iterate 5 apply add
      exact le_rfl
    _ = _ := by dsimp [b]; ring

end
end TreeCount

open TreeCount in
theorem good_tree {q : ℕ} (R : SimpleGraph V) (hc : Fintype.card V = q^2)
    (d : ℝ) (hd : 0 < d) (hle : d ≤ 1) (hq : 1 ≤ d * (q:ℝ))
    (hr : ∀ v, R.degree v ≤ q)
    (he : (1-d) * (q:ℝ)^3 ≤ 2 * R.edgeFinset.card)
    (hw : ((crowd R).card : ℝ) ≤ d * (q:ℝ)^4) :
    (1-100*d) * (q:ℝ)^7 ≤ ((#{z : V × V × V × V × V × V |
       Spot R z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2} : ℕ) : ℝ) := by
  change (1-100*d) * (q:ℝ)^7 ≤ (#(spots R) : ℝ)
  have hq1 : 1 ≤ (q:ℝ) := hq.trans (mul_le_of_le_one_left (Nat.cast_nonneg q) hle)
  have hq0 := zero_lt_one.trans_le hq1
  have hq3 := pow_nonneg hq0.le 3
  have hb : (#(bad R) : ℝ) ≤ #(crowd R) + (q:ℝ)^3 := by exact_mod_cast bad_bound hc hr
  have hb' : (#(bad R) : ℝ) ≤ 2*d * (q:ℝ)^4 := by
    linarith only [hw, hb, mul_le_mul_of_nonneg_right hq hq3]
  have hcov : (#(trees R) : ℝ) ≤ #(spots R) + 5 * (#(bad R) * (q:ℝ)^3) := by
    exact_mod_cast cover hr
  calc
    _ ≤ (1-15*d) * (q:ℝ)^7 :=
      (mul_lt_mul_of_pos_right (by linarith only [hd]) (pow_pos hq0 7)).le
    _ ≤ _ := by
      linarith only [lower R hc hr he, hcov, mul_le_mul_of_nonneg_right hb' hq3]

end EP713
