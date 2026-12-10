import Submission.LowerDefs

namespace E571

open Filter Finset SimpleGraph

/-- The prefix determines an outgoing solution: `proj` does not read the
output coordinates of its second point. -/
private def completePrefix {z u h s : ℕ} {K : Type} [CommRing K]
    (c : CIdx u h s → K) (x : Pt z u K) (a : Fin z → K) : Pt z u K :=
  Sum.elim a fun i => ∑ t : Fin h, ∑ j : Fin s,
    c (i, t, j) * (proj t.val x (Sum.elim a (fun _ => 0))) ^ j.val

/-- Hence any solution is exactly the completion of its own prefix. -/
private theorem polyRel_iff_completed {z u h s : ℕ} {K : Type} [CommRing K]
    (c : CIdx u h s → K) (x y : Pt z u K) :
    PolyRel c x y ↔ y = completePrefix c x (fun j => y (.inl j)) := by
  constructor
  · intro hy
    funext j
    cases j with
    | inl j => rfl
    | inr i => exact hy i
  · intro hy i
    exact congrFun hy (.inr i)

open scoped Classical in
private theorem prefix_card_le_degree_add_one {z u h s p : ℕ} [Fact p.Prime]
    (c : CIdx u h s → ZMod p) (x : Pt z u (ZMod p)) :
    p ^ z ≤ (PolyGraph c).degree x + 1 := by
  classical
  let G := PolyGraph (z := z) c
  let f := completePrefix c x
  have hf : Function.Injective f := by
    intro a b hab
    funext i
    exact congrFun hab (.inl i)
  have hrel (a : Fin z → ZMod p) : PolyRel c x (f a) := (polyRel_iff_completed ..).2 rfl
  calc
    p ^ z = (univ : Finset (Fin z → ZMod p)).card := by simp
    _ ≤ (insert x (G.neighborFinset x)).card := by
      apply card_le_card_of_injOn f _ hf.injOn
      intro a _
      by_cases heq : f a = x
      · exact mem_insert.mpr (Or.inl heq)
      · exact mem_insert.mpr (Or.inr ((G.mem_neighborFinset x _).mpr ⟨Ne.symm heq, Or.inl (hrel a)⟩))
    _ ≤ G.degree x + 1 := card_insert_le _ _

private theorem free_of_no_placements (P : Template) {t : ℕ} {W : Type}
    {G : SimpleGraph W} (h : ¬ Placements P (Fin t) G) : (P.power t).graph.Free G := by
  rintro ⟨f⟩
  apply h
  refine ⟨f.toEmbedding, fun i e => ?_⟩
  exact f.toHom.map_adj (Or.inl ⟨(i, e), rfl, rfl⟩)

/-- Summing the prefix bound sacrifices at most one loop per vertex and a
factor two for the two ends of each edge. -/
private theorem prime_order_bound (P : Template) (hlt : P.nu < P.ne) {t p : ℕ}
    [hp : Fact p.Prime] (c : P.Indices → ZMod p)
    (hc : ¬ Placements P (Fin t) (PolyGraph (z := P.nz) c)) :
    p ^ P.ne * p ^ P.nz ≤ 4 * extremalNumber (p ^ P.ne) (P.power t).graph := by
  classical
  let W := Pt P.nz P.nu (ZMod p)
  let G : SimpleGraph W := PolyGraph c
  have hcard : Fintype.card W = p ^ P.ne := by
    simp [W, Pt, Template.nz, Nat.sub_add_cancel hlt.le]
  have hz : P.nz ≠ 0 := (Nat.sub_pos_of_lt hlt).ne'
  have htwo : 2 ≤ p ^ P.nz := hp.out.two_le.trans (Nat.le_self_pow hz p)
  have hd (x : W) : p ^ P.nz ≤ 2 * G.degree x := by
    have h : p ^ P.nz ≤ G.degree x + 1 := prefix_card_le_degree_add_one c x
    omega
  have hfree : (P.power t).graph.Free G := free_of_no_placements P hc
  calc
    p ^ P.ne * p ^ P.nz = ∑ _ : W, p ^ P.nz := by simp [hcard]
    _ ≤ ∑ x : W, 2 * G.degree x := sum_le_sum fun x _ => hd x
    _ = 4 * G.edgeFinset.card := by rw [← mul_sum, G.sum_degrees_eq_twice_card_edges]; omega
    _ ≤ _ := Nat.mul_le_mul_left 4 (by simpa only [hcard] using card_edgeFinset_le_extremalNumber hfree)

/-- Bertrand at the floor of the `e`th root gives a prime order above `n`
with bounded overshoot, even if `n` is not a perfect power. -/
private theorem prime_host_order (e M n : ℕ) (he : e ≠ 0) (hn : 2 ≤ n) (hM : M ^ e ≤ n) :
    ∃ p : ℕ, p.Prime ∧ M ≤ p ∧ n ≤ p ^ e ∧ p ^ e ≤ 2 ^ e * n := by
  let b := e.nthRoot n
  have hb : 1 ≤ b := (Nat.le_nthRoot_iff he).2 (by simpa using (show 1 ≤ n by omega))
  obtain ⟨p, hp, hbp, hpb⟩ := Nat.exists_prime_lt_and_le_two_mul b (by omega)
  refine ⟨p, hp, ((Nat.le_nthRoot_iff he).2 hM).trans hbp.le, ?_, ?_⟩
  · exact (Nat.lt_pow_nthRoot_add_one he n).le.trans (Nat.pow_le_pow_left hbp e)
  · calc
      p ^ e ≤ (2 * b) ^ e := Nat.pow_le_pow_left hpb e
      _ = 2 ^ e * b ^ e := mul_pow ..
      _ ≤ 2 ^ e * n := Nat.mul_le_mul_left _ (Nat.pow_nthRoot_le_iff.mpr (Or.inl he))

/-- Transfer an extremal edge count from a larger order by comparing the
numbers of unordered pairs. This does not require padding a free graph. -/
private theorem compare_orders {W : Type} (H : SimpleGraph W) {n N : ℕ} (hn : 2 ≤ n)
    (hnN : n ≤ N) {K : ℝ} (hK : (N : ℝ) ≤ K * n) :
    (extremalNumber N H : ℝ) ≤ (2 * K ^ 2) * extremalNumber n H := by
  have hc : (N.choose 2 : ℝ) ≤ (2 * K ^ 2) * n.choose 2 := by
    rw [Nat.cast_choose_two, Nat.cast_choose_two]
    have hn' : 2 ≤ (n : ℝ) := by exact_mod_cast hn
    calc
      _ ≤ (N : ℝ) ^ 2 / 2 := by nlinarith only [Nat.cast_nonneg (α := ℝ) N]
      _ ≤ (K * n) ^ 2 / 2 := by gcongr
      _ = K ^ 2 * ((n : ℝ) ^ 2 / 2) := by ring
      _ ≤ K ^ 2 * ((n : ℝ) * (n - 1)) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg K)
        nlinarith only [mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr hn')]
      _ = _ := by ring
  have hpos (k : ℕ) (hk : 2 ≤ k) : 0 < (k.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos hk
  have hr := antitoneOn_extremalNumber_div_choose_two H (show n ∈ Set.Ici 2 from hn)
    (show N ∈ Set.Ici 2 from hn.trans hnN) hnN
  apply (mul_le_mul_iff_left₀ (hpos n hn)).mp
  calc
    _ ≤ (extremalNumber n H : ℝ) * N.choose 2 :=
      (div_le_div_iff₀ (hpos N (hn.trans hnN)) (hpos n hn)).mp hr
    _ ≤ (extremalNumber n H : ℝ) * ((2 * K ^ 2) * n.choose 2) :=
      mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)
    _ = _ := by ring

/-- Dense placement-free polynomial graphs give a power-law lower bound at
all sufficiently large orders, for the same fixed power of the template. -/
theorem lower_all_orders (P : Template) (hu : 0 < P.nu) (hlt : P.nu < P.ne) (hfree : P.FiniteFree) :
    ∃ t : ℕ, 0 < t ∧ ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      c * (n : ℝ) ^ (1 + (P.nz : ℝ) / P.ne) ≤ (SimpleGraph.extremalNumber n (P.power t).graph : ℝ) := by
  obtain ⟨t, M, ht, hf⟩ := hfree
  have he : P.ne ≠ 0 := (hu.trans hlt).ne'
  let K : ℝ := 2 ^ P.ne
  have hKpos : 0 < 8 * K ^ 2 := by dsimp [K]; positivity
  refine ⟨t, ht, 1 / (8 * K ^ 2), one_div_pos.mpr hKpos, ?_⟩
  filter_upwards [eventually_ge_atTop (max 2 (M ^ P.ne))] with n hn
  have hn2 : 2 ≤ n := (le_max_left ..).trans hn
  obtain ⟨p, hp, hM, hnN, hsize⟩ := prime_host_order P.ne M n he hn2 ((le_max_right ..).trans hn)
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨c, hc⟩ := hf p hM
  let H := (P.power t).graph
  have hcomp := compare_orders H hn2 hnN (K := K) (by dsimp [K]; exact_mod_cast hsize)
  have hnN' : (n : ℝ) ≤ (p : ℝ) ^ P.ne := by exact_mod_cast hnN
  have hd : (n : ℝ) ^ ((P.nz : ℝ) / P.ne) ≤ (p : ℝ) ^ P.nz := calc
    _ ≤ ((p : ℝ) ^ P.ne) ^ ((P.nz : ℝ) / P.ne) :=
      Real.rpow_le_rpow (Nat.cast_nonneg n) hnN' (by positivity)
    _ = (p : ℝ) ^ P.nz := by
      rw [← Real.rpow_natCast_mul (Nat.cast_nonneg p), mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr he),
        Real.rpow_natCast]
  have hnpos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [one_div, inv_mul_le_iff₀ hKpos, Real.rpow_add hnpos, Real.rpow_one]
  calc
    _ ≤ (p : ℝ) ^ P.ne * (p : ℝ) ^ P.nz := mul_le_mul hnN' hd (by positivity) (by positivity)
    _ ≤ 4 * (extremalNumber (p ^ P.ne) H : ℝ) := by exact_mod_cast prime_order_bound P hlt c hc
    _ ≤ 4 * ((2 * K ^ 2) * (extremalNumber n H : ℝ)) := mul_le_mul_of_nonneg_left hcomp (by norm_num)
    _ = _ := by ring

end E571
