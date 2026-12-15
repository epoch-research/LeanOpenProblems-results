import Submission.Move
import Submission.Partition

/-! # Composition of cell moves and obstructions from extremality -/

noncomputable section
namespace Erdos1083
open Filter

variable {E X Y : Type} {a : E → X} {b : E → Y}
  {U : Ultrafilter ℕ} {s : ℕ → Finset E} {V : Ultrafilter (ℕ × E)}
  {L : ℕ → ℝ} {ε : ℝ} {w i j w' i' j' A B : ℕ}

private lemma move_count_pos {t : Finset E} : 0 < count t ↔ t.Nonempty := by
  rw [count, Nat.cast_pos, Finset.card_pos]

private lemma move_nonempty {t u : Finset E} {C : ℝ} (ht : t.Nonempty) (hC : 0 < C)
    (hu : count t ≤ C * count u) : u.Nonempty :=
  move_count_pos.mp ((mul_pos_iff_of_pos_left hC).mp ((move_count_pos.mpr ht).trans_le hu))

private lemma compose_saves {t u v : Finset E} {D δ : ℝ} (hD : 0 < D)
    (h : Saves a b t u D (δ/2) w i j) (g : Saves a b u v D (δ/2) w' i' j') :
    Saves a b t v D δ (w + w') (i + i') (j + j') := by
  have split : D ^ δ = D ^ (δ/2) * D ^ (δ/2) := by
    rw [← Real.rpow_add hD, add_halves]
  have endpoint {p q : ℕ} {x y z : ℝ} (h₁ : D ^ w * y ≤ D ^ p * D ^ (δ/2) * x)
      (h₂ : D ^ w' * z ≤ D ^ q * D ^ (δ/2) * y) :
      D ^ (w + w') * z ≤ D ^ (p + q) * D ^ δ * x := by
    calc
      _ = D ^ w * (D ^ w' * z) := by rw [pow_add, mul_assoc]
      _ ≤ D ^ w * (D ^ q * D ^ (δ/2) * y) := mul_le_mul_of_nonneg_left h₂ (by positivity)
      _ = D ^ q * D ^ (δ/2) * (D ^ w * y) := by ring
      _ ≤ D ^ q * D ^ (δ/2) * (D ^ p * D ^ (δ/2) * x) :=
        mul_le_mul_of_nonneg_left h₁ (by positivity)
      _ = _ := by rw [pow_add, split]; ring
  refine ⟨g.sub.trans h.sub, ?_, endpoint h.left g.left, endpoint h.right g.right⟩
  calc
    count t ≤ D ^ w * D ^ (δ/2) * count u := h.edges
    _ ≤ D ^ w * D ^ (δ/2) * (D ^ w' * D ^ (δ/2) * count v) :=
      mul_le_mul_of_nonneg_left g.edges (by positivity)
    _ = _ := by rw [pow_add, split]; ring

/-- Execute two moves in sequence, using half the error exponent for each. -/
theorem Move.add (h : Move a b U s V w i j) (g : Move a b U s V w' i' j') :
    Move a b U s V (w + w') (i + i') (j + j') := by
  obtain ⟨S, hS, m⟩ := h
  obtain ⟨T, hT, m'⟩ := g
  refine ⟨S ∩ T, inter_mem hS hT, fun δ hδ => ?_⟩
  filter_upwards [m (δ/2) (half_pos hδ), m' (δ/2) (half_pos hδ)] with k hm hm'
  intro c hc
  let C := ((2:ℝ) ^ k) ^ w * ((2:ℝ) ^ k) ^ (δ/2)
  have hC : 0 < C := by unfold C; positivity
  filter_upwards [hm c hc, hm' (c / C) (div_pos hc hC)] with n hn hn'
  intro t hts ht htc hne
  obtain ⟨u, hu⟩ := hn t hts (fun e he => (ht e he).1) htc hne
  have huc : c / C * count (s n) ≤ count u := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hC, mul_comm (count u)]
    exact htc.trans hu.edges
  obtain ⟨v, hv⟩ := hn' u (hu.sub.trans hts) (fun e he => (ht e (hu.sub he)).2) huc
    (move_nonempty hne hC hu.edges)
  exact ⟨v, compose_saves (by positivity) hu hv⟩

private lemma trivial_move : Move a b U s V 0 0 0 := by
  refine ⟨Set.univ, univ_mem, fun δ hδ => Eventually.of_forall fun k _ _ =>
    Eventually.of_forall fun _ t _ _ _ _ => ?_⟩
  have h : 1 ≤ ((2:ℝ) ^ k) ^ δ := Real.one_le_rpow (one_le_pow₀ (by norm_num)) hδ.le
  refine ⟨t, Finset.Subset.refl _, ?_, ?_, ?_⟩ <;>
    simp only [pow_zero, one_mul, count, occ] <;>
    exact le_mul_of_one_le_left (Nat.cast_nonneg _) h

/-- Repeat a move any fixed number of times, possibly zero. -/
theorem Move.mul (h : Move a b U s V w i j) (k : ℕ) :
    Move a b U s V (k * w) (k * i) (k * j) := by
  induction k with
  | zero => simpa only [zero_mul] using (trivial_move (a := a) (b := b) (U := U) (s := s) (V := V))
  | succ k ih => simpa only [Nat.succ_mul] using ih.add h

theorem Move.swap (h : Move a b U s V w i j) : Move b a U s V w j i := by
  obtain ⟨S, hS, m⟩ := h
  refine ⟨S, hS, fun δ hδ => ?_⟩
  filter_upwards [m δ hδ] with k hk
  intro c hc
  filter_upwards [hk c hc] with n hn
  intro t hts ht htc hne
  obtain ⟨u, hu⟩ := hn t hts ht htc hne
  exact ⟨u, hu.sub, hu.edges, hu.right, hu.left⟩

theorem Extremal.swap (h : Extremal a b U s L A B ε) : Extremal b a U s L B A ε := by
  refine ⟨h.pos, h.lim, ?_, fun D hD => ?_⟩
  · filter_upwards [h.size] with n hn
    exact ⟨hn.1, hn.2.2, hn.2.1⟩
  · filter_upwards [h.bound D hD] with n hn
    intro t hts hb ha
    rw [add_comm (B : ℝ)]
    exact hn t hts ha hb

open scoped Classical in
private lemma move_occ_mono {t u : Finset E} (h : t ⊆ u) : occ a t ≤ occ a u :=
  Nat.cast_le.mpr (Finset.card_le_card (Finset.image_subset_image h))

/-- The additional loss for reducing the left endpoint count from the level
achieved by a move to the one required by extremality at scale `D ^ d`. -/
private def thinExp (A d i w : ℕ) (δ : ℝ) : ℝ := (A : ℝ) * d + i - w + δ

private lemma thin_saved {D δ R : ℝ} {d : ℕ} {t u : Finset E}
    (hD : 1 < D) (hδ : 0 < δ) (hR : D ^ d ≤ R) (hi : w ≤ A * d + i)
    (hu : u.Nonempty) (he : D ^ w * occ a u ≤ D ^ i * D ^ δ * occ a t)
    (ht : occ a t ≤ R ^ A) :
    ∃ v ⊆ u, occ a v ≤ (R / D ^ d) ^ A ∧
      count u ≤ 4 * D ^ thinExp A d i w δ * count v := by
  classical
  have hD0 : 0 < D := zero_lt_one.trans hD
  have hn : 1 ≤ (R / D ^ d) ^ A := one_le_pow₀ ((one_le_div (pow_pos hD0 _)).mpr hR)
  have hM : 1 ≤ D ^ thinExp A d i w δ := by
    have hi' : (w : ℝ) ≤ (A : ℝ) * d + i := by exact_mod_cast hi
    exact Real.one_le_rpow hD.le (add_nonneg (sub_nonneg.mpr hi') hδ.le)
  refine thin_image u a _ _ hu hn hM ?_
  change occ a u ≤ _
  apply (mul_le_mul_iff_right₀ (pow_pos hD0 w)).mp
  refine (he.trans (mul_le_mul_of_nonneg_left ht (by positivity))).trans_eq ?_
  rw [div_pow, ← pow_mul, div_mul_eq_mul_div, ← mul_div_assoc, eq_div_iff (by positivity)]
  have hpow : D ^ i * D ^ δ * D ^ (d * A) = D ^ w * D ^ thinExp A d i w δ := by
    simp only [← Real.rpow_natCast D, ← Real.rpow_add hD0, Nat.cast_mul, thinExp]
    congr 1
    ring
  calc
    _ = D ^ i * D ^ δ * D ^ (d * A) * R ^ A := by ac_rfl
    _ = _ := by rw [hpow]; ring

/-- One quarter of the exponent gain absorbs the constant losses; the other
three quarters pay for the move and the two endpoint thinnings. -/
private lemma edge_budget {D δ c S T X Y Z : ℝ} {d : ℕ} (hD : 0 < D)
    (hδ : 4 * δ = (d : ℝ) * ε) (hw : w = i + j + d) (hS : 0 < S)
    (hcost : 64 < c * D ^ δ) (ht : c * S ≤ T) (hu : T ≤ D ^ w * D ^ δ * X)
    (hv : X ≤ 4 * D ^ thinExp A d i w δ * Y) (hz : Y ≤ 4 * D ^ thinExp B d j w δ * Z)
    (hb : Z * (D ^ d) ^ ((A : ℝ) + B - 1 + ε) ≤ 4 * S) : False := by
  let M := D ^ thinExp A d i w δ
  let N := D ^ thinExp B d j w δ
  have hpow : D ^ δ * (D ^ w * D ^ δ) * M * N =
      (D ^ d) ^ ((A : ℝ) + B - 1 + ε) := by
    have hw' : (w : ℝ) = (i : ℝ) + j + d := by exact_mod_cast hw
    rw [← Real.rpow_natCast D d, ← Real.rpow_mul hD.le]
    simp only [M, N, ← Real.rpow_natCast D, ← Real.rpow_add hD, thinExp]
    congr 1
    linear_combination hδ - hw'
  have hrest : c * S ≤ D ^ w * D ^ δ * (4 * M * (4 * N * Z)) := by
    refine (ht.trans hu).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact hv.trans (mul_le_mul_of_nonneg_left hz (by positivity))
  apply lt_irrefl (64 * S)
  calc
    64 * S < c * D ^ δ * S := mul_lt_mul_of_pos_right hcost hS
    _ = D ^ δ * (c * S) := by ac_rfl
    _ ≤ D ^ δ * (D ^ w * D ^ δ * (4 * M * (4 * N * Z))) :=
      mul_le_mul_of_nonneg_left hrest (by positivity)
    _ = 16 * (Z * (D ^ d) ^ ((A : ℝ) + B - 1 + ε)) := by rw [← hpow]; ring
    _ ≤ 16 * (4 * S) := mul_le_mul_of_nonneg_left hb (by norm_num)
    _ = 64 * S := by ring

/-- A move beating the extremal exponent after both endpoints are thinned
cannot be available on a wide band. -/
theorem Extremal.ban (e : Extremal a b U s L A B ε) (h : Wide U s V)
    (m : Move a b U s V w i j) {d : ℕ} (hd : 0 < d) (hw : w = i + j + d)
    (hi : i + d ≤ B * d) (hj : j + d ≤ A * d) : False := by
  classical
  obtain ⟨S, hS, hm⟩ := m
  obtain ⟨c, hc, hmass⟩ := h.mass S hS
  let δ := (d : ℝ) * ε / 4
  have hδ : 0 < δ := div_pos (mul_pos (Nat.cast_pos.mpr hd) e.pos) (by norm_num)
  have htop : Tendsto (fun k : ℕ => (2:ℝ) ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hlarge := ((tendsto_rpow_atTop hδ).comp htop).eventually_gt_atTop (64 / c)
  obtain ⟨k, hk, hD, hcost⟩ := ((hm δ hδ).and ((htop.eventually_gt_atTop 1).and hlarge)).exists
  let D := (2:ℝ) ^ k
  change 1 < D at hD
  have hD0 : 0 < D := zero_lt_one.trans hD
  have hcD : 64 < c * D ^ δ := (div_lt_iff₀' hc).mp hcost
  have hDd : 1 < D ^ d := one_lt_pow₀ hD hd.ne'
  obtain ⟨n, ⟨hne, ha, hb⟩, hL, hbnd, hmass', hn⟩ :=
    (e.size.and ((e.lim.eventually_ge_atTop (D ^ d)).and
      ((e.bound (D ^ d) hDd).and (hmass.and (hk c hc))))).exists
  let t := (s n).filter fun x => (n, x) ∈ S
  have ht : t ⊆ s n := Finset.filter_subset _ _
  have hct : c * count (s n) ≤ count t := hmass'
  have htne : t.Nonempty := move_count_pos.mp ((mul_pos hc (move_count_pos.mpr hne)).trans_le hct)
  obtain ⟨u, hu⟩ := hn t ht (fun _ he => (Finset.mem_filter.mp he).2) hct htne
  have hune := move_nonempty htne (by positivity) hu.edges
  obtain ⟨v, hv, hva, hcv⟩ := thin_saved hD hδ hL (show w ≤ A * d + i by omega)
    hune hu.left ((move_occ_mono ht).trans ha)
  obtain ⟨z, hz, hzb, hcz⟩ := thin_saved hD hδ hL (show w ≤ B * d + j by omega)
    (move_nonempty hune (by positivity) hcv)
    ((mul_le_mul_of_nonneg_left (move_occ_mono (a := b) hv) (pow_pos hD0 w).le).trans hu.right)
    ((move_occ_mono ht).trans hb)
  have hfinal := hbnd z (hz.trans (hv.trans (hu.sub.trans ht))) ((move_occ_mono hz).trans hva) hzb
  have heq : 4 * δ = (d : ℝ) * ε := by unfold δ; ring
  exact edge_budget hD0 heq hw (move_count_pos.mpr hne) hcD hct hu.edges hcv hcz hfinal

/-- Mix one-sided moves in an integral ratio. If the first move does not
already suffice, make the left endpoint constraint an equality. -/
theorem Extremal.ban_mix (e : Extremal a b U s L A B ε) (h : Wide U s V)
    (hA : 2 ≤ A) (hB : 2 ≤ B) {p t q r : ℕ}
    (m1 : Move a b U s V (p + t) 0 t) (m2 : Move a b U s V (q + r) r 0)
    (hp : 0 < p) (hq : 0 < q)
    (hmix : t * r ≤ (A - 1) * p * r + (B - 1) * q * t) : False := by
  have add_one {x y n : ℕ} (hy : 2 ≤ y) (hx : x ≤ (y - 1) * n) : x + n ≤ y * n := by
    calc
      _ ≤ (y - 1) * n + n := Nat.add_le_add_right hx n
      _ = y * n := by rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ y)]
  by_cases ht : t ≤ (A - 1) * p
  · exact e.ban h m1 hp (by omega) (add_one hB (Nat.zero_le _)) (add_one hA ht)
  let k := (A - 1) * q
  let l := t - (A - 1) * p
  have ht' : (A - 1) * p + l = t := Nat.add_sub_of_le (by omega)
  have hsum : k * p + l * q = q * t := by
    calc
      _ = q * ((A - 1) * p + l) := by unfold k; ring
      _ = _ := by rw [ht']
  have hd : 0 < q * t := Nat.mul_pos hq (by omega)
  refine e.ban h ((m1.mul k).add (m2.mul l)) hd ?_ ?_ ?_
  · rw [← hsum]; ring
  · apply add_one hB
    simp only [mul_zero, zero_add]
    have htr : t * r = (A - 1) * p * r + l * r := by rw [← add_mul, ht']
    rw [htr, mul_assoc (B - 1) q t] at hmix
    exact Nat.le_of_add_le_add_left hmix
  · apply add_one hA
    simp only [k, mul_zero, add_zero, mul_assoc, le_refl]

end Erdos1083
