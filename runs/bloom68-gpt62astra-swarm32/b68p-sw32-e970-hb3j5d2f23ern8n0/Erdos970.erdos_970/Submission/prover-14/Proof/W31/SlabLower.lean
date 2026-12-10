import Submission.Proof.W31.Paths
import Submission.Proof.W31.PrimeBoxes

/-!
# A uniform lower bound on the moving slab

At `x = s.ell / t`, reserve `2.30*t` of the logarithmic level for two
terminal primes and the final state. Vary the common center of the bulk box
and the parity of its length so that this reserve is accurate to `0.001*t`.
All chosen edges satisfy the cubic test, even in the phase that only tests a
square. The fixed terminal boxes then put the last endpoint in `Target t`.
-/

namespace Pass31

open Filter Finset Real

/-- Round down or up to get the right phase, then move the center rather than
leaving a rounding error of order one in the sum of bulk exponents. -/
private theorem choose_bulk {A x : ℝ} (hA : 100 ≤ A) (hlo : A/2 ≤ x) (hhi : x ≤ A)
    (σ : Bool) : ∃ m : ℕ, 20 ≤ m ∧ (m : ℝ) ≤ 2*A ∧ m.bodd = σ ∧
      ∃ a ∈ Set.Icc (4/5 : ℝ) (19/20), (m : ℝ)*a = x - 2.30 := by
  let y := (x - 2.30) / 0.875
  let n := ⌊y⌋₊
  have hy : 0 ≤ y := div_nonneg (by linarith only [hA, hlo]) (by norm_num)
  have hxy : y * 0.875 = x - 2.30 := div_mul_cancel₀ _ (by norm_num)
  have hn₁ : (n : ℝ) ≤ y := Nat.floor_le hy
  have hn₂ : y < (n : ℝ) + 1 := Nat.lt_floor_add_one y
  obtain ⟨m, hmσ, h₁, h₂⟩ : ∃ m : ℕ, m.bodd = σ ∧ y-1 ≤ m ∧ (m : ℝ) ≤ y+1 := by
    by_cases hn : n.bodd = σ
    · exact ⟨n, hn, by linarith, by linarith⟩
    · exact ⟨n+1, by rw [Nat.bodd_succ, ← Bool.eq_not_of_ne (Ne.symm hn)],
        by push_cast; linarith, by push_cast; linarith⟩
  have hm : (20 : ℝ) ≤ m := by linarith only [hA, hlo, h₁, hxy]
  have hpos : 0 < (m : ℝ) := by linarith
  refine ⟨m, by exact_mod_cast hm, by linarith only [hA, hhi, h₂, hxy], hmσ,
    (x-2.30)/m, ⟨(le_div_iff₀ hpos).mpr ?_, (div_le_iff₀ hpos).mpr ?_⟩, ?_⟩
  · linarith only [hm, h₂, hxy]
  · linarith only [hm, h₁, hxy]
  · rw [mul_comm, div_mul_cancel₀ _ hpos.ne']

private theorem box_logs {p : ℕ} {t l r : ℝ} (h : p ∈ primeBox t l r) :
    p.Prime ∧ l*t < log p ∧ log p < r*t := by
  obtain ⟨hp, hl, hr⟩ := mem_primeBox.mp h
  have hp₀ : 0 < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  exact ⟨hp, (lt_log_iff_exp_lt hp₀).mpr hl, (log_lt_iff_lt_exp hp₀).mpr hr⟩

private noncomputable def logSum (vs : List ℕ) : ℝ := (vs.map fun v : ℕ ↦ log (v : ℝ)).sum

/-- Termwise bounds, with the number of summands retained explicitly. -/
private theorem logSum_bounds {vs : List ℕ} {l r : ℝ}
    (hb : ∀ v ∈ vs, l ≤ log v ∧ log v ≤ r) :
    vs.length * l ≤ logSum vs ∧ logSum vs ≤ vs.length * r := by
  constructor
  · simpa only [List.map_const', List.sum_replicate, nsmul_eq_mul, logSum] using
      List.sum_le_sum (fun v hv ↦ (hb v hv).1)
  · simpa only [List.map_const', List.sum_replicate, nsmul_eq_mul, logSum] using
      List.sum_le_sum (fun v hv ↦ (hb v hv).2)

/-- The log of the exact product denominator is the sum of the individual logs. -/
private theorem endState_ell_logSum {s : State} {vs : List ℕ} (he : s.E ≠ 0)
    (hpr : ∀ v ∈ vs, Nat.Prime v) : (endState s vs).ell = s.ell - logSum vs := by
  have hv : 0 < vs.prod := List.prod_pos fun v h ↦ (hpr v h).pos
  rw [State.ell, endState_E, log_div he (Nat.cast_ne_zero.mpr hv.ne'), Nat.cast_list_prod,
    log_list_prod]
  · simp [logSum, State.ell, List.map_map, Function.comp_def]
  · intro u hu
    obtain ⟨v, hv', rfl⟩ := List.mem_map.mp hu
    exact Nat.cast_ne_zero.mpr (hpr v hv').ne_zero

private theorem good_level_pos {s : State} (hs : s.Good) : 0 < s.E :=
  (Nat.cast_pos.mpr (Nat.zero_lt_of_lt hs.1)).trans_le hs.2

private theorem kid_of_cubic {s : State} (hs : s.Good) {p : ℕ} (hp : p.Prime)
    (hw : p < s.w) (hc : 3 * log p ≤ s.ell) : p ∈ s.kids := by
  have hβ : beta s.σ ≤ 3 := by cases s.σ <;> decide
  refine mem_kids.mpr ⟨hw, hp, (pow_le_pow_right₀ (by exact_mod_cast hp.one_le) hβ).trans ?_⟩
  apply (log_le_log_iff (pow_pos (Nat.cast_pos.mpr hp.pos) 3) (good_level_pos hs)).mp
  simpa only [log_pow, Nat.cast_ofNat, State.ell] using hc

/-- It suffices that the level *after the entire bulk* pays for two
additional copies of every bulk log: the third copy is still in the list. -/
private theorem passes_of_bulk_reserve {s : State} {vs : List ℕ} (hs : s.Good)
    (hdec : vs.Pairwise (· > ·)) (hw : ∀ v ∈ vs, v < s.w)
    (hp : ∀ v ∈ vs, Nat.Prime v)
    (hr : ∀ v ∈ vs, 2 * log v ≤ s.ell - logSum vs) : Passes s vs := by
  induction vs generalizing s with
  | nil => exact passes_nil _
  | cons v vs ih =>
    obtain ⟨hvgt, htdec⟩ := List.pairwise_cons.mp hdec
    have hp' (u : ℕ) (hu : u ∈ vs) := hp u (List.mem_cons_of_mem _ hu)
    have htail : 0 ≤ logSum vs := by
      apply List.sum_nonneg
      intro u hu
      obtain ⟨r, hr', rfl⟩ := List.mem_map.mp hu
      exact log_nonneg (by exact_mod_cast (hp' r hr').one_le)
    have hcons : logSum (v :: vs) = log v + logSum vs := rfl
    have hk := kid_of_cubic hs (hp v List.mem_cons_self) (hw v List.mem_cons_self)
      (by linarith only [hr v List.mem_cons_self, hcons, htail])
    refine ⟨hk, ih (good_child hk) htdec hvgt hp' ?_⟩
    intro u hu
    rw [ell_child hk]
    linarith only [hr u (List.mem_cons_of_mem _ hu), hcons]

private theorem nat_lt_of_log_lt {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (h : log p < log q) : p < q :=
  Nat.cast_lt.mp ((log_lt_log_iff (Nat.cast_pos.mpr hp) (Nat.cast_pos.mpr hq)).mp h)

/-- Geometric part: every list from the three specified boxes is an actual
passed path, with the *strict* terminal log-window and phase `false`. -/
theorem slabPath_mem_targetPaths {s : State} {t a η : ℝ} {m : ℕ}
    (hs : s.Good) (ht : 0 < t) (hw : 4*t < log s.w)
    (ha : a ∈ Set.Icc (4/5 : ℝ) (19/20)) (hη : η ≤ 0.001) (herr : (m : ℝ)*η ≤ 0.001)
    (hcenter : (m : ℝ)*a*t = s.ell - 2.30*t) (hphase : m.bodd = s.σ)
    {vs : List ℕ} {p q : ℕ} (hvs : vs ∈ primePrefixes t (a-η) (a+η) m)
    (hp : p ∈ primeBox t 0.749 0.751) (hq : q ∈ primeBox t 0.479 0.481) :
    vs ++ [p, q] ∈ s.targetPaths t := by
  obtain ⟨hlen, hdec, hvbox⟩ := mem_primePrefixes.mp hvs
  have hv (v : ℕ) (h : v ∈ vs) := box_logs (hvbox v h)
  obtain ⟨hpr, hpl, hpu⟩ := box_logs hp
  obtain ⟨hqr, hql, hqu⟩ := box_logs hq
  have hsum := logSum_bounds (fun v hv' ↦ ⟨(hv v hv').2.1.le, (hv v hv').2.2.le⟩)
  rw [hlen] at hsum
  have he := mul_le_mul_of_nonneg_right herr ht.le
  have hl : 2.299*t ≤ s.ell - logSum vs := by linarith only [he, hcenter, hsum.2]
  have hu : s.ell - logSum vs ≤ 2.301*t := by linarith only [he, hcenter, hsum.1]
  have hvl (v : ℕ) (h : v ∈ vs) : 0.79*t < log v :=
    (mul_le_mul_of_nonneg_right (by linarith only [ha.1, hη] : 0.79 ≤ a-η) ht.le).trans_lt (hv v h).2.1
  have hvu (v : ℕ) (h : v ∈ vs) : log v < 0.96*t := (hv v h).2.2.trans_le
    (mul_le_mul_of_nonneg_right (by linarith only [ha.2, hη]) ht.le)
  have hw₀ : 0 < s.w := Nat.zero_lt_of_lt hs.1
  have hbulk : Passes s vs := passes_of_bulk_reserve hs hdec
    (fun v h ↦ nat_lt_of_log_lt (hv v h).1.pos hw₀ (by linarith only [hvu v h, hw, ht]))
    (fun v h ↦ (hv v h).1) (fun v h ↦ by linarith only [hvu v h, hl, ht])
  let b := endState s vs
  have hb : b.Good := hbulk.endState_good hs
  have hbℓ : b.ell = s.ell - logSum vs :=
    endState_ell_logSum (good_level_pos hs).ne' (fun v h ↦ (hv v h).1)
  have hpw : p < b.w := by
    rw [show b.w = vs.getLastD s.w from endState_w ..]
    rcases List.mem_cons.mp (List.getLastD_mem_cons (l := vs) (a := s.w)) with eq | h
    · rw [eq]; exact nat_lt_of_log_lt hpr.pos hw₀ (by linarith only [hpu, hw, ht])
    · exact nat_lt_of_log_lt hpr.pos (hv _ h).1.pos (by linarith only [hpu, hvl _ h, ht])
  have hpk := kid_of_cubic hb hpr hpw (by linarith only [hpu, hl, hbℓ, ht])
  have hqp := nat_lt_of_log_lt hqr.pos hpr.pos (by linarith only [hqu, hpl, ht])
  have hqk := kid_of_cubic (good_child hpk) hqr hqp
    (by rw [ell_child hpk]; linarith only [hqu, hpu, hl, hbℓ, ht])
  have htarget_lo : 1.067*t ≤ ((b.child p).child q).ell := by
    rw [ell_child hqk, ell_child hpk]; linarith only [hqu, hpu, hl, hbℓ]
  have htarget_hi : ((b.child p).child q).ell ≤ 1.073*t := by
    rw [ell_child hqk, ell_child hpk]; linarith only [hql, hpl, hu, hbℓ]
  have hbσ : b.σ = false := by simp [b, endState_σ, hlen, hphase]
  refine mem_targetPaths.mpr ⟨passes_append.mpr ⟨hbulk, hpk, hqk, trivial⟩, ?_⟩
  rw [endState_append]
  change Target t ((b.child p).child q)
  exact ⟨by simp [hbσ], by linarith only [htarget_lo, ht], by linarith only [htarget_hi, ht],
    by rw [child_w]; linarith only [htarget_hi, hql, ht],
    by rw [child_w]; linarith only [htarget_lo, hqu, ht]⟩

private theorem pathWeight_lower {s : State} {t : ℝ} {vs : List ℕ}
    (hs : s.Good) (ht : 0 < t) (hvs : vs ∈ s.targetPaths t) :
    s.E/(2*t)^2 * (1 / (vs.prod : ℝ)) ≤ (endState s vs).E / (endState s vs).ell^2 := by
  have h := (mem_targetPaths.mp hvs).2
  have hE : 0 ≤ (endState s vs).E := by rw [endState_E]; exact div_nonneg (good_level_pos hs).le (Nat.cast_nonneg _)
  calc
    _ = (endState s vs).E / (2*t)^2 := by rw [endState_E]; ring
    _ ≤ _ := div_le_div_of_nonneg_left hE (sq_pos_of_pos h.ell_pos)
      (pow_le_pow_left₀ h.ell_pos.le (by linarith only [h.ell_le, ht]) 2)

/-- The two last entries recover both terminal choices, so there is no
multiplicity even if the set of allowed bulk lengths is not a singleton. -/
private def appendPair : (List ℕ × ℕ × ℕ) ↪ List ℕ where
  toFun x := x.1 ++ [x.2.1, x.2.2]
  inj' := by
    rintro ⟨vs, p, q⟩ ⟨ws, r, u⟩ h
    obtain ⟨rfl, he⟩ := List.append_inj' h rfl
    obtain ⟨rfl, rfl⟩ : p = r ∧ q = u := by simpa using he
    rfl

private theorem sum_appendPair (V : Finset (List ℕ)) (P Q : Finset ℕ) :
    (∑ us ∈ (V ×ˢ (P ×ˢ Q)).map appendPair, (1 : ℝ)/us.prod) =
      (∑ vs ∈ V, (1 : ℝ)/vs.prod) * ((∑ p ∈ P, (1 : ℝ)/p) * ∑ q ∈ Q, (1 : ℝ)/q) := by
  rw [sum_map, sum_product, sum_mul]
  refine sum_congr rfl fun vs _ ↦ ?_
  rw [sum_product, sum_mul_sum P Q, mul_sum]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun q _ ↦ ?_
  change (1 : ℝ)/(vs ++ [p,q]).prod = (1 / (vs.prod : ℝ)) * ((1/(p : ℝ)) * (1/(q : ℝ)))
  simp only [List.prod_append, List.prod_cons, List.prod_nil, mul_one, Nat.cast_mul, one_div,
    mul_inv_rev]
  ring

/-- Counting part: a Cartesian product of choices injects into the finite
sum defining `F`. The three factors are reciprocal masses, not cardinalities. -/
theorem appendPair_mass_le_F {s : State} {t : ℝ} (hs : s.Good) (ht : 0 < t)
    (V : Finset (List ℕ)) (P Q : Finset ℕ)
    (hpath : ∀ vs ∈ V, ∀ p ∈ P, ∀ q ∈ Q, vs ++ [p,q] ∈ s.targetPaths t) :
    s.E/(2*t)^2 * ((∑ vs ∈ V, (1 : ℝ)/vs.prod) *
      ((∑ p ∈ P, (1 : ℝ)/p) * ∑ q ∈ Q, (1 : ℝ)/q)) ≤ F t s := by
  let D := (V ×ˢ (P ×ˢ Q)).map appendPair
  have hsub : D ⊆ s.targetPaths t := by
    intro us hus
    obtain ⟨⟨vs, p, q⟩, h, rfl⟩ := mem_map.mp hus
    obtain ⟨hv, hpq⟩ := mem_product.mp h
    exact hpath vs hv p (mem_product.mp hpq).1 q (mem_product.mp hpq).2
  rw [← sum_appendPair, mul_sum]
  calc
    _ ≤ ∑ vs ∈ D, (endState s vs).E / (endState s vs).ell^2 :=
      sum_le_sum fun vs hv ↦ pathWeight_lower hs ht (hsub hv)
    _ ≤ F t s := sum_le_sum_of_subset_of_nonneg hsub fun vs _ _ ↦ by
      rw [endState_E]; exact div_nonneg (div_nonneg (good_level_pos hs).le (Nat.cast_nonneg _)) (sq_nonneg _)

/-- For each fixed `A ≥ 100`, one positive constant and one onset work on the
entire moving slab, for both root phases and all large prime endpoints. -/
theorem eventually_F_slab_lower (A : ℝ) (hA : 100 ≤ A) :
    ∃ c_A > (0 : ℝ), ∀ᶠ t : ℝ in atTop, ∀ s : State, s.Good →
      A*t/2 ≤ s.ell → s.ell ≤ A*t → 4*t < log s.w → c_A*s.E/t^2 ≤ F t s := by
  let M := ⌈2*A+2⌉₊
  have hM : 2*A+2 ≤ M := Nat.le_ceil _
  have hM₁ : 1 ≤ (M : ℝ) := by linarith only [hM, hA]
  have hM₀ := zero_lt_one.trans_le hM₁
  let η : ℝ := 0.001/M
  have hη : 0 < η := div_pos (by norm_num) hM₀
  have hηsmall : η ≤ 0.001 := (div_le_iff₀ hM₀).mpr (by linarith only [hM₁])
  have hMη : (M : ℝ)*η = 0.001 := by rw [mul_comm]; exact div_mul_cancel₀ _ hM₀.ne'
  obtain ⟨c, hc, hbulk⟩ := eventually_movingPrimePrefixMass_lower hη M
  refine ⟨c * (0.001*0.001) / 4, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ), hbulk,
    eventually_primeBoxMass_fixed (c := 0.749) (d := 0.751) (by norm_num) (by norm_num),
    eventually_primeBoxMass_fixed (c := 0.479) (d := 0.481) (by norm_num) (by norm_num)]
    with t ht hB hP hQ
  intro s hs hlo hhi hw
  obtain ⟨m, _, hm, hmσ, a, ha, hma⟩ := choose_bulk (x := s.ell/t) hA
    ((le_div_iff₀ ht).mpr (by linarith only [hlo])) ((div_le_iff₀ ht).mpr hhi) s.σ
  have hmM : (m : ℝ) ≤ M := by linarith only [hm, hM]
  have herr := (mul_le_mul_of_nonneg_right hmM hη.le).trans_eq hMη
  have hcenter : (m : ℝ)*a*t = s.ell - 2.30*t := by rw [hma, sub_mul, div_mul_cancel₀ _ ht.ne']
  have hV := hB a ha m (by exact_mod_cast hmM)
  have hp : (0.001 : ℝ) ≤ primeBoxMass t 0.749 0.751 := (by norm_num : (0.001 : ℝ) ≤ (0.751-0.749)/(2*0.751)).trans hP.1
  have hq : (0.001 : ℝ) ≤ primeBoxMass t 0.479 0.481 := (by norm_num : (0.001 : ℝ) ≤ (0.481-0.479)/(2*0.481)).trans hQ.1
  have hpq := mul_le_mul hp hq (by norm_num) ((by norm_num : (0 : ℝ) ≤ 0.001).trans hp)
  have hmass := mul_le_mul hV hpq (by norm_num) (hc.le.trans hV)
  calc
    c * (0.001*0.001) / 4 * s.E / t^2 = s.E/(2*t)^2 * (c * (0.001*0.001)) := by
      field_simp [ht.ne']; ring
    _ ≤ s.E/(2*t)^2 * (primePrefixMass t (a-η) (a+η) m *
        (primeBoxMass t 0.749 0.751 * primeBoxMass t 0.479 0.481)) :=
      mul_le_mul_of_nonneg_left hmass (div_nonneg (good_level_pos hs).le (sq_nonneg _))
    _ ≤ F t s := appendPair_mass_le_F hs ht _ _ _ fun _ hv _ hp' _ hq' ↦
      slabPath_mem_targetPaths hs ht hw ha hηsmall herr hcenter hmσ hv hp' hq'

end Pass31
