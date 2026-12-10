import Submission.Proof.W31.Paths

/-!
# Finite change of level in the ordinary passed-prime tree

Only the real level varies; the strict prime cutoff `w` and starting phase `σ`
are held fixed. Each edge of a passed path has an *integer* threshold at the
root. In particular, the ordinary path support factors through the natural
floor of a nonnegative level. A jump at `m` has a divisor cover indexed by a
prime factor of `m` and an exponent in `{2,3}`. Nothing here asserts floor
invariance of the separate logarithmic `Target` predicate.
-/

namespace Pass31.LevelTransport
open Finset

/-- Integer root-level threshold of the edge `p` after prefix `u`. -/
def cut (σ : Bool) (u : List ℕ) (p : ℕ) : ℕ :=
  u.prod * p ^ beta (σ ^^ u.length.bodd)

private theorem cast_cut_le_iff {s : State} {u : List ℕ} {p : ℕ} (hu : 0 < u.prod) :
    (cut s.σ u p : ℝ) ≤ s.E ↔ (p : ℝ)^beta (s.σ ^^ u.length.bodd) ≤ s.E / u.prod := by
  rw [le_div_iff₀ (Nat.cast_pos.mpr hu)]
  simp only [cut, Nat.cast_mul, Nat.cast_pow, mul_comm]

/-- Prefix checks at the root, before division. Positivity of the prefix
product follows from passage, even when the root is not `Good`. -/
theorem passes_iff_cut_checks {s : State} {ps : List ℕ} : Passes s ps ↔
    ∀ (u : List ℕ) (p : ℕ) (v : List ℕ), ps = u ++ p :: v →
      p < u.getLastD s.w ∧ p.Prime ∧ 0 < u.prod ∧ (cut s.σ u p : ℝ) ≤ s.E := by
  constructor
  · rintro h u p v rfl
    have hu := (passes_append.mp h).1.prod_pos
    obtain ⟨hw, hp, he⟩ := passes_iff_prefix_checks.mp h u p v rfl
    exact ⟨hw, hp, hu, (cast_cut_le_iff hu).2 he⟩
  · intro h
    apply passes_iff_prefix_checks.mpr
    intro u p v huv
    obtain ⟨hw, hp, hu, he⟩ := h u p v huv
    exact ⟨hw, hp, (cast_cut_le_iff hu).1 he⟩

/-- Passage is monotone in arbitrary real root levels, for either phase. -/
theorem passes_mono {D E : ℝ} {w : ℕ} {σ : Bool} {ps : List ℕ} (hDE : D ≤ E)
    (h : Passes ⟨D,w,σ⟩ ps) : Passes ⟨E,w,σ⟩ ps := by
  apply passes_iff_cut_checks.mpr
  intro u p v he
  obtain ⟨hw, hp, hu, hc⟩ := passes_iff_cut_checks.mp h u p v he
  exact ⟨hw, hp, hu, hc.trans hDE⟩

theorem paths_mono (w : ℕ) (σ : Bool) : Monotone (fun D : ℝ => (State.mk D w σ).paths) :=
  fun _ _ h _ hp => mem_paths.mpr (passes_mono h (mem_paths.mp hp))

theorem pathProducts_mono (w : ℕ) (σ : Bool) : Monotone (fun D : ℝ => (State.mk D w σ).pathProducts) :=
  fun _ _ h => image_subset_image (paths_mono w σ h)

theorem passes_iff_of_floor_eq {D E : ℝ} {w : ℕ} {σ : Bool} {ps : List ℕ}
    (hD : 0 ≤ D) (hE : 0 ≤ E) (h : ⌊D⌋₊ = ⌊E⌋₊) :
    Passes ⟨D,w,σ⟩ ps ↔ Passes ⟨E,w,σ⟩ ps := by
  have hc (k : ℕ) : (k : ℝ) ≤ D ↔ (k : ℝ) ≤ E := by
    rw [← Nat.le_floor_iff hD, ← Nat.le_floor_iff hE, h]
  simp only [passes_iff_cut_checks, hc]

theorem paths_eq_of_floor_eq {D E : ℝ} (w : ℕ) (σ : Bool)
    (hD : 0 ≤ D) (hE : 0 ≤ E) (h : ⌊D⌋₊ = ⌊E⌋₊) :
    (State.mk D w σ).paths = (State.mk E w σ).paths := by
  ext ps
  exact mem_paths.trans ((passes_iff_of_floor_eq hD hE h).trans mem_paths.symm)

theorem pathProducts_eq_of_floor_eq {D E : ℝ} (w : ℕ) (σ : Bool)
    (hD : 0 ≤ D) (hE : 0 ≤ E) (h : ⌊D⌋₊ = ⌊E⌋₊) :
    (State.mk D w σ).pathProducts = (State.mk E w σ).pathProducts :=
  congrArg (image List.prod) (paths_eq_of_floor_eq w σ hD hE h)

theorem paths_floor {D : ℝ} (w : ℕ) (σ : Bool) (hD : 0 ≤ D) :
    (State.mk (⌊D⌋₊ : ℝ) w σ).paths = (State.mk D w σ).paths :=
  paths_eq_of_floor_eq w σ (Nat.cast_nonneg _) hD (Nat.floor_natCast _)

theorem pathProducts_floor {D : ℝ} (w : ℕ) (σ : Bool) (hD : 0 ≤ D) :
    (State.mk (⌊D⌋₊ : ℝ) w σ).pathProducts = (State.mk D w σ).pathProducts :=
  pathProducts_eq_of_floor_eq w σ (Nat.cast_nonneg _) hD (Nat.floor_natCast _)

/-- A first failed edge of an arbitrary list: its preceding prefix still passes. -/
theorem exists_first_failed_cut {s : State} {ps : List ℕ} (hn : ¬ Passes s ps) :
    ∃ (u : List ℕ) (p : ℕ) (v : List ℕ), ps = u ++ p :: v ∧
      Passes s u ∧ p ∉ (endState s u).kids := by
  induction ps generalizing s with
  | nil => exact (hn (passes_nil s)).elim
  | cons q qs ih =>
    by_cases hq : q ∈ s.kids
    · obtain ⟨u, p, v, he, hu, hp⟩ := ih (s := s.child q) (fun h => hn ⟨hq,h⟩)
      exact ⟨q :: u, p, v, congrArg (q :: ·) he, ⟨hq,hu⟩, hp⟩
    · exact ⟨[], q, qs, rfl, passes_nil _, hq⟩

/-- Crossing from `D` to `E`: the first previously failed edge has an integer
threshold in `(D,E]`, with the actual phase and prefix of the path. -/
theorem exists_first_new_cut {D E : ℝ} {w : ℕ} {σ : Bool} {ps : List ℕ}
    (h : Passes ⟨E,w,σ⟩ ps) (hn : ¬ Passes ⟨D,w,σ⟩ ps) :
    ∃ (u : List ℕ) (p : ℕ) (v : List ℕ), ps = u ++ p :: v ∧
      Passes ⟨D,w,σ⟩ u ∧ p.Prime ∧ D < (cut σ u p : ℝ) ∧ (cut σ u p : ℝ) ≤ E := by
  obtain ⟨u,p,v,he,hpre,hfail⟩ := exists_first_failed_cut hn
  obtain ⟨hw,hp,hu,hcut⟩ := passes_iff_cut_checks.mp h u p v he
  refine ⟨u,p,v,he,hpre,hp,lt_of_not_ge (fun hle => hfail ?_),hcut⟩
  apply mem_kids.mpr
  rw [endState_w, endState_σ, endState_E]
  exact ⟨hw,hp,(cast_cut_le_iff (s := ⟨D,w,σ⟩) hu).mp hle⟩

/-- For one integer jump the first new threshold is exactly `m`. -/
theorem exists_first_cut_eq_of_pred {m w : ℕ} {σ : Bool} {ps : List ℕ}
    (h : Passes ⟨(m:ℝ),w,σ⟩ ps) (hn : ¬ Passes ⟨((m-1:ℕ):ℝ),w,σ⟩ ps) :
    ∃ (u : List ℕ) (p : ℕ) (v : List ℕ), ps = u ++ p :: v ∧
      Passes ⟨((m-1:ℕ):ℝ),w,σ⟩ u ∧ p.Prime ∧ cut σ u p = m := by
  obtain ⟨u,p,v,he,hu,hp,hlo,hhi⟩ := exists_first_new_cut h hn
  have hlo' : m - 1 < cut σ u p := by exact_mod_cast hlo
  have hhi' : cut σ u p ≤ m := by exact_mod_cast hhi
  exact ⟨u,p,v,he,hu,hp,by omega⟩

/-- Change of the actual distinct-product support at integer boundary `m`.
At `m=0` the natural predecessor is also zero. -/
noncomputable def jumpChanges (m w : ℕ) (σ : Bool) : Finset ℕ :=
  (State.mk (m:ℝ) w σ).pathProducts \ (State.mk ((m-1:ℕ):ℝ) w σ).pathProducts

/-- The newly allowed divisor `a*p` is exactly the cofactor of `p^(b-1)`
in the threshold `a*p^b`. Its cube covers the threshold also in the square case. -/
theorem divisor_of_cut {a p b m : ℕ} (ha : 0 < a) (hp : p.Prime)
    (hb : b = 2 ∨ b = 3) (he : a * p^b = m) :
    p ∈ m.primeFactors ∧ m / p^(b-1) = a*p ∧ m ≤ (a*p)^3 := by
  have hfac : m = (a*p)*p^(b-1) := by
    rw [Nat.mul_assoc, ← pow_succ', Nat.sub_add_cancel (show 1 ≤ b by omega), he]
  have hd : p ∣ m := hfac ▸ dvd_mul_of_dvd_left (dvd_mul_left p a) _
  have hm : 0 < m := he ▸ Nat.mul_pos ha (pow_pos hp.pos _)
  refine ⟨hp.mem_primeFactors hd hm.ne', ?_, ?_⟩
  · rw [hfac, Nat.mul_div_cancel _ (pow_pos hp.pos _)]
  · rw [← he, mul_pow]
    exact Nat.mul_le_mul (by simpa using (pow_le_pow_right₀ ha (by decide : 1 ≤ 3)))
      (pow_le_pow_right₀ hp.one_le (by omega))

/-- Pointwise one-jump certificate. There are no other changed products and
no spurious root term. Both signs use their own actual square/cube phases. -/
theorem jumpChanges_cover {m w d : ℕ} {σ : Bool} (hm : 0 < m) (hd : d ∈ jumpChanges m w σ) :
    0 < d ∧ d ≤ m ∧ ∃ p ∈ m.primeFactors, ∃ b ∈ ({2,3} : Finset ℕ),
      m / p^(b-1) ∣ d ∧ m ≤ (m / p^(b-1))^3 := by
  obtain ⟨hhi,hlo⟩ := mem_sdiff.mp hd
  obtain ⟨ps,hps,rfl⟩ := mem_image.mp hhi
  have h := mem_paths.mp hps
  have hn : ¬ Passes ⟨((m-1:ℕ):ℝ),w,σ⟩ ps := fun hh => hlo (mem_image.mpr ⟨ps,mem_paths.mpr hh,rfl⟩)
  obtain ⟨u,p,v,he,hu,hp,hcut⟩ := exists_first_cut_eq_of_pred h hn
  let b := beta (σ ^^ u.length.bodd)
  have hb : b = 2 ∨ b = 3 := by dsimp only [b, beta]; split <;> simp
  obtain ⟨hpf,hdiv,hcube⟩ := divisor_of_cut hu.prod_pos hp hb hcut
  refine ⟨h.prod_pos, ?_, p,hpf,b,by simpa only [mem_insert, mem_singleton] using hb, ?_, ?_⟩
  · have hle : (ps.prod : ℝ) ≤ (m:ℝ) := h.prod_le (by exact_mod_cast hm : 1 ≤ (m:ℝ))
    exact Nat.cast_le.mp hle
  · rw [hdiv, he, List.prod_append, List.prod_cons, ← Nat.mul_assoc]
    exact dvd_mul_right ..
  · simpa only [hdiv] using hcube

/-- Ordinary independent main, *normalized* (before multiplication by the row
length). The signed real coefficient is a fixed function of the product. -/
noncomputable def normalizedMain (c : ℕ → ℝ) (s : State) : ℝ := ∑ d ∈ s.pathProducts, c d

/-- The usual signed coefficient for both supports. -/
noncomputable def moebiusCoeff (d : ℕ) : ℝ := (ArithmeticFunction.moebius d : ℝ) / d

theorem abs_moebiusCoeff_le (d : ℕ) : |moebiusCoeff d| ≤ 1 / (d : ℝ) := by
  rw [moebiusCoeff, abs_div, abs_of_nonneg (Nat.cast_nonneg d : (0:ℝ) ≤ d)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))

theorem abs_moebiusCoeff_of_mem {s : State} {d : ℕ} (hd : d ∈ s.pathProducts) :
    |moebiusCoeff d| = 1 / (d : ℝ) := by
  obtain ⟨ps, hp, rfl⟩ := mem_image.mp hd
  rw [moebiusCoeff, abs_div, abs_of_nonneg (Nat.cast_nonneg ps.prod : (0:ℝ) ≤ ps.prod)]
  congr 1
  exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree (mem_paths.mp hp).squarefree_prod

/-- List-sign convention: each descent changes the sign once, starting with `+1`
at `[]`, independently of which phase controls the first cut. -/
theorem moebiusCoeff_of_passes {s : State} {ps : List ℕ} (h : Passes s ps) :
    moebiusCoeff ps.prod = (-1 : ℝ)^ps.length / ps.prod := by
  have hlen := congrArg List.length h.eq_reverse_primeFactorsList
  simp only [List.length_reverse] at hlen
  simp [moebiusCoeff, ArithmeticFunction.moebius_apply_of_squarefree h.squarefree_prod,
    ArithmeticFunction.cardFactors_apply, ← hlen]

theorem normalizedMain_moebius_eq_paths (s : State) : normalizedMain moebiusCoeff s =
    ∑ ps ∈ s.paths, (-1 : ℝ)^ps.length / ps.prod := by
  rw [normalizedMain, sum_pathProducts]
  exact sum_congr rfl fun ps hp => moebiusCoeff_of_passes (mem_paths.mp hp)

theorem normalizedMain_floor (c : ℕ → ℝ) (w : ℕ) (σ : Bool) {D : ℝ} (hD : 0 ≤ D) :
    normalizedMain c ⟨(⌊D⌋₊ : ℝ),w,σ⟩ = normalizedMain c ⟨D,w,σ⟩ := by
  simp only [normalizedMain, pathProducts_floor w σ hD]

/-- Exact cancellation of the common signed coefficients, not a claim that
the signed main itself is monotone. -/
theorem main_sub_eq_sum_sdiff (c : ℕ → ℝ) {s t : State} (h : s.pathProducts ⊆ t.pathProducts) :
    normalizedMain c t - normalizedMain c s = ∑ d ∈ t.pathProducts \ s.pathProducts, c d :=
  (sum_sdiff_eq_sub h).symm

/-- Only the coefficients on changed products need be bounded. -/
theorem abs_main_sub_le_sdiff {c : ℕ → ℝ} {s t : State} (h : s.pathProducts ⊆ t.pathProducts)
    (hc : ∀ d ∈ t.pathProducts \ s.pathProducts, |c d| ≤ 1 / (d : ℝ)) :
    |normalizedMain c t - normalizedMain c s| ≤ ∑ d ∈ t.pathProducts \ s.pathProducts, 1 / (d : ℝ) := by
  rw [main_sub_eq_sum_sdiff c h]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum hc)

theorem abs_main_sub_le_of_le {D E : ℝ} {w : ℕ} {σ : Bool} {c : ℕ → ℝ}
    (hDE : D ≤ E) (hc : ∀ d, |c d| ≤ 1 / (d : ℝ)) :
    |normalizedMain c ⟨E,w,σ⟩ - normalizedMain c ⟨D,w,σ⟩| ≤
      ∑ d ∈ (State.mk E w σ).pathProducts \ (State.mk D w σ).pathProducts, 1 / (d : ℝ) :=
  abs_main_sub_le_sdiff (pathProducts_mono w σ hDE) (fun d _ => hc d)

/-- Purely finite budget to be estimated by the divisor-harmonic bound. -/
noncomputable def jumpMass (m w : ℕ) (σ : Bool) : ℝ := ∑ d ∈ jumpChanges m w σ, 1 / (d : ℝ)

theorem jumpMass_nonneg (m w : ℕ) (σ : Bool) : 0 ≤ jumpMass m w σ :=
  sum_nonneg fun _ _ => by positivity

theorem abs_main_jump_le {m w : ℕ} {σ : Bool} {c : ℕ → ℝ} (hc : ∀ d, |c d| ≤ 1 / (d : ℝ)) :
    |normalizedMain c ⟨(m:ℝ),w,σ⟩ - normalizedMain c ⟨((m-1:ℕ):ℝ),w,σ⟩| ≤ jumpMass m w σ :=
  abs_main_sub_le_of_le (Nat.cast_le.mpr (Nat.sub_le m 1)) hc

private theorem abs_main_nat_sub_le {a b w : ℕ} {σ : Bool} {c : ℕ → ℝ}
    (hab : a ≤ b+1) (hba : b ≤ a+1) (hc : ∀ d, |c d| ≤ 1 / (d : ℝ)) :
    |normalizedMain c ⟨(b:ℝ),w,σ⟩ - normalizedMain c ⟨(a:ℝ),w,σ⟩| ≤ jumpMass (max a b) w σ := by
  rcases lt_trichotomy a b with h | rfl | h
  · rw [max_eq_right h.le, show a = b-1 by omega]
    exact abs_main_jump_le hc
  · simpa only [max_self, sub_self, abs_zero] using (jumpMass_nonneg a w σ)
  · rw [max_eq_left h.le, abs_sub_comm, show b = a-1 by omega]
    exact abs_main_jump_le hc

/-- Arbitrary nonnegative real levels whose natural floors are at distance at
most one, in *either* order. Bound by a single boundary, not by two sums. -/
theorem abs_main_sub_le_of_floor_close {D E : ℝ} {w : ℕ} {σ : Bool} {c : ℕ → ℝ}
    (hD : 0 ≤ D) (hE : 0 ≤ E) (hDE : ⌊D⌋₊ ≤ ⌊E⌋₊+1) (hED : ⌊E⌋₊ ≤ ⌊D⌋₊+1)
    (hc : ∀ d, |c d| ≤ 1 / (d : ℝ)) :
    |normalizedMain c ⟨E,w,σ⟩ - normalizedMain c ⟨D,w,σ⟩| ≤ jumpMass (max ⌊D⌋₊ ⌊E⌋₊) w σ := by
  rw [← normalizedMain_floor c w σ hD, ← normalizedMain_floor c w σ hE]
  exact abs_main_nat_sub_le hDE hED hc

/-- Also handles exact distance one, including an integral level moved *down* by one. -/
theorem abs_main_sub_le_of_close {D E : ℝ} {w : ℕ} {σ : Bool} {c : ℕ → ℝ}
    (hD : 0 ≤ D) (hE : 0 ≤ E) (h : |E-D| ≤ 1) (hc : ∀ d, |c d| ≤ 1 / (d : ℝ)) :
    |normalizedMain c ⟨E,w,σ⟩ - normalizedMain c ⟨D,w,σ⟩| ≤ jumpMass (max ⌊D⌋₊ ⌊E⌋₊) w σ := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  apply abs_main_sub_le_of_floor_close hD hE _ _ hc
  · rw [← Nat.floor_add_one hE]
    exact Nat.floor_mono (by linarith)
  · rw [← Nat.floor_add_one hD]
    exact Nat.floor_mono (by linarith)

/-- Strict closeness, as in `Cof13.len_error`, pins the natural length to the
floor or to the ceiling of the real level. At an integer they coincide. -/
theorem floor_or_ceil_of_close {D : ℝ} {M : ℕ} (hD : 0 ≤ D) (h : |(M:ℝ) - D| < 1) :
    M = ⌊D⌋₊ ∨ M = ⌈D⌉₊ := by
  obtain ⟨hlo,hhi⟩ := abs_lt.mp h
  by_cases hle : (M:ℝ) ≤ D
  · exact Or.inl ((Nat.floor_eq_iff hD).mpr ⟨hle,by linarith⟩).symm
  · have hM : 0 < M := Nat.cast_pos.mp (hD.trans_lt (lt_of_not_ge hle))
    right
    apply ((Nat.ceil_eq_iff hM.ne').mpr _).symm
    rw [Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]
    exact ⟨by linarith, (lt_of_not_ge hle).le⟩

/-- Physical cofactor row: no assumption that `M ≥ D`. If `M = ⌊D⌋₊` the
mains are exactly equal; otherwise the sole possible boundary is `⌊D⌋₊+1`. -/
theorem abs_main_sub_le_of_floor_or_ceil {D : ℝ} {M w : ℕ} {σ : Bool} {c : ℕ → ℝ}
    (hD : 0 ≤ D) (hM : M = ⌊D⌋₊ ∨ M = ⌈D⌉₊) (hc : ∀ d, |c d| ≤ 1 / (d : ℝ)) :
    |normalizedMain c ⟨(M:ℝ),w,σ⟩ - normalizedMain c ⟨D,w,σ⟩| ≤ jumpMass (⌊D⌋₊+1) w σ := by
  rw [← normalizedMain_floor c w σ hD]
  by_cases heq : M = ⌊D⌋₊
  · simpa only [heq, sub_self, abs_zero] using jumpMass_nonneg (⌊D⌋₊+1) w σ
  · have hceil := hM.resolve_left heq
    have hs : M = ⌊D⌋₊+1 := by have := Nat.floor_le_ceil D; have := Nat.ceil_le_floor_add_one D; omega
    rw [hs]
    simpa only [Nat.add_sub_cancel] using (abs_main_jump_le (m := ⌊D⌋₊+1) (w := w) (σ := σ) hc)

theorem abs_main_sub_le_of_row_close {D : ℝ} {M w : ℕ} {σ : Bool} {c : ℕ → ℝ}
    (hD : 0 ≤ D) (h : |(M:ℝ) - D| < 1) (hc : ∀ d, |c d| ≤ 1 / (d : ℝ)) :
    |normalizedMain c ⟨(M:ℝ),w,σ⟩ - normalizedMain c ⟨D,w,σ⟩| ≤ jumpMass (⌊D⌋₊+1) w σ :=
  abs_main_sub_le_of_floor_or_ceil hD (floor_or_ceil_of_close hD h) hc

/-- Separate changing the sieve level from changing the multiplier (interval
length). No estimate on the comparator or on the divisor cover is assumed. -/
theorem abs_scaled_main_sub_le_of_row_close {D : ℝ} {M w : ℕ} {σ : Bool} {c : ℕ → ℝ}
    (hD : 0 ≤ D) (h : |(M:ℝ) - D| < 1) (hc : ∀ d, |c d| ≤ 1 / (d : ℝ)) :
    |(M:ℝ) * normalizedMain c ⟨(M:ℝ),w,σ⟩ - D * normalizedMain c ⟨D,w,σ⟩| ≤
      M * jumpMass (⌊D⌋₊+1) w σ + |(M:ℝ)-D| * |normalizedMain c ⟨D,w,σ⟩| := by
  set a := normalizedMain c ⟨(M:ℝ),w,σ⟩
  set b := normalizedMain c ⟨D,w,σ⟩
  have hab : |a-b| ≤ jumpMass (⌊D⌋₊+1) w σ := abs_main_sub_le_of_row_close hD h hc
  calc
    |(M:ℝ)*a - D*b| = |M*(a-b) + (M-D)*b| := by congr 1; ring
    _ ≤ |(M:ℝ)*(a-b)| + |(M-D)*b| := abs_add_le ..
    _ ≤ _ := by rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg M)]; gcongr

end Pass31.LevelTransport
