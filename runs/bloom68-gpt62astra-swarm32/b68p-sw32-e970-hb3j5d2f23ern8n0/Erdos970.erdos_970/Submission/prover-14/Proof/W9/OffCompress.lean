import FormalConjecturesUtil

/-!
# Compressing an off-center incidence row

`compress_off_row` indexes `X` from its least position by steps of `m*s`. The image
of the index set is exactly `X`, so any further restriction on positions (e.g. `n ∈ J`)
is preserved. The affine prime coordinate is an integer, including when the sign is `-1`;
its value at every retained index is the cast of a natural prime strictly above `y`.
-/

namespace W9

/-- Cancel `v` modulo `m`, then combine the two coprime divisibilities. No primality
of the row values, or sign restriction on `sig`, is needed for this step. -/
theorem offRow_step_dvd_sub {m s v : ℕ} {n0 n t0 t u sig : ℤ}
    (hms : m.Coprime s) (hmv : m.Coprime v) (hs : n0 ≡ n [ZMOD (s : ℤ)])
    (h0 : (v : ℤ) * n0 - u = sig * m * t0) (hn : (v : ℤ) * n - u = sig * m * t) :
    (m : ℤ) * s ∣ n - n0 := by
  refine hms.isCoprime.mul_dvd (hmv.isCoprime.dvd_of_dvd_mul_left ?_) hs.dvd
  exact ⟨sig * (t - t0), by linear_combination hn - h0⟩

/-- For a finite nonempty set in `(A,A+H]`, a common positive step from the minimum
produces an exact chart in `range (H/d+1)`. The set may have arbitrary holes. -/
theorem exists_interval_step_chart {X : Finset ℤ} {A : ℤ} {H d : ℕ} (hX : X.Nonempty)
    (hI : X ⊆ Finset.Ioc A (A + H)) (hd : 0 < d)
    (hstep : ∀ n ∈ X, (d : ℤ) ∣ n - X.min' hX) :
    ∃ S : Finset ℕ, S ⊆ Finset.range (H / d + 1) ∧ S.card = X.card ∧
      S.image (fun j : ℕ => X.min' hX + (d : ℤ) * j) = X ∧ 0 ∈ S := by
  let n0 := X.min' hX
  have h0 : n0 ∈ X := X.min'_mem hX
  let pos (j : ℕ) := n0 + (d : ℤ) * j
  let S := (Finset.range (H / d + 1)).filter fun j => pos j ∈ X
  have himage : S.image pos = X := by
    apply Finset.Subset.antisymm
    · intro n hn
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hn
      exact (Finset.mem_filter.mp hj).2
    · intro n hn
      have hcast : ((n - n0).toNat : ℤ) = n - n0 :=
        Int.toNat_of_nonneg (sub_nonneg.mpr (X.min'_le n hn))
      have hdvd : d ∣ (n - n0).toNat := Int.natCast_dvd_natCast.mp (by
        rw [hcast]; exact hstep n hn)
      let j := (n - n0).toNat / d
      have hpos : pos j = n := by
        dsimp only [pos, j]
        rw [← Nat.cast_mul, Nat.mul_div_cancel' hdvd, hcast]
        abel
      have hleft := (Finset.mem_Ioc.mp (hI h0)).1
      have hright := (Finset.mem_Ioc.mp (hI hn)).2
      have hspan : (n - n0).toNat ≤ H := by omega
      have hj : j ∈ Finset.range (H / d + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hspan))
      exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, hpos.symm ▸ hn⟩, hpos⟩
  have hinj : Function.Injective pos := by
    intro j k h
    change n0 + (d : ℤ) * j = n0 + (d : ℤ) * k at h
    exact_mod_cast mul_left_cancel₀ (Int.natCast_ne_zero.mpr hd.ne') (add_left_cancel h)
  refine ⟨S, Finset.filter_subset _ _, ?_, himage, ?_⟩
  · rw [← himage, Finset.card_image_of_injective _ hinj]
  · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _), by simpa [pos] using h0⟩

/-- An exact chart on the row `n = n0 + m*s*j`, `t = t0 + sig*v*s*j`.
The labels on `T` are arbitrary: the chart merely transfers their avoidance. -/
structure OffRowChart (X : Finset ℤ) (H v m s y : ℕ) (u sig n0 t0 : ℤ)
    (r : ℕ → ℤ) (T S : Finset ℕ) : Prop where
  sign : sig = 1 ∨ sig = -1
  row : (v : ℤ) * n0 - u = sig * m * t0
  zero_mem : 0 ∈ S
  subset_range : S ⊆ Finset.range (H / (m * s) + 1)
  card_eq : S.card = X.card
  image_eq : S.image (fun j : ℕ => n0 + (m : ℤ) * s * j) = X
  prime_at : ∀ j ∈ S, ∃ t : ℕ, t.Prime ∧ y < t ∧ t0 + sig * (v : ℤ) * s * j = t
  avoid : ∀ j ∈ S, ∀ p ∈ T, ¬ (n0 + (m : ℤ) * s * j ≡ r p [ZMOD (p : ℤ)])

/-- Compress a row with prime witnesses, taking the origin to be exactly the least position.
No lower bound on `y`, positivity of `v`, primality of members of `T`, or conditions on
`r` besides the stated pointwise avoidance are required. -/
theorem compress_off_row {X : Finset ℤ} {A a u sig : ℤ} {H v m s y : ℕ}
    {r : ℕ → ℤ} {T : Finset ℕ} (hX : X.Nonempty) (hI : X ⊆ Finset.Ioc A (A + H))
    (hm : 0 < m) (hs : 0 < s) (hms : m.Coprime s) (hmv : m.Coprime v)
    (hsig : sig = 1 ∨ sig = -1) (ha : ∀ n ∈ X, n ≡ a [ZMOD (s : ℤ)])
    (hw : ∀ n ∈ X, ∃ t : ℕ, t.Prime ∧ y < t ∧ (v : ℤ) * n - u = sig * m * t ∧
      ∀ p ∈ T, ¬ (n ≡ r p [ZMOD (p : ℤ)])) :
    ∃ (n0 t0 : ℤ) (S : Finset ℕ), n0 = X.min' hX ∧ OffRowChart X H v m s y u sig n0 t0 r T S := by
  let n0 := X.min' hX
  have h0 : n0 ∈ X := X.min'_mem hX
  obtain ⟨b, _, _, hb, _⟩ := hw n0 h0
  have hstep (n : ℤ) (hn : n ∈ X) : ((m * s : ℕ) : ℤ) ∣ n - n0 := by
    obtain ⟨t, _, _, ht, _⟩ := hw n hn
    rw [Nat.cast_mul]
    exact offRow_step_dvd_sub hms hmv ((ha n0 h0).trans (ha n hn).symm) hb ht
  obtain ⟨S, hsub, hcard, himage, hz⟩ := exists_interval_step_chart hX hI (Nat.mul_pos hm hs) hstep
  have he : S.image (fun j : ℕ => n0 + (m : ℤ) * s * j) = X := by
    simpa only [Nat.cast_mul] using himage
  have hmem (j : ℕ) (hj : j ∈ S) : n0 + (m : ℤ) * s * j ∈ X :=
    he ▸ Finset.mem_image_of_mem _ hj
  refine ⟨n0, b, S, rfl, ⟨hsig, hb, hz, hsub, hcard, he, ?_, ?_⟩⟩
  · intro j hj
    obtain ⟨t, ht, hyt, hrow, _⟩ := hw _ (hmem j hj)
    refine ⟨t, ht, hyt, ?_⟩
    have hsig' : sig ≠ 0 := by rcases hsig with rfl | rfl <;> decide
    apply mul_left_cancel₀ (mul_ne_zero hsig' (Int.natCast_ne_zero.mpr hm.ne'))
    rcases hsig with rfl | rfl <;> linear_combination hrow - hb
  · intro j hj
    obtain ⟨_, _, _, _, havoid⟩ := hw _ (hmem j hj)
    exact havoid

namespace OffRowChart

variable {X : Finset ℤ} {H v m s y : ℕ} {u sig n0 t0 : ℤ} {r : ℕ → ℤ} {T S : Finset ℕ}

/-- In particular any ambient membership requirement on `X` still holds on the chart. -/
theorem position_mem (c : OffRowChart X H v m s y u sig n0 t0 r T S) {j : ℕ} (hj : j ∈ S) :
    n0 + (m : ℤ) * s * j ∈ X := c.image_eq ▸ Finset.mem_image_of_mem _ hj

/-- The integer base coordinate itself is a positive natural prime above `y`. -/
theorem base_prime (c : OffRowChart X H v m s y u sig n0 t0 r T S) :
    ∃ t : ℕ, t.Prime ∧ y < t ∧ t0 = t := by simpa using c.prime_at 0 c.zero_mem

/-- No prime at most `y` divides the integer prime coordinate, for either sign. -/
theorem small_prime_not_dvd (c : OffRowChart X H v m s y u sig n0 t0 r T S) {j p : ℕ}
    (hj : j ∈ S) (hp : p.Prime) (hpy : p ≤ y) : ¬ (p : ℤ) ∣ t0 + sig * (v : ℤ) * s * j := by
  obtain ⟨t, ht, hyt, he⟩ := c.prime_at j hj
  rw [he, Int.natCast_dvd_natCast, Nat.prime_dvd_prime_iff_eq hp ht]
  exact ne_of_lt (hpy.trans_lt hyt)

/-- The negated disjunction for `W9.intCast_mem_ban_iff` from `W9.LocalBan`.
In the second test the subtraction is *position minus label*. -/
theorem avoids_ban_tests (c : OffRowChart X H v m s y u sig n0 t0 r T S) {j p : ℕ}
    (hj : j ∈ S) (hp : p.Prime) (hpy : p ≤ y) :
    ¬ ((¬ p ∣ v ∧ (p : ℤ) ∣ t0 + sig * (v : ℤ) * s * j) ∨
       (p ∈ T ∧ (p : ℤ) ∣ n0 + (m : ℤ) * s * j - r p)) := by
  rintro (⟨_, ht⟩ | ⟨hT, hn⟩)
  · exact c.small_prime_not_dvd hj hp hpy ht
  · exact c.avoid j hj p hT (Int.modEq_of_dvd hn).symm

end OffRowChart

/-- Trivial incidence bound: points of one residue class in `(A,A+H]` number at most
`H/s+1`. This includes the empty set and does not require any primality. -/
theorem card_le_div_add_one_of_modEq {X : Finset ℤ} {A a : ℤ} {H s : ℕ}
    (hI : X ⊆ Finset.Ioc A (A + H)) (hs : 0 < s) (ha : ∀ n ∈ X, n ≡ a [ZMOD (s : ℤ)]) :
    X.card ≤ H / s + 1 := by
  rcases X.eq_empty_or_nonempty with rfl | hX
  · simp
  · have h0 := ha _ (X.min'_mem hX)
    have hd (n : ℤ) (hn : n ∈ X) : (s : ℤ) ∣ n - X.min' hX := (h0.trans (ha n hn).symm).dvd
    obtain ⟨S, hsub, hcard, _, _⟩ := exists_interval_step_chart hX hI hs hd
    simpa only [hcard, Finset.card_range] using Finset.card_le_card hsub

/-- Filter form of the incidence bound, for any finite ambient `J` inside the interval. -/
theorem card_filter_modEq_le {J : Finset ℤ} {A : ℤ} {H s : ℕ}
    (hI : J ⊆ Finset.Ioc A (A + H)) (hs : 0 < s) (a : ℤ) :
    (J.filter fun n => n ≡ a [ZMOD (s : ℤ)]).card ≤ H / s + 1 :=
  card_le_div_add_one_of_modEq ((Finset.filter_subset _ _).trans hI) hs
    (fun _ hn => (Finset.mem_filter.mp hn).2)

end W9
