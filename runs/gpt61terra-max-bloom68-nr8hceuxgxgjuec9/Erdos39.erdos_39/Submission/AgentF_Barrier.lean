import Submission.AgentF_Construct

/-!
# The leading-digit interpolation obstruction

A Sidon set with at most one member in each interval `[dM,(d+1)M)`
above `M` has only `O(sqrt M)` members up to `M*sqrt M`: the old members
are bounded by the Sidon difference bound, and there are only `sqrt M`
new leading digits.  Thus one per leading digit forces a cubic-root
bottleneck even if the radix grows and all no-carry overhead is subpower.
-/

namespace AgentF

/-- Positive differences of a Sidon set in `[0,M]` are all distinct. -/
lemma sidon_finset_choose_le {S : Finset ℕ} {M : ℕ}
    (hSid : IsSidon (S : Set ℕ)) (hbound : ∀ x ∈ S, x ≤ M) :
    S.card.choose 2 ≤ M := by
  let P : Finset (ℕ × ℕ) := (S ×ˢ S).filter fun e => e.1 < e.2
  let f : ℕ × ℕ → ℕ := fun e => e.2 - e.1
  have hmap : Set.MapsTo f (P : Set (ℕ × ℕ)) (Finset.Icc 1 M) := by
    rintro ⟨a, b⟩ hab
    obtain ⟨habS, hlt⟩ := Finset.mem_filter.mp hab
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp habS
    have hb' := hbound b hb
    exact Finset.mem_Icc.mpr ⟨by dsimp [f]; omega, by dsimp [f]; omega⟩
  have hinj : Set.InjOn f (P : Set (ℕ × ℕ)) := by
    rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd heq
    obtain ⟨habS, hlt⟩ := Finset.mem_filter.mp hab
    obtain ⟨hcdS, hlt'⟩ := Finset.mem_filter.mp hcd
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp habS
    obtain ⟨hc, hd⟩ := Finset.mem_product.mp hcdS
    change b - a = d - c at heq
    have hsum : b + c = d + a := by omega
    have hh := hSid b hb d hd c hc a ha hsum
    rcases hh with ⟨hbd, hca⟩ | ⟨hba, _⟩
    · exact Prod.ext hca.symm hbd
    · omega
  have hc := Finset.card_le_card_of_injOn f hmap hinj
  change P.card ≤ (Finset.Icc 1 M).card at hc
  simpa [P, Finset.card_product_filter_lt, Nat.card_Icc] using hc

lemma sidon_finset_sq_bound {S : Finset ℕ} {M : ℕ}
    (hSid : IsSidon (S : Set ℕ)) (hbound : ∀ x ∈ S, x ≤ M) :
    S.card ^ 2 ≤ 4 * M + 1 := by
  have hc := sidon_finset_choose_le hSid hbound
  have hreal : (S.card.choose 2 : ℝ) ≤ M := by exact_mod_cast hc
  rw [Nat.cast_choose_two] at hreal
  have hsquare : (S.card : ℝ) ^ 2 ≤ 4 * (M : ℝ) + 1 := by
    nlinarith [sq_nonneg ((S.card : ℝ) - 1)]
  exact_mod_cast hsquare

/-- Every non-old member is injected into one of at most `T` top quotients.
This is independent of no-carry, field structure, and the low digits. -/
theorem one_per_quotient_count (S : Finset ℕ) {M T : ℕ} (hm : 0 < M)
    (hbound : ∀ x ∈ S, x ≤ M * T)
    (hinj : ∀ x ∈ S, ∀ y ∈ S, M ≤ x → M ≤ y → x / M = y / M → x = y) :
    S.card ≤ (S.filter fun x => x < M).card + T := by
  classical
  let Old := S.filter fun x => x < M
  let New := S.filter fun x => ¬ x < M
  have hmap : Set.MapsTo (fun x : ℕ => x / M) (New : Set ℕ) (Finset.Icc 1 T) := by
    intro x hx
    obtain ⟨hxS, hxnew⟩ := Finset.mem_filter.mp hx
    have hxM : M ≤ x := by omega
    have hlo := Nat.div_pos hxM hm
    have hh := Nat.div_le_div_right (hbound x hxS) (c := M)
    have hhi : x / M ≤ T := by simpa [Nat.mul_div_cancel_left T hm] using hh
    exact Finset.mem_Icc.mpr ⟨hlo, hhi⟩
  have hfinj : Set.InjOn (fun x : ℕ => x / M) (New : Set ℕ) := by
    intro x hx y hy heq
    obtain ⟨hxS, hxnew⟩ := Finset.mem_filter.mp hx
    obtain ⟨hyS, hynew⟩ := Finset.mem_filter.mp hy
    exact hinj x hxS y hyS (by omega) (by omega) heq
  have hc := Finset.card_le_card_of_injOn (fun x : ℕ => x / M) hmap hfinj
  have hnew : New.card ≤ T := by simpa [Nat.card_Icc] using hc
  have hsum : Old.card + New.card = S.card :=
    Finset.card_filter_add_card_filter_not (s := S) (fun x => x < M)
  change S.card ≤ Old.card + T
  omega

/-- A universal finite obstruction at the intermediate scale. -/
theorem one_per_quotient_cubic (S : Finset ℕ) {M : ℕ} (hm : 1 ≤ M)
    (hSid : IsSidon (S : Set ℕ))
    (hbound : ∀ x ∈ S, x ≤ M * Nat.sqrt M)
    (hinj : ∀ x ∈ S, ∀ y ∈ S, M ≤ x → M ≤ y → x / M = y / M → x = y) :
    S.card ^ 3 ≤ 216 * (M * Nat.sqrt M) := by
  let T := Nat.sqrt M
  let Old := S.filter fun x => x < M
  have hOldSid : IsSidon (Old : Set ℕ) := by
    apply Set.IsSidon.subset hSid
    exact Finset.filter_subset _ _
  have hOldSq : Old.card ^ 2 ≤ 4 * M + 1 := by
    apply sidon_finset_sq_bound hOldSid
    intro x hx
    exact (Finset.mem_filter.mp hx).2.le
  have hTpos : 1 ≤ T := Nat.le_sqrt.mpr (by simpa using hm)
  have hTsq : T * T ≤ M := Nat.sqrt_le M
  have hTnext : M < (T + 1) * (T + 1) := by
    simpa [T, Nat.succ_eq_add_one] using Nat.lt_succ_sqrt M
  have hOld : Old.card ≤ 2 * (T + 1) + 1 := by nlinarith
  have htotal : S.card ≤ Old.card + T := one_per_quotient_count S (by omega) hbound hinj
  have hcard : S.card ≤ 6 * T := by omega
  have hpow := Nat.pow_le_pow_left hcard 3
  have hmul := Nat.mul_le_mul_right T hTsq
  calc
    S.card ^ 3 ≤ (6 * T) ^ 3 := hpow
    _ = 216 * (T * T * T) := by ring
    _ ≤ 216 * (M * T) := Nat.mul_le_mul_left 216 hmul

/-- Every member of a finite prefix belongs to one of its constituent stages. -/
lemma stagePrefix_mem_some_block {n x : ℕ} (hx : x ∈ stagePrefix n) :
    ∃ j < n, x ∈ stageBlock j := by
  induction n with
  | zero => simp [stagePrefix] at hx
  | succ n ih =>
    simp only [stagePrefix, Finset.mem_union] at hx
    rcases hx with hx | hx
    · obtain ⟨j, hj, hx⟩ := ih hx
      exact ⟨j, by omega, hx⟩
    · exact ⟨n, by omega, hx⟩

lemma primeStageSet_mem_some_block {x : ℕ} (hx : x ∈ primeStageSet) :
    ∃ j, x ∈ stageBlock j := by
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
  obtain ⟨j, _, hj⟩ := stagePrefix_mem_some_block hn
  exact ⟨j, hj⟩

lemma stageBlock_quotient_injective (k : ℕ) {x y : ℕ}
    (hx : x ∈ stageBlock k) (hy : y ∈ stageBlock k)
    (heq : x / separator k = y / separator k) : x = y := by
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
  have hp := (stagePrime_spec k).1.pos
  have hpm : stagePrime k ≤ separator k := by have := prime_half k; omega
  simp only [stageCode_div hp hpm] at heq
  have hij : i = j := by omega
  subst j
  rfl

noncomputable def intermediateScale (k : ℕ) : ℕ :=
  separator k * Nat.sqrt (separator k)

lemma intermediateScale_lt_next (k : ℕ) :
    intermediateScale k < separator (k + 1) := by
  have hmul := Nat.mul_le_mul_left (separator k) (Nat.sqrt_le_self (separator k))
  calc
    intermediateScale k ≤ separator k * separator k := hmul
    _ = separator k ^ 2 := by ring
    _ < separator (k + 1) := (separator_square_growth k).1

lemma intermediateScale_ge_separator (k : ℕ) : separator k ≤ intermediateScale k := by
  have hm := separator_pos k
  have hs : 1 ≤ Nat.sqrt (separator k) := Nat.le_sqrt.mpr (by omega)
  have hh := Nat.mul_le_mul_left (separator k) hs
  simpa [intermediateScale] using hh

/-- In the interpolation window, every new member must come from this stage,
not any earlier or later stage. -/
lemma intermediate_new_member (k : ℕ) {x : ℕ} (hx : x ∈ primeStageSet)
    (hlo : separator k ≤ x) (hhi : x ≤ intermediateScale k) : x ∈ stageBlock k := by
  obtain ⟨j, hj⟩ := primeStageSet_mem_some_block hx
  have hnext := intermediateScale_lt_next k
  have hjk : j = k := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hsep : separator (j + 1) ≤ separator k :=
        separator_strictMono.monotone (by omega)
      have hbound := stageBlock_high j hj
      omega
    · have hsep : separator (k + 1) ≤ separator j :=
        separator_strictMono.monotone (by omega)
      have hbound := stageBlock_low j hj
      omega
  subst j
  exact hj

/-- The constructed infinite set actually attains the universal cubic-root
bottleneck on every intermediate scale `Mₖ*floor(sqrt Mₖ)`. -/
theorem primeStageSet_intermediate_upper (k : ℕ) :
    (stageTally (intermediateScale k)) ^ 3 ≤ 216 * intermediateScale k := by
  let N := intermediateScale k
  let C : Set ℕ := Set.Icc 1 N ∩ primeStageSet
  have hfin : C.Finite := (Set.finite_Icc 1 N).inter_of_left primeStageSet
  let S := hfin.toFinset
  have hset : (S : Set ℕ) = C := hfin.coe_toFinset
  have hSid : IsSidon (S : Set ℕ) := by
    apply Set.IsSidon.subset primeStageSet_isSidon
    rw [hset]
    exact Set.inter_subset_right
  have hbound : ∀ x ∈ S, x ≤ separator k * Nat.sqrt (separator k) := by
    intro x hx
    have hxC : x ∈ C := by rw [← hset]; exact hx
    exact hxC.1.2
  have hinj : ∀ x ∈ S, ∀ y ∈ S, separator k ≤ x → separator k ≤ y →
      x / separator k = y / separator k → x = y := by
    intro x hx y hy hxM hyM heq
    have hxC : x ∈ C := by rw [← hset]; exact hx
    have hyC : y ∈ C := by rw [← hset]; exact hy
    have hxs := intermediate_new_member k hxC.2 hxM hxC.1.2
    have hys := intermediate_new_member k hyC.2 hyM hyC.1.2
    exact stageBlock_quotient_injective k hxs hys heq
  have hc := one_per_quotient_cubic S (by have := separator_pos k; omega) hSid hbound hinj
  have hcard : S.card = stageTally N := by
    calc
      S.card = (S : Set ℕ).ncard := (Set.ncard_coe_finset S).symm
      _ = stageTally N := by rw [hset]; rfl
  simpa only [hcard, N, intermediateScale] using hc

/-- Conversely the same set has square-root-size prefixes at the stage ends. -/
theorem primeStageSet_dense_endpoints (k : ℕ) :
    separator (k + 1) ≤ 16 * (stageTally (separator (k + 1))) ^ 2 := by
  let N := separator (k + 1)
  have hsub : (stageBlock k : Set ℕ) ⊆ Set.Icc 1 N ∩ primeStageSet := by
    intro x hx
    have hlo := stageBlock_low k hx
    have hsep := separator_ge_eight k
    have hhi := stageBlock_high k hx
    exact ⟨⟨by omega, by omega⟩, stageBlock_subset_set k hx⟩
  have hfin : (Set.Icc 1 N ∩ primeStageSet).Finite :=
    (Set.finite_Icc 1 N).inter_of_left primeStageSet
  have hc := Set.ncard_le_ncard hsub hfin
  have hp : stagePrime k ≤ stageTally N := by
    simpa only [Set.ncard_coe_finset, stageBlock_card, stageTally] using hc
  have hp2 := Nat.pow_le_pow_left hp 2
  exact (separator_le_sixteen_prime_sq k).trans (Nat.mul_le_mul_left 16 hp2)

/-- The concrete staged set does not satisfy the target exponent `5/12`:
its intermediate bottlenecks contradict any such big-O lower bound. -/
theorem primeStageSet_not_five_twelfths :
    ¬ ((fun N : ℕ => (N : ℝ) ^ ((5 : ℝ) / 12)) =O[Filter.atTop]
      (fun N => (stageTally N : ℝ))) := by
  intro h
  obtain ⟨c, hc, hbound⟩ := (Asymptotics.isBigO_iff'').1 h
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hbound
  have htend : Filter.Tendsto (fun N : ℕ => c ^ 3 * (N : ℝ) ^ ((1 : ℝ) / 4))
      Filter.atTop Filter.atTop :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul_atTop (pow_pos hc 3)
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (htend.eventually_gt_atTop (216 : ℝ))
  let k := N₀ + N₁ + 1
  let N := intermediateScale k
  have hindex := index_le_separator k
  have hscale := intermediateScale_ge_separator k
  have hN0 : N₀ ≤ N := by dsimp [k, N] at *; omega
  have hN1 : N₁ ≤ N := by dsimp [k, N] at *; omega
  have hNposNat : 0 < N := by dsimp [k, N] at *; omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hNposNat
  have hlarge : (216 : ℝ) < c ^ 3 * (N : ℝ) ^ ((1 : ℝ) / 4) := hN₁ N hN1
  have hlow : c * (N : ℝ) ^ ((5 : ℝ) / 12) ≤ (stageTally N : ℝ) := by
    have hh := hN₀ N hN0
    change c * ‖(N : ℝ) ^ ((5 : ℝ) / 12)‖ ≤ ‖(stageTally N : ℝ)‖ at hh
    simpa only [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _),
      Real.norm_of_nonneg (Nat.cast_nonneg _)] using hh
  have hcub : c ^ 3 * ((N : ℝ) ^ ((5 : ℝ) / 12)) ^ 3 ≤ (stageTally N : ℝ) ^ 3 := by
    have hh := pow_le_pow_left₀
      (mul_nonneg hc.le (Real.rpow_nonneg (Nat.cast_nonneg N) _)) hlow 3
    simpa only [mul_pow] using hh
  have hupper : (stageTally N : ℝ) ^ 3 ≤ 216 * (N : ℝ) := by
    have hh := primeStageSet_intermediate_upper k
    exact_mod_cast hh
  have hrpow : ((N : ℝ) ^ ((5 : ℝ) / 12)) ^ 3 =
      (N : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 4) := by
    have hh := Real.rpow_mul_natCast (Nat.cast_nonneg N) ((5 : ℝ) / 12) 3
    simp only [Nat.cast_ofNat] at hh
    have hexp : ((5 : ℝ) / 12) * (3 : ℝ) = 1 + 1 / 4 := by norm_num
    rw [hexp, Real.rpow_add hNpos, Real.rpow_one] at hh
    exact hh.symm
  rw [hrpow] at hcub
  have hpositive : 0 < (N : ℝ) * (c ^ 3 * (N : ℝ) ^ ((1 : ℝ) / 4) - 216) :=
    mul_pos hNpos (by linarith)
  nlinarith

#print axioms one_per_quotient_count
#print axioms one_per_quotient_cubic
#print axioms primeStageSet_intermediate_upper
#print axioms primeStageSet_dense_endpoints
#print axioms primeStageSet_not_five_twelfths

end AgentF
