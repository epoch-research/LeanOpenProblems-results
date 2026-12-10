import Submission.Core

/-!
# Counting medium and big test words

Condition on the label word. A dictionary only needs entries for labels whose frequency
exceeds the threshold. For a medium test the entries are quadratic-law coefficients modulo
the label prime; for a big test they are exact bounded coefficients.
-/

namespace E138

open Finset

/-- Labels occurring more than `a` times in the word `y`. -/
def largeLabels {k : ℕ} (a : ℕ) (y : Fin k → ℕ) : Finset ℕ :=
  (univ.image y).filter fun v => a < freq y v

@[simp] theorem mem_largeLabels {k a v : ℕ} {y : Fin k → ℕ} :
    v ∈ largeLabels a y ↔ a < freq y v := by
  rw [largeLabels, mem_filter]
  apply and_iff_right_of_imp
  intro hv
  obtain ⟨i, hi⟩ := card_pos.mp (Nat.zero_lt_of_lt hv : 0 < freq y v)
  exact mem_image.mpr ⟨i, mem_univ _, (mem_filter.mp hi).2⟩

/-- The selected labels have disjoint fibers of size at least `a + 1`. -/
theorem succ_mul_card_largeLabels_le {k : ℕ} (a : ℕ) (y : Fin k → ℕ) :
    (a + 1) * (largeLabels a y).card ≤ k := calc
  _ = ∑ _v ∈ largeLabels a y, (a + 1) := by simp [mul_comm]
  _ ≤ ∑ v ∈ largeLabels a y, freq y v := sum_le_sum fun _ hv => mem_largeLabels.mp hv
  _ = (univ.filter fun i => y i ∈ largeLabels a y).card :=
    sum_card_fiberwise_eq_card_filter univ (largeLabels a y) y
  _ ≤ k := by simpa using (univ.filter fun i => y i ∈ largeLabels a y).card_le_univ

/-- A cap derived from `k ≤ a * cap`, without any rounding conventions. -/
theorem card_largeLabels_le {k a cap : ℕ} (y : Fin k → ℕ) (hk : k ≤ a * cap) :
    (largeLabels a y).card ≤ cap :=
  Nat.le_of_mul_le_mul_left ((succ_mul_card_largeLabels_le a y).trans
    (hk.trans (Nat.mul_le_mul_right cap (Nat.le_succ a)))) (Nat.succ_pos a)

/-- On one fiber of `Y`, it suffices to distinguish the words by dictionaries on `L`.
The dictionary need not be uniquely determined by the output word. -/
theorem card_image_fiber_le_of_dict {σ α β ι κ : Type*} [Fintype σ] [Fintype κ]
    [DecidableEq α] [DecidableEq β] (Y : σ → α) (W : σ → β) (y : α) (L : Finset ι)
    (dict : σ → L → κ)
    (hdet : ∀ s t, Y s = y → Y t = y → dict s = dict t → W s = W t) :
    ((univ.filter fun s => Y s = y).image W).card ≤ Fintype.card κ ^ L.card := by
  classical
  let A := (univ.filter fun s => Y s = y).image W
  have represented (w : A) : ∃ s, Y s = y ∧ W s = w.val := by
    obtain ⟨s, hs, he⟩ := mem_image.mp w.property
    exact ⟨s, (mem_filter.mp hs).2, he⟩
  choose rep hY hW using represented
  have hinj : Function.Injective (fun w : A => dict (rep w)) := by
    intro w w' he
    exact Subtype.ext ((hW w).symm.trans ((hdet _ _ (hY w) (hY w') he).trans (hW w')))
  simpa only [Fintype.card_fun, Fintype.card_coe, A] using Fintype.card_le_of_injective _ hinj

/-- Conditional image count with a set of dictionary keys determined by the first word.
Only equality of the entries on the selected keys is needed. -/
theorem card_image_le_mul_pow_of_dict {σ α β ι κ : Type*} [Fintype σ] [Fintype κ]
    [DecidableEq α] [DecidableEq β] (Y : σ → α) (W : σ → β) (sel : α → Finset ι)
    (entry : σ → ι → κ) {q cap : ℕ} (hq : 0 < q) (hκ : Fintype.card κ ≤ q)
    (hcap : ∀ s, (sel (Y s)).card ≤ cap)
    (hdet : ∀ s t, Y s = Y t → (∀ v ∈ sel (Y s), entry s v = entry t v) → W s = W t) :
    (univ.image W).card ≤ (univ.image Y).card * q ^ cap := by
  classical
  let words (y : α) := (univ.filter fun s => Y s = y).image W
  have hsub : univ.image W ⊆ (univ.image Y).biUnion words := by
    intro w hw
    obtain ⟨s, _, rfl⟩ := mem_image.mp hw
    exact mem_biUnion.mpr ⟨Y s, mem_image_of_mem Y (mem_univ s),
      mem_image_of_mem W (mem_filter.mpr ⟨mem_univ s, rfl⟩)⟩
  apply (card_le_card hsub).trans (card_biUnion_le_card_mul _ _ _ ?_)
  intro y hy
  obtain ⟨s₀, _, rfl⟩ := mem_image.mp hy
  calc
    (words (Y s₀)).card ≤ Fintype.card κ ^ (sel (Y s₀)).card := by
      apply card_image_fiber_le_of_dict Y W (Y s₀) (sel (Y s₀)) (fun s v => entry s v.val)
      intro s t hs ht he
      apply hdet s t (hs.trans ht.symm)
      intro v hv
      exact congrFun he ⟨v, hs ▸ hv⟩
    _ ≤ q ^ (sel (Y s₀)).card := Nat.pow_le_pow_left hκ _
    _ ≤ q ^ cap := Nat.pow_le_pow_right hq (hcap s₀)

private def coeffs {k r T : ℕ} {y e : Fin k → ℕ} (L : Law r T y e) (v : ℕ) : Fin 4 → ℤ :=
  ![(L.h : ℤ), (L.C : ℤ), L.B v, L.D v]

private theorem eqn_cast {R : Type*} [CommRing R] {k r T : ℕ} {y e : Fin k → ℕ}
    (L : Law r T y e) (i : Fin k) :
    (L.h : R) ^ 2 * (e i : R) =
      (L.C : R) * (i.val : R) ^ 2 + (L.B (y i) : R) * i.val + L.D (y i) := by
  simpa only [Int.cast_mul, Int.cast_pow, Int.cast_add, Int.cast_natCast] using
    congrArg (Int.cast : ℤ → R) (L.eqn i)

/-- The same cancellation of `h²` works over the integers and over a prime field. -/
private theorem energy_cast_eq {R : Type*} [CommRing R] [IsDomain R] {k r T : ℕ}
    {y e e' : Fin k → ℕ} (L : Law r T y e) (L' : Law r T y e') (i : Fin k)
    (h0 : (L.h : R) ≠ 0)
    (hc : ∀ j, (coeffs L (y i) j : R) = (coeffs L' (y i) j : R)) :
    (e i : R) = (e' i : R) := by
  have hh : (L.h : R) = (L'.h : R) := by simpa [coeffs] using hc 0
  have hC : (L.C : R) = (L'.C : R) := by simpa [coeffs] using hc 1
  have hB : (L.B (y i) : R) = (L'.B (y i) : R) := hc 2
  have hD : (L.D (y i) : R) = (L'.D (y i) : R) := hc 3
  apply mul_left_cancel₀ (pow_ne_zero 2 h0)
  rw [eqn_cast L i, hh, hC, hB, hD, eqn_cast L' i]

/-- The outer remainder makes this a total code even at unused labels. It does not
change the representative when `0 < p ≤ V`. -/
private def modDigit (V p : ℕ) (z : ℤ) : Fin (V + 2) :=
  ⟨(z : ZMod p).val % (V + 2), Nat.mod_lt _ (by omega)⟩

private theorem modDigit_inj {V p : ℕ} (hp : 0 < p) (hV : p ≤ V) {z z' : ℤ}
    (he : modDigit V p z = modDigit V p z') : (z : ZMod p) = (z' : ZMod p) := by
  let : NeZero p := ⟨hp.ne'⟩
  have hlt (a : ZMod p) : a.val < V + 2 := a.val_lt.trans_le (by omega)
  apply ZMod.val_injective p
  simpa only [modDigit, Nat.mod_eq_of_lt (hlt _)] using congrArg Fin.val he

private def medEntry {k r T : ℕ} {y e : Fin k → ℕ} (V : ℕ) (P : ℕ → ℕ)
    (L : Law r T y e) (v : ℕ) : Fin 4 → Fin (V + 2) :=
  fun j => modDigit V (P v) (coeffs L v j)

private theorem med_eq_of_entries {k r T l u V : ℕ} {y y' e e' : Fin k → ℕ}
    (P : ℕ → ℕ) (L : Law r T y e) (L' : Law r T y' e') (hy : y = y')
    (hP : ∀ i, (P (y i)).Prime ∧ k < P (y i) ∧ P (y i) ≤ V)
    (he : ∀ v ∈ largeLabels l y, medEntry V P L v = medEntry V P L' v) :
    med l u P L.C y e = med l u P L'.C y' e' := by
  subst y'
  funext i
  by_cases hf : l < freq y (y i)
  · obtain ⟨hp, hkp, hpV⟩ := hP i
    let : Fact (P (y i)).Prime := ⟨hp⟩
    have hc (j : Fin 4) : (coeffs L (y i) j : ZMod (P (y i))) =
        (coeffs L' (y i) j : ZMod (P (y i))) :=
      modDigit_inj hp.pos hpV (congrFun (he _ (mem_largeLabels.mpr hf)) j)
    have hC : (L.C : ZMod (P (y i))) = (L'.C : ZMod (P (y i))) := by simpa [coeffs] using hc 1
    -- The residue of `C` already gives the keep/drop flag.
    have hd : P (y i) ∣ L.C ↔ P (y i) ∣ L'.C := by simp only [← ZMod.natCast_eq_zero_iff, hC]
    have hh : (L.h : ZMod (P (y i))) ≠ 0 := fun hz =>
      Nat.not_dvd_of_pos_of_lt L.hpos (L.hle.trans_lt hkp) ((ZMod.natCast_eq_zero_iff _ _).mp hz)
    have hr := (ZMod.natCast_eq_natCast_iff' _ _ _).mp (energy_cast_eq L L' i hh hc)
    simp only [med, hd, hr]
  · simp [med, hf]

/-- Number of medium test words. The prime hypotheses are only needed for labels that occur. -/
theorem card_med_words {σ : Type*} [Fintype σ] {k r T l u V sCap : ℕ}
    (Y E : σ → Fin k → ℕ) (law : ∀ s, Law r T (Y s) (E s)) (P : ℕ → ℕ)
    (hP : ∀ s i, (P (Y s i)).Prime ∧ k < P (Y s i) ∧ P (Y s i) ≤ V) (hk : k ≤ l * sCap) :
    (univ.image (fun s => med l u P (law s).C (Y s) (E s))).card ≤
      (univ.image Y).card * ((V + 2) ^ 6) ^ sCap := by
  refine card_image_le_mul_pow_of_dict Y _ (largeLabels l) (fun s => medEntry V P (law s))
    (by positivity) ?_ (fun s => card_largeLabels_le (Y s) hk) ?_
  · simp only [Fintype.card_fun, Fintype.card_fin]
    exact Nat.pow_le_pow_right (by omega) (by decide : 4 ≤ 6)
  · intro s t hy he
    exact med_eq_of_entries P (law s) (law t) hy (hP s) he

private theorem abs_coeff_le {k r T : ℕ} {y e : Fin k → ℕ} (L : Law r T y e) (v : ℕ) (j : Fin 4) :
    |coeffs L v j| ≤ (coefBound k r T : ℤ) := by
  let n := k + r + T + 2
  have hc : (r + 1) * (T + 1) ^ 2 ≤ coefBound k r T := calc
    _ ≤ n * n ^ 2 := Nat.mul_le_mul (by dsimp [n]; omega)
      (Nat.pow_le_pow_left (by dsimp [n]; omega) _)
    _ = n ^ 3 := by ring
    _ ≤ n ^ 8 := Nat.pow_le_pow_right (by dsimp [n]; omega) (by decide : 3 ≤ 8)
  have hk : k ≤ coefBound k r T :=
    (show k ≤ n by dsimp [n]; omega).trans (Nat.le_self_pow (by decide : 8 ≠ 0) _)
  fin_cases j
  · simpa [coeffs] using (show (L.h : ℤ) ≤ coefBound k r T by exact_mod_cast L.hle.trans hk)
  · simpa [coeffs] using (show (L.C : ℤ) ≤ coefBound k r T by exact_mod_cast L.cle.trans hc)
  · simpa [coeffs, Int.natCast_natAbs] using (Int.ofNat_le.mpr (L.bbound v))
  · simpa [coeffs, Int.natCast_natAbs] using (Int.ofNat_le.mpr (L.dbound v))

private abbrev IntervalDigit (M : ℕ) := ↥(Icc (-(M : ℤ)) (M : ℤ))

private def bigEntry {k r T : ℕ} {y e : Fin k → ℕ} (L : Law r T y e) (v : ℕ) :
    Fin 4 → IntervalDigit (coefBound k r T) := fun j =>
  ⟨coeffs L v j, mem_Icc.mpr (abs_le.mp (abs_coeff_le L v j))⟩

private theorem card_bigEntry_le (M : ℕ) :
    Fintype.card (Fin 4 → IntervalDigit M) ≤ (2 * M + 10) ^ 6 := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, Int.card_Icc]
  calc
    _ ≤ (2 * M + 10) ^ 4 := Nat.pow_le_pow_left (by omega) _
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide : 4 ≤ 6)

private theorem big_eq_of_entries {k r T u : ℕ} {y y' e e' : Fin k → ℕ}
    (L : Law r T y e) (L' : Law r T y' e') (hy : y = y')
    (he : ∀ v ∈ largeLabels u y, bigEntry L v = bigEntry L' v) :
    big u y e = big u y' e' := by
  subst y'
  funext i
  by_cases hf : u < freq y (y i)
  · have hc (j : Fin 4) : coeffs L (y i) j = coeffs L' (y i) j :=
      congrArg Subtype.val (congrFun (he _ (mem_largeLabels.mpr hf)) j)
    have hh : (L.h : ℤ) ≠ 0 := by exact_mod_cast L.hpos.ne'
    have hz := energy_cast_eq L L' i hh (by simpa only [Int.cast_id] using hc)
    have hn : e i = e' i := by exact_mod_cast hz
    simp only [big, hn]
  · simp [big, hf]

/-- Number of big test words; no primes or bounds on the energies themselves are needed. -/
theorem card_big_words {σ : Type*} [Fintype σ] {k r T u rCap : ℕ}
    (Y E : σ → Fin k → ℕ) (law : ∀ s, Law r T (Y s) (E s)) (hk : k ≤ u * rCap) :
    (univ.image (fun s => big u (Y s) (E s))).card ≤
      (univ.image Y).card * ((2 * coefBound k r T + 10) ^ 6) ^ rCap := by
  refine card_image_le_mul_pow_of_dict Y _ (largeLabels u) (fun s => bigEntry (law s))
    (by positivity) (card_bigEntry_le _) (fun s => card_largeLabels_le (Y s) hk) ?_
  intro s t hy he
  exact big_eq_of_entries (law s) (law t) hy he

end E138
