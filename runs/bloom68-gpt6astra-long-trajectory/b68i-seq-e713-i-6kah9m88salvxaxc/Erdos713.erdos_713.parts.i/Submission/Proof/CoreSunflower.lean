import Submission.Proof.CoreWeights

/-! The weighted rank-bounded dominant triple theorem (R97 §3).
The family is purely set-theoretic. No source or graph premise occurs. -/
open Finset
open scoped BigOperators

namespace TripleCore
variable {V : Type*} [DecidableEq V]
variable {F : Finset (Finset V)} {w : Finset V → ℝ}

/-- Exact-three partners are covered by the triples through x in the anchor. -/
theorem goodMass_le_sum_coreMass (hw : ∀ C ∈ F, 0 ≤ w C) {x : V}
    (hx : ∀ C ∈ F, x ∈ C) {C₀ : Finset V} (hx₀ : x ∈ C₀) :
    mass (F.filter (fun D => (C₀ ∩ D).card = 3)) w ≤
      ∑ T ∈ triplesAt C₀ x, coreMass F w T := by
  simp only [coreMass, mass, containing, sum_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro D hD
  have hwD := hw D hD
  by_cases hd : (C₀ ∩ D).card = 3
  · rw [if_pos hd]
    have hT : C₀ ∩ D ∈ triplesAt C₀ x :=
      mem_triplesAt.mpr ⟨inter_subset_left, hd, mem_inter.mpr ⟨hx₀, hx D hD⟩⟩
    have hh := single_le_sum (s := triplesAt C₀ x)
      (f := fun T => if T ⊆ D then w D else 0)
      (fun T _ => by split_ifs <;> positivity) hT
    simpa only [if_pos (inter_subset_right : C₀ ∩ D ⊆ D)] using hh
  · rw [if_neg hd]
    exact sum_nonneg (fun T _ => by split_ifs <;> positivity)

/-- Initial pigeonhole core. The rank appears only through binom(R-1,2). -/
theorem exists_large_core (hw : ∀ C ∈ F, 0 ≤ w C) {x : V}
    (hx : ∀ C ∈ F, x ∈ C) {R : ℕ} (hr : ∀ C ∈ F, C.card ≤ R)
    (hd : 0 < mass F w) (hE : energy F w ≤ (mass F w)^2 / 2) :
    ∃ T, T.card = 3 ∧ x ∈ T ∧ (∃ C ∈ F, T ⊆ C) ∧
      mass F w ≤ 2 * (multiplicity R : ℝ) * coreMass F w T := by
  obtain ⟨C₀, hC₀, hb⟩ := exists_le_weighted_average hw hd (badMass F w)
  have hbE : mass F w * badMass F w C₀ ≤ energy F w :=
    hb.trans (weighted_badMass_le_energy hw)
  have hhalf : badMass F w C₀ ≤ mass F w / 2 := by nlinarith
  have hsplit := mass_filter_add_compl (F := F) (w := w) (fun D => (C₀ ∩ D).card = 3)
  have hgood := goodMass_le_sum_coreMass hw hx (hx C₀ hC₀)
  have hsum : 0 < ∑ T ∈ triplesAt C₀ x, coreMass F w T := by
    change _ + badMass F w C₀ = _ at hsplit
    linarith
  have hnon : (triplesAt C₀ x).Nonempty := mass_nonempty hsum
  obtain ⟨T, hT, hmax⟩ := (triplesAt C₀ x).exists_max_image (coreMass F w) hnon
  obtain ⟨hTC₀, hcard, hxT⟩ := mem_triplesAt.mp hT
  refine ⟨T, hcard, hxT, ⟨C₀, hC₀, hTC₀⟩, ?_⟩
  have hbound : (∑ U ∈ triplesAt C₀ x, coreMass F w U) ≤
      (multiplicity R : ℝ) * coreMass F w T := by
    calc
      _ ≤ ∑ _U ∈ triplesAt C₀ x, coreMass F w T := sum_le_sum (fun U hU => hmax U hU)
      _ = ((triplesAt C₀ x).card : ℝ) * coreMass F w T := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (by exact_mod_cast card_triplesAt_le (hx C₀ hC₀) (hr C₀ hC₀)) (coreMass_nonneg hw T)
  change _ + badMass F w C₀ = _ at hsplit
  linarith

/-- Insert one petal element into the core, then expand by its indicator. -/
theorem coreMass_insert (T : Finset V) (z : V) :
    coreMass F w (insert z T) =
      ∑ C ∈ containing F T, if z ∈ C then w C else 0 := by
  simp only [coreMass, mass, containing, sum_filter, insert_subset_iff]
  apply sum_congr rfl
  intro C _
  by_cases hz : z ∈ C <;> by_cases ht : T ⊆ C <;> simp [hz, ht]

/-- Finite Fubini: a sum of squared vertex loads counts intersection points. -/
theorem sum_load_sq (A : Finset V) (S : Finset (Finset V)) (w : Finset V → ℝ) :
    (∑ z ∈ A, (∑ C ∈ S, if z ∈ C then w C else 0)^2) =
      ∑ C ∈ S, ∑ D ∈ S, ((A ∩ (C ∩ D)).card : ℝ) * w C * w D := by
  simp only [pow_two, sum_mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro C _
  rw [sum_comm]
  apply sum_congr rfl
  intro D _
  calc
    _ = ∑ z ∈ A, if z ∈ C ∧ z ∈ D then w C * w D else 0 := by
      apply sum_congr rfl
      intro z _
      by_cases hc : z ∈ C <;> by_cases hd : z ∈ D <;> simp [hc, hd]
    _ = _ := by
      rw [← sum_filter]
      have he : A.filter (fun z => z ∈ C ∧ z ∈ D) = A ∩ (C ∩ D) := by ext; simp
      rw [he]
      simp [mul_assoc]

/-- Petal-square energy bound. The sum ranges over an arbitrary finite probe E,
not over a bounded number of contexts or petals. -/
theorem petal_square_le_energy (hw : ∀ C ∈ F, 0 ≤ w C) {T : Finset V}
    (hT : T.card = 3) (E : Finset V) :
    (∑ z ∈ E \ T, (coreMass F w (insert z T))^2) ≤ energy F w := by
  simp_rw [coreMass_insert]
  rw [sum_load_sq]
  apply le_trans _ (energy_mono hw (show containing F T ⊆ F from filter_subset _ _))
  apply sum_le_sum
  intro C hC
  apply sum_le_sum
  intro D hD
  have hc := (mem_containing.mp hC).2
  have hd := (mem_containing.mp hD).2
  have htcd : T ⊆ C ∩ D := subset_inter hc hd
  have hcard : ((E \ T) ∩ (C ∩ D)).card ≤ (C ∩ D).card - 3 := by
    rw [← hT, ← card_sdiff_of_subset htcd]
    apply card_le_card
    intro z hz
    simp only [mem_inter, mem_sdiff] at hz ⊢
    exact ⟨hz.2, hz.1.2⟩
  have h3 : 3 ≤ (C ∩ D).card := hT ▸ card_le_card htcd
  have hgap : (((E \ T) ∩ (C ∩ D)).card : ℝ) ≤ gap C D := by
    have h3r : (3 : ℝ) ≤ (C ∩ D).card := by exact_mod_cast h3
    rw [gap, abs_of_nonneg (by linarith)]
    have hh : (((E \ T) ∩ (C ∩ D)).card : ℝ) ≤ ((C ∩ D).card - 3 : ℕ) := by
      exact_mod_cast hcard
    simpa only [Nat.cast_sub h3, Nat.cast_ofNat] using hh
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hgap (hw C (mem_containing.mp hC).1))
    (hw D (mem_containing.mp hD).1)

/-- Cauchy uses |E|≤R, not the number of contexts. -/
theorem petal_sum_sq_le (hw : ∀ C ∈ F, 0 ≤ w C) {T E : Finset V} (hT : T.card = 3)
    {R : ℕ} (hE : E.card ≤ R) :
    (∑ z ∈ E \ T, coreMass F w (insert z T))^2 ≤ (R : ℝ) * energy F w := by
  have hcs := sum_mul_sq_le_sq_mul_sq (E \ T) (fun _ => (1 : ℝ))
    (fun z => coreMass F w (insert z T))
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hcs
  have hc : ((E \ T).card : ℝ) ≤ R := by exact_mod_cast ((card_le_card (sdiff_subset : E \ T ⊆ E)).trans hE)
  calc
    _ ≤ ((E \ T).card : ℝ) * ∑ z ∈ E \ T, coreMass F w (insert z T)^2 := hcs
    _ ≤ (R : ℝ) * ∑ z ∈ E \ T, coreMass F w (insert z T)^2 :=
      mul_le_mul_of_nonneg_right hc (sum_nonneg (fun _ _ => sq_nonneg _))
    _ ≤ _ := mul_le_mul_of_nonneg_left (petal_square_le_energy hw hT E) (Nat.cast_nonneg R)

/-- A set missing the core must use an outside element to meet a core set in three points. -/
theorem exists_petal_of_good {T C E : Finset V} (hT : T.card = 3)
    (_hc : T ⊆ C) (he : ¬ T ⊆ E) (hce : (C ∩ E).card = 3) :
    ∃ z ∈ E \ T, z ∈ C := by
  by_contra hn
  push Not at hn
  have hsub : C ∩ E ⊆ T := by
    intro z hz
    by_contra hzt
    exact hn z (mem_sdiff.mpr ⟨(mem_inter.mp hz).2, hzt⟩) (mem_inter.mp hz).1
  have heq : C ∩ E = T := eq_of_subset_of_card_le hsub (by omega)
  exact he (heq ▸ inter_subset_right)

/-- Union bound for the mass of exact-three partners of a set missing the core. -/
theorem good_coreMass_le_petals (hw : ∀ C ∈ F, 0 ≤ w C) {T E : Finset V}
    (hT : T.card = 3) (he : ¬ T ⊆ E) :
    mass ((containing F T).filter (fun C => (E ∩ C).card = 3)) w ≤
      ∑ z ∈ E \ T, coreMass F w (insert z T) := by
  simp_rw [coreMass_insert]
  rw [sum_comm]
  simp only [mass, sum_filter]
  apply sum_le_sum
  intro C hC
  have hwC := hw C (mem_containing.mp hC).1
  by_cases h : (E ∩ C).card = 3
  · rw [if_pos h]
    obtain ⟨z, hz, hzc⟩ := exists_petal_of_good hT (mem_containing.mp hC).2 he
      (by simpa [inter_comm] using h)
    have hh := single_le_sum (s := E \ T) (f := fun z => if z ∈ C then w C else 0)
      (fun z _ => by split_ifs <;> positivity) hz
    simpa [hzc] using hh
  · rw [if_neg h]
    exact sum_nonneg (fun z _ => by split_ifs <;> positivity)


/-- The small-energy hypothesis bounds every rank-R petal union. -/
theorem petal_sum_le_quarter (hw : ∀ C ∈ F, 0 ≤ w C) {T E : Finset V}
    (hT : T.card = 3) {R : ℕ} (hR : 3 ≤ R) (hE : E.card ≤ R)
    (hd : 0 < mass F w)
    (hsmall : energy F w ≤ (mass F w)^2 / (16 * R * (multiplicity R : ℝ)^2)) :
    (∑ z ∈ E \ T, coreMass F w (insert z T)) ≤ mass F w / (4 * multiplicity R) := by
  have hr : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  have hm : (0 : ℝ) < multiplicity R := by exact_mod_cast multiplicity_pos hR
  have hs := petal_sum_sq_le hw hT hE
  have hb : (R : ℝ) * energy F w ≤ (mass F w / (4 * multiplicity R))^2 := by
    calc
      _ ≤ (R : ℝ) * ((mass F w)^2 / (16 * R * (multiplicity R : ℝ)^2)) :=
        mul_le_mul_of_nonneg_left hsmall hr.le
      _ = _ := by field_simp; ring
  have hq : 0 < mass F w / (4 * multiplicity R) := by positivity
  nlinarith

/-- Every set missing a large core has a definite mass of bad partners. -/
theorem missing_core_badMass (hw : ∀ C ∈ F, 0 ≤ w C) {T E : Finset V}
    (hT : T.card = 3) (he : ¬ T ⊆ E) {R : ℕ} (hR : 3 ≤ R) (hE : E.card ≤ R)
    (hd : 0 < mass F w)
    (hsmall : energy F w ≤ (mass F w)^2 / (16 * R * (multiplicity R : ℝ)^2))
    (hlarge : mass F w ≤ 2 * (multiplicity R : ℝ) * coreMass F w T) :
    mass F w / (4 * multiplicity R) ≤ badMass (containing F T) w E := by
  have hm : (0 : ℝ) < multiplicity R := by exact_mod_cast multiplicity_pos hR
  have hp := (good_coreMass_le_petals hw hT he).trans
    (petal_sum_le_quarter hw hT hR hE hd hsmall)
  have hsplit := mass_filter_add_compl (F := containing F T) (w := w)
    (fun C => (E ∩ C).card = 3)
  change _ + badMass (containing F T) w E = coreMass F w T at hsplit
  have hlarge' : mass F w / (2 * multiplicity R) ≤ coreMass F w T := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * multiplicity R)).mpr
    nlinarith
  have heq : mass F w / (2 * multiplicity R) = 2 * (mass F w / (4 * multiplicity R)) := by
    ring
  linarith

/-- Dominant triple-core theorem with the original R97 constants.
The necessary d>0 premise excludes empty/all-zero families. -/
theorem dominant_triple (hw : ∀ C ∈ F, 0 ≤ w C) {x : V}
    (hx : ∀ C ∈ F, x ∈ C) {R : ℕ} (hR : 3 ≤ R)
    (hr : ∀ C ∈ F, C.card ≤ R) (hd : 0 < mass F w)
    (hsmall : energy F w ≤ (mass F w)^2 / (16 * R * (multiplicity R : ℝ)^2)) :
    ∃ T : Finset V, T.card = 3 ∧ x ∈ T ∧ (∃ C ∈ F, T ⊆ C) ∧
      mass F w - coreMass F w T ≤ 4 * multiplicity R * energy F w / mass F w := by
  have hr' : (3 : ℝ) ≤ R := by exact_mod_cast hR
  have hm : (1 : ℝ) ≤ multiplicity R := by exact_mod_cast multiplicity_one_le hR
  have hden : (0 : ℝ) < 16 * R * (multiplicity R : ℝ)^2 := by positivity
  have hden2 : (2 : ℝ) ≤ 16 * R * (multiplicity R : ℝ)^2 := by
    have hms : (1 : ℝ) ≤ (multiplicity R : ℝ)^2 := by nlinarith
    nlinarith
  have hhalf : energy F w ≤ (mass F w)^2 / 2 := hsmall.trans
    (div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) hden2)
  obtain ⟨T, hT, hxT, hactual, hlarge⟩ := exists_large_core hw hx hr hd hhalf
  refine ⟨T, hT, hxT, hactual, ?_⟩
  let U := F.filter (fun E => ¬ T ⊆ E)
  have hu : U ⊆ F := filter_subset _ _
  have hcharge : mass U w * (mass F w / (4 * multiplicity R)) ≤ energy F w := by
    calc
      _ = ∑ E ∈ U, w E * (mass F w / (4 * multiplicity R)) := by rw [mass, sum_mul]
      _ ≤ ∑ E ∈ U, w E * badMass (containing F T) w E := by
        apply sum_le_sum
        intro E hE
        exact mul_le_mul_of_nonneg_left
          (missing_core_badMass hw hT (mem_filter.mp hE).2 hR (hr E (hu hE)) hd hsmall hlarge)
          (hw E (hu hE))
      _ ≤ ∑ E ∈ U, w E * badMass F w E := by
        apply sum_le_sum
        intro E hE
        apply mul_le_mul_of_nonneg_left _ (hw E (hu hE))
        apply mass_mono (fun C hC => hw C (mem_filter.mp hC).1)
        exact filter_subset_filter _ (filter_subset _ _)
      _ ≤ ∑ E ∈ F, w E * badMass F w E :=
        sum_le_sum_of_subset_of_nonneg hu
          (fun E hE _ => mul_nonneg (hw E hE) (badMass_nonneg hw E))
      _ ≤ _ := weighted_badMass_le_energy hw
  have hsplit := mass_filter_add_compl (F := F) (w := w) (fun C => T ⊆ C)
  change coreMass F w T + mass U w = mass F w at hsplit
  have hh : (mass F w - coreMass F w T) * mass F w ≤ 4 * multiplicity R * energy F w := by
    have hh' := (div_le_iff₀ (show (0 : ℝ) < 4 * multiplicity R by positivity)).mp
      (show mass U w * mass F w / (4 * multiplicity R) ≤ energy F w from by
        simpa only [mul_div_assoc] using hcharge)
    nlinarith
  exact (le_div_iff₀ hd).mpr hh

/-- Any maximum-mass actual triple through x satisfies the same deficit estimate. -/
theorem dominant_triple_of_max (hw : ∀ C ∈ F, 0 ≤ w C) {x : V}
    (hx : ∀ C ∈ F, x ∈ C) {R : ℕ} (hR : 3 ≤ R)
    (hr : ∀ C ∈ F, C.card ≤ R) (hd : 0 < mass F w)
    (hsmall : energy F w ≤ (mass F w)^2 / (16 * R * (multiplicity R : ℝ)^2))
    {T : Finset V}
    (hmax : ∀ U : Finset V, U.card = 3 → x ∈ U → (∃ C ∈ F, U ⊆ C) →
      coreMass F w U ≤ coreMass F w T) :
    mass F w - coreMass F w T ≤ 4 * multiplicity R * energy F w / mass F w := by
  obtain ⟨U, hU, hxU, hactual, hb⟩ := dominant_triple hw hx hR hr hd hsmall
  linarith [hmax U hU hxU hactual]

end TripleCore
