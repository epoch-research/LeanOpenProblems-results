import Submission.Basic

/-!
# Anchor divisibility and relative height

An anchor sum can be made to divide the product of its differences from the
other anchors by discarding at most one strict valuation maximum per prime.
The affine form also allows a common step coprime to the constant term.  It
will be used with the anchors divided by their content.
-/

open Finset

namespace Erdos126Support

/-- For affine anchor sums supported on `S`, a strict valuation maximum can
occur at at most one anchor for each prime.  If the number of anchors exceeds
the number of allowed primes, one of the sums divides the product of its
normalized distances to all the other anchors. -/
theorem affine_anchor_divides (S U : Finset ℕ) (c q : ℕ)
    (hcard : S.card < U.card)
    (hsmooth : ∀ u ∈ U, c + q * u ∈ Nat.factoredNumbers S)
    (hcop : Nat.Coprime c q) :
    ∃ u ∈ U, c + q * u ∣ ∏ v ∈ U.erase u, Nat.dist u v := by
  classical
  let badAt : ℕ → Finset ℕ := fun p => U.filter fun u =>
    ∀ v ∈ U, v ≠ u → (c + q * v).factorization p < (c + q * u).factorization p
  have hbadAt (p : ℕ) : (badAt p).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro u hu v hv
    by_contra hne
    have hu' := Finset.mem_filter.mp hu
    have hv' := Finset.mem_filter.mp hv
    have h₁ := hu'.2 v hv'.1 (Ne.symm hne)
    have h₂ := hv'.2 u hu'.1 hne
    omega
  let bad := S.biUnion badAt
  have hbad : bad.card ≤ S.card := by
    have h := Finset.card_biUnion_le_card_mul S badAt 1 (fun p _ => hbadAt p)
    simpa [bad] using h
  have hnot : ¬ U ⊆ bad := by
    intro h
    have hh := Finset.card_le_card h
    omega
  obtain ⟨u, hu, hunot⟩ := Finset.not_subset.mp hnot
  let D := ∏ v ∈ U.erase u, Nat.dist u v
  have hD : D ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro v hv
    have hvne : v ≠ u := (Finset.mem_erase.mp hv).1
    exact (Nat.dist_pos_of_ne hvne.symm).ne'
  have hsum : c + q * u ≠ 0 := Nat.ne_zero_of_mem_factoredNumbers (hsmooth u hu)
  refine ⟨u, hu, (Nat.factorization_le_iff_dvd hsum hD).mp ?_⟩
  apply Finsupp.le_def.mpr
  intro p
  by_cases hzero : (c + q * u).factorization p = 0
  · simp [hzero]
  have hpF : p ∈ (c + q * u).primeFactors := by
    rw [← Nat.support_factorization]
    exact Finsupp.mem_support_iff.mpr hzero
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hpF
  have hpS : p ∈ S := Nat.primeFactors_subset_of_mem_factoredNumbers (hsmooth u hu) hpF
  have hvexists : ∃ v ∈ U, v ≠ u ∧
      (c + q * u).factorization p ≤ (c + q * v).factorization p := by
    by_contra hnone
    have hmax : ∀ v ∈ U, v ≠ u →
        (c + q * v).factorization p < (c + q * u).factorization p := by
      intro v hv hvne
      by_contra hn
      exact hnone ⟨v, hv, hvne, by omega⟩
    apply hunot
    apply Finset.mem_biUnion.mpr
    exact ⟨p, hpS, Finset.mem_filter.mpr ⟨hu, hmax⟩⟩
  obtain ⟨v, hv, hvne, hle⟩ := hvexists
  let P := p ^ (c + q * u).factorization p
  have hPu : P ∣ c + q * u := Nat.ordProj_dvd _ _
  have hPv : P ∣ c + q * v :=
    (hp.pow_dvd_iff_le_factorization (Nat.ne_zero_of_mem_factoredNumbers (hsmooth v hv))).mpr hle
  have hPdist : P ∣ Nat.dist (c + q * u) (c + q * v) := by
    by_cases huv : c + q * u ≤ c + q * v
    · rw [Nat.dist_eq_sub_of_le huv]
      exact Nat.dvd_sub hPv hPu
    · rw [Nat.dist_eq_sub_of_le_right (by omega : c + q * v ≤ c + q * u)]
      exact Nat.dvd_sub hPu hPv
  rw [Nat.dist_add_add_left, Nat.dist_mul_left] at hPdist
  have hcopsum : Nat.Coprime (c + q * u) q :=
    (Nat.coprime_add_mul_left_left c q u).mpr hcop
  have hcopP : Nat.Coprime P q := Nat.Coprime.of_dvd_left hPu hcopsum
  have hPuv : P ∣ Nat.dist u v := hcopP.dvd_mul_left.mp hPdist
  have hPD : P ∣ D := hPuv.trans (Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨hvne, hv⟩))
  exact (hp.pow_dvd_iff_le_factorization hD).mp hPD

/-- The `k+1` anchor divisibility lemma (5), in fact valid with any number
of anchors strictly exceeding the cardinality of `S`. -/
theorem anchor_divides (S U : Finset ℕ) (x : ℕ)
    (hcard : S.card < U.card)
    (hsmooth : ∀ u ∈ U, x + u ∈ Nat.factoredNumbers S) :
    ∃ u ∈ U, x + u ∣ ∏ v ∈ U.erase u, Nat.dist u v := by
  simpa only [one_mul] using
    affine_anchor_divides S U x 1 hcard (by simpa only [one_mul] using hsmooth)
      (Nat.coprime_one_right x)

/-- The product of distances to the other members of a finset is positive. -/
lemma anchor_dist_prod_pos (U : Finset ℕ) (u : ℕ) :
    0 < ∏ v ∈ U.erase u, Nat.dist u v := by
  apply Finset.prod_pos
  intro v hv
  exact Nat.dist_pos_of_ne (Finset.mem_erase.mp hv).1.symm

/-- If the anchors lie in `[0,R]`, their distance product has the expected
`|U|-1`-st power bound. -/
lemma anchor_dist_prod_le_pow (U : Finset ℕ) (u R : ℕ)
    (hu : u ∈ U) (hbound : ∀ v ∈ U, v ≤ R) :
    (∏ v ∈ U.erase u, Nat.dist u v) ≤ R ^ (U.card - 1) := by
  calc
    (∏ v ∈ U.erase u, Nat.dist u v) ≤ ∏ _v ∈ U.erase u, R := by
      apply Finset.prod_le_prod'
      intro v hv
      have hv' := (Finset.mem_erase.mp hv).2
      have huR := hbound u hu
      have hvR := hbound v hv'
      by_cases hle : u ≤ v
      · rw [Nat.dist_eq_sub_of_le hle]
        omega
      · rw [Nat.dist_eq_sub_of_le_right (by omega : v ≤ u)]
        omega
    _ = R ^ (U.card - 1) := by rw [Finset.prod_const, Finset.card_erase_of_mem hu]

/-- Bounded affine anchors give a bounded affine sum.  This form does not
require the anchors themselves to be positive. -/
theorem affine_anchor_le_pow (S U : Finset ℕ) (c q R : ℕ)
    (hcard : U.card = S.card + 1)
    (hsmooth : ∀ u ∈ U, c + q * u ∈ Nat.factoredNumbers S)
    (hcop : Nat.Coprime c q) (hbound : ∀ u ∈ U, u ≤ R) :
    ∃ u ∈ U, c + q * u ≤ R ^ S.card := by
  obtain ⟨u, hu, hdiv⟩ := affine_anchor_divides S U c q (by omega) hsmooth hcop
  refine ⟨u, hu, ?_⟩
  have hle := Nat.le_of_dvd (anchor_dist_prod_pos U u) hdiv
  have hprod := anchor_dist_prod_le_pow U u R hu hbound
  rw [hcard, Nat.add_sub_cancel] at hprod
  exact hle.trans hprod

/-- Equation (8) for any `k+1` positive, bounded affine anchors. -/
theorem affine_anchor_constant_step_le_pow (S U : Finset ℕ) (c q R : ℕ)
    (hcard : S.card + 1 ≤ U.card)
    (hpositive : Positive U)
    (hsmooth : ∀ u ∈ U, c + q * u ∈ Nat.factoredNumbers S)
    (hcop : Nat.Coprime c q) (hbound : ∀ u ∈ U, u ≤ R) :
    c + q ≤ R ^ S.card := by
  obtain ⟨V, hVU, hVcard⟩ := Finset.exists_subset_card_eq hcard
  obtain ⟨u, huV, hu⟩ := affine_anchor_le_pow S V c q R hVcard
    (fun u hu => hsmooth u (hVU hu)) hcop (fun u hu => hbound u (hVU hu))
  have hupos : 0 < u := hpositive u (hVU huV)
  have hq : q ≤ q * u := by nlinarith
  omega

/-- A point with smooth sums to at least `k+1` positive anchors bounded by
`R` is strictly less than `R^k`. -/
theorem anchor_lt_pow (S U : Finset ℕ) (x R : ℕ)
    (hcard : S.card + 1 ≤ U.card)
    (hpositive : Positive U)
    (hsmooth : ∀ u ∈ U, x + u ∈ Nat.factoredNumbers S)
    (hbound : ∀ u ∈ U, u ≤ R) :
    x < R ^ S.card := by
  obtain ⟨V, hVU, hVcard⟩ := Finset.exists_subset_card_eq hcard
  obtain ⟨u, huV, hu⟩ := affine_anchor_le_pow S V x 1 R hVcard
    (by simpa only [one_mul] using (fun u hu => hsmooth u (hVU hu)))
    (Nat.coprime_one_right x) (fun u hu => hbound u (hVU hu))
  have hupos := hpositive u (hVU huV)
  simp only [one_mul] at hu
  omega

/-- The outside-vertex form of (6): taking `U` to be the first `k+1`
vertices and `x` to be the maximum gives the stated height estimate. -/
theorem outside_lt_anchor_height_pow (S X U : Finset ℕ) (x : ℕ)
    (hX : Positive X) (hsmooth : SmoothSums S X)
    (hU : U ⊆ X) (hcard : S.card + 1 ≤ U.card)
    (hx : x ∈ X) (hxU : x ∉ U) :
    x < height U ^ S.card := by
  apply anchor_lt_pow S U x (height U) hcard
    (fun u hu => hX u (hU hu)) ?_ ?_
  · intro u hu
    apply hsmooth x hx u (hU hu)
    intro h
    exact hxU (h ▸ hu)
  · intro u hu
    exact Finset.le_sup (f := id) hu

/-- Equation (6): if `X` has at least `k+2` vertices, its height is less
than the `k`-th power of its `(k+1)`-st smallest vertex. -/
theorem height_lt_order_statistic_pow (S X : Finset ℕ)
    (hX : Positive X) (hsmooth : SmoothSums S X)
    (hcard : S.card + 2 ≤ X.card) :
    height X < (X.orderEmbOfFin rfl ⟨S.card, by omega⟩) ^ S.card := by
  classical
  let k := S.card
  have hk1 : k + 1 ≤ X.card := by dsimp [k]; omega
  have hk : k < X.card := by dsimp [k]; omega
  have hk2 : k + 1 < X.card := by dsimp [k]; omega
  let f : Fin X.card ↪o ℕ := X.orderEmbOfFin rfl
  let a := f ⟨k, hk⟩
  let U : Finset ℕ := Finset.univ.image (fun i : Fin (k + 1) => f (Fin.castLE hk1 i))
  have hUsub : U ⊆ X := by
    intro u hu
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
    exact X.orderEmbOfFin_mem rfl (Fin.castLE hk1 i)
  have hinj : Function.Injective (fun i : Fin (k + 1) => f (Fin.castLE hk1 i)) := by
    intro i j h
    apply Fin.castLE_injective hk1
    exact f.injective h
  have hUcard : U.card = k + 1 := by
    dsimp [U]
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hUbound : ∀ u ∈ U, u ≤ a := by
    intro u hu
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
    apply f.monotone
    change i.val ≤ k
    omega
  have hah : a < height X := by
    have hlt : a < f ⟨k + 1, hk2⟩ := by
      apply f.strictMono
      change k < k + 1
      omega
    have hmem : f ⟨k + 1, hk2⟩ ∈ X := X.orderEmbOfFin_mem rfl _
    exact hlt.trans_le (Finset.le_sup (f := id) hmem)
  have hxmem : height X ∈ X := by
    have hne : X.Nonempty := Finset.card_pos.mp (by omega)
    have h := Finset.sup_mem_of_nonempty (f := id) hne
    simpa [height] using h
  change height X < a ^ k
  apply anchor_lt_pow S U (height X) a
    (by rw [hUcard])
    (fun u hu => hX u (hUsub hu)) ?_ hUbound
  intro u hu
  apply hsmooth (height X) hxmem u (hUsub hu)
  have hbound := hUbound u hu
  omega


/-- The content divides every vertex. -/
lemma content_dvd_of_mem {C : Finset ℕ} {u : ℕ} (hu : u ∈ C) :
    content C ∣ u := Finset.gcd_dvd (f := id) hu

/-- A nonempty positive set has positive content. -/
lemma content_pos_of_positive {C : Finset ℕ} (hC : Positive C) (hne : C.Nonempty) :
    0 < content C := by
  obtain ⟨u, hu⟩ := hne
  apply Nat.pos_of_ne_zero
  apply Finset.gcd_ne_zero_iff.mpr
  exact ⟨u, hu, (hC u hu).ne'⟩

/-- A normalized vertex of a positive set is positive and does not exceed
its relative height. -/
lemma normalized_vertex_bounds {C : Finset ℕ} (hC : Positive C) {u : ℕ} (hu : u ∈ C) :
    0 < u / content C ∧ u / content C ≤ height C / content C := by
  have hd : 0 < content C := content_pos_of_positive hC ⟨u, hu⟩
  have hdu : content C ∣ u := content_dvd_of_mem hu
  constructor
  · exact Nat.div_pos (Nat.le_of_dvd (hC u hu) hdu) hd
  · exact Nat.div_le_div_right (Finset.le_sup (f := id) hu)

/-- With two distinct anchors the content divides a smooth pair sum, hence
it is itself `S`-smooth. -/
lemma content_mem_factoredNumbers (S C : Finset ℕ) (hcard : 2 ≤ C.card)
    (hsmooth : SmoothSums S C) : content C ∈ Nat.factoredNumbers S := by
  obtain ⟨u, hu, v, hv, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < C.card)
  have hdiv : content C ∣ u + v := dvd_add (content_dvd_of_mem hu) (content_dvd_of_mem hv)
  exact Nat.mem_factoredNumbers_of_dvd (hsmooth u hu v hv hne) hdiv

/-- Equation (8): write `d = content C`, `g = gcd x d`, and normalize the
anchors by `d`.  The affine sums are smooth divisors of the original pair
sums, while their constant term and step are coprime. -/
theorem normalized_outside_anchor_bound (S X C : Finset ℕ) (x : ℕ)
    (hX : Positive X) (hsmooth : SmoothSums S X) (hC : C ⊆ X)
    (hcard : S.card + 1 ≤ C.card) (hx : x ∈ X) (hxC : x ∉ C) :
    x / Nat.gcd x (content C) + content C / Nat.gcd x (content C) ≤
      (height C / content C) ^ S.card := by
  let d := content C
  let g := Nat.gcd x d
  let R := height C / d
  let B := C.image (fun u => u / d)
  have hCpos : Positive C := fun u hu => hX u (hC hu)
  have hCne : C.Nonempty := Finset.card_pos.mp (by omega)
  have hd : 0 < d := content_pos_of_positive hCpos hCne
  have hdvd (u : ℕ) (hu : u ∈ C) : d ∣ u := content_dvd_of_mem hu
  have hg : 0 < g := Nat.gcd_pos_of_pos_right x hd
  have hgx : g ∣ x := Nat.gcd_dvd_left x d
  have hgd : g ∣ d := Nat.gcd_dvd_right x d
  have hx_eq : g * (x / g) = x := by rw [mul_comm, Nat.div_mul_cancel hgx]
  have hd_eq : g * (d / g) = d := by rw [mul_comm, Nat.div_mul_cancel hgd]
  have hBcard : B.card = C.card := by
    apply Finset.card_image_iff.mpr
    intro u hu v hv heq
    exact (Nat.div_left_inj (hdvd u hu) (hdvd v hv)).mp heq
  have hBpos : Positive B := by
    intro b hb
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hb
    exact (normalized_vertex_bounds hCpos hu).1
  have hBbound : ∀ b ∈ B, b ≤ R := by
    intro b hb
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hb
    exact (normalized_vertex_bounds hCpos hu).2
  have hBsmooth : ∀ b ∈ B, x / g + (d / g) * b ∈ Nat.factoredNumbers S := by
    intro b hb
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hb
    have hne : x ≠ u := by
      intro heq
      exact hxC (heq ▸ hu)
    have hu_eq : d * (u / d) = u := by rw [mul_comm, Nat.div_mul_cancel (hdvd u hu)]
    have hsum_eq : x + u = g * (x / g + (d / g) * (u / d)) := by
      calc
        x + u = g * (x / g) + (g * (d / g)) * (u / d) := by rw [hx_eq, hd_eq, hu_eq]
        _ = g * (x / g + (d / g) * (u / d)) := by ring
    apply Nat.mem_factoredNumbers_of_dvd (hsmooth x hx u (hC hu) hne)
    refine ⟨g, ?_⟩
    rw [hsum_eq, mul_comm]
  have hcop : Nat.Coprime (x / g) (d / g) := Nat.coprime_div_gcd_div_gcd hg
  have hbound := affine_anchor_constant_step_le_pow S B (x / g) (d / g) R
    (by rw [hBcard]; exact hcard) hBpos hBsmooth hcop hBbound
  exact hbound

/-- Every outside vertex is at most the content times the `k`-th power of
the relative height. -/
theorem outside_le_content_mul_relative_pow (S X C : Finset ℕ) (x : ℕ)
    (hX : Positive X) (hsmooth : SmoothSums S X) (hC : C ⊆ X)
    (hcard : S.card + 1 ≤ C.card) (hx : x ∈ X) (hxC : x ∉ C) :
    x ≤ content C * (height C / content C) ^ S.card := by
  let d := content C
  let g := Nat.gcd x d
  have hCpos : Positive C := fun u hu => hX u (hC hu)
  have hd : 0 < d := content_pos_of_positive hCpos (Finset.card_pos.mp (by omega))
  have hgx : g ∣ x := Nat.gcd_dvd_left x d
  have hgd : g ∣ d := Nat.gcd_dvd_right x d
  have hgle : g ≤ d := Nat.le_of_dvd hd hgd
  have h := normalized_outside_anchor_bound S X C x hX hsmooth hC hcard hx hxC
  change x / g + d / g ≤ (height C / d) ^ S.card at h
  have hc : x / g ≤ (height C / d) ^ S.card := (Nat.le_add_right _ _).trans h
  calc
    x = g * (x / g) := by rw [mul_comm, Nat.div_mul_cancel hgx]
    _ ≤ d * (x / g) := Nat.mul_le_mul_right _ hgle
    _ ≤ d * (height C / d) ^ S.card := Nat.mul_le_mul_left _ hc

/-- In a primitive set, every prime-power component of the content of a
large anchor set is at most the `k`-th power of its relative height. -/
theorem content_prime_power_le_relative_pow (S X C : Finset ℕ) {p : ℕ}
    (hX : Positive X) (hprimitive : content X = 1)
    (hsmooth : SmoothSums S X) (hC : C ⊆ X)
    (hcard : S.card + 1 ≤ C.card) (hp : p.Prime) (hpd : p ∣ content C) :
    p ^ (content C).factorization p ≤ (height C / content C) ^ S.card := by
  classical
  let d := content C
  have hCpos : Positive C := fun u hu => hX u (hC hu)
  have hd : 0 < d := content_pos_of_positive hCpos (Finset.card_pos.mp (by omega))
  have hex : ∃ x ∈ X, ¬ p ∣ x := by
    by_contra hn
    have hpX : p ∣ content X := by
      apply Finset.dvd_gcd
      intro x hx
      by_contra hpx
      exact hn ⟨x, hx, hpx⟩
    rw [hprimitive] at hpX
    exact hp.not_dvd_one hpX
  obtain ⟨x, hx, hpx⟩ := hex
  have hxC : x ∉ C := by
    intro hxC
    exact hpx (hpd.trans (content_dvd_of_mem hxC))
  let g := Nat.gcd x d
  have hg : 0 < g := Nat.gcd_pos_of_pos_right x hd
  have hgx : g ∣ x := Nat.gcd_dvd_left x d
  have hgd : g ∣ d := Nat.gcd_dvd_right x d
  have hpnotg : ¬ p ∣ g := fun h => hpx (h.trans hgx)
  have hcop : Nat.Coprime (p ^ d.factorization p) g :=
    (hp.coprime_pow_of_not_dvd hpnotg).symm
  have hpdvd : p ^ d.factorization p ∣ d := Nat.ordProj_dvd d p
  have hgd_eq : g * (d / g) = d := by rw [mul_comm, Nat.div_mul_cancel hgd]
  have hpQ : p ^ d.factorization p ∣ d / g := hcop.dvd_mul_left.mp (by
    rw [hgd_eq]
    exact hpdvd)
  have hQpos : 0 < d / g := Nat.div_pos (Nat.le_of_dvd hd hgd) hg
  have hbound := normalized_outside_anchor_bound S X C x hX hsmooth hC hcard hx hxC
  change x / g + d / g ≤ (height C / d) ^ S.card at hbound
  calc
    p ^ d.factorization p ≤ d / g := Nat.le_of_dvd hQpos hpQ
    _ ≤ x / g + d / g := Nat.le_add_left _ _
    _ ≤ (height C / d) ^ S.card := hbound

/-- With no allowed primes, a positive primitive set is the singleton `{1}`.
This also handles the zero-exponent case of the relative-height estimate. -/
lemma primitive_empty_support_eq_singleton (X : Finset ℕ)
    (hX : Positive X) (hprimitive : content X = 1)
    (hsmooth : SmoothSums ∅ X) : X = {1} := by
  have hXne : X.Nonempty := by
    by_contra hn
    have hzero : X = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    simp [content, hzero] at hprimitive
  have hcard : X.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro u hu v hv
    by_contra hne
    have hs := hsmooth u hu v hv hne
    have hsum : u + v = 1 := by
      simpa only [Nat.factoredNumbers_empty, Set.mem_singleton_iff] using hs
    have hu_pos := hX u hu
    have hv_pos := hX v hv
    omega
  obtain ⟨u, hu⟩ := hXne
  have hall : ∀ x ∈ X, x = u := fun x hx => Finset.card_le_one.mp hcard x hx u hu
  have hdiv : u ∣ content X := by
    apply Finset.dvd_gcd
    intro x hx
    rw [hall x hx]
    exact dvd_refl u
  rw [hprimitive] at hdiv
  have hu1 : u = 1 := Nat.dvd_one.mp hdiv
  apply Finset.eq_singleton_iff_unique_mem.mpr
  exact ⟨hu1 ▸ hu, fun x hx => (hall x hx).trans hu1⟩

/-- In the zero-prime case every nonempty subset is also `{1}`. -/
lemma primitive_no_support_subset_eq (S X C : Finset ℕ)
    (hS : S.card = 0) (hX : Positive X) (hprimitive : content X = 1)
    (hsmooth : SmoothSums S X) (hC : C ⊆ X) (hCne : C.Nonempty) :
    X = {1} ∧ C = {1} := by
  have hSempty : S = ∅ := Finset.card_eq_zero.mp hS
  have hXone := primitive_empty_support_eq_singleton X hX hprimitive (by simpa [hSempty] using hsmooth)
  have hall : ∀ x ∈ C, x = 1 := by
    intro x hx
    have hxX := hC hx
    rw [hXone] at hxX
    exact Finset.mem_singleton.mp hxX
  obtain ⟨u, hu⟩ := hCne
  have hcone : C = {1} := Finset.eq_singleton_iff_unique_mem.mpr
    ⟨(hall u hu) ▸ hu, hall⟩
  exact ⟨hXone, hcone⟩

/-- In the primitive situation, the anchor content is `S`-smooth even in
the degenerate case `S = ∅` and `C` has just one element. -/
lemma primitive_content_mem_factoredNumbers (S X C : Finset ℕ)
    (hX : Positive X) (hprimitive : content X = 1)
    (hsmooth : SmoothSums S X) (hC : C ⊆ X)
    (hcard : S.card + 1 ≤ C.card) : content C ∈ Nat.factoredNumbers S := by
  by_cases hSzero : S.card = 0
  · obtain ⟨_, hCone⟩ := primitive_no_support_subset_eq S X C hSzero hX hprimitive
      hsmooth hC (Finset.card_pos.mp (by omega))
    simp [hCone, content, Nat.mem_factoredNumbers_iff_primeFactors_subset]
  · apply content_mem_factoredNumbers S C (by omega)
    intro u hu v hv hne
    exact hsmooth u (hC hu) v (hC hv) hne

/-- The relative height of a nonempty positive set is positive. -/
lemma relative_height_pos {C : Finset ℕ} (hC : Positive C) (hne : C.Nonempty) :
    0 < height C / content C := by
  obtain ⟨u, hu⟩ := hne
  exact lt_of_lt_of_le (normalized_vertex_bounds hC hu).1 (normalized_vertex_bounds hC hu).2

/-- The first half of (7): the gcd of the anchor set is bounded by the
`k²`-th power of its relative height. -/
theorem content_le_relative_pow (S X C : Finset ℕ)
    (hX : Positive X) (hprimitive : content X = 1)
    (hsmooth : SmoothSums S X) (hC : C ⊆ X)
    (hcard : S.card + 1 ≤ C.card) :
    content C ≤ (height C / content C) ^ (S.card ^ 2) := by
  let d := content C
  let R := height C / d
  have hCpos : Positive C := fun u hu => hX u (hC hu)
  have hCne : C.Nonempty := Finset.card_pos.mp (by omega)
  have hd : 0 < d := content_pos_of_positive hCpos hCne
  have hR : 0 < R := relative_height_pos hCpos hCne
  have hdsmooth : d ∈ Nat.factoredNumbers S :=
    primitive_content_mem_factoredNumbers S X C hX hprimitive hsmooth hC hcard
  have hpsub : d.primeFactors ⊆ S := Nat.primeFactors_subset_of_mem_factoredNumbers hdsmooth
  have hpcount : d.primeFactors.card ≤ S.card := Finset.card_le_card hpsub
  calc
    d = ∏ p ∈ d.primeFactors, p ^ d.factorization p :=
      Nat.prod_primeFactors_pow_factorization hd.ne'
    _ ≤ ∏ _p ∈ d.primeFactors, R ^ S.card := by
      apply Finset.prod_le_prod'
      intro p hp
      have hprime := Nat.prime_of_mem_primeFactors hp
      have hpd : p ∣ d := (Nat.mem_primeFactors.mp hp).2.1
      exact content_prime_power_le_relative_pow S X C hX hprimitive hsmooth hC hcard hprime hpd
    _ = (R ^ S.card) ^ d.primeFactors.card := by rw [Finset.prod_const]
    _ ≤ (R ^ S.card) ^ S.card := Nat.pow_le_pow_right (Nat.pow_pos hR) hpcount
    _ = R ^ (S.card ^ 2) := by rw [pow_two, pow_mul]

/-- For an admissible primitive configuration, `R ≤ R^k`, including the
otherwise exceptional case `k = 0`. -/
lemma relative_height_le_pow (S X C : Finset ℕ)
    (hX : Positive X) (hprimitive : content X = 1)
    (hsmooth : SmoothSums S X) (hC : C ⊆ X)
    (hcard : S.card + 1 ≤ C.card) :
    height C / content C ≤ (height C / content C) ^ S.card := by
  by_cases hSzero : S.card = 0
  · obtain ⟨_, hCone⟩ := primitive_no_support_subset_eq S X C hSzero hX hprimitive
      hsmooth hC (Finset.card_pos.mp (by omega))
    simp [hCone, height, content, hSzero]
  · exact Nat.le_pow (Nat.pos_of_ne_zero hSzero)

/-- The height is at most the content times the `k`-th power of the relative
height.  For vertices outside `C` this is (8), and for vertices inside `C`
it follows directly from their normalization. -/
theorem height_le_content_mul_relative_pow (S X C : Finset ℕ)
    (hX : Positive X) (hprimitive : content X = 1)
    (hsmooth : SmoothSums S X) (hC : C ⊆ X)
    (hcard : S.card + 1 ≤ C.card) :
    height X ≤ content C * (height C / content C) ^ S.card := by
  let d := content C
  let R := height C / d
  have hCpos : Positive C := fun u hu => hX u (hC hu)
  have hRpow : R ≤ R ^ S.card := relative_height_le_pow S X C hX hprimitive hsmooth hC hcard
  apply Finset.sup_le
  intro x hx
  by_cases hxC : x ∈ C
  · have hdiv : d ∣ x := content_dvd_of_mem hxC
    have hbound : x / d ≤ R := (normalized_vertex_bounds hCpos hxC).2
    calc
      x = d * (x / d) := by rw [mul_comm, Nat.div_mul_cancel hdiv]
      _ ≤ d * R := Nat.mul_le_mul_left _ hbound
      _ ≤ d * R ^ S.card := Nat.mul_le_mul_left _ hRpow
  · exact outside_le_content_mul_relative_pow S X C x hX hsmooth hC hcard hx hxC

/-- The primitive subset relative-height bound (7).  No assumption that the
members of `S` are prime is needed: non-primes merely enlarge its cardinality. -/
theorem height_le_relative_pow (S X C : Finset ℕ)
    (hX : Positive X) (hprimitive : content X = 1)
    (hsmooth : SmoothSums S X) (hC : C ⊆ X)
    (hcard : S.card + 1 ≤ C.card) :
    height X ≤ (height C / content C) ^ (S.card ^ 2 + S.card) := by
  let d := content C
  let R := height C / d
  have hcontent : d ≤ R ^ (S.card ^ 2) :=
    content_le_relative_pow S X C hX hprimitive hsmooth hC hcard
  have hheight : height X ≤ d * R ^ S.card :=
    height_le_content_mul_relative_pow S X C hX hprimitive hsmooth hC hcard
  calc
    height X ≤ d * R ^ S.card := hheight
    _ ≤ R ^ (S.card ^ 2) * R ^ S.card := Nat.mul_le_mul_right _ hcontent
    _ = R ^ (S.card ^ 2 + S.card) := (pow_add R _ _).symm

/-- Both bounds in (7), packaged together. -/
theorem primitive_subset_relative_height (S X C : Finset ℕ)
    (hX : Positive X) (hprimitive : content X = 1)
    (hsmooth : SmoothSums S X) (hC : C ⊆ X)
    (hcard : S.card + 1 ≤ C.card) :
    content C ≤ (height C / content C) ^ (S.card ^ 2) ∧
    height X ≤ (height C / content C) ^ (S.card ^ 2 + S.card) :=
  ⟨content_le_relative_pow S X C hX hprimitive hsmooth hC hcard,
    height_le_relative_pow S X C hX hprimitive hsmooth hC hcard⟩

end Erdos126Support
