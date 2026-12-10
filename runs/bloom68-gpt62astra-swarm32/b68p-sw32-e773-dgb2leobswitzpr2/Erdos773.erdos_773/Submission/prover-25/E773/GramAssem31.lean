import Submission.E773.GramEnd4
import Submission.E773.GramExceptions

/-!
# Finite rectangle assembly at the physical normalization

`mixed_compare` and `mean_compare` retain the actual coefficient cost of any supplied
chirp dictionaries. The four real functions in `mixed_compare` may be different and
signed. No positivity is asserted for their mixed pairing. `gramLaw_of_uniform` uses
the positive-semidefinite argument **only** for the self-pairing `(g,g,h,h)`.

The model is fixed before the two atoms are chosen. Its estimates, including any Weyl,
periodicity or coherence input needed to prove them, are hypotheses, not axioms.
-/

namespace E773.GramAssem31
noncomputable section
open GramExpansion8 GramPositive GramFinish GramEnd4
open scoped BigOperators ComplexConjugate

/-- A light-weight calling convention for four torus arguments, not a new phase law.
`(α,c,β,γ)` has exactly the field order of `GramElim.PlanarAtom.mk`. -/
abbrev Args := T × T × T × T

abbrev physical (N : ℕ) (t : Args) := atom N t.1 t.2.1 t.2.2.1 t.2.2.2
abbrev Rows := Args → Ang → Ang → ℂ
abbrev curryRows (R : Rows) : ScalarModel := fun α c β γ => R (α,c,β,γ)

/-- A specific finite chirp dictionary. Its size can be zero. -/
structure Waves (ι : Type*) where
  coeff : ι → ℂ
  quad : ι → T
  lin : ι → T

variable {ι κ ι' κ' : Type*} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']

def Waves.cost (P : Waves ι) : ℝ := ∑ i, ‖P.coeff i‖

def Waves.rep (P : Waves ι) (N : ℕ) (f : RF) : Prop := ∀ n ∈ pos N,
  (f n : ℂ) = ∑ i, P.coeff i * chirp (P.quad i) (P.lin i) n

theorem cheap_iff {N : ℕ} {f : RF} {K : ℝ} :
    Cheap N f K ↔ ∃ (n : ℕ) (P : Waves (Fin n)), P.cost ≤ K ∧ P.rep N f := by
  constructor
  · rintro ⟨n,c,a,b,hc,h⟩
    exact ⟨n, ⟨c,a,b⟩, hc, h⟩
  · rintro ⟨n,P,hc,h⟩
    exact ⟨n, P.coeff, P.quad, P.lin, hc, h⟩

abbrev weight (P : Waves ι) (Q : Waves κ) (t : ι × κ) := P.coeff t.1 * Q.coeff t.2
abbrev params (P : Waves ι) (Q : Waves κ) (t : ι × κ) : Args :=
  (P.quad t.1, Q.quad t.2, P.lin t.1, Q.lin t.2)

/-- No factor `#ι` or `#κ`. This is an equality, before budget majorization. -/
theorem tensor_cost (P : Waves ι) (Q : Waves κ) :
    (∑ t, ‖weight P Q t‖) = P.cost * Q.cost := by
  simp only [weight, Waves.cost, Fintype.sum_prod_type, norm_mul, Fintype.sum_mul_sum]

private theorem outer_cost {η ξ : Type*} [Fintype η] [Fintype ξ] (u : η → ℂ) (v : ξ → ℂ) :
    (∑ t : η × ξ, ‖u t.1 * conj (v t.2)‖) = (∑ i, ‖u i‖) * (∑ j, ‖v j‖) := by
  simp only [Fintype.sum_prod_type, norm_mul, Complex.norm_conj, Fintype.sum_mul_sum]

theorem mixed_cost (P : Waves ι) (Q : Waves κ) (P' : Waves ι') (Q' : Waves κ') :
    (∑ t : (ι × κ) × (ι' × κ'), ‖weight P Q t.1 * conj (weight P' Q' t.2)‖) =
      (P.cost * Q.cost) * (P'.cost * Q'.cost) := by
  rw [outer_cost, tensor_cost, tensor_cost]

theorem costs_le (P : Waves ι) (Q : Waves κ) {K : ℝ} (hP : P.cost ≤ K) (hQ : Q.cost ≤ K) :
    (∑ t, ‖weight P Q t‖) ≤ K^2 ∧
    (∑ t : (ι × κ) × (ι × κ), ‖weight P Q t.1 * conj (weight P Q t.2)‖) ≤ K^4 := by
  have hP₀ : 0 ≤ P.cost := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hQ₀ : 0 ≤ Q.cost := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have h : P.cost * Q.cost ≤ K^2 := (mul_le_mul hP hQ hQ₀ (hP₀.trans hP)).trans_eq (sq K).symm
  rw [tensor_cost, mixed_cost]
  exact ⟨h, (mul_le_mul h h (mul_nonneg hP₀ hQ₀) (sq_nonneg K)).trans_eq (by ring)⟩

variable {N : ℕ} {g h : RF}

/-- Tensor expansion on the *whole plane*. Both chirps are killed if either slot is
outside the positive interval. Real endpoints need not be nonnegative. -/
theorem tensor_eval (P : Waves ι) (Q : Waves κ) (sg : supp (pos N) g) (sh : supp (pos N) h)
    (rg : P.rep N g) (rh : Q.rep N h) (z : Ang) :
    ((g z.1 * h z.2 : ℝ) : ℂ) = ∑ t, weight P Q t * physical N (params P Q t) z := by
  by_cases hz : z.1 ∈ pos N ∧ z.2 ∈ pos N
  · simp only [Complex.ofReal_mul, rg _ hz.1, rh _ hz.2, Fintype.sum_mul_sum,
      Fintype.sum_prod_type, weight, physical, atom, if_pos hz]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  · have hzero : g z.1 * h z.2 = 0 := by
      by_cases hx : z.1 ∈ pos N
      · rw [sh z.2 (fun hy => hz ⟨hx,hy⟩), mul_zero]
      · rw [sg z.1 hx, zero_mul]
    simp [physical, atom, hz, hzero]

theorem tensor_mean (P : Waves ι) (Q : Waves κ) (sg : supp (pos N) g) (sh : supp (pos N) h)
    (rg : P.rep N g) (rh : Q.rep N h) :
    ((mean N g * mean N h : ℝ) : ℂ) =
      ∑ t, weight P Q t * atomMean N (physical N (params P Q t)) := by
  rw [← atomMean_eq_mean_mul, funext (tensor_eval P Q sg sh rg rh), atomMean_sum]

/-- All four real endpoints; the weights as well as the atoms for slots 2 and 3 are
conjugated. Uses the *signed* orientation supplied by the caller. -/
theorem four_form (a : Ang) (P : Waves ι) (Q : Waves κ) (P' : Waves ι') (Q' : Waves κ')
    {g' h' : RF} (sg : supp (pos N) g) (sh : supp (pos N) h)
    (sg' : supp (pos N) g') (sh' : supp (pos N) h')
    (rg : P.rep N g) (rh : Q.rep N h) (rg' : P'.rep N g') (rh' : Q'.rep N h') :
    (form N a g g' h' h : ℂ) = ∑ t : (ι × κ) × (ι' × κ'),
      (weight P Q t.1 * conj (weight P' Q' t.2)) *
        raw N a (physical N (params P Q t.1)) (physical N (params P' Q' t.2)) := by
  rw [← raw_eq_form_four, funext (tensor_eval P Q sg sh rg rh),
    funext (tensor_eval P' Q' sg' sh' rg' rh'), raw_sum]
  simp only [Fintype.sum_prod_type]

/-- The *same* selected row family is used at every occurrence of an atom. -/
def assembled (R : Rows) (P : Waves ι) (Q : Waves κ) (i z : Ang) :=
  ∑ t, weight P Q t * R (params P Q t) i z

abbrev modelPair (N : ℕ) (R : Rows) (t u : Args) (p : Ang × Ang) :=
  modelSum N (fun z => R t p.1 z * conj (R u p.2 z))

private theorem sum_linear {η ξ : Type*} [Fintype η] (S : Finset ξ) (scale : ℂ)
    (v : η → ℂ) (F : η → ξ → ℂ) :
    (∑ x ∈ S, ∑ i, v i * F i x) / scale = ∑ i, v i * ((∑ x ∈ S, F i x) / scale) := by
  rw [Finset.sum_comm, Finset.sum_div]
  simp only [← Finset.mul_sum, mul_div_assoc]

private theorem sum_pair {η ξ : Type*} [Fintype η] [Fintype ξ]
    (u F : η → ℂ) (v G : ξ → ℂ) :
    (∑ i, u i * F i) * conj (∑ j, v j * G j) =
      ∑ t : η × ξ, (u t.1 * conj (v t.2)) * (F t.1 * conj (G t.2)) := by
  simp only [map_sum, map_mul, Fintype.sum_mul_sum, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private theorem modelPair_linear (N : ℕ) (R : Rows) (P : Waves ι) (Q : Waves κ)
    (P' : Waves ι') (Q' : Waves κ') (p : Ang × Ang) :
    modelSum N (fun z => assembled R P Q p.1 z * conj (assembled R P' Q' p.2 z)) =
      ∑ t : (ι × κ) × (ι' × κ'), (weight P Q t.1 * conj (weight P' Q' t.2)) *
        modelPair N R (params P Q t.1) (params P' Q' t.2) p := by
  have expand (z : Ang) : assembled R P Q p.1 z * conj (assembled R P' Q' p.2 z) =
      ∑ t : (ι × κ) × (ι' × κ'), (weight P Q t.1 * conj (weight P' Q' t.2)) *
        (R (params P Q t.1) p.1 z * conj (R (params P' Q' t.2) p.2 z)) := by
    exact sum_pair (weight P Q) _ (weight P' Q') _
  unfold modelSum
  simp_rw [expand]
  exact sum_linear ..

/-- Polarized physical comparison, even when cancellation is available only *after*
averaging the mixed complex entries. No diagonal comparison or sign restriction. -/
theorem mixed_compare (I : Finset Ang) (R : Rows) (P : Waves ι) (Q : Waves κ)
    (P' : Waves ι') (Q' : Waves κ') {g' h' : RF} {δ : ℝ}
    (sg : supp (pos N) g) (sh : supp (pos N) h) (sg' : supp (pos N) g') (sh' : supp (pos N) h')
    (rg : P.rep N g) (rh : Q.rep N h) (rg' : P'.rep N g') (rh' : Q'.rep N h')
    (hp : ∀ t u, ‖offAvg I (signedRaw N (physical N t) (physical N u)) -
      offAvg I (modelPair N R t u)‖ ≤ δ) :
    ‖offAvg I (fun p => (form N (signedAngle p.swap) g g' h' h : ℂ)) -
      offAvg I (fun p => modelSum N (fun z => assembled R P Q p.1 z *
        conj (assembled R P' Q' p.2 z)))‖ ≤ (P.cost * Q.cost) * (P'.cost * Q'.cost) * δ := by
  rw [funext (fun p : Ang × Ang => four_form (signedAngle p.swap) P Q P' Q' sg sh sg' sh' rg rh rg' rh'),
    funext (modelPair_linear N R P Q P' Q')]
  refine (norm_offAvg_weighted_sub_le I (Finset.univ : Finset ((ι × κ) × (ι' × κ')))
    (fun t => weight P Q t.1 * conj (weight P' Q' t.2))
    (fun t => signedRaw N (physical N (params P Q t.1)) (physical N (params P' Q' t.2)))
    (fun t => modelPair N R (params P Q t.1) (params P' Q' t.2)) (fun _ => δ)
    (fun t _ => hp (params P Q t.1) (params P' Q' t.2))).trans_eq ?_
  rw [← Finset.sum_mul, mixed_cost]

/-- Physical singleton comparison for a rectangular expansion; the `K²` cost is not
squared here. This version also permits cancellation between rows. -/
theorem mean_compare (I : Finset Ang) (R : Rows) (P : Waves ι) (Q : Waves κ)
    {ε : ℝ} (sg : supp (pos N) g) (sh : supp (pos N) h) (rg : P.rep N g) (rh : Q.rep N h)
    (hm : ∀ t, ‖meanOn I (fun i => modelSum N (R t i)) - atomMean N (physical N t)‖ ≤ ε) :
    ‖meanOn I (fun i => modelSum N (assembled R P Q i)) - ((mean N g * mean N h : ℝ) : ℂ)‖ ≤
      (P.cost * Q.cost) * ε := by
  have inner (i : Ang) : modelSum N (assembled R P Q i) =
      ∑ t, weight P Q t * modelSum N (R (params P Q t) i) := sum_linear ..
  simp_rw [inner]
  rw [meanOn, sum_linear, tensor_mean P Q sg sh rg rh, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  rw [← tensor_cost, Finset.sum_mul]
  refine Finset.sum_le_sum fun t _ => ?_
  rw [← mul_sub, norm_mul]
  exact mul_le_mul_of_nonneg_left (hm (params P Q t)) (norm_nonneg _)

/- ## Tuple-local exceptions, before weighting -/

/-- A certificate for one tuple. The exceptional set is inside the quantifier on that
particular tuple, not a union over all denominators in the Fourier expansion. -/
def Except {η : Type*} (S : Finset η) (F : η → ℝ) (small cap : ℝ) (b : ℕ) : Prop :=
  ∃ E ⊆ S, E.card ≤ b ∧ (∀ i ∈ S, i ∉ E → F i ≤ small) ∧ ∀ i ∈ E, F i ≤ cap

section Exceptional
variable {η : Type*} {S : Finset η} {F : η → ℝ} {small cap : ℝ} {b : ℕ}

theorem Except.uniform (hf : ∀ i ∈ S, F i ≤ small) : Except S F small cap b :=
  ⟨∅, Finset.empty_subset _, by simp, fun i hi _ => hf i hi, by simp⟩

theorem Except.mono {small' cap' : ℝ} {b' : ℕ} (h : Except S F small cap b)
    (hs : small ≤ small') (hc : cap ≤ cap') (hb : b ≤ b') : Except S F small' cap' b' := by
  obtain ⟨E,hE,he,hg,hb'⟩ := h
  exact ⟨E,hE,he.trans hb,fun x hx hx' => (hg x hx hx').trans hs,fun x hx => (hb' x hx).trans hc⟩

/-- The incoherent branch can have separately small physical and model sums. -/
theorem Except.of_minor {A B : η → ℂ} {a d : ℝ} (ha : ∀ x ∈ S, ‖A x‖ ≤ a)
    (hd : ∀ x ∈ S, ‖B x‖ ≤ d) : Except S (fun x => ‖A x - B x‖) (a+d) cap b :=
  Except.uniform fun x hx => (norm_sub_le ..).trans (add_le_add (ha x hx) (hd x hx))

theorem Except.sum_le (h : Except S F small cap b) (hs : 0 ≤ small) (hc : 0 ≤ cap) :
    ∑ x ∈ S, F x ≤ (S.card : ℝ)*small + (b : ℝ)*cap := by
  classical
  obtain ⟨E,hE,he,hg,hb⟩ := h
  rw [← Finset.sum_sdiff (f := F) hE]
  apply add_le_add
  · have h₁ := Finset.sum_le_card_nsmul (S \ E) F small (fun x hx =>
        hg x (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hx).2)
    rw [nsmul_eq_mul] at h₁
    have ht := Finset.card_le_card (Finset.sdiff_subset : S \ E ⊆ S)
    exact h₁.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast ht) hs)
  · have h₂ := Finset.sum_le_card_nsmul E F cap hb
    rw [nsmul_eq_mul] at h₂
    exact h₂.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast he) hc)

/-- Includes `S = ∅`, with Lean's zero-division convention. -/
theorem Except.mean_le (h : Except S F small cap b) (hs : 0 ≤ small) (hc : 0 ≤ cap) :
    meanOn S F ≤ small + ((b : ℝ)*cap)/S.card := by
  calc meanOn S F ≤ ((S.card : ℝ)*small + (b : ℝ)*cap)/S.card :=
        div_le_div_of_nonneg_right (h.sum_le hs hc) (Nat.cast_nonneg _)
    _ ≤ _ := by
      rw [add_div, mul_comm (S.card : ℝ), mul_div_assoc]
      gcongr
      exact mul_le_of_le_one_right hs (div_self_le_one _)

/-- `b * J` bad **ordered** pairs cost `b*cap/J`, still normalized by `J²`. -/
theorem Except.off_le {H : η × η → ℝ} (h : Except S.offDiag H small cap (b*S.card))
    (hs : 0 ≤ small) (hc : 0 ≤ cap) : offAvg S H ≤ small + ((b : ℝ)*cap)/S.card := by
  by_cases hn : S.card = 0
  · simp [offAvg, hn, hs]
  have hn' : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hcard : (S.offDiag.card : ℝ) ≤ (S.card : ℝ)^2 := by
    exact_mod_cast (show S.offDiag.card ≤ S.card^2 by rw [Finset.offDiag_card, sq]; omega)
  calc offAvg S H ≤ ((S.offDiag.card : ℝ)*small + (↑(b*S.card) : ℝ)*cap)/(S.card:ℝ)^2 :=
        div_le_div_of_nonneg_right (h.sum_le hs hc) (sq_nonneg _)
    _ ≤ ((S.card : ℝ)^2 *small + (↑(b*S.card) : ℝ)*cap)/(S.card:ℝ)^2 := by gcongr
    _ = _ := by push_cast; field_simp

end Exceptional

/-- The positive per-tuple conductor version. No coprimality against one enormous
common period is required. Even the exceptional rows need only the stated cap. -/
theorem mean_except_of_conductor {l q m : ℕ} (B : PrimeBand l) (hM : 16 ≤ short l)
    (hq : 0 < q) (hqM : q ≤ short l^m) {F : Ang → ℝ} {small cap : ℝ}
    (good : ∀ i ∈ B.reps, (D i).toNat.Coprime q → F i ≤ small)
    (bad : ∀ i ∈ GramExceptions.badReps B q, F i ≤ cap) :
    Except B.reps F small cap (2*m) := by
  refine ⟨GramExceptions.badReps B q, Finset.filter_subset ..,
    GramExceptions.card_badReps_le B hM hq hqM, ?_, bad⟩
  intro i hi hx
  exact good i hi ((B.prime i hi).coprime_iff_not_dvd.mpr fun hd => hx (Finset.mem_filter.mpr ⟨hi,hd⟩))

theorem pair_except_of_conductor {l q m : ℕ} (B : PrimeBand l) (hM : 16 ≤ short l)
    (hq : 0 < q) (hqM : q ≤ short l^m) {F : Ang × Ang → ℝ} {small cap : ℝ}
    (good : ∀ p ∈ B.reps.offDiag, ((D p.1).toNat * (D p.2).toNat).Coprime q → F p ≤ small)
    (bad : ∀ p ∈ GramExceptions.badPairsIn B.reps.offDiag q, F p ≤ cap) :
    Except B.reps.offDiag F small cap ((4*m)*B.reps.card) := by
  have hD := GramExceptions.offDiag_subset_square B
  exact ⟨GramExceptions.badPairsIn B.reps.offDiag q, Finset.filter_subset ..,
    GramExceptions.card_badPairsIn_le_four_mul B hD hM hq hqM,
    fun p hp hx => good p hp (GramExceptions.coprime_norms_mul_of_good B hD hp hx), bad⟩

/-- One selected singleton. Only the coherent branch needs to produce a conductor;
a minor bound can be supplied with no choice of period. `good` uses the literal
nondivisibility test needed by the prime grid comparison. -/
theorem mean_le_of_cases {l m : ℕ} (B : PrimeBand l) (hM : 16 ≤ short l)
    {F : Ang → ℝ} {coherent : Prop} {small cap : ℝ} (hs : 0 ≤ small) (hc : 0 ≤ cap)
    (bound : ∀ i ∈ B.reps, F i ≤ cap)
    (major : coherent → ∃ q : ℕ, 0 < q ∧ q ≤ short l^m ∧
      ∀ i ∈ B.reps, ¬ (D i).toNat ∣ q → F i ≤ small)
    (minor : ¬ coherent → ∀ i ∈ B.reps, F i ≤ small) :
    meanOn B.reps F ≤ small + ((2*m : ℕ) : ℝ)*cap/B.reps.card := by
  apply Except.mean_le _ hs hc
  by_cases h : coherent
  · obtain ⟨q,hq,hle,good⟩ := major h
    apply mean_except_of_conductor B hM hq hle
    · exact fun i hi hcp => good i hi ((B.prime i hi).coprime_iff_not_dvd.mp hcp)
    · exact fun i hi => bound i (Finset.mem_filter.mp hi).1
  · exact Except.uniform (minor h)

/-- One selected mixed pair, in either signed orientation. In the major branch
`q` is allowed to depend on BOTH atoms. No prime index is discarded globally. -/
theorem pair_le_of_cases {l m : ℕ} (B : PrimeBand l) (hM : 16 ≤ short l)
    {F : Ang × Ang → ℝ} {coherent : Prop} {small cap : ℝ} (hs : 0 ≤ small) (hc : 0 ≤ cap)
    (bound : ∀ p ∈ B.reps.offDiag, F p ≤ cap)
    (major : coherent → ∃ q : ℕ, 0 < q ∧ q ≤ short l^m ∧ ∀ p ∈ B.reps.offDiag,
      ¬ (D p.1).toNat ∣ q → ¬ (D p.2).toNat ∣ q → F p ≤ small)
    (minor : ¬ coherent → ∀ p ∈ B.reps.offDiag, F p ≤ small) :
    offAvg B.reps F ≤ small + ((4*m : ℕ) : ℝ)*cap/B.reps.card := by
  apply Except.off_le _ hs hc
  by_cases h : coherent
  · obtain ⟨q,hq,hle,good⟩ := major h
    refine ⟨GramExceptions.badPairsIn B.reps.offDiag q, Finset.filter_subset ..,
      GramExceptions.card_badPairsIn_le_four_mul B (GramExceptions.offDiag_subset_square B) hM hq hle,
      ?_, fun p hp => bound p (Finset.mem_filter.mp hp).1⟩
    intro p hp hn
    exact good p hp (fun hd => hn (Finset.mem_filter.mpr ⟨hp,.inl hd⟩))
      (fun hd => hn (Finset.mem_filter.mpr ⟨hp,.inr hd⟩))
  · exact Except.uniform (minor h)

/- ## Selected model comparisons in unscaled physical units -/

abbrev meanErr (N : ℕ) (R : Rows) (t : Args) (i : Ang) :=
  ‖modelSum N (R t i) - atomMean N (physical N t)‖
abbrev pairErr (N : ℕ) (R : Rows) (t u : Args) (p : Ang × Ang) :=
  ‖signedRaw N (physical N t) (physical N u) p - modelPair N R t u p‖

/-- Per-atom `ℓ¹` tests. Different errors can be used for singletons and pairs. -/
structure PhysicalL1 (N : ℕ) (I : Finset Ang) (R : Rows) (ε δ : ℝ) : Prop where
  unit : ∀ t i, i ∈ I → ∀ z ∈ modelBox N, ‖R t i z‖ ≤ 1
  singleton : ∀ t, meanOn I (meanErr N R t) ≤ ε
  pair : ∀ t u, offAvg I (pairErr N R t u) ≤ δ

/-- Producer directly into the official `GramEnd4` consumer. -/
theorem PhysicalL1.comparison {I : Finset Ang} {R : Rows} {ε δ err : ℝ}
    (h : PhysicalL1 N I R ε δ) (hN : 1 ≤ N) (hI : I.Nonempty) (he : ε ≤ err) (hd : δ ≤ err) :
    AtomComparison N I (curryRows R) err :=
  AtomComparison.of_physicalL1 hN hI (fun a c b g => h.unit (a,c,b,g))
    (fun a c b g => (h.singleton (a,c,b,g)).trans he)
    (fun a c b g a' c' b' g' => (h.pair (a,c,b,g) (a',c',b',g')).trans hd)

/-- When the analytic input bounds the *average* of the omitted physical entries,
use it as given. It need not imply a pointwise bound at every orientation. -/
theorem PhysicalL1.of_selected {I : Finset Ang} {R : Rows} {sel : Args → Prop} {ε δ : ℝ}
    (bound : ∀ t, sel t → ∀ i ∈ I, ∀ z ∈ modelBox N, ‖R t i z‖ ≤ 1)
    (zero : ∀ t, ¬ sel t → R t = 0)
    (means : ∀ t, sel t → meanOn I (meanErr N R t) ≤ ε)
    (means₀ : ∀ t, ¬ sel t → ‖atomMean N (physical N t)‖ ≤ ε)
    (pairs : ∀ t u, sel t → sel u → offAvg I (pairErr N R t u) ≤ δ)
    (pairs₀ : ∀ t u, ¬ (sel t ∧ sel u) →
      offAvg I (fun p => ‖signedRaw N (physical N t) (physical N u) p‖) ≤ δ) :
    PhysicalL1 N I R ε δ := by
  refine ⟨?_, ?_, ?_⟩
  · intro t i hi z hz
    by_cases ht : sel t
    · exact bound t ht i hi z hz
    · simp [zero t ht]
  · intro t
    by_cases ht : sel t
    · exact means t ht
    · have h : Except I (meanErr N R t) ‖atomMean N (physical N t)‖ 0 0 := by
        apply Except.uniform
        intro i _
        simp [meanErr, zero t ht, modelSum]
      simpa using (h.mean_le (norm_nonneg _) le_rfl).trans (by simpa using means₀ t ht)
  · intro t u
    by_cases h : sel t ∧ sel u
    · exact pairs t u h.1 h.2
    · have hz : pairErr N R t u = fun p => ‖signedRaw N (physical N t) (physical N u) p‖ := by
        funext p
        by_cases ht : sel t
        · simp [pairErr, modelPair, zero u (fun hu => h ⟨ht,hu⟩), modelSum]
        · simp [pairErr, modelPair, zero t ht, modelSum]
      rw [hz]
      exact pairs₀ t u h

/-- Reindex only the omitted raw bound (the entire `offAvg`), never individual
entries of a mixed tuple. -/
theorem offAvg_norm_signedRaw (N : ℕ) (I : Finset Ang) (t u : Args) :
    offAvg I (fun p => ‖signedRaw N (physical N t) (physical N u) p‖) =
      offAvg I (fun p => ‖raw N (signedAngle p) (physical N t) (physical N u)‖) :=
  offAvg_swap I (fun p => ‖raw N (signedAngle p) (physical N t) (physical N u)‖)

/-- Cost of the *physical* model normalization on an exceptional row. -/
theorem norm_modelSum_le {F : Ang → ℂ} {A : ℝ} (hN : 1 ≤ N)
    (hF : ∀ z ∈ modelBox N, ‖F z‖ ≤ A) : ‖modelSum N F‖ ≤ 25*A := by
  have hu : meanOn (modelBox N) (fun z => ‖F z‖) ≤ A := by
    rw [meanOn, ← Finset.expect_eq_sum_div_card]
    exact Finset.expect_le (modelBox_nonempty N) hF
  have h := (norm_meanOn_le (modelBox N) F).trans hu
  have hc := (boxMass_bounds hN).1
  rw [meanOn_eq_density_mul hN, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by linarith only [hc] : 0 ≤ boxMass N)] at h
  linarith only [mul_le_mul_of_nonneg_right hc (norm_nonneg (modelSum N F)), h]

/-- Use this weaker test when estimates already exploit complex cancellation between
orientations. No estimate on individual absolute errors is then necessary. -/
structure Uniform (N : ℕ) (I : Finset Ang) (R : Rows) (ε δ : ℝ) : Prop where
  unit : ∀ t i, i ∈ I → ∀ z ∈ modelBox N, ‖R t i z‖ ≤ 1
  singleton : ∀ t, ‖meanOn I (fun i => modelSum N (R t i)) - atomMean N (physical N t)‖ ≤ ε
  pair : ∀ t u, ‖offAvg I (signedRaw N (physical N t) (physical N u)) -
    offAvg I (modelPair N R t u)‖ ≤ δ

theorem PhysicalL1.uniform {I : Finset Ang} {R : Rows} {ε δ : ℝ}
    (h : PhysicalL1 N I R ε δ) (hI : I.Nonempty) : Uniform N I R ε δ := by
  refine ⟨h.unit, ?_, fun t u => (norm_offAvg_sub_le ..).trans (h.pair t u)⟩
  intro t
  have hsub (f : Ang → ℂ) (a : ℂ) : meanOn I (fun i => f i - a) = meanOn I f - a := by
    simp only [meanOn, ← Finset.expect_eq_sum_div_card, Finset.expect_sub_distrib, Finset.expect_const hI]
  rw [← hsub]
  exact (norm_meanOn_le ..).trans (h.singleton t)

/-- One weighted selected model for *both* comparisons, constructed from the
actual Cheap witnesses. This conclusion is in physical units, before Jensen and
before multiplying by `N²/#Z`. No `l2sq`, `J>1` or `N>0` is needed here. -/
theorem Uniform.weighted {I : Finset Ang} {R : Rows} {ε δ K : ℝ}
    (u : Uniform N I R ε δ) (sg : supp (pos N) g) (sh : supp (pos N) h)
    (cg : Cheap N g K) (ch : Cheap N h K) : ∃ G : Ang → Ang → ℂ,
      (∀ i ∈ I, ∀ z ∈ modelBox N, ‖G i z‖ ≤ K^2) ∧
      ‖meanOn I (fun i => modelSum N (G i)) - ((mean N g * mean N h : ℝ) : ℂ)‖ ≤ K^2 * ε ∧
      ‖offAvg I (fun p => (form N (signedAngle p.swap) g g h h : ℂ)) -
        offAvg I (fun p => modelSum N (fun z => G p.1 z * conj (G p.2 z)))‖ ≤ K^4 * δ := by
  obtain ⟨m,P,cP,rP⟩ := cheap_iff.mp cg
  obtain ⟨n,Q,cQ,rQ⟩ := cheap_iff.mp ch
  obtain ⟨h₂,h₄⟩ := costs_le P Q cP cQ
  refine ⟨assembled R P Q, ?_, ?_, ?_⟩
  · intro i hi z hz
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun t _ => ?_).trans h₂)
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (u.unit (params P Q t) i hi z hz)
  · rw [tensor_cost] at h₂
    exact (mean_compare I R P Q sg sh rP rQ u.singleton).trans
      (mul_le_mul_of_nonneg_right h₂ ((norm_nonneg _).trans (u.singleton (0,0,0,0))))
  · rw [mixed_cost] at h₄
    exact (mixed_compare I R P Q P Q sg sh sg sh rP rQ rP rQ u.pair).trans
      (mul_le_mul_of_nonneg_right h₄ ((norm_nonneg _).trans (u.pair (0,0,0,0) (0,0,0,0))))

theorem Uniform.comparison {I : Finset Ang} {R : Rows} {ε δ err : ℝ}
    (h : Uniform N I R ε δ) (hN : 1 ≤ N) (he : ε ≤ err) (hd : δ ≤ err) :
    AtomComparison N I (curryRows R) err := by
  have hc := boxMass_bounds hN
  have hc' : ‖(boxMass N : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [hc.1] : 0 ≤ boxMass N)]
    exact hc.2
  refine ⟨fun a c b g => h.unit (a,c,b,g), ?_, ?_⟩
  · intro a c b g
    rw [jointMean_eq_rows]
    simp_rw [meanOn_eq_density_mul hN]
    have factor (f : Ang → ℂ) : meanOn I (fun i => (boxMass N : ℂ)*f i) =
        (boxMass N : ℂ)*meanOn I f := by simp only [meanOn, ← Finset.mul_sum, mul_div_assoc]
    rw [factor, ← mul_sub, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hc').trans ((h.singleton (a,c,b,g)).trans he)
  · intro a c b g a' c' b' g'
    unfold modelEntry
    simp_rw [meanOn_eq_density_mul hN]
    rw [GramTransfer8.offAvg_const_mul, ← mul_sub, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hc').trans ((h.pair (a,c,b,g) (a',c',b',g')).trans hd)

/-- Concrete branch inputs: on omission the *model* is zero, not the physical chirp.
On selected tuples the coherent/incoherent proofs supply the estimates; the exceptional
sets (and hence the arithmetic periods used to choose them) may depend on the tuple. -/
structure Pieces (N : ℕ) (I : Finset Ang) (R : Rows) (sel : Args → Prop)
    (sμ sπ cμ cπ : ℝ) (bμ bπ : ℕ) : Prop where
  unit : ∀ t, sel t → ∀ i ∈ I, ∀ z ∈ modelBox N, ‖R t i z‖ ≤ 1
  zero : ∀ t, ¬ sel t → R t = 0
  mean_sel : ∀ t, sel t → Except I (meanErr N R t) sμ cμ bμ
  mean_omit : ∀ t, ¬ sel t → ‖atomMean N (physical N t)‖ ≤ sμ
  pair_sel : ∀ t u, sel t → sel u → Except I.offDiag (pairErr N R t u) sπ cπ (bπ*I.card)
  pair_omit : ∀ t u, ¬ (sel t ∧ sel u) →
    Except I.offDiag (fun p => ‖signedRaw N (physical N t) (physical N u) p‖) sπ cπ (bπ*I.card)

theorem Pieces.physicalL1 {I : Finset Ang} {R : Rows} {sel : Args → Prop}
    {sμ sπ cμ cπ : ℝ} {bμ bπ : ℕ} (h : Pieces N I R sel sμ sπ cμ cπ bμ bπ)
    (hμ : 0 ≤ sμ) (hπ : 0 ≤ sπ) (hcμ : 0 ≤ cμ) (hcπ : 0 ≤ cπ) :
    PhysicalL1 N I R (sμ + bμ*cμ/I.card) (sπ + bπ*cπ/I.card) := by
  exact PhysicalL1.of_selected h.unit h.zero
    (fun t ht => (h.mean_sel t ht).mean_le hμ hcμ)
    (fun t ht => (h.mean_omit t ht).trans (le_add_of_nonneg_right (by positivity)))
    (fun t u ht hu => (h.pair_sel t u ht hu).off_le hπ hcπ)
    (fun t u hh => (h.pair_omit t u hh).off_le hπ hcπ)

/- ## Pay the analytic rate at the actual prime-band scales. -/

def rate (l : ℕ) (I : Finset Ang) : ℝ := 1/(short l : ℝ) + 1/(I.card : ℝ)

theorem rate_nonneg (l : ℕ) (I : Finset Ang) : 0 ≤ rate l I := by unfold rate; positivity

/-- Here `B.enough K` is the actual header's `M ≤ K*J`. In particular we do not
round `M/K` down to an integer or assume a positive lower bound for signed `form`. -/
theorem pay_rate {l K : ℕ} {B : PrimeBand l} {C : ℝ} (he : B.enough K)
    (hK : 1 ≤ K) (hl : 0 < l) (hC : 0 ≤ C) (hroom : 2*C*K ≤ (l : ℝ)) :
    C * rate l B.reps ≤ 1/(l : ℝ) := by
  have hJ := enough_one_div_card he hl
  have hk : 1 ≤ (K : ℝ) := by exact_mod_cast hK
  have hn : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hl.ne'
  simp only [rate, short, Nat.cast_pow]
  calc _ ≤ C * (1/(l:ℝ)^2 + K/(l:ℝ)^2) := by gcongr
    _ = (C * (1 + K))/(l:ℝ)^2 := by ring
    _ ≤ (l:ℝ)/(l:ℝ)^2 := div_le_div_of_nonneg_right
      (le_trans (by nlinarith only [mul_nonneg hC (sub_nonneg.mpr hk)] :
        C*(1+(K:ℝ)) ≤ 2*C*K) hroom) (sq_nonneg _)
    _ = _ := by field_simp

/-- Consume an ensemble-specific (but atom-partner-independent) scalar model at
`C*(1/M + 1/J)`. Explicit witnesses: `c=1/25`, `E=max S (max (e+1) 14)` for
any `2*C ≤ 2^e`. `1≤N` and `I.Nonempty` are derived here for the producer. -/
theorem gramLaw_of_comparison_rate {S : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (produce : ∀ (l K : ℕ) (B : PrimeBand l), Budget l K → B.enough K → K^S ≤ l →
      1 ≤ bigN l → B.reps.Nonempty → ∃ R : Rows,
        AtomComparison (bigN l) B.reps (curryRows R) (C*rate l B.reps)) : GramLaw := by
  obtain ⟨e,he⟩ := pow_unbounded_of_one_lt (2*C) (by norm_num : (1:ℝ) < 2)
  let E := max S (max (e+1) 14)
  refine ⟨E, 1/25, by norm_num, ?_⟩
  intro l K B hb hen hl g h sg sh lg lh cg ch
  have hk := hb.1
  have hk₀ : 0 < K := by omega
  have room {k : ℕ} (h : k ≤ E) := (Nat.pow_le_pow_right hk₀ h).trans hl
  have hS := room (le_max_left ..)
  have h14 : K^14 ≤ l := room ((le_max_right ..).trans (le_max_right ..))
  have hKl : K ≤ l := by simpa only [pow_one] using (Nat.pow_le_pow_right hk₀ (show 1 ≤ 14 by decide)).trans h14
  have hl₀ := hk₀.trans_le hKl
  have hCe : (2:ℝ)*C ≤ (K:ℝ)^e := he.le.trans
    (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hk) e)
  have hCe' : K^(e+1) ≤ l := room ((le_max_left ..).trans (le_max_right ..))
  have hCroom : 2*C*K ≤ (l:ℝ) := calc
    _ ≤ (K:ℝ)^e * K := mul_le_mul_of_nonneg_right hCe (Nat.cast_nonneg _)
    _ = (K:ℝ)^(e+1) := (pow_succ ..).symm
    _ ≤ _ := by exact_mod_cast hCe'
  have hI := enough_card hen hk hKl
  obtain ⟨R,cmp⟩ := produce l K B hb hen hS (pow_pos hl₀ _)
    (Finset.card_pos.mp (by omega))
  exact gram_bound_of_atomComparison (A := 0) cmp hk hen h14
    (mul_nonneg hC (rate_nonneg ..)) (by simpa using pay_rate hen (by omega) hl₀ hC hCroom)
    sg sh lg lh cg ch

/-- The requested uniform-pair/mean consumer. The real GramLaw is for *arbitrary*
Cheap `g,h` with the shared header's support/energy assumptions. The inputs have no
`g`, `h`, coefficient multiplicity, PSD assumption, or assumed weighted comparison. -/
theorem gramLaw_of_uniform {S : ℕ} {Cμ Cπ : ℝ}
    (produce : ∀ (l K : ℕ) (B : PrimeBand l), Budget l K → B.enough K → K^S ≤ l →
      ∃ R : Rows, Uniform (bigN l) B.reps R (Cμ*rate l B.reps) (Cπ*rate l B.reps)) : GramLaw := by
  let C := max 0 (max Cμ Cπ)
  have hC : max Cμ Cπ ≤ C := le_max_right ..
  apply gramLaw_of_comparison_rate (S := S) (C := C) (le_max_left ..)
  intro l K B hb hen hl hN _
  obtain ⟨R,cmp⟩ := produce l K B hb hen hl
  exact ⟨R,cmp.comparison hN (mul_le_mul_of_nonneg_right ((le_max_left ..).trans hC) (rate_nonneg ..))
    (mul_le_mul_of_nonneg_right ((le_max_right ..).trans hC) (rate_nonneg ..))⟩

/-- `ℓ¹`-input version at the two natural scales, in particular for the output of
`PhysicalL1.of_selected`. Both constants are independent of the chirp dictionaries. -/
theorem gramLaw_of_physicalL1 {S : ℕ} {Cμ Cπ : ℝ}
    (produce : ∀ (l K : ℕ) (B : PrimeBand l), Budget l K → B.enough K → K^S ≤ l →
      ∃ R : Rows, PhysicalL1 (bigN l) B.reps R (Cμ*rate l B.reps) (Cπ*rate l B.reps)) : GramLaw := by
  let C := max 0 (max Cμ Cπ)
  have hC : max Cμ Cπ ≤ C := le_max_right ..
  apply gramLaw_of_comparison_rate (S := S) (C := C) (le_max_left ..)
  intro l K B hb hen hl hN hI
  obtain ⟨R,cmp⟩ := produce l K B hb hen hl
  exact ⟨R,cmp.comparison hN hI (mul_le_mul_of_nonneg_right ((le_max_left ..).trans hC) (rate_nonneg ..))
    (mul_le_mul_of_nonneg_right ((le_max_right ..).trans hC) (rate_nonneg ..))⟩

/-- Absorb separate constants on the two reciprocal scales. -/
theorem split_rate_le {a b C : ℝ} (l : ℕ) (I : Finset Ang) (ha : a ≤ C) (hb : b ≤ C) :
    a/(short l : ℝ) + b/(I.card : ℝ) ≤ C*rate l I := by
  calc _ ≤ C/(short l : ℝ) + C/(I.card : ℝ) := by gcongr
    _ = _ := by unfold rate; ring

/-- End-to-end version *before* exceptional averaging and before omitted atoms are
inserted as zero rows. On good rows: mean error `aμ/M`, pair error `aπ/M`; on the
`bμ` exceptional rows or `bπ*J` exceptional ordered pairs: caps `cμ`, `cπ`. -/
theorem gramLaw_of_pieces {S bμ bπ : ℕ} {aμ aπ cμ cπ : ℝ}
    (haμ : 0 ≤ aμ) (haπ : 0 ≤ aπ) (hcμ : 0 ≤ cμ) (hcπ : 0 ≤ cπ)
    (produce : ∀ (l K : ℕ) (B : PrimeBand l), Budget l K → B.enough K → K^S ≤ l →
      ∃ (R : Rows) (sel : Args → Prop), Pieces (bigN l) B.reps R sel
        (aμ/(short l : ℝ)) (aπ/(short l : ℝ)) cμ cπ bμ bπ) : GramLaw := by
  let Cμ := max aμ (bμ*cμ)
  let Cπ := max aπ (bπ*cπ)
  let C := max Cμ Cπ
  have hμ : Cμ ≤ C := le_max_left ..
  have hπ : Cπ ≤ C := le_max_right ..
  apply gramLaw_of_comparison_rate (S := S) (C := C) ((haμ.trans (le_max_left ..)).trans hμ)
  intro l K B hb he hS hN hI
  obtain ⟨R,sel,h⟩ := produce l K B hb he hS
  have hL := h.physicalL1 (div_nonneg haμ (Nat.cast_nonneg _)) (div_nonneg haπ (Nat.cast_nonneg _)) hcμ hcπ
  exact ⟨R, hL.comparison hN hI (split_rate_le l B.reps ((le_max_left ..).trans hμ) ((le_max_right ..).trans hμ))
    (split_rate_le l B.reps ((le_max_left ..).trans hπ) ((le_max_right ..).trans hπ))⟩

end
end E773.GramAssem31
