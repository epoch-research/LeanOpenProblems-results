import Submission.R970.MesoGeomPhysical14

/-!
# Full physical columns from a paid, terminal-independent integer decoder

The adapter deals in the *output* of the full digital inverse, never in draws.
A family of tests may be chosen after the height and the box. Its conductor,
residue, signed frequency and endpoint may all depend on the mode. The usable
integral templates for a given mode are fixed before the terminal is given.
-/
namespace Erdos970.MesoGeom14.Dense
open Finset Filter Real GeomBudget14 RadialFreeze4 Grid4
open scoped Classical
noncomputable section

universe u

/-- The data actually used to evaluate a family of complete `PrimeBox` means.
Use e.g. the subtype of the valid core/frequency/endpoint triples for `ι`. -/
structure Columns {s : ℕ} (D : PrimeBox (Fin s)) (S : Finset ℕ) (ι : Type u) where
  prime : ∀ P ∈ S, P.Prime
  v : ι → ℕ
  nz : ∀ i, NeZero (v i)
  rv : (i : ι) → ZMod (v i)
  k : ι → ℤ
  t : ι → ℝ
  hv : ∀ i (p : ↥S), (v i).Coprime p.val
  hg : ∀ i (p : ↥S) x r, (v i * p.val).Coprime (D.radius x r)

namespace Columns
variable {s : ℕ} {D : PrimeBox (Fin s)} {S : Finset ℕ} {ι : Type u} (F : Columns D S ι)
  (label : (q : ℕ) → ZMod q)

/-- Definitionally the original, unswitched, full `D.physicalMean`. -/
abbrev phys (i : ι) (p : ↥S) : ℂ :=
  letI := F.nz i
  physicalColumn D S F.prime (F.hv i) (F.hg i) (F.rv i) label (F.k i) (F.t i) p

/-- The corresponding full `D.digitalMean`, not a sampled grid mean. -/
abbrev dig (i : ι) (p : ↥S) : ℂ := D.digitalMean (P := p.val) (F.rv i) label (F.k i)

/-- The clause supplied by p4's integer inverse. The orientation, canonical
first digit, integer predictions and both coordinates are fixed here. -/
abbrev denseAt (δ : ℝ) (T : Finset (ℕ → ℤ)) (i : ι) (p : ↥S) : Prop :=
  ∃ θ ∈ T, (δ ^ 3 / 1000) * D.R.card ≤
    ((Det14.Matches D.R (pre (F.rv i) label) θ ((p.val : ℤ), pre (F.rv i) label p.val)).card : ℝ)

/-- One genuine off-exception set; the relative estimate is available whenever
one supplies the terminal population inequality (e.g. on the closed interval).
The same set works for *all* tests and the conclusion is strict at the bias cutoff. -/
abbrev SmallOff (Sphase : ℕ → ℤ) (q : Option ℚ) (H Z δ ε : ℝ) : Prop :=
  ∃ E : Finset ℕ, E ⊆ Off.offSet S Sphase q ∧ (E.card : ℝ) ≤ Z * H ^ (-1/12500 : ℝ) ∧
    (Z / (4 * log Z) ≤ (S.card : ℝ) → (E.card : ℝ) ≤ ε * S.card) ∧
    ∀ p : ↥S, p.val ∈ Off.offSet S Sphase q → p.val ∉ E → ∀ i, ‖F.phys label i p‖ < δ

end Columns

private structure Pay (K J ε H : ℝ) : Prop where
  b : Budget H (max (3*K+1) J) (exp ((4/10:ℝ) * (log H) ^ (1/50:ℝ)))
  hL : 1000 ≤ log H
  hH : 1 < H
  relative : ∀ Z N : ℝ, 1 < Z → Z ≤ H → Z / (4*log Z) ≤ N → Z * H^(-1/12500:ℝ) ≤ ε*N

private theorem eventual_pay (K J : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ H : ℕ in atTop, Pay K J ε H := by
  filter_upwards [eventually_budget_nat (max (3*K+1) J) (show (0:ℝ) < 4/10 by norm_num),
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1000,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop 1,
    tendsto_natCast_atTop_atTop.eventually (Off.eventually_relative hε)] with H b hL hH hrel
  exact ⟨b,hL,hH,hrel⟩

private theorem density_lower {L K J : ℝ} (hL : 1000 ≤ L) :
    L^(-(max (3*K+1) J)) ≤ (1/L^K)^3/1000 := by
  have h : 0 < L := by linarith
  have hone : 1 ≤ L := by linarith
  have h3 : L ^ (3*K+1) = (L^K)^3 * L := by
    rw [rpow_add h, rpow_one, mul_comm 3 K, rpow_mul h.le]
    norm_num
  rw [rpow_neg h.le, div_pow, one_pow, div_div, ← one_div]
  exact one_div_le_one_div_of_le (by positivity : 0 < (L^K)^3 * 1000)
    ((mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ (L^K)^3)).trans
      (h3 ▸ rpow_le_rpow_of_exponent_le hone (le_max_left (3*K+1) J)))

private theorem finish {s m : ℕ} {ι : Type u} [Fintype ι] {D : PrimeBox (Fin s)} {S : Finset ℕ}
    (F : Columns D S ι) (label : (q : ℕ) → ZMod q) (phase : ℕ → ℤ) (rm : ℤ)
    (globalD : Finset ℚ) (q : Option ℚ) {H K J Y Z ε : ℝ} (hp : Pay K J ε H) (hK : 0 ≤ K)
    (hY : (log H) ^ (3/100:ℝ) ≤ Y) (hR : exp (4/10 * Y) ≤ (D.R.card : ℝ))
    (hz : H ^ (37/100:ℝ) ≤ Z) (hz' : Z ≤ H ^ (43/100:ℝ))
    (hterm : ∀ p ∈ S, Z ≤ (p:ℝ) ∧ (p:ℝ) ≤ 2*Z) (hm : 0 < m) (hmv : ∀ i, m ∣ F.v i)
    (hcon : ∀ i, ((F.rv i).val : ℤ) ≡ rm [ZMOD (m:ℤ)]) (hJ : ∀ i, (F.v i:ℝ)*Z/H ≤ (log H)^J)
    (hphase : ∀ p ∈ S ∪ D.R, (phase p : ZMod p) = label p)
    (hsel : ∀ B ∈ globalD, Dirty14.Economical H m rm B → q = some B)
    (hD : Pair14.dictionary (H^3) D.R phase (beta ((1/(log H)^K)^3/1000)) ⊆ globalD)
    (images : ∀ i, ∃ T : Finset (ℕ → ℤ), (Fintype.card ι : ℝ)*T.card ≤ H^(3/250000:ℝ) ∧
      ∀ p : ↥S, 1/(log H)^K ≤ ‖F.phys label i p‖ → F.denseAt label (1/(log H)^K) T i p) :
    F.SmallOff label phase q H Z (1/(log H)^K) ε := by
  let L := log H
  let δ := 1/L^K
  let rho := δ^3/1000
  let A := F.phys label
  let U := Off.exceptions univ S phase H m rm (fun _ ↦ D.R) (fun _ ↦ rho) (fun _ ↦ δ) A
  let E := Off.offSet S phase q ∩ U
  have hZlo : H^(9/25:ℝ) ≤ Z := (rpow_le_rpow_of_exponent_le hp.hH.le (by norm_num : (9/25:ℝ) ≤ 37/100)).trans hz
  have hZhi : Z ≤ H^(9/20:ℝ) := hz'.trans (rpow_le_rpow_of_exponent_le hp.hH.le (by norm_num))
  have hR' := (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    ((rpow_le_rpow_of_exponent_le hp.b.hL (by norm_num : (1/50:ℝ) ≤ 3/100)).trans hY)
    (by norm_num : (0:ℝ) ≤ 4/10))).trans hR
  have hδ₁ : δ ≤ 1 := (one_div_le_one_div_of_le zero_lt_one (one_le_rpow hp.b.hL hK)).trans_eq (div_one 1)
  have hrhi : rho ≤ 1 := by
    have h := pow_le_one₀ (show 0 ≤ δ by dsimp only [δ]; exact one_div_nonneg.mpr (rpow_nonneg (zero_le_one.trans hp.b.hL) K)) hδ₁ (n := 3)
    dsimp only [rho]; linarith
  have hU : (U.card : ℝ) ≤ Z * H^(-1/12500:ℝ) := by
    apply Off.exceptions_le _ _ _ _ _ _ _ _ _ _ hp.b hZlo
    intro i _
    rw [card_univ]
    let := F.nz i
    let I := Off.biased S (A i) δ
    have hi : I ⊆ S := filter_subset ..
    rcases S.eq_empty_or_nonempty with hs | hs
    · have hI : I = ∅ := subset_empty.mp (hs ▸ hi)
      change (Fintype.card ι : ℝ) * (noSource H rho I D.R phase m rm).card ≤ _
      simp only [hI, noSource, filter_empty, card_empty, Nat.cast_zero, mul_zero]
      exact mul_nonneg ((rpow_nonneg (zero_le_one.trans hp.hH.le) _).trans hz) (rpow_nonneg (zero_le_one.trans hp.hH.le) _)
    obtain ⟨T,ht,hP⟩ := images i
    apply paid_no_source_le T I D.R phase (F.rv i) label (fun p h ↦ F.prime p (hi h)) D.row_prime
      (fun p h ↦ (hterm _ (hi h)).2) hm (hmv i) (hcon i) _
      (fun p h ↦ hphase _ (union_subset_union hi (Finset.Subset.refl D.R) h)) _ hp.b (Fintype.card ι)
      hZlo hZhi (density_lower hp.hL) hrhi hR' (fun p h ↦ (hterm _ (hi h)).1) (hJ i)
      (rpow_le_rpow_of_exponent_le hp.b.hL (le_max_right _ _)) ht
    · intro p h
      rcases mem_union.mp h with h | h
      · exact F.hv i ⟨p,hi h⟩
      · exact (row_coprime_of_radius D (F.hg i ⟨hs.choose, hs.choose_spec⟩) ⟨p,h⟩).1
    · intro p h
      exact hP ⟨p,hi h⟩ ((Off.mem_biased (hi h)).mp h)
  have hE := (Nat.cast_le.mpr (card_le_card (inter_subset_right (s₁ := Off.offSet S phase q) (s₂ := U))) : (E.card : ℝ) ≤ _).trans hU
  refine ⟨E,inter_subset_left,hE,?_,?_⟩
  · exact fun hn ↦ hE.trans (hp.relative Z _ ((one_lt_rpow hp.hH (by norm_num)).trans_le hz)
      (hz'.trans ((rpow_le_rpow_of_exponent_le hp.hH.le (by norm_num : (43/100:ℝ) ≤ 1)).trans_eq (rpow_one H))) hn)
  · intro p ho hnot i
    exact Off.small_off univ S phase H m rm (fun _ ↦ D.R) (fun _ ↦ rho) (fun _ ↦ δ) A globalD q
      (fun _ _ ↦ hD) hsel p.property ho (fun hu ↦ hnot (mem_inter.mpr ⟨ho,hu⟩)) i (mem_univ i)


/-- Outside one exceptional set, for the selected physical source on the fixed
prefix. The conductor of `Economical` is `m`, not the tested conductor `F.v i`.
The selector is flexible: `Dirty14.source?` on a surviving prefix, or the
none/some alternative from a clean family. This is a conclusion, not an input. -/
abbrev Columns.OnPrefix {s : ℕ} {D : PrimeBox (Fin s)} {S : Finset ℕ} {ι : Type u}
    (F : Columns D S ι) (label : (p : ℕ) → ZMod p) (H Z δ J ε : ℝ) : Prop :=
  ∀ {m : ℕ} (phase : ℕ → ℤ) (rm : ℤ) (globalD : Finset ℚ) (q : Option ℚ),
    0 < m → (∀ i, m ∣ F.v i) → (∀ i, ((F.rv i).val : ℤ) ≡ rm [ZMOD (m:ℤ)]) →
    (∀ i, (F.v i:ℝ) * Z / H ≤ (log H)^J) → (∀ p ∈ S ∪ D.R, (phase p : ZMod p) = label p) →
    (∀ B ∈ globalD, Dirty14.Economical H m rm B → q = some B) →
    Pair14.dictionary (H^3) D.R phase (beta (δ^3/1000)) ⊆ globalD → F.SmallOff label phase q H Z δ ε

/-- Use the genuine canonical selector on a surviving prefix. No existence or
uniqueness hypothesis about sources is required in this specialization. -/
theorem Columns.OnPrefix.clean {s m : ℕ} {D : PrimeBox (Fin s)} {S : Finset ℕ} {ι : Type u}
    {F : Columns D S ι} {label : (p : ℕ) → ZMod p} {H Z δ J ε : ℝ} (run : F.OnPrefix label H Z δ J ε)
    (M : Finset ℕ) (phase row : ℕ → ℤ) (G : Finset ℚ) (hm : 0 < m) (hmM : m ∈ M)
    (hc : m ∉ Dirty14.dirtyPrefixes H M G row) (hv : ∀ i, m ∣ F.v i)
    (hcon : ∀ i, ((F.rv i).val : ℤ) ≡ row m [ZMOD (m:ℤ)])
    (hJ : ∀ i, (F.v i:ℝ)*Z/H ≤ (log H)^J) (hphase : ∀ p ∈ S ∪ D.R, (phase p : ZMod p) = label p)
    (hD : Pair14.dictionary (H^3) D.R phase (beta (δ^3/1000)) ⊆ G) :
    F.SmallOff label phase (Dirty14.source? H G row m) H Z δ ε :=
  run phase (row m) G _ hm hv hcon hJ hphase
    (fun _ hB hec ↦ (Dirty14.source?_eq_some_iff hmM hc).mpr ⟨hB,hec⟩) hD

/-- p4's joint output at one height and one box. The terminal index is *inside*
the image quantifier; there is no product of row-alphabet sizes and no `#S` cost. -/
abbrev Columns.Paid {s : ℕ} {D : PrimeBox (Fin s)} {S : Finset ℕ} {ι : Type u} [Fintype ι]
    (F : Columns D S ι) (label : (p : ℕ) → ZMod p) (H δ : ℝ) : Prop :=
  ∀ i, ∃ T : Finset (ℕ → ℤ), (Fintype.card ι : ℝ) * T.card ≤ H ^ (3/250000:ℝ) ∧
    ∀ p : ↥S, δ ≤ ‖F.phys label i p‖ → F.denseAt label δ T i p

/-- Exact direct entry for an upstream decoder that already returns *paid*
integer images on the full physical bias. No description, radial or mixing
obligation is charged a second time. In particular no lower bound on the mode
count, positive-frequency choice, or a nonempty terminal cell is necessary. -/
theorem eventually_of_paid (K J : ℝ) (hK : 0 ≤ K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ H : ℕ in atTop, let L := log H; let δ := 1/L^K
      ∀ {s : ℕ} {ι : Type u} [Fintype ι] {D : PrimeBox (Fin s)} {S : Finset ℕ}
        (F : Columns D S ι) (label : (p : ℕ) → ZMod p) {Y Z : ℝ},
        L^(3/100:ℝ) ≤ Y → exp (4/10 * Y) ≤ (D.R.card : ℝ) →
        (H:ℝ)^(37/100:ℝ) ≤ Z → Z ≤ (H:ℝ)^(43/100:ℝ) →
        (∀ p ∈ S, Z ≤ (p:ℝ) ∧ (p:ℝ) ≤ 2*Z) → F.Paid label H δ → F.OnPrefix label H Z δ J ε := by
  filter_upwards [eventual_pay K J hε] with H hp
  intro L δ s ι inst D S F label Y Z hY hR hZ hZ' hterm images m phase rm globalD q hm hmv hcon hJ hphase hsel hD
  exact finish F label phase rm globalD q hp hK hY hR hZ hZ' hterm hm hmv hcon hJ hphase hsel hD images

/-- Pay the mode factor left over after p4 pays the entire template image at
`H^(1/100000)`. This is uniform in the actual integer mode and image sizes. -/
theorem eventually_joint (Dmode : ℝ) : ∀ᶠ H : ℕ in atTop, let L := log H
    ∀ M T : ℕ, (M:ℝ) ≤ 4*L^Dmode → (T:ℝ) ≤ (H:ℝ)^(1/100000:ℝ) →
      (M:ℝ)*T ≤ (H:ℝ)^(3/250000:ℝ) := by
  filter_upwards [eventually_budget_nat (Dmode+1) (show (0:ℝ) < 1 by norm_num),
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 4] with H b h4
  intro L M T hm ht
  change 4 ≤ L at h4
  rw [mul_comm]
  apply b.product_of_power ht (Nat.cast_nonneg _) (hm.trans ?_)
  rw [rpow_add (zero_lt_one.trans_le b.hL), rpow_one]
  exact (mul_le_mul_of_nonneg_right h4 (rpow_nonneg (zero_le_one.trans b.hL) Dmode)).trans_eq (mul_comm ..)

end
end Erdos970.MesoGeom14.Dense
