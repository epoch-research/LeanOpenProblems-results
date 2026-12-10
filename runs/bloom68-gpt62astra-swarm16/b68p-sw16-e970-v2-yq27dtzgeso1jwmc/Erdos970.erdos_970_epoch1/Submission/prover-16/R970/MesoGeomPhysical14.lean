import Submission.R970.MesoGeomOff14
import Submission.R970.MesoGeomSample14

/-! End-to-end finite application on *actual* `PrimeBox.physicalMean` columns.
Sampling (large physical signal ⇒ a suitable draw) is upstream. No geometric
matches, source, conditional off bounds, or exception-size premise is assumed. -/
namespace Erdos970.MesoGeom14
open Finset RadialFreeze4 Grid4 GeomBudget14
open scoped Classical
noncomputable section

/-- The endpoint of p4's complete box indexed by the positive terminal subtype,
so the client does not require the impossible typeclass `[∀ P : ℕ, NeZero P]`. -/
def physicalColumn {s v : ℕ} [NeZero v] (D : PrimeBox (Fin s)) (S : Finset ℕ)
    (hp : ∀ P ∈ S, P.Prime) (hv : ∀ p : ↥S, v.Coprime p.val)
    (hg : ∀ (p : ↥S) x r, (v * p.val).Coprime (D.radius x r))
    (rv : ZMod v) (label : (q : ℕ) → ZMod q) (k : ℤ) (t : ℝ) (p : ↥S) : ℂ :=
  letI : NeZero p.val := ⟨(hp _ p.property).ne_zero⟩
  D.physicalMean (hv p) (hg p) rv label k t

/-- In a fixed box on a clean prefix, modes may have different tested
conductors, prefix residues, signed frequencies and endpoints. For each mode
and *each biased P* the good sampled word is chosen afresh. Still, one small
exception set works for all off P and all modes. Take as `ι` the subtype of
the valid modes, not an ambient type containing invalid (e.g. zero) tests. -/
theorem physical_small_off_with {ι : Type*} [Fintype ι] {s n m : ℕ} [NeZero n]
    (D : PrimeBox (Fin s)) (S : Finset ℕ) (hs : S.Nonempty) (hp : ∀ P ∈ S, P.Prime)
    (phase : ℕ → ℤ) (rm : ℤ) (label : (q : ℕ) → ZMod q) (globalD : Finset ℚ) (q : Option ℚ)
    {H C N Z δ u : ℝ} (v : ι → ℕ) [∀ i, NeZero (v i)] (rv : (i : ι) → ZMod (v i))
    (k : ι → ℤ) (t J : ι → ℝ) (hv : ∀ i (p : ↥S), (v i).Coprime p.val)
    (hg : ∀ i (p : ↥S) x r, (v i * p.val).Coprime (D.radius x r))
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (b : Budget H C N)
    (pay : DescriptionBudget.{0,0} s n (Sample.capacity δ) (Fintype.card ι) (Real.exp u) (Real.exp u)
      (H ^ (3/250000 : ℝ))) (hS : ∀ a, ∀ p ∈ D.S a, (p : ℝ) ≤ Real.exp u)
    (hk : ∀ i (r : D.R), (k i : ZMod r.val) ≠ 0)
    (hZlo : H ^ (9/25 : ℝ) ≤ Z) (hZhi : Z ≤ H ^ (9/20 : ℝ))
    (hrlo : (Real.log H) ^ (-C) ≤ δ ^ 3 / 1000) (hR : N ≤ (D.R.card : ℝ))
    (hbox : ∀ P ∈ S, Z ≤ (P : ℝ) ∧ (P : ℝ) ≤ 2 * Z)
    (hm : 0 < m) (hmv : ∀ i, m ∣ v i) (hcon : ∀ i, ((rv i).val : ℤ) ≡ rm [ZMOD (m : ℤ)])
    (hJ : ∀ i, (v i : ℝ) * Z / H ≤ J i) (hJhi : ∀ i, J i ≤ (Real.log H)^C)
    (hphase : ∀ q ∈ S ∪ D.R, (phase q : ZMod q) = label q)
    (hsel : ∀ B ∈ globalD, Dirty14.Economical H m rm B → q = some B)
    (hD : Pair14.dictionary (H ^ 3) D.R phase (beta (δ ^ 3 / 1000)) ⊆ globalD)
    (hdraw : ∀ i (p : ↥S), δ ≤ ‖physicalColumn D S hp (hv i) (hg i) (rv i) label (k i) (t i) p‖ →
      ∃ x : Sample.Draw D n, Sample.GoodDraw D (rv i) label p.val δ (k i) x) :
    ∃ E : Finset ℕ, (E.card : ℝ) ≤ Z * H ^ (-1/12500 : ℝ) ∧
      ∀ p : ↥S, p.val ∈ Off.offSet S phase q → p.val ∉ E → ∀ i,
        ‖physicalColumn D S hp (hv i) (hg i) (rv i) label (k i) (t i) p‖ < δ := by
  let A (i : ι) := physicalColumn D S hp (hv i) (hg i) (rv i) label (k i) (t i)
  let R (_ : ι) := D.R
  let rho (_ : ι) := δ ^ 3 / 1000
  let d (_ : ι) := δ
  let E := Off.exceptions univ S phase H m rm R rho d A
  refine ⟨E, Off.exceptions_le univ S phase H m rm R rho d A b hZlo ?_, ?_⟩
  · intro i _
    let I := Off.biased S (A i) δ
    have hi : I ⊆ S := filter_subset ..
    let p₀ : ↥S := ⟨hs.choose,hs.choose_spec⟩
    rw [card_univ]
    refine Sample.paid_of_draws D I phase (rv i) label rm (k i) hδ hδ₁ b pay hS (hk i)
      hZlo hZhi hrlo hR (fun p h ↦ hp p (hi h)) (fun p h ↦ hbox p (hi h)) hm (hmv i) (hcon i)
      (hJ i) (hJhi i) ?_ ?_ (fun q h ↦ hphase q (Finset.union_subset_union hi (Finset.Subset.refl D.R) h)) ?_
    · intro q hq
      rcases mem_union.mp hq with hp' | hr
      · exact hv i ⟨q,hi hp'⟩
      · exact (row_coprime_of_radius D (hg i p₀) ⟨q,hr⟩).1
    · intro P hP r hr
      exact (row_coprime_of_radius D (hg i ⟨P,hi hP⟩) ⟨r,hr⟩).2
    · intro P hP
      exact hdraw i ⟨P,hi hP⟩ ((Off.mem_biased (hi hP)).mp hP)
  · intro p hoff he i
    exact Off.small_off univ S phase H m rm R rho d A globalD q (fun _ _ ↦ hD) hsel
      p.property hoff he i (mem_univ _)

/-- Specialization to the canonical `Dirty14` selector on a surviving prefix. -/
theorem physical_small_off {ι : Type*} [Fintype ι] {s n m : ℕ} [NeZero n]
    (D : PrimeBox (Fin s)) (S M : Finset ℕ) (hs : S.Nonempty) (hp : ∀ P ∈ S, P.Prime)
    (phase row : ℕ → ℤ) (label : (q : ℕ) → ZMod q) (globalD : Finset ℚ)
    {H C N Z δ u : ℝ} (v : ι → ℕ) [∀ i, NeZero (v i)] (rv : (i : ι) → ZMod (v i))
    (k : ι → ℤ) (t J : ι → ℝ) (hv : ∀ i (p : ↥S), (v i).Coprime p.val)
    (hg : ∀ i (p : ↥S) x r, (v i * p.val).Coprime (D.radius x r))
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (b : Budget H C N)
    (pay : DescriptionBudget.{0,0} s n (Sample.capacity δ) (Fintype.card ι) (Real.exp u) (Real.exp u)
      (H ^ (3/250000 : ℝ))) (hS : ∀ a, ∀ p ∈ D.S a, (p : ℝ) ≤ Real.exp u)
    (hk : ∀ i (r : D.R), (k i : ZMod r.val) ≠ 0)
    (hZlo : H ^ (9/25 : ℝ) ≤ Z) (hZhi : Z ≤ H ^ (9/20 : ℝ))
    (hrlo : (Real.log H) ^ (-C) ≤ δ ^ 3 / 1000) (hR : N ≤ (D.R.card : ℝ))
    (hbox : ∀ P ∈ S, Z ≤ (P : ℝ) ∧ (P : ℝ) ≤ 2 * Z)
    (hm : 0 < m) (hmv : ∀ i, m ∣ v i) (hcon : ∀ i, ((rv i).val : ℤ) ≡ row m [ZMOD (m : ℤ)])
    (hJ : ∀ i, (v i : ℝ) * Z / H ≤ J i) (hJhi : ∀ i, J i ≤ (Real.log H)^C)
    (hphase : ∀ q ∈ S ∪ D.R, (phase q : ZMod q) = label q)
    (hmM : m ∈ M) (hclean : m ∉ Dirty14.dirtyPrefixes H M globalD row)
    (hD : Pair14.dictionary (H ^ 3) D.R phase (beta (δ ^ 3 / 1000)) ⊆ globalD)
    (hdraw : ∀ i (p : ↥S), δ ≤ ‖physicalColumn D S hp (hv i) (hg i) (rv i) label (k i) (t i) p‖ →
      ∃ x : Sample.Draw D n, Sample.GoodDraw D (rv i) label p.val δ (k i) x) :
    ∃ E : Finset ℕ, (E.card : ℝ) ≤ Z * H ^ (-1/12500 : ℝ) ∧
      ∀ p : ↥S, p.val ∈ Off.offSet S phase (Dirty14.source? H globalD row m) → p.val ∉ E → ∀ i,
        ‖physicalColumn D S hp (hv i) (hg i) (rv i) label (k i) (t i) p‖ < δ :=
  physical_small_off_with D S hs hp phase (row m) label globalD (Dirty14.source? H globalD row m)
    v rv k t J hv hg hδ hδ₁ b pay hS hk hZlo hZhi hrlo hR hbox hm hmv hcon hJ hJhi hphase
    (fun _ hB hec ↦ (Dirty14.source?_eq_some_iff hmM hclean).mpr ⟨hB,hec⟩) hD hdraw

end
end Erdos970.MesoGeom14
