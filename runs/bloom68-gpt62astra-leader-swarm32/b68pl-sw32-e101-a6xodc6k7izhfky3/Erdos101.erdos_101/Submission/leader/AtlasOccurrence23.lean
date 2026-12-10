import Submission.Occurrence23
import Submission.ConnectedPrime23

/-! At a fixed realization of the retained Web, have a stationary chart indexed by
lattice-slot occurrences. The value stored at each occurrence need agree with a row
representative only *projectively*. Transfer genuine and all finite-place masks and
three quantities: total, mixed, and supported mass, without an equivariant row selector. -/
namespace Erdos101.AtlasOccurrence23
open Finset Filter Matrix IsDedekindDomain FrequencyPrime23 LocalGauge26 WeightedGaugeBridge30
open scoped Classical
noncomputable section
variable {Z L E I K Γ : Type*} [Field K] [Fintype I]

/-- The intrinsic valuation hit test is unchanged under unary rescaling of the ray. -/
theorem hit_smul [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ) (h x : I→K) {c : K} (hc : c≠0) :
    SeedReduction20.Hit v h (c • x) ↔ SeedReduction20.Hit v h x := by
  simp only [SeedReduction20.Hit, dotProduct_smul, Pi.smul_apply, smul_eq_mul, map_mul]
  have hc' : 0 < v c := zero_lt_iff.mpr (v.ne_zero_iff.mpr hc)
  simp only [show ∀i j : I, v (h i) * (v c * v (x j)) = v c * (v (h i) * v (x j)) by intros; ac_rfl,
    mul_lt_mul_iff_right₀ hc']

theorem reduced_test_smul [Nonempty I] [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ) (u : Normal (I:=I) v)
    {x : I→K} (hx : x≠0) {c : K} (hc : c≠0) :
    u.val ⬝ᵥ reduced v (c•x) = 0 ↔ u.val ⬝ᵥ reduced v x = 0 := by
  obtain ⟨h,_,H⟩ := NormalBridge23.exists_hit_normal v u
  exact ((H _ (smul_ne_zero hc hx)).symm.trans (hit_smul v h x hc)).trans (H _ hx)

open Erdos101.Seed.Ordinal
variable (W : Web L E) (site : E ↪ Z) (row : (e:E) → Fin 4 ≃ (W.rows e))

/-- Fixed-world interpretation of occurrence charts, with no global representative
of each geometric site. The geometric radii/rank grid define the observation windows.
The same fixed code serves for all three input predicates and the output. -/
structure View where
  win : ℝ → Finset Z
  inside (e r) : e ∈ W.inside r ↔ site e ∈ win r
  hot : Set Z
  active : hot = Set.range site

namespace View
variable (X : View W site)

/-- For each label, one arbitrary occupied occurrence, local to this sample. -/
lemma witness (l : L) : ∃e : E, ∃s : Fin 4, (row e s).val=l := by
  obtain ⟨e,he⟩ := W.active l
  refine ⟨e,(row e).symm ⟨l,he⟩,?_⟩
  exact congrArg Subtype.val ((row e).apply_symm_apply ⟨l,he⟩)

omit [Fintype I] in
/-- Actual occurrence lifts can differ by a different scalar at every site/slot. -/
lemma representatives (q : Z×Fin 4→I→K)
    (hproj : ∀ e f s t, (row e s).val=(row f t).val →
      ∃c:K, c≠0 ∧ q (site e,s)=c • q (site f,t)) :
    ∃Q : L→I→K, (∀l, ∃e s, Q l=q (site e,s)) ∧
      ∀e s, ∃c:K, c≠0 ∧ q (site e,s) = c • Q ((row e s).val) := by
  choose ed sl hrow using witness W row
  exact ⟨fun l => q (site (ed l), sl l),fun l => ⟨ed l,sl l,rfl⟩,
    fun e s => hproj e _ s _ (hrow _).symm⟩

/-- The formal active mask on occurrences `z×Fin4`. -/
def occHot : Set (Z×Fin 4) := Prod.fst ⁻¹' X.hot

lemma hot_pull : X.occHot = pullMask W.rows site row Set.univ := by
  ext p
  simp [occHot,X.active,pullMask]

variable (q : Z×Fin 4→I→K) (Q : L→I→K)

omit [Field K] [Fintype I] in
/-- Pull back any projectively well-defined label test to its hot occurrences. -/
lemma test_pull (p : (I→K)→Prop)
    (hp : ∀e s, p (q (site e,s)) ↔ p (Q ((row e s).val))) :
    {a | a∈X.occHot ∧ p (q a)} = pullMask W.rows site row {l | p (Q l)} := by
  ext ⟨z,s⟩
  simp only [Set.mem_ofPred_eq,pullMask]
  constructor
  · rintro ⟨hz,hh⟩
    change z ∈ X.hot at hz
    rw [X.active] at hz
    obtain ⟨e,rfl⟩ := hz
    exact ⟨e,rfl,(hp e s).mp hh⟩
  · rintro ⟨e,rfl,he⟩
    exact ⟨by change site e ∈ X.hot; rw [X.active]; exact Set.mem_range_self _,(hp e s).mpr he⟩

variable [Nonempty I] (R : Type*) [CommRing R] [IsDedekindDomain R] [Algebra R K] [IsFractionRing R K]

/-- **Fixed-world occurrence chart** from connected WGP. Every input and the output
uses only lattice slots with the specified `hot`/`q`; no global relabeling of recurring
rows or persistence of a chosen representative under shifts is required. -/
theorem connected_good (P : W.Params) (T : W.Tails P.ε)
    (hp : Erdos101.Seed.PairLinear (fun l e => l ∈ W.rows e))
    (hP : ∀e f s t, (row e s).val=(row f t).val →
      ∃c:K, c≠0 ∧ q (site e,s)=c • q (site f,t))
    (hnz : ∀e s, q (site e,s) ≠ 0)
    (hpos : PositiveRank.Positive (fun n : ℕ => (incs slot (X.win ((1+P.η)^n)) X.occHot : ℝ)/((1+P.η)^n)^2))
    (hwgp : ∀ θ > (0:ℝ), ∃ᶠ n : ℕ in atTop, ∀ U : Submodule K (I→K), U ≠ ⊤ →
      (incs slot (X.win ((1+P.η)^n)) {a | a∈X.occHot ∧ q a∈U} : ℝ) ≤ θ*((1+P.η)^n)^2)
    (hrare : ∀ θ > (0:ℝ), ∃ r₀ : ℝ, ∀ᶠ v : HeightOneSpectrum R in cofinite, ∀ r ≥ r₀,
      ∀ u : Normal (I:=I) (v.valuation K),
        ((mixed slot (X.win r) (mask (v.valuation K) q X.occHot u)).card : ℝ) ≤ θ*r^2) :
    ∀ᶠ v : HeightOneSpectrum R in cofinite, Gap (fun n => (n:ℝ)^2)
      (fun n => incs slot (X.win n) X.occHot)
      (fun n u => incs slot (X.win n) (mask (v.valuation K) q X.occHot u)) := by
  obtain ⟨F,hF0,hF⟩ := representatives W site row q hP
  have Fne (l : L) : F l ≠ 0 := by obtain ⟨e,s,hh⟩ := hF0 l; rw [hh]; exact hnz e s
  have hh := hot_pull W site row X
  have hg (U : Submodule K (I→K)) : {a | a∈X.occHot ∧ q a∈U} =
      pullMask W.rows site row (F ⁻¹' (U : Set (I→K))) := by
    apply test_pull W site row X q F (·∈U)
    intro e s
    obtain ⟨c,hc,he⟩ := hF e s
    rw [he]
    exact U.smul_mem_iff hc
  have hv (v : HeightOneSpectrum R) (u : Normal (I:=I) (v.valuation K)) :
      mask (v.valuation K) q X.occHot u = pullMask W.rows site row (mask (v.valuation K) F Set.univ u) := by
    rw [show mask (v.valuation K) F Set.univ u =
      {l | u.val ⬝ᵥ reduced (v.valuation K) (F l) = 0} by ext; simp [mask]]
    apply test_pull W site row X q F (fun x => u.val ⬝ᵥ reduced (v.valuation K) x = 0)
    intro e s
    obtain ⟨c,hc,he⟩ := hF e s
    rw [he]
    exact reduced_test_smul (v.valuation K) u (Fne _) hc
  have eqi (r : ℝ) (M : Set L) := incs_slots W.rows site row (W.inside r) (X.win r) (fun e => X.inside e r) M
  have eqm (r : ℝ) (M : Set L) := mixed_slots W.rows site row (W.inside r) (X.win r) (fun e => X.inside e r) M
  have hmain := W.connected_cofinite_gap P F R T hp Fne (by simpa only [hh,eqi] using hpos)
    (by simpa only [hg,eqi] using hwgp) (by simpa only [hv,eqm,Finset.card_map] using hrare)
  simp_rw [hv]
  simpa only [hh,eqi] using hmain

#print axioms connected_good

end View
end
end Erdos101.AtlasOccurrence23
