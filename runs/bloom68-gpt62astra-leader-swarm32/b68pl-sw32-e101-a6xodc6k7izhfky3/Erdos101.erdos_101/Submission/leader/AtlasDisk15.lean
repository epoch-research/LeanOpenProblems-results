import Submission.AtlasRoot15

/-! # Real disk occurrence inputs for the prime-gap barrier

Ordinary integer squares control all sufficiently large real radii, including the sample's
geometric radii without measurability of its parameter.  The lower density is positive
almost surely on every nonempty hot sample, not merely on some invariant event. -/

namespace Erdos101.AtlasDisk15
open Filter Set MeasureTheory MeasurableSpace Matrix Function
open AtlasRoot15 SpatialPath15 SquareErgodic15 LocalGauge26
open scoped Classical BigOperators Topology
noncomputable section
set_option linter.unusedSectionVars false
variable {Ω K I : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {Lab : Ω → Type*} {d : ℕ}

lemma condexp_support [IsFiniteMeasure μ] (m : MeasurableSpace Ω) (hm : m ≤ mΩ) {f : Ω → ℝ}
    (hi : Integrable f μ) (hn : 0 ≤ᵐ[μ] f) : ∀ᵐ ω ∂μ, 0 < f ω → 0 < μ[f|m] ω := by
  let B := {ω | μ[f|m] ω ≤ 0}
  have hB : MeasurableSet[m] B := measurableSet_le stronglyMeasurable_condExp.measurable measurable_const
  have hle : ∫ x in B,f x ∂μ ≤ 0 := by
    rw [← setIntegral_condExp hm hi hB]; exact integral_nonpos_of_ae <| (ae_restrict_mem (hm _ hB)).mono fun x hx ↦ hx
  have hh := ((integral_eq_zero_iff_of_nonneg_ae (ae_restrict_le hn) hi.integrableOn).mp
    (hle.antisymm <| integral_nonneg_of_ae (ae_restrict_le hn)))
  filter_upwards [(ae_restrict_iff' (hm _ hB)).mp hh] with ω hω
  intro hf; exact lt_of_not_ge fun hw ↦ hf.ne' (hω hw)

theorem spatial_support [IsProbabilityMeasure μ] (A : ZAction μ) {f : Ω → ℝ}
    (hi : Integrable f μ) (hn : 0 ≤ᵐ[μ] f) :
    ∀ᵐ ω ∂μ, (∃ g, 0 < f (A.run g ω)) → 0 < A.spatialLimit f ω := by
  have h1 := condexp_support (invariants (A.run ZAction.ex1)) (invariants_le _) hi hn
  have h2 := condexp_support (invariants (A.run ZAction.ex2)) (invariants_le _) (μ := μ)
    (f := μ[f|invariants (A.run ZAction.ex1)]) integrable_condExp (condExp_nonneg hn)
  have h : ∀ᵐ ω ∂μ, 0 < f ω → 0 < A.spatialLimit f ω := by
    filter_upwards [h1,h2] with ω h1 h2
    exact h2 ∘ h1
  have H (g : SquareErgodic15.Lattice) : ∀ᵐ ω ∂μ, 0 < f (A.run g ω) → 0 < A.spatialLimit f ω := by
    filter_upwards [(A.preserves g).quasiMeasurePreserving.ae h,A.spatialLimit_invariant f g] with ω h hj hf
    exact (h hf).trans_eq hj
  filter_upwards [ae_all_iff.mpr H] with ω h ⟨g,hg⟩; exact h g hg

abbrev Z := ℤ × ℤ

def point (z : Z) : ℂ := ⟨z.1,z.2⟩

structure Disks (W : ℝ → Finset Z) : Prop where
  outer : ∀ r, 1 ≤ r → W r ⊆ AtlasRoot15.box 0 ⌈r⌉₊
  inner : ∀ n r, 2 * ((n+1:ℕ):ℝ) ≤ r → ZAction.catalogue n ⊆ W r

lemma Disks.of_norm (W : ℝ → Finset Z) (h : ∀ r z, z ∈ W r ↔ ‖point z‖ ≤ r) : Disks W where
  outer r _ := by
    intro z hz; have hr := (h r _).1 hz; have hx := (Complex.abs_re_le_norm (point z)).trans hr
    have hy := (Complex.abs_im_le_norm (point z)).trans hr
    have hc : r ≤ ↑(⌈r⌉₊ : ℕ) := Nat.le_ceil r
    simp only [point,abs_le] at hx hy
    simp only [AtlasRoot15.box,WeightedAtlas.box,Finset.mem_product,Finset.mem_Icc,Prod.fst_zero,Prod.snd_zero,zero_sub,zero_add]
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
    · exact_mod_cast (show -((⌈r⌉₊:ℕ):ℝ) ≤ (z.1:ℝ) by linarith)
    · exact_mod_cast (show (z.1:ℝ) ≤ ((⌈r⌉₊:ℕ):ℝ) by linarith)
    · exact_mod_cast (show -((⌈r⌉₊:ℕ):ℝ) ≤ (z.2:ℝ) by linarith)
    · exact_mod_cast (show (z.2:ℝ) ≤ ((⌈r⌉₊:ℕ):ℝ) by linarith)
  inner n r hr := by
    intro z hz; apply (h _ _).mpr
    have h₁ := Complex.norm_le_abs_re_add_abs_im (point z)
    simp only [ZAction.catalogue,Finset.mem_product,Finset.mem_Icc] at hz
    have hx : |(z.1:ℝ)| ≤ ((n+1:ℕ):ℝ) := by rw [abs_le]; exact_mod_cast (by omega : -(↑(n+1):ℤ) ≤ z.1 ∧ z.1 ≤ ↑(n+1))
    have hy : |(z.2:ℝ)| ≤ ((n+1:ℕ):ℝ) := by rw [abs_le]; exact_mod_cast (by omega : -(↑(n+1):ℤ) ≤ z.2 ∧ z.2 ≤ ↑(n+1))
    exact h₁.trans ((add_le_add hx hy).trans (by linarith))

def slots (I : Type*) [Fintype I] (z : Z) : Finset (Z × I) := {z} ×ˢ Finset.univ

def count [Fintype I] (W : Finset Z) (M : Set (Z × I)) : ℕ := ∑ z ∈ W, ((slots I z).filter (· ∈ M)).card

def mixed [Fintype I] (W : Finset Z) (M : Set (Z × I)) : Finset Z := W.filter fun z ↦
  ∃ a ∈ slots I z, ∃ b ∈ slots I z, a ∈ M ∧ b ∉ M

private lemma count_mono [Fintype I] {U V : Finset Z} (H : U ⊆ V) (M : Set (Z × I)) : count U M ≤ count V M :=
  Finset.sum_le_sum_of_subset_of_nonneg H (by intros; positivity)

private lemma count_eq [Fintype I] (U : Finset Z) (M : Set (Z × I)) :
    count U M = ∑ z ∈ U, ∑ i : I, (if (z,i) ∈ M then 1 else 0 : ℕ) := by
  classical
  simp only [count,slots,Finset.card_filter,Finset.sum_product,Finset.sum_singleton]

private lemma mixed_eq [Fintype I] (U : Finset Z) (A : Z → Prop) (F : Z × I → Prop) :
    mixed U {o | A o.1 ∧ F o} = U.filter (fun z ↦ A z ∧ (∃ i, F (z,i)) ∧ ∃ j, ¬ F (z,j)) := by
  ext z
  have hm (a : Z × I) : a ∈ slots I z ↔ a.1 = z := by simp only [slots,Finset.mem_product,Finset.mem_singleton,Finset.mem_univ,and_true]
  simp only [mixed,Finset.mem_filter,hm,Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hu,⟨x,i⟩,rfl,⟨y,j⟩,rfl,⟨ha,hf⟩,hn⟩; exact ⟨hu,ha,⟨i,hf⟩,j,fun h ↦ hn ⟨ha,h⟩⟩
  · rintro ⟨hu,ha,⟨i,hi⟩,j,hj⟩; exact ⟨hu,(z,i),rfl,(z,j),rfl,⟨ha,hi⟩,fun h ↦ hj h.2⟩

private lemma natceil_sq {r : ℝ} (hr : 1 ≤ r) : ((⌈r⌉₊:ℕ):ℝ)^2 ≤ 4*r^2 := by
  have H := Nat.ceil_lt_add_one (by linarith : 0 ≤ r)
  have H' : ((⌈r⌉₊:ℕ):ℝ) ≤ 2*r := by linarith
  nlinarith [pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) ⌈r⌉₊) H' 2]

variable [Fintype I] [Field K] (C : SpatialPath15.Model Ω K I Lab d)

def occHot (ω : Ω) : Set (Z × I) := {o | C.hot ω o.1}
def rays (ω : Ω) (o : Z × I) := vector C ω o.1 o.2

lemma position_eq (ω : Ω) (n : ℕ) (S : Submodule K (Fin d → K)) :
    (C.web ω).incidence (C.q ω) S (C.patch ω n) =
      count (AtlasRoot15.box 0 n) (occHot C ω ∩ rays C ω ⁻¹' (S : Set (Fin d → K))) := by
  classical
  rw [C.incidence_eq,count_eq]; apply Finset.sum_congr rfl; intro z _
  by_cases hz : C.hot ω z <;> simp [hz,rays,occHot]

theorem position_disks (ω : Ω)
    (H : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ S : Submodule K (Fin d → K), S ≠ ⊤ →
      ((C.web ω).incidence (C.q ω) S (C.patch ω n):ℝ) ≤ ε*(n:ℝ)^2)
    (W : ℝ → Finset Z) (hW : Disks W) :
    ∀ θ : ℝ, 0 < θ → ∀ᶠ r : ℝ in atTop, ∀ S : Submodule K (Fin d → K), S ≠ ⊤ →
      (count (W r) (occHot C ω ∩ rays C ω ⁻¹' (S : Set (Fin d → K))) : ℝ) ≤ θ*r^2 := by
  intro θ hθ; obtain ⟨N,hN⟩ := eventually_atTop.mp (H (θ/4) (by positivity))
  filter_upwards [eventually_ge_atTop (max (N:ℝ) 1)] with r hr S hS
  have hr' := (le_max_right _ _).trans hr
  have hn : N ≤ ⌈r⌉₊ := by exact_mod_cast (show (N:ℝ) ≤ (⌈r⌉₊:ℝ) by exact ((le_max_left _ _).trans hr).trans (Nat.le_ceil r))
  have ha := hN _ hn S hS; rw [position_eq] at ha
  exact ((Nat.cast_le (α := ℝ)).mpr (count_mono (hW.outer _ hr') _)).trans (ha.trans (by nlinarith [mul_le_mul_of_nonneg_left (natceil_sq hr') hθ.le]))

theorem hot_disks [IsProbabilityMeasure μ] [Nonempty I] (A : ZAction μ)
    (hm : Measurable (fun ω ↦ C.hot ω 0))
    (hc : ∀ g, ∀ᵐ ω ∂μ, C.hot (A.run g ω) 0 ↔ C.hot ω g) :
    ∀ᵐ ω ∂μ, (∃ e, C.hot ω e) → ∃ c : ℝ, 0 < c ∧ ∀ W : ℝ → Finset Z, Disks W →
      ∀ᶠ r : ℝ in atTop, c*r^2 ≤ (count (W r) (occHot C ω) : ℝ) := by
  classical
  let f : Ω → ℝ := {ω | C.hot ω 0}.indicator 1
  have hi : Integrable f μ := (integrable_const _).indicator (measurableSet_setOfPred.mpr hm)
  have hf : 0 ≤ᵐ[μ] f := .of_forall fun x ↦ by by_cases h : C.hot x 0 <;> simp [f,h]
  filter_upwards [ae_all_iff.mpr hc,spatial_support A hi hf,A.centered_ergodic' hi] with ω hc hp hT hot
  have he (z : Z) : f (A.run z ω) = if C.hot ω z then 1 else 0 := by
    by_cases hh : C.hot ω z <;> simp [f,hc z,hh]
  have hpos : 0 < A.spatialLimit f ω := by
    obtain ⟨z,hz⟩ := hot; exact hp ⟨z,by simp [he,hz]⟩
  let a := A.spatialLimit f ω / 2
  have hap : 0 < a := half_pos hpos
  obtain ⟨k,hk⟩ := eventually_atTop.mp (hT.eventually_const_lt (show a < A.spatialLimit f ω by dsimp [a]; linarith))
  refine ⟨a/4,by positivity,?_⟩; intro W hW
  filter_upwards [eventually_ge_atTop (max (4*(k:ℝ)) 4)] with r hr
  let n := ⌊r/4⌋₊
  have h₁ : k ≤ n := Nat.le_floor (by linarith [(le_max_left (4*(k:ℝ)) 4).trans hr])
  have hr' := (le_max_right _ _).trans hr
  have hnr : 2*((n+1:ℕ):ℝ) ≤ r := by push_cast; linarith [Nat.floor_le (by linarith : 0 ≤ r/4)]
  have hrn : r ≤ 4*((n+1:ℕ):ℝ) := by push_cast; linarith [Nat.lt_floor_add_one (r/4)]
  have hcount : (((ZAction.catalogue n).filter (C.hot ω)).card : ℝ) = ∑ z ∈ ZAction.catalogue n, f (A.run z ω) := by
    simp only [he,Finset.natCast_card_filter]
  have hB := hk n h₁
  rw [ZAction.centeredAverage,lt_div_iff₀ (by positivity),← hcount] at hB
  have hslot : ((ZAction.catalogue n).filter (C.hot ω)).card ≤ count (W r) (occHot C ω) := by
    refine (Finset.card_le_card (Finset.filter_subset_filter _ (hW.inner n r hnr))).trans ?_
    rw [Finset.card_filter,count_eq]; apply Finset.sum_le_sum; intro z _
    by_cases hx : C.hot ω z
    · simpa [occHot,hx] using Nat.succ_le_of_lt (Fintype.card_pos (α := I))
    · simp [occHot,hx]
  have halg : r^2 ≤ (4*((n+1:ℕ):ℝ))^2 := pow_le_pow_left₀ (by linarith) hrn _
  exact le_trans (by nlinarith [mul_le_mul_of_nonneg_left halg hap.le])
    (hB.le.trans (Nat.cast_le.mpr hslot))

variable (R : Type*) [CommRing R] [IsDedekindDomain R] [Algebra R K] [IsFractionRing R K] [NeZero d]
open IsDedekindDomain

def occMask (ω : Ω) (c : Target R K d) : Set (Z × I) :=
  {o | o ∈ occHot C ω ∧ c.normal ⬝ᵥ reduced (c.place.valuation K) (c.frame.val *ᵥ rays C ω o) = 0}

theorem rare_disks (ω : Ω)
    (H : ∀ q > 0, ∃ exc : Finset (HeightOneSpectrum R), ∃ N, ∀ c : Target R K d, c.place ∉ exc →
      ∀ n ≥ N, q*((AtlasRoot15.box 0 n).filter (fun e ↦ C.hot ω e ∧
        WeightedAtlas.mixed (fun i x ↦ C.row ω x i) (mask C R ω c) e)).card ≤ n^2)
    (W : ℝ → Finset Z) (hW : Disks W) :
    ∀ θ > (0 : ℝ), ∃ X : ℝ, ∀ᶠ v : HeightOneSpectrum R in cofinite, ∀ r ≥ X,
      ∀ c : Target R K d, c.place = v → ((mixed (W r) (occMask C R ω c)).card : ℝ) ≤ θ*r^2 := by
  intro θ hθ; obtain ⟨q,hq⟩ := exists_nat_gt (4/θ)
  have hpos : 0 < q := by exact_mod_cast (show (0:ℝ) < q from lt_trans (by positivity) hq)
  obtain ⟨exc,N,hN⟩ := H q hpos
  refine ⟨max (N:ℝ) 1,?_⟩
  filter_upwards [exc.finite_toSet.compl_mem_cofinite] with v hv r hr c hcv
  have hr' := (le_max_right _ _).trans hr
  have hn : N ≤ ⌈r⌉₊ := by exact_mod_cast (show (N:ℝ) ≤ (⌈r⌉₊:ℝ) by exact ((le_max_left _ _).trans hr).trans (Nat.le_ceil r))
  have h := hN c (hcv ▸ hv) _ hn
  have ht : q*(mixed (W r) (occMask C R ω c)).card ≤ ⌈r⌉₊^2 := by
    refine (Nat.mul_le_mul_left _ (Finset.card_le_card ?_)).trans h
    rw [show occMask C R ω c = {o : Z × I | C.hot ω o.1 ∧ mask C R ω c (C.row ω o.1 o.2)} from rfl,mixed_eq]
    intro x hx; exact Finset.mem_filter.mpr ⟨hW.outer r hr' (Finset.mem_filter.mp hx).1,(Finset.mem_filter.mp hx).2⟩
  have ht' : (q:ℝ)*(mixed (W r) (occMask C R ω c)).card ≤ ((⌈r⌉₊:ℕ):ℝ)^2 := by exact_mod_cast ht
  apply (mul_le_mul_iff_right₀ (show (0:ℝ) < q by exact_mod_cast hpos)).mp
  have h4 := (div_lt_iff₀ hθ).mp hq
  nlinarith [ht'.trans (natceil_sq hr'),mul_le_mul_of_nonneg_right h4.le (sq_nonneg r)]

structure Inputs (ω : Ω) (W : ℝ → Finset Z) (b : ℝ) : Prop where
  positive : ∃ t > (0:ℝ), ∃ᶠ n : ℕ in atTop, t ≤ (count (W (b^n)) (occHot C ω) : ℝ)/(b^n)^2
  wgp : ∀ θ > (0:ℝ), ∃ᶠ n : ℕ in atTop, ∀ S : Submodule K (Fin d → K), S ≠ ⊤ →
    (count (W (b^n)) (occHot C ω ∩ rays C ω ⁻¹' (S : Set (Fin d → K))) : ℝ) ≤ θ*(b^n)^2
  rare : ∀ θ > (0:ℝ), ∃ X : ℝ, ∀ᶠ v : HeightOneSpectrum R in cofinite, ∀ r ≥ X,
    ∀ u : {u : Fin d → IsLocalRing.ResidueField (v.valuation K).integer // u ≠ 0},
      ((mixed (W r) {o | o ∈ occHot C ω ∧ u.val ⬝ᵥ reduced (v.valuation K) (rays C ω o) = 0}).card : ℝ) ≤ θ*r^2

theorem ready [MeasurableSpace K] [MeasurableSingletonClass K] [Countable K] [IsProbabilityMeasure μ] [Nonempty I]
    (A : ZAction μ) (hh : ∀ i, Measurable (fun ω ↦ C.hot ω i))
    (hq : ∀ x i, Measurable (fun ω ↦ vector C ω x i))
    (ht : ∀ g, ∀ᵐ ω ∂μ, Nonempty (Rechart C g ω (A.run g ω)))
    (hn : ∀ᵐ ω ∂μ, ∀ x, C.hot ω x → ∀ i, vector C ω x i ≠ 0)
    (hw : ∀ᵐ ω ∂μ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ S : Submodule K (Fin d → K), S ≠ ⊤ →
      ((C.web ω).incidence (C.q ω) S (C.patch ω n):ℝ) ≤ ε*(n:ℝ)^2) :
    ∀ᵐ ω ∂μ, (∃ e, C.hot ω e) → ∀ W : ℝ → Finset Z, Disks W → ∀ b > (1:ℝ), Inputs C R ω W b := by
  have hc (g) : ∀ᵐ ω ∂μ, C.hot (A.run g ω) 0 ↔ C.hot ω g := (ht g).mono fun _ h ↦ by simpa using h.some.hot 0
  filter_upwards [hot_disks C A (hh 0) hc,hw,cofinite_mixed C R A hh hq ht hn hw] with ω hP hw HR H W hW b hb
  have hlim := tendsto_pow_atTop_atTop_of_one_lt hb
  obtain ⟨t,ht',hρ⟩ := hP H
  constructor
  · refine ⟨t,ht',Filter.Eventually.frequently ?_⟩
    filter_upwards [hlim.eventually (hρ W hW)] with n hn
    exact (le_div_iff₀ (sq_pos_of_pos (pow_pos (zero_lt_one.trans hb) n))).mpr hn
  · exact fun θ hθ ↦ (hlim.eventually (position_disks C ω hw W hW θ hθ)).frequently
  · intro θ hθ; obtain ⟨X,hX⟩ := rare_disks C R ω HR W hW θ hθ
    refine ⟨X,?_⟩; filter_upwards [hX] with v hv r hr u
    let c : Target R K d := ⟨v,1,u.val,u.property⟩
    simpa only [occMask,c,Units.val_one,one_mulVec] using hv r hr c rfl

end
end Erdos101.AtlasDisk15
