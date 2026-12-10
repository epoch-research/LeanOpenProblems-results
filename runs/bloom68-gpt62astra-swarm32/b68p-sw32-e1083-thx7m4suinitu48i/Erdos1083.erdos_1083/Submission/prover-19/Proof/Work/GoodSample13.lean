import Submission.Proof.Work.Thinning13
import Submission.Proof.Work.PolarClaims5

/-! # Weighted input to capped polar incidence claims

Sample weighted sites on one shore, allowing arbitrary flag scores. Whole
linear containment counts are tested simultaneously, including the entire
input and traces of maximal nulls whether or not they are canonical tests.
-/
namespace Erdos1083.GoodSample13
open Finset PolarClaims5

/-- Scalar-weight specialization of independent thinning on an arbitrary ambient
type. Only the sites in `X` may get sampled. -/
theorem sample_sets {ι : Type*} [DecidableEq ι] (X : Finset ι)
    (T : Finset (Finset ι)) (hT : ∀ t ∈ T, t ⊆ X)
    (p v : ι → ℝ) (hp : ∀ i ∈ X, p i ∈ Set.Icc (0:ℝ) 1) (hv : ∀ i ∈ X, 0 ≤ v i) :
    ∃ S ⊆ X, (∀ t ∈ T, (t ∩ S).card ≤ ⌈2 * ∑ x ∈ t, p x⌉₊ + 1 + Nat.clog 2 (2*T.card)) ∧
      (∑ i ∈ X, p i * v i)/2 ≤ ∑ i ∈ S, v i := by
  classical
  let emb := Function.Embedding.subtype (fun x => x ∈ X)
  obtain ⟨s,hs,hm⟩ := Thinning.exists_sample (I := X) T (fun t => t.subtype (· ∈ X))
    univ (fun i => {i}) (v ∘ emb) (fun i _ => hv _ i.2) (p ∘ emb) (fun i => hp _ i.2) 1 (by simp)
  refine ⟨s.map emb, ?_, ?_, ?_⟩
  · intro x hx
    rcases mem_map.mp hx with ⟨i,_,rfl⟩
    exact i.2
  · intro t ht
    have heq : (t ∩ s.map emb) = ((t.subtype (· ∈ X)) ∩ s).map emb := by ext; simp [emb]
    rw [heq,card_map]
    have hb := hs t ht
    change _ ≤ ⌈2 * ∑ x ∈ t.subtype (· ∈ X), p x.val⌉₊ + 1 + Nat.clog 2 (2*T.card) at hb
    rwa [sum_subtype_of_mem p (hT t ht)] at hb
  · rw [Finset.sum_map]
    have hsum : (∑ i ∈ X, p i*v i) = ∑ i : X, p i.val * v i.val :=
      sum_subtype X (fun _ => Iff.rfl) _
    rw [hsum]
    simpa only [Thinning.expected, Thinning.score, Function.comp_apply, emb, Function.Embedding.coe_subtype, prod_singleton, singleton_subset_iff, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, sum_ite_mem, univ_inter, mul_comm] using hm

section Geometry
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

open Classical in
/-- Every trace of a linear containment on the given finite site list. -/
noncomputable def traces (X : Finset (Space V)) : Finset (Finset (Space V)) :=
  X.powerset.filter fun t => ∃ J, inside X J = t

@[simp] theorem inside_mem_traces (X : Finset (Space V)) (J : Space V) : inside X J ∈ traces X := by
  classical
  exact mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _), J, rfl⟩

@[simp] theorem inside_top (X : Finset (Space V)) : inside X ⊤ = X := by
  ext; simp

open Classical in
/-- No matter which tests are actually requested after sampling, their budget
is available. -/
theorem sample_inside (X : Finset (Space V)) (p score : Space V → ℝ)
    (hp : ∀ i ∈ X, p i ∈ Set.Icc (0:ℝ) 1) (hv : ∀ i ∈ X, 0 ≤ score i) :
    ∃ S ⊆ X, (∀ J : Space V, (inside S J).card ≤
          ⌈2 * ∑ x ∈ inside X J, p x⌉₊ + 1 + Nat.clog 2 (2*(traces X).card)) ∧
      (∑ i ∈ X, p i * score i)/2 ≤ ∑ i ∈ S, score i := by
  classical
  obtain ⟨S,hS,ht,hv'⟩ := sample_sets X (traces X)
    (fun t h => mem_powerset.mp (mem_filter.mp h).1) p score hp hv
  refine ⟨S,hS,fun J => ?_,hv'⟩
  specialize ht (inside X J) (inside_mem_traces X J)
  convert! ht using 2
  ext a; exact ⟨fun h => mem_inter.mpr ⟨mem_inside.mpr ⟨hS (mem_inside.mp h).1,(mem_inside.mp h).2⟩, (mem_inside.mp h).1⟩,
    fun h => mem_inside.mpr ⟨(mem_inter.mp h).2,(mem_inside.mp (mem_inter.mp h).1).2⟩⟩

/-- Radius multiplier for the simultaneous population bounds. -/
def radiusFactor (C N D : ℕ) := 2*C + (N+1)*D + 2

theorem radiusFactor_pos (C N D : ℕ) : 0 < radiusFactor C N D := by simp [radiusFactor]

private theorem clog_radius {R n t N D : ℕ} (hR : 1 ≤ R) (hn : n ≤ R^N) (ht : t ≤ (n+1)^D) :
    Nat.clog 2 (2*t) ≤ ((N+1)*D+1)*R := by
  apply Nat.clog_le_of_le_pow
  have hr : R ≤ 2^R := (Nat.lt_pow_self (by decide) : R < (2:ℕ)^R).le
  have htwo : 2 ≤ (2:ℕ)^R := by simpa using (Nat.pow_le_pow_right (n:=2) (by decide) hR)
  have hn' : n+1 ≤ (2^R)^(N+1) := calc
    _ ≤ 2 * R^N := by have := Nat.one_le_pow N R (by omega); omega
    _ ≤ 2^R * (2^R)^N := Nat.mul_le_mul htwo (Nat.pow_le_pow_left hr _)
    _ = _ := by rw [pow_succ, mul_comm]
  calc
    _ ≤ 2^R * ((2^R)^(N+1))^D := Nat.mul_le_mul htwo (ht.trans (Nat.pow_le_pow_left hn' _))
    _ = _ := by rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring

/-- Hypotheses for a normalized input `p`: weighted size/caps for positive
exponents and the distinct-carrier cap at exponent zero. `N` bounds only the
raw number of sites before thinning; it need not be the effective budget. -/
structure WeightedGood (Cn : ℕ → Space V → Prop) (P e R C N : ℕ) (X : Finset (Space V))
    (p : Space V → ℝ) : Prop where
  prob : ∀ i ∈ X, p i ∈ Set.Icc (0:ℝ) 1
  mem_carrier : ∀ U ∈ X, Cn e U
  eq_cap : ∀ J, Cn e J → (inside X J).card ≤ 1
  raw_size : X.card ≤ R^N
  weighted_size : (∑ U ∈ X, p U) ≤ (C:ℝ)*R^(P-e)
  weighted_cap : ∀ l, e<l → l<P → ∀ J, Cn l J →
    (∑ U ∈ inside X J, p U) ≤ (C:ℝ)*R^(l-e)

private theorem sample_cap {R n t N D C k : ℕ} (hR : 1≤R) (hn : n≤R^N) (ht : t≤(n+1)^D)
    {u : ℝ} (hu : u ≤ (C:ℝ)*R^k) (hk : 0<k) :
    ⌈2*u⌉₊+1+Nat.clog 2 (2*t) ≤ (radiusFactor C N D*R)^k := by
  have hceil : ⌈2*u⌉₊ ≤ 2*C*R^k := Nat.ceil_le.mpr (by push_cast; linarith)
  have hrk : R ≤ R^k := Nat.le_self_pow hk.ne' _
  have hclog := clog_radius hR hn ht
  calc
    _ ≤ 2*C*R^k + R^k + ((N+1)*D+1)*R^k := Nat.add_le_add (Nat.add_le_add hceil (hR.trans hrk))
      (hclog.trans (Nat.mul_le_mul_left _ hrk))
    _ = radiusFactor C N D * R^k := by unfold radiusFactor; ring
    _ ≤ _ := by rw [mul_pow]; exact Nat.mul_le_mul_right _ (Nat.le_self_pow hk.ne' _)

/-- Select a genuinely cap-good sample; the additional bound against *all*
subspaces allows costs at the nondyadic maximal-null-clique threshold too. -/
theorem select_good_of_trace_bound {Cn : ℕ → Space V → Prop} {P e R C N D : ℕ} (hR : 1≤R) (he : e<P)
    {X : Finset (Space V)} {p : Space V → ℝ} (hX : WeightedGood Cn P e R C N X p)
    (ht : (traces X).card ≤ (X.card+1)^D) (score : Space V → ℝ) (hv : ∀ i ∈ X, 0 ≤ score i) :
    ∃ S ⊆ X, Good Cn P e (radiusFactor C N D*R) S ∧
      (∀ J : Space V, (inside S J).card ≤
        ⌈2 * ∑ x ∈ inside X J, p x⌉₊ + 1 + Nat.clog 2 (2*(X.card+1)^D)) ∧
      (∑ i ∈ X, p i * score i)/2 ≤ ∑ i ∈ S, score i := by
  classical
  obtain ⟨S,hS,hcap,hscore⟩ := sample_inside X p score hX.prob hv
  refine ⟨S,hS,?_,?_,hscore⟩
  · refine ⟨fun i hi => hX.mem_carrier _ (hS hi), ?_, ?_⟩
    · have h := hcap ⊤
      simp only [inside_top] at h
      exact h.trans (sample_cap hR hX.raw_size ht hX.weighted_size (Nat.sub_pos_of_lt he))
    · intro l hel hl J hJ
      rcases eq_or_lt_of_le hel with rfl | hlt
      · have hsub : inside S J ⊆ inside X J := fun i hi => mem_inside.mpr ⟨hS (mem_inside.mp hi).1,(mem_inside.mp hi).2⟩
        simpa using (card_le_card hsub).trans (hX.eq_cap _ hJ)
      exact (hcap J).trans (sample_cap hR hX.raw_size ht (hX.weighted_cap _ hlt hl _ hJ) (Nat.sub_pos_of_lt hlt))
  · exact fun J => (hcap J).trans (Nat.add_le_add_left (Nat.clog_monotone _ (Nat.mul_le_mul_left _ ht)) _)

/-- A realized flat trace is recovered by a tuple of at most `dim V`
original carriers: lift a vector basis of their joint span to containing
carriers and pad the tuple with empty positions. -/
theorem traces_card [FiniteDimensional ℝ V] (X : Finset (Space V)) :
    (traces X).card ≤ (X.card+1)^(Module.finrank ℝ V) := by
  classical
  let D := Module.finrank ℝ V
  let space (v : Option X) : Space V := v.elim ⊥ Subtype.val
  let cut (c : Fin D → Option X) := inside X (⨆ i, space (c i))
  have hsub : traces X ⊆ univ.image cut := by
    intro t ht
    obtain ⟨J,rfl⟩ := (mem_filter.mp ht).2
    let S : Set V := {z | ∃ U ∈ X, U ≤ J ∧ z ∈ U}
    let r := Module.finrank ℝ (Submodule.span ℝ S)
    have hr : r ≤ D := Submodule.finrank_le _
    obtain ⟨v,hv,hspan,_⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ S
    choose U hUX hUJ hUv using hv
    let c (i : Fin D) : Option X := if h : i.val<r then some ⟨U ⟨i.val,h⟩, hUX _⟩ else none
    have hS : Submodule.span ℝ S ≤ J := Submodule.span_le.mpr fun _ ⟨_,_,h,hz⟩ => h hz
    have hs_le (i : Fin D) : space (c i) ≤ Submodule.span ℝ S := by
      simp only [space,c]; split
      · rename_i hi
        exact fun z hz => Submodule.subset_span ⟨U ⟨i,hi⟩,hUX _,hUJ _,hz⟩
      · exact bot_le
    have hsc : Submodule.span ℝ S ≤ ⨆ i, space (c i) := by
      rw [← hspan]
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      let u : Fin D := ⟨i.val,i.isLt.trans_le hr⟩
      apply (le_iSup (fun i => space (c i)) u : space (c u) ≤ _)
      dsimp only [space,c,u]; rw [dif_pos (show i.val<r from i.isLt)]; exact hUv i
    apply mem_image.mpr ⟨c,mem_univ _,?_⟩
    ext U
    simp only [cut, mem_inside]
    exact ⟨fun h => ⟨h.1,h.2.trans ((iSup_le hs_le).trans hS)⟩,
      fun h => ⟨h.1,le_trans (fun z hz => Submodule.subset_span (show z ∈ S from ⟨U,h.1,h.2,hz⟩)) hsc⟩⟩
  simpa [Fintype.card_fun, D] using (card_le_card hsub).trans (card_image_le (f := cut) (s:=univ))

/-- Normalized weighted inputs have a cap-good subpopulation carrying at least
half of any prescribed weighted score. -/
theorem select_good [FiniteDimensional ℝ V] {Cn : ℕ → Space V → Prop} {P e R C N : ℕ}
    (hR : 1≤R) (he : e<P) {X : Finset (Space V)} {p : Space V → ℝ}
    (hX : WeightedGood Cn P e R C N X p) (score : Space V → ℝ) (hv : ∀ i ∈ X, 0 ≤ score i) :
    ∃ S ⊆ X, Good Cn P e (radiusFactor C N (Module.finrank ℝ V)*R) S ∧
      (∀ J : Space V, (inside S J).card ≤
        ⌈2 * ∑ x ∈ inside X J, p x⌉₊ + 1 + Nat.clog 2 (2*(X.card+1)^Module.finrank ℝ V)) ∧
      (∑ i ∈ X, p i * score i)/2 ≤ ∑ i ∈ S, score i :=
  select_good_of_trace_bound hR he hX (traces_card X) score hv

end Geometry
end Erdos1083.GoodSample13
