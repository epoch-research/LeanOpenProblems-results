import Mathlib.LinearAlgebra.QuadraticForm.Signature
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic

/-! .                                                             

                                                                                      
                                                                                      
                                                                                        
                                                                                        
                                 
-/

noncomputable section
namespace Erdos1083.NormalizedSpan16
open Filter Set Module Submodule LinearMap
open scoped Topology

section Open
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- .                                                                                    
                                                                                           -/
theorem self_zero_of_nhds (B : LinearMap.BilinForm ℝ F) {a : F} (h : {v | B v v = 0} ∈ 𝓝 a) (u : F) : B u u = 0 := by
  have hc (v : F) : Filter.Tendsto (fun t : ℝ => a + t • v) (𝓝[>] (0:ℝ)) (𝓝 a) := by
    have h' : Continuous (fun t : ℝ => a + t • v) := by fun_prop
    simpa using (h'.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hvan (v : F) : ∀ᶠ t : ℝ in 𝓝[>] 0, B (a+t • v) (a+t • v) = 0 := hc v h
  obtain ⟨t,ht,hp,hm⟩ := (hpos.and ((hvan u).and (hvan (-u)))).exists
  have he : B a a = 0 := (show a ∈ {v | B v v = 0} from mem_of_mem_nhds h)
  change B (a+t • u) (a+t • u) = 0 at hp
  change B (a+t • (-u)) (a+t • (-u)) = 0 at hm
  simp only [map_add,map_smul,map_neg,LinearMap.add_apply,LinearMap.neg_apply,
    LinearMap.smul_apply,smul_eq_mul,he] at hp hm
  have h0 : (t*t) * B u u = 0 := by linarith only [hp,hm]
  exact (mul_eq_zero.mp h0).resolve_left (mul_ne_zero ht.ne' ht.ne')

end Open

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {j : ℕ}

/-- .                                                                               
                                                                                        
                                                                                          -/
theorem lifted_nhds (g : Module.Dual ℝ V) (π : V →ₗ[ℝ] (Fin j → ℝ)) {Z : Set V}
    (hg : ∀ v ∈ Z, g v = 1) {a : Fin j → ℝ} (ha : a ∈ interior (π '' Z)) :
    {z : ℝ × (Fin j → ℝ) | ∃ (u : V) (c : ℝ), u ∈ Z ∧ (g.prod π) (c • u) = z} ∈ 𝓝 (1,a) := by
  have hf : ContinuousAt (fun z : ℝ × (Fin j → ℝ) => z.1⁻¹ • z.2) (1,a) := by
    exact (continuous_fst.continuousAt.inv₀ one_ne_zero).smul continuous_snd.continuousAt
  have hm := hf.tendsto (show π '' Z ∈ 𝓝 ((1:ℝ)⁻¹ • a) by simpa using mem_interior_iff_mem_nhds.mp ha)
  have hne : ∀ᶠ z : ℝ × (Fin j → ℝ) in 𝓝 (1,a), z.1 ≠ 0 :=
    continuous_fst.continuousAt.eventually_ne (by simp)
  filter_upwards [hne, hm] with z hn hz
  obtain ⟨u,hu,he⟩ := hz
  refine ⟨u,z.1,hu,Prod.ext ?_ ?_⟩
  · change g (z.1 • u) = z.1
    simp [hg u hu]
  · change π (z.1 • u) = z.2
    rw [map_smul,he,smul_smul,mul_inv_cancel₀ hn,one_smul]

variable [FiniteDimensional ℝ V]

/-- .                                                                                    
                                                                          -/
theorem rank_span (B : LinearMap.BilinForm ℝ V) (g : Module.Dual ℝ V) (π : V →ₗ[ℝ] (Fin j → ℝ))
    {Z : Set V} (hg : ∀ v ∈ Z, g v = 1) (hz : ∀ v ∈ Z, B v v = 0) (ho : (interior (π '' Z)).Nonempty) :
    j+1 ≤ finrank ℝ (span ℝ Z) ∧ (j+2 ≤ finrank ℝ (span ℝ Z) ∨ ∀ u ∈ span ℝ Z, B u u = 0) := by
  let S := span ℝ Z
  let ψ := (g.prod π).domRestrict S
  obtain ⟨a,ha⟩ := ho
  have ho' := lifted_nhds g π hg ha
  have hsur : Function.Surjective ψ := by
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_nonempty_interior'
    refine ⟨(1,a), mem_interior_iff_mem_nhds.mpr ?_⟩
    filter_upwards [ho'] with z hz
    obtain ⟨u,c,hu,rfl⟩ := hz
    exact ⟨⟨c • u,S.smul_mem c (subset_span hu)⟩,rfl⟩
  have hr : finrank ℝ (ℝ × (Fin j → ℝ)) = j+1 := by simp [Module.finrank_prod,Nat.add_comm]
  have hle : j+1 ≤ finrank ℝ S := hr ▸ LinearMap.finrank_le_finrank_of_surjective hsur
  refine ⟨hle,?_⟩
  by_cases hge : j+2 ≤ finrank ℝ S
  · exact Or.inl hge
  · have heq : finrank ℝ S = finrank ℝ (ℝ × (Fin j → ℝ)) := by omega
    let L := LinearEquiv.ofBijective ψ ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).mpr hsur,hsur⟩
    let B' : LinearMap.BilinForm ℝ (ℝ × (Fin j → ℝ)) := (B.restrict S).compl₁₂ L.symm.toLinearMap L.symm.toLinearMap
    have hB : ∀ u, B' u u = 0 := self_zero_of_nhds B' (a := (1,a)) (by
      filter_upwards [ho'] with z h
      obtain ⟨u,c,hu,rfl⟩ := h
      let y : S := ⟨c • u,S.smul_mem _ (subset_span hu)⟩
      change B (L.symm (L y)) (L.symm (L y)) = 0
      rw [L.symm_apply_apply]
      change B (c • u) (c • u) = 0
      simp [hz u hu])
    right
    intro u hu
    have h := hB (L ⟨u,hu⟩)
    change B (L.symm (L ⟨u,hu⟩)) (L.symm (L ⟨u,hu⟩)) = 0 at h
    rwa [L.symm_apply_apply] at h

open QuadraticMap

/-- .                                                                               
                                                                                           -/
theorem polar_span_le {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {d e : ℕ} (he : e+1 < d) (Q : QuadraticForm ℝ V) (hd : finrank ℝ V = 2*d+2)
    (hp : sigPos Q = d+1) (hn : sigNeg Q = d+1) (g : Module.Dual ℝ V) (π : V →ₗ[ℝ] (Fin (2*d-e-1) → ℝ))
    {Z : Set V} (hg : ∀ v ∈ Z, g v = 1) (hz : ∀ v ∈ Z, Q v = 0) (ho : (interior (π '' Z)).Nonempty) :
    finrank ℝ (LinearMap.BilinForm.orthogonal (associated Q) (span ℝ Z)) ≤ e+1 := by
  let B : LinearMap.BilinForm ℝ V := associated Q
  let T := span ℝ Z
  have hs : ∀ v ∈ Z, B v v = 0 := by simpa only [B,QuadraticMap.associated_eq_self_apply] using hz
  obtain ⟨hle,hge⟩ := rank_span B g π hg hs ho
  have hnd : B.Nondegenerate := by
    have hsum := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := Q)
    exact Q.nondegenerate_associated_iff.mpr (Q.nondegenerate_iff_radical_eq_bot.mpr (Submodule.finrank_eq_zero.mp (by omega)))
  have hr := LinearMap.BilinForm.finrank_orthogonal hnd T
  change finrank ℝ (B.orthogonal T) ≤ e+1
  change 2*d-e-1+1 ≤ finrank ℝ T at hle
  rcases hge with h | h
  · change 2*d-e-1+2 ≤ finrank ℝ T at h
    omega
  · have hnon : ∀ v ∈ T, Q v ≤ 0 := fun v hv => by simpa only [B,QuadraticMap.associated_eq_self_apply] using (h v hv).le
    have hbad := QuadraticForm.sigPos_add_finrank_le_of_nonpos (Q := Q) (V := T) hnon
    omega

/-- .                                                                                 
                                                                                      
                                                                                    -/
theorem extend_readout {U V F : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
    [AddCommGroup F] [Module ℝ F] (A : U →ₗ[ℝ] V) (hA : Function.Injective A) (o : V)
    (g : Module.Dual ℝ V) {S : Set U} (hg : ∀ x ∈ S, g (o + A x) = 1) (π : U →ₗ[ℝ] F) :
    ∃ φ : V →ₗ[ℝ] F, ∀ x ∈ S, φ (o + A x) = π x := by
  obtain ⟨p,hp⟩ := A.exists_leftInverse_of_injective (ker_eq_bot.mpr hA)
  refine ⟨π.comp p - g.smulRight (π (p o)), ?_⟩
  intro x hx
  have hpx : p (A x) = x := LinearMap.congr_fun hp x
  rw [LinearMap.sub_apply,smulRight_apply,hg x hx,one_smul,LinearMap.comp_apply,map_add,map_add,hpx]
  abel

/-- .                                                                                     -/
theorem polar_span_affine {V U : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup U] [Module ℝ U] {d e : ℕ} (he : e+1 < d) (Q : QuadraticForm ℝ V)
    (hd : finrank ℝ V = 2*d+2) (hp : sigPos Q = d+1) (hn : sigNeg Q = d+1)
    (S : Set U) (o : V) (A : U →ₗ[ℝ] V) (hA : Function.Injective A) (g : Module.Dual ℝ V)
    (hg : ∀ x ∈ S, g (o+A x) = 1) (hz : ∀ x ∈ S, Q (o+A x) = 0)
    (π : U →ₗ[ℝ] (Fin (2*d-e-1) → ℝ)) (ho : (interior (π '' S)).Nonempty) :
    finrank ℝ (LinearMap.BilinForm.orthogonal (associated Q) (span ℝ ((fun x => o+A x) '' S))) ≤ e+1 := by
  obtain ⟨φ,hφ⟩ := extend_readout A hA o g hg π
  apply polar_span_le he Q hd hp hn g φ
  · rintro _ ⟨x,hx,rfl⟩; exact hg x hx
  · rintro _ ⟨x,hx,rfl⟩; exact hz x hx
  · rwa [Set.image_image,Set.image_congr hφ]

end Erdos1083.NormalizedSpan16
