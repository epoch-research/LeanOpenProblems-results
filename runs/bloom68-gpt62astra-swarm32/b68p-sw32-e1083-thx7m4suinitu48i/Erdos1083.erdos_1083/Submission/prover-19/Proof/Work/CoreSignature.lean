import Mathlib.LinearAlgebra.QuadraticForm.Signature
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! .                                                                   

                                                                      
                                                                    
                                                                     
-/

noncomputable section
namespace Erdos1083.CoreSignature
open LinearMap (BilinForm)
open Module (finrank)

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
variable (B : BilinForm ℝ E) (K : Submodule ℝ E)

abbrev idx := sigPos (B.restrict K).toQuadraticMap
abbrev negIdx := sigNeg (B.restrict K).toQuadraticMap

/-- .                                                               -/
theorem radical_eq_ker (hs : B.IsSymm) : B.toQuadraticMap.radical = B.ker := by
  rw [QuadraticMap.radical_eq_ker_associated]
  exact congrArg LinearMap.ker (QuadraticMap.associated_left_inverse ℝ hs.eq)

/-- .                                                                             -/
theorem radical_restrict_map (hs : B.IsSymm) :
    (B.restrict K).toQuadraticMap.radical.map K.subtype = K ⊓ B.orthogonal K := by
  rw [radical_eq_ker _ (hs.restrict K)]
  ext x
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨v.property, fun y hy ↦ hs.isRefl _ _ (LinearMap.congr_fun
      (LinearMap.mem_ker.mp hv) (⟨y, hy⟩ : K))⟩
  · rintro ⟨hx, ho⟩
    refine ⟨⟨x, hx⟩, LinearMap.mem_ker.mpr ?_, rfl⟩
    ext y
    exact hs.isRefl _ _ (ho y y.property)

private theorem orth_ker_le (hs : B.IsSymm) : B.ker ≤ B.orthogonal K := by
  intro z hz w _
  exact hs.isRefl _ _ (LinearMap.congr_fun (LinearMap.mem_ker.mp hz) w)

section Finite
variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem radical_restrict_rank (hs : B.IsSymm) :
    finrank ℝ (B.restrict K).toQuadraticMap.radical = finrank ℝ (K ⊓ B.orthogonal K : Submodule ℝ E) := by
  rw [← radical_restrict_map B K hs, Submodule.finrank_map_subtype_eq]

theorem double_orthogonal (hs : B.IsSymm) : B.orthogonal (B.orthogonal K) = K ⊔ B.ker := by
  apply (Submodule.eq_of_le_of_finrank_le (sup_le (BilinForm.le_orthogonal_orthogonal hs.isRefl)
    (orth_ker_le B (B.orthogonal K) hs)) _).symm
  have h₁ := BilinForm.finrank_add_finrank_orthogonal' (B := B) K
  have h₂ := BilinForm.finrank_add_finrank_orthogonal' (B := B) (B.orthogonal K)
  rw [inf_eq_right.mpr (orth_ker_le B K hs)] at h₂
  have h₃ := Submodule.finrank_sup_add_finrank_inf_eq K B.ker
  omega

theorem radical_perp_map (hs : B.IsSymm) :
    (B.restrict (B.orthogonal K)).toQuadraticMap.radical.map (B.orthogonal K).subtype =
      (K ⊓ B.orthogonal K) ⊔ B.ker := by
  rw [radical_restrict_map _ _ hs, double_orthogonal B K hs]
  apply le_antisymm
  · intro x hx
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hx.2
    exact Submodule.mem_sup.mpr ⟨a, ⟨ha, by
      have hd := (B.orthogonal K).sub_mem hx.1 (orth_ker_le B K hs hb)
      rwa [← hab, add_sub_cancel_right] at hd⟩, b, hb, hab⟩
  · exact le_inf (sup_le inf_le_right (orth_ker_le B K hs))
      (sup_le_sup_right inf_le_left B.ker)

/-- .                                                                                  -/
theorem radical_perp_rank (hs : B.IsSymm) :
    finrank ℝ (B.restrict (B.orthogonal K)).toQuadraticMap.radical +
      finrank ℝ (K ⊓ B.ker : Submodule ℝ E) =
      finrank ℝ (K ⊓ B.orthogonal K : Submodule ℝ E) + finrank ℝ B.ker := by
  have hr := Submodule.finrank_sup_add_finrank_inf_eq (K ⊓ B.orthogonal K) B.ker
  rw [inf_assoc, inf_eq_right.mpr (orth_ker_le B K hs), ← radical_perp_map B K hs,
    Submodule.finrank_map_subtype_eq] at hr
  exact hr

/-- .                                                                   -/
private theorem exists_positive (K : Submodule ℝ E) :
    ∃ A : Submodule ℝ E, A ≤ K ∧ finrank ℝ A = idx B K ∧ ∀ x ∈ A, x ≠ 0 → 0 < B x x := by
  obtain ⟨V, hd, hp⟩ := exists_finrank_eq_sigPos_and_posDef (B.restrict K).toQuadraticMap
  refine ⟨V.map K.subtype, ?_, (Submodule.finrank_map_subtype_eq _ _).trans hd, ?_⟩
  · rintro _ ⟨v, _, rfl⟩; exact v.property
  · rintro _ ⟨u, hu, rfl⟩ hn
    exact hp ⟨u, hu⟩ (fun h ↦ hn <| congrArg (fun z : V ↦ ((z : K) : E)) h)

private theorem rank_sup_of_disjoint {A C : Submodule ℝ E} (hd : Disjoint A C) :
    finrank ℝ (A ⊔ C : Submodule ℝ E) = finrank ℝ A + finrank ℝ C := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq A C
  have h₀ : finrank ℝ ↥(A ⊓ C : Submodule ℝ E) = 0 :=
    (congrArg (fun U : Submodule ℝ E ↦ finrank ℝ U) hd.eq_bot).trans (finrank_bot ℝ E)
  omega

/-- .                                                                            
                                                                      -/
private theorem inertia_le (hs : B.IsSymm) :
    sigNeg B.toQuadraticMap + idx B K + idx B (B.orthogonal K) +
      finrank ℝ (B.restrict (B.orthogonal K)).toQuadraticMap.radical ≤ finrank ℝ E := by
  let W := B.orthogonal K
  let F := W ⊓ B.orthogonal W
  obtain ⟨A, hA, dA, hposA⟩ := exists_positive B K
  obtain ⟨C, hC, dC, hposC⟩ := exists_positive B W
  have hzAC (a : E) (ha : a ∈ A) (c : E) (hc : c ∈ C) : B a c = 0 := hC hc a (hA ha)
  have dis : Disjoint A C := Submodule.disjoint_def.mpr fun x hx hy ↦
    by_contra fun hn ↦ (hposA x hx hn).ne' (hzAC x hx x hy)
  have pos (x : E) (hx : x ∈ A ⊔ C) (hn : x ≠ 0) : 0 < B x x := by
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hx
    have h := hzAC u hu v hv
    have h' := hs.isRefl _ _ h
    simp only [map_add, LinearMap.add_apply, h, h', add_zero, zero_add]
    rcases eq_or_ne u 0 with rfl | hnu
    · simpa using hposC v hv (by simpa using hn)
    · rcases eq_or_ne v 0 with rfl | hnv
      · simpa using hposA u hu hnu
      · exact add_pos (hposA u hu hnu) (hposC v hv hnv)
  have hz (u : E) (hu : u ∈ A ⊔ C) (f : E) (hf : f ∈ F) : B u f = 0 := by
    obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.mp hu
    rw [BilinForm.add_left, hf.1 a (hA ha), hf.2 c (hC hc), zero_add]
  have zer (f : E) (hf : f ∈ F) : B f f = 0 := hf.2 f hf.1
  have disF : Disjoint (A ⊔ C) F := Submodule.disjoint_def.mpr fun x hx hy ↦
    by_contra fun hn ↦ (pos x hx hn).ne' (zer x hy)
  have hnneg (x : E) (hx : x ∈ (A ⊔ C) ⊔ F) : 0 ≤ B x x := by
    obtain ⟨u, hu, f, hf, rfl⟩ := Submodule.mem_sup.mp hx
    have h := hz u hu f hf
    simp only [map_add, LinearMap.add_apply, h, hs.isRefl _ _ h, zer f hf, add_zero]
    rcases eq_or_ne u 0 with rfl | hne
    · simp
    · exact (pos u hu hne).le
  have hdim := QuadraticForm.sigPos_add_finrank_le_of_nonpos
    (Q := -B.toQuadraticMap) (V := (A ⊔ C) ⊔ F) (fun x hx ↦ neg_nonpos.mpr (hnneg x hx))
  rw [sigPos_neg, rank_sup_of_disjoint disF, rank_sup_of_disjoint dis, dA, dC] at hdim
  rw [radical_restrict_rank B W hs]
  dsimp only [W, F] at *
  omega
omit [FiniteDimensional ℝ E] in
private theorem perp_neg (K : Submodule ℝ E) : (-B).orthogonal K = B.orthogonal K := by
  ext x
  simp only [BilinForm.mem_orthogonal_iff, LinearMap.neg_apply, neg_eq_zero]

omit [FiniteDimensional ℝ E] in
private theorem restr_neg (K : Submodule ℝ E) : (-B).restrict K = -(B.restrict K) := by
  ext; rfl

private theorem pos_perp_le (hs : B.IsSymm) :
    idx B K + idx B (B.orthogonal K) + finrank ℝ (K ⊓ B.orthogonal K : Submodule ℝ E) ≤
      sigPos B.toQuadraticMap + finrank ℝ (K ⊓ B.ker : Submodule ℝ E) := by
  have hh := inertia_le B K hs
  have hr := radical_perp_rank B K hs
  have ht := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := B.toQuadraticMap)
  rw [radical_eq_ker B hs] at ht
  omega

/-- .                                                                                         -/
theorem inertia_perp (hs : B.IsSymm) :
    idx B K + idx B (B.orthogonal K) + finrank ℝ (K ⊓ B.orthogonal K : Submodule ℝ E) =
      sigPos B.toQuadraticMap + finrank ℝ (K ⊓ B.ker : Submodule ℝ E) ∧
    negIdx B K + negIdx B (B.orthogonal K) + finrank ℝ (K ⊓ B.orthogonal K : Submodule ℝ E) =
      sigNeg B.toQuadraticMap + finrank ℝ (K ⊓ B.ker : Submodule ℝ E) := by
  have h := pos_perp_le B K hs
  have h' := pos_perp_le (-B) K hs.neg
  rw [perp_neg B K, LinearMap.ker_neg, idx, idx, restr_neg, restr_neg] at h'
  simp only [LinearMap.BilinMap.toQuadraticMap_neg, sigPos_neg] at h'
  have hr := radical_perp_rank B K hs
  have hK := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := (B.restrict K).toQuadraticMap)
  have hW := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := (B.restrict (B.orthogonal K)).toQuadraticMap)
  rw [radical_restrict_rank B K hs] at hK
  have hc := BilinForm.finrank_add_finrank_orthogonal' (B := B) K
  have h₁ := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := B.toQuadraticMap)
  rw [radical_eq_ker B hs] at h₁
  dsimp only [idx, negIdx] at *
  constructor <;> omega

/-- .                                                                                     
                                                                                   -/
theorem inertia_perp_nondegenerate (hs : B.IsSymm) (hd : B.Nondegenerate) :
    idx B K + idx B (B.orthogonal K) + finrank ℝ (K ⊓ B.orthogonal K : Submodule ℝ E) =
      sigPos B.toQuadraticMap ∧
    negIdx B K + negIdx B (B.orthogonal K) + finrank ℝ (K ⊓ B.orthogonal K : Submodule ℝ E) =
      sigNeg B.toQuadraticMap := by
  have h₀ : finrank ℝ (K ⊓ B.ker : Submodule ℝ E) = 0 := by
    rw [hd.ker_eq_bot, inf_bot_eq, finrank_bot]
  simpa only [h₀, add_zero] using inertia_perp B K hs

/-- .                                                                       -/
theorem inertia_perp_add_finrank (hs : B.IsSymm) :
    idx B (B.orthogonal K) + finrank ℝ K =
      sigPos B.toQuadraticMap + negIdx B K + finrank ℝ (K ⊓ B.ker : Submodule ℝ E) ∧
    negIdx B (B.orthogonal K) + finrank ℝ K =
      sigNeg B.toQuadraticMap + idx B K + finrank ℝ (K ⊓ B.ker : Submodule ℝ E) := by
  obtain ⟨hp, hn⟩ := inertia_perp B K hs
  have hsK := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := (B.restrict K).toQuadraticMap)
  change idx B K + negIdx B K + _ = _ at hsK
  rw [radical_restrict_rank B K hs] at hsK
  constructor <;> omega

/-- .                                                                                      
                                                                     -/
theorem indices_restrict_codim (hs : B.IsSymm) :
    sigPos B.toQuadraticMap + finrank ℝ B.ker + finrank ℝ K ≤
      idx B K + finrank ℝ E + finrank ℝ (K ⊓ B.ker : Submodule ℝ E) ∧
    sigNeg B.toQuadraticMap + finrank ℝ B.ker + finrank ℝ K ≤
      negIdx B K + finrank ℝ E + finrank ℝ (K ⊓ B.ker : Submodule ℝ E) := by
  obtain ⟨hp, hn⟩ := inertia_perp B K hs
  have hsW := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := (B.restrict (B.orthogonal K)).toQuadraticMap)
  change idx B (B.orthogonal K) + negIdx B (B.orthogonal K) + _ = _ at hsW
  have hr := radical_perp_rank B K hs
  have hc := BilinForm.finrank_add_finrank_orthogonal' (B := B) K
  constructor <;> omega

/-- .                                                                                       -/
theorem split_perp {a e : ℕ} (hs : B.IsSymm) (hd : B.Nondegenerate)
    (hp : sigPos B.toQuadraticMap = a + e) (hn : sigNeg B.toQuadraticMap = a + e)
    (hr : finrank ℝ K = e) :
    idx B (B.orthogonal K) = a + negIdx B K ∧
      negIdx B (B.orthogonal K) = a + idx B K := by
  obtain ⟨hp', hn'⟩ := inertia_perp_add_finrank B K hs
  have h₀ : finrank ℝ (K ⊓ B.ker : Submodule ℝ E) = 0 := by rw [hd.ker_eq_bot, inf_bot_eq, finrank_bot]
  omega

private theorem sigPos_comp_le {M N : Type*} [AddCommGroup M] [Module ℝ M]
    [FiniteDimensional ℝ M] [AddCommGroup N] [Module ℝ N] [FiniteDimensional ℝ N]
    (Q : QuadraticForm ℝ N) (f : M →ₗ[ℝ] N) : sigPos (Q.comp f) ≤ sigPos Q := by
  obtain ⟨V, hr, hp⟩ := exists_finrank_eq_sigPos_and_posDef (Q.comp f)
  have hi : Function.Injective (f.domRestrict V) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    by_contra hn
    have h := hp x hn
    change 0 < Q (f x) at h
    have hx' : f x = 0 := LinearMap.mem_ker.mp hx
    simp [hx'] at h
  have hp' : (Q.restrict (V.map f)).PosDef := by
    rintro ⟨_, x, hx, rfl⟩ hn
    exact hp ⟨x, hx⟩ (fun h ↦ hn <| Subtype.ext <| by
      simpa using congrArg (fun u : V ↦ f u) h)
  rw [← hr, ← LinearMap.finrank_range_of_inj hi, LinearMap.range_domRestrict]
  exact le_sigPos_of_posDef Q hp'

/-- .                                                                                           -/
theorem indices_comp_surjective {M N : Type*} [AddCommGroup M] [Module ℝ M]
    [FiniteDimensional ℝ M] [AddCommGroup N] [Module ℝ N] [FiniteDimensional ℝ N]
    (Q : QuadraticForm ℝ N) (f : M →ₗ[ℝ] N) (hf : Function.Surjective f) :
    sigPos (Q.comp f) = sigPos Q ∧ sigNeg (Q.comp f) = sigNeg Q := by
  have aux (q : QuadraticForm ℝ N) : sigPos (q.comp f) = sigPos q := by
    apply (sigPos_comp_le q f).antisymm
    obtain ⟨g, hg⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hf)
    have hh : (q.comp f).comp g = q := by
      ext x
      exact congrArg q (LinearMap.congr_fun hg x)
    calc
      sigPos q = sigPos ((q.comp f).comp g) := congrArg sigPos hh.symm
      _ ≤ _ := sigPos_comp_le (q.comp f) g
  exact ⟨aux Q, aux (-Q)⟩

/-- .                                                                                       
                                                                            -/
theorem inertia_quotient (Q : QuadraticForm ℝ E) {L : Submodule ℝ E} (hL : L ≤ Q.radical) :
    sigPos (Q.lift L hL) = sigPos Q ∧ sigNeg (Q.lift L hL) = sigNeg Q ∧
      finrank ℝ (Q.lift L hL).radical + finrank ℝ L = finrank ℝ Q.radical := by
  obtain ⟨hp, hn⟩ := indices_comp_surjective (Q.lift L hL) L.mkQ L.mkQ_surjective
  change sigPos Q = _ at hp
  change sigNeg Q = _ at hn
  have h₁ := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := Q.lift L hL)
  have h₂ := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := Q)
  have := L.finrank_quotient_add_finrank
  exact ⟨hp.symm, hn.symm, by omega⟩

omit [FiniteDimensional ℝ E] in
private theorem null_le_perp (hs : B.IsSymm) (hz : ∀ v ∈ K, B v v = 0) : K ≤ B.orthogonal K := by
  intro v hv w hw
  have hh := hz (w + v) (K.add_mem hw hv)
  simp only [map_add, LinearMap.add_apply, hz w hw, hz v hv, zero_add, add_zero, hs.eq w v] at hh
  rw [hs.eq w v]
  linarith

omit [FiniteDimensional ℝ E] in
/-- .                                                           -/
theorem submoduleOf_le_radical (hs : B.IsSymm) :
    K.submoduleOf (B.orthogonal K) ≤ (B.restrict (B.orthogonal K)).toQuadraticMap.radical := by
  rw [radical_eq_ker _ (hs.restrict _)]
  intro x hx
  apply LinearMap.mem_ker.mpr
  ext w
  exact w.property x hx

/-- .                                                                                       
                                                                                       -/
theorem inertia_null_quotient (hs : B.IsSymm) (hz : ∀ v ∈ K, B v v = 0) :
    let S := K.submoduleOf (B.orthogonal K)
    let Q' := (B.restrict (B.orthogonal K)).toQuadraticMap.lift S (submoduleOf_le_radical B K hs)
    sigPos Q' + finrank ℝ K = sigPos B.toQuadraticMap + finrank ℝ (K ⊓ B.ker : Submodule ℝ E) ∧
    sigNeg Q' + finrank ℝ K = sigNeg B.toQuadraticMap + finrank ℝ (K ⊓ B.ker : Submodule ℝ E) ∧
    finrank ℝ Q'.radical + finrank ℝ (K ⊓ B.ker : Submodule ℝ E) = finrank ℝ B.ker := by
  dsimp only
  have hKW := null_le_perp B K hs hz
  have hK := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := (B.restrict K).toQuadraticMap)
  rw [radical_restrict_rank B K hs, inf_eq_left.mpr hKW] at hK
  have hr := radical_perp_rank B K hs
  rw [inf_eq_left.mpr hKW] at hr
  obtain ⟨hp, hn⟩ := inertia_perp_add_finrank B K hs
  obtain ⟨hp', hn', hr'⟩ := inertia_quotient _ (submoduleOf_le_radical B K hs)
  have hm := (Submodule.submoduleOfEquivOfLe hKW).finrank_eq (R := ℝ)
  dsimp only [idx, negIdx] at *
  omega

end Finite
end Erdos1083.CoreSignature
