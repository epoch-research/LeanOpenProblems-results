import Submission.Proof.Work.CoreSignature
import Submission.Proof.Work.DefiniteCore
import Submission.Proof.Work.NullAdjacency16
import Submission.Proof.Work.PolarCanonical5

/-! .                                                                

                                                                                    
                                                                           
-/

noncomputable section
namespace Erdos1083.NonNullInertia16
open Module (finrank)
open Submodule QuadraticMap
open NullAdjacency16 (proj)
open PolarClaims5 (Space RealCanon)

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

abbrev polarSpace (Q : QuadraticForm ℝ E) (K : Submodule ℝ E) := DefiniteCore.W (associated Q) K

private def negateGood {B : LinearMap.BilinForm ℝ E} (H : QuadricCore.Good B) :
    QuadricCore.Good (-B) where
  e := H.e
  f := -H.f
  z := H.z
  ee := by simp [H.ee]
  ff := by simp [H.ff]
  ef := by simp [H.ef]
  ez := by simp [H.ez]
  fz := by simp [H.fz]
  zz := by simpa using H.zz

/-- .                                                                             -/
theorem carrier_neg (B : LinearMap.BilinForm ℝ E) :
    QuadricCore.Carrier (-B) = QuadricCore.Carrier B := by
  have one (C : LinearMap.BilinForm ℝ E) (t : ℕ) (J : Submodule ℝ E)
      (h : QuadricCore.Carrier C t J) : QuadricCore.Carrier (-C) t J := by
    rcases h with ⟨hn, hr⟩ | ⟨⟨G⟩, hr⟩
    · exact Or.inl ⟨fun x hx y hy => by simp [hn x hx y hy], hr⟩
    · exact Or.inr ⟨⟨negateGood G⟩, hr⟩
  funext t J
  apply propext
  refine ⟨fun h => ?_, one B t J⟩
  have h' := one (-B) t J h
  have hBB : -(-B) = B := by ext x y; exact _root_.neg_neg (B x y)
  rwa [hBB] at h'

/-- .                                                                     -/
theorem realCanon_neg {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (Q : QuadraticForm ℝ V) : RealCanon (associated (-Q)) = RealCanon (associated Q) := by
  rw [map_neg]
  exact carrier_neg _

/-- .                                                                        -/
theorem radical_neg (Q : QuadraticForm ℝ E) : (-Q).radical = Q.radical := by
  rw [radical_eq_ker_associated, radical_eq_ker_associated, map_neg, LinearMap.ker_neg]

private theorem restr_toQuad (Q : QuadraticForm ℝ E) (K : Submodule ℝ E) :
    (LinearMap.BilinForm.restrict (associated Q) K).toQuadraticMap = Q.restrict K :=
  QuadraticMap.ext fun x => Q.associated_eq_self_apply ℝ x.val

variable [FiniteDimensional ℝ E] {Q : QuadraticForm ℝ E} {K U : Submodule ℝ E} {e d : ℕ}

theorem split_nondegenerate (hd : finrank ℝ E = 2*d+2) (hp : sigPos Q = d+1)
    (hn : sigNeg Q = d+1) : (associated Q).Nondegenerate := by
  have hsum := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := Q)
  exact Q.nondegenerate_associated_iff.mpr <| Q.nondegenerate_iff_radical_eq_bot.mpr <|
    Submodule.finrank_eq_zero.mp (by omega)

/-- .                                                                      -/
theorem split_inertia (he : e ≤ d) (hd : finrank ℝ E = 2*d+2) (hp : sigPos Q = d+1)
    (hn : sigNeg Q = d+1) (hK : finrank ℝ K = e+1) :
    let W := polarSpace Q K
    finrank ℝ W = d-e+d+1 ∧
    sigPos (Q.restrict W) = d-e + sigNeg (Q.restrict K) ∧
    sigNeg (Q.restrict W) = d-e + sigPos (Q.restrict K) ∧
    finrank ℝ (Q.restrict W).radical = finrank ℝ (Q.restrict K).radical := by
  let B : LinearMap.BilinForm ℝ E := associated Q
  have hs : B.IsSymm := ⟨QuadraticMap.associated_isSymm ℝ Q⟩
  have hnd : B.Nondegenerate := split_nondegenerate hd hp hn
  have hB : B.toQuadraticMap = Q := Q.toQuadraticMap_associated ℝ
  obtain ⟨hP,hN⟩ := CoreSignature.split_perp B K (a := d-e) hs hnd
    (by rw [hB,hp]; omega) (by rw [hB,hn]; omega) hK
  have hD := LinearMap.BilinForm.finrank_orthogonal hnd K
  have hD' : finrank ℝ (polarSpace Q K) = d-e+d+1 := by change finrank ℝ (B.orthogonal K) = _; omega
  simp only [CoreSignature.idx,CoreSignature.negIdx,B,restr_toQuad] at hP hN
  change sigPos (Q.restrict (polarSpace Q K)) = _ at hP
  change sigNeg (Q.restrict (polarSpace Q K)) = _ at hN
  refine ⟨hD',hP,hN,?_⟩
  have h₁ := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := Q.restrict K)
  have h₂ := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := Q.restrict (polarSpace Q K))
  omega

/-- .                                                                        
                                                                                   -/
theorem not_null_core {B : LinearMap.BilinForm ℝ E} (hs : B.IsSymm) (hle : K ≤ U)
    (hcod : finrank ℝ U = finrank ℝ K + 1) (hU : Nonempty (QuadricCore.Good (B.restrict U))) :
    ¬ QuadricCore.TotallyNull B K := by
  let S := K.submoduleOf U
  have hr : finrank ℝ S = finrank ℝ K := (submoduleOfEquivOfLe hle).finrank_eq (R := ℝ)
  have htop : S ≠ ⊤ := by
    intro h
    rw [h,finrank_top] at hr
    omega
  obtain ⟨l,hl,hle'⟩ := S.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr htop)
  have hdim := QuadricCore.ker_finrank_of_ne_zero hl
  have hh : S = l.ker := eq_of_le_of_finrank_eq hle' (by omega)
  intro hnull
  have hz : QuadricCore.TotallyNull (B.restrict U) l.ker := by
    rw [← hh]
    exact fun x hx y hy => hnull x hx y hy
  obtain ⟨G⟩ := hU
  have h3 := G.finrank_range_ge (hs.restrict U)
  have h2 := QuadricCore.rank_le_two_of_null_kernel (B.restrict U) l hl hz
  omega

/-- .                                                                       -/
theorem core_radical_le (hK : finrank ℝ K = e+1) (h : ¬ QuadricCore.TotallyNull (associated Q) K) :
    finrank ℝ (Q.restrict K).radical ≤ e := by
  have hr := CoreSignature.radical_restrict_rank (associated Q) K ⟨QuadraticMap.associated_isSymm ℝ Q⟩
  rw [restr_toQuad] at hr
  have hlt : K ⊓ polarSpace Q K < K := by
    refine lt_of_le_of_ne inf_le_left (fun hh => h ?_)
    have ha : K ≤ polarSpace Q K := inf_eq_left.mp hh
    exact fun x hx y hy => ha hy x hx
  have hdim := Submodule.finrank_lt_finrank_of_lt hlt
  change finrank ℝ (K ⊓ polarSpace Q K : Submodule ℝ E) < _ at hdim
  change finrank ℝ (Q.restrict K).radical = finrank ℝ (K ⊓ polarSpace Q K : Submodule ℝ E) at hr
  omega

/-- .                                                                                   -/
theorem inertia_cases (he : e ≤ d) (hd : finrank ℝ E = 2*d+2) (hp : sigPos Q = d+1)
    (hn : sigNeg Q = d+1) (hK : finrank ℝ K = e+1) (h : ¬ QuadricCore.TotallyNull (associated Q) K) :
    let A := Q.restrict (polarSpace Q K)
    let r := finrank ℝ A.radical
    r ≤ e ∧ (d-e < min (sigPos A) (sigNeg A) ∨
      (sigNeg (Q.restrict K) = 0 ∧ sigPos A = d-e ∧ sigNeg A = d+1-r) ∨
      (sigPos (Q.restrict K) = 0 ∧ sigPos (-A) = d-e ∧ sigNeg (-A) = d+1-r)) := by
  obtain ⟨_,hP,hN,hr⟩ := split_inertia he hd hp hn hK
  dsimp only
  have hr' := core_radical_le hK h
  have hsum := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := Q.restrict K)
  refine ⟨hr.le.trans hr',?_⟩
  by_cases hnz : sigNeg (Q.restrict K) = 0
  · exact Or.inr (Or.inl ⟨hnz,by omega,by omega⟩)
  by_cases hpz : sigPos (Q.restrict K) = 0
  · simp only [sigPos_neg,sigNeg_neg]
    exact Or.inr (Or.inr ⟨hpz,by omega,by omega⟩)
  exact Or.inl (lt_min (by omega) (by omega))

/-- .                                                                               
                                                          -/
theorem nonpos_of_sigPos_zero (h : sigPos Q = 0) (x : E) : Q x ≤ 0 := by
  by_contra! hx
  have hx0 : x ≠ 0 := fun he => by simp [he] at hx
  have hline : (Q.restrict (ℝ ∙ x)).PosDef := by
    rintro ⟨v,hv⟩ hne
    obtain ⟨c,rfl⟩ := mem_span_singleton.mp hv
    have hc : c ≠ 0 := fun h0 => hne (Subtype.ext (by simp [h0]))
    change 0 < Q (c • x)
    rw [QuadraticMap.map_smul]
    exact mul_pos (mul_self_pos.mpr hc) hx
  have hl := le_sigPos_of_posDef Q hline
  rw [finrank_span_singleton hx0,h] at hl
  omega

theorem nonneg_of_sigNeg_zero (h : sigNeg Q = 0) (x : E) : 0 ≤ Q x :=
  neg_nonpos.mp (nonpos_of_sigPos_zero (Q := -Q) h x)

omit [FiniteDimensional ℝ E] in
/-- .                                                                         -/
theorem signed_vectors {B : LinearMap.BilinForm ℝ E} (hs : B.IsSymm)
    (hU : Nonempty (QuadricCore.Good (B.restrict U))) :
    (∃ v ∈ U, B v v < 0) ∧ (∃ v ∈ U, 0 < B v v) := by
  obtain ⟨H⟩ := hU
  let C := B.restrict U
  have hfe := H.fe (hs.restrict U)
  refine ⟨⟨(H.e-H.f : U).val,(H.e-H.f : U).property,?_⟩,
    ⟨(H.e+H.f : U).val,(H.e+H.f : U).property,?_⟩⟩
  · change C (H.e-H.f) (H.e-H.f) < 0
    simp only [C,map_sub,LinearMap.sub_apply,H.ee,H.ff,H.ef,hfe]
    norm_num
  · change 0 < C (H.e+H.f) (H.e+H.f)
    simp only [C,map_add,LinearMap.add_apply,H.ee,H.ff,H.ef,hfe]
    norm_num

/-- .                                                                             
                                                                                 -/
private theorem decompose_row (hnd : (associated Q).Nondegenerate)
    (hkill : U.map (proj (associated Q) K) ≤ (Q.restrict (polarSpace Q K)).radical.dualAnnihilator)
    {v : E} (hv : v ∈ U) :
    ∃ (k : K) (w : polarSpace Q K),
      Q v = Q.restrict K k + Q.restrict (polarSpace Q K) w ∧
      associated (Q.restrict (polarSpace Q K)) w ∈ U.map (proj (associated Q) K) := by
  let B : LinearMap.BilinForm ℝ E := associated Q
  let W := polarSpace Q K
  have hs : B.IsSymm := ⟨QuadraticMap.associated_isSymm ℝ Q⟩
  have hrad : (Q.restrict W).radical = DefiniteCore.FW B K := by
    rw [← restr_toQuad]
    exact DefiniteCore.radical_restrict_W B K hs hnd
  have hann := hkill (mem_map_of_mem hv (f := proj B K))
  change DefiniteCore.test B K v ∈ (Q.restrict W).radical.dualAnnihilator at hann
  rw [hrad] at hann
  obtain ⟨k,w,hw⟩ := (DefiniteCore.mem_orthogonal_F_iff B K hs hnd v).mp
    ((DefiniteCore.test_mem_annihilator_iff B K hs v).mp hann)
  have ht := (DefiniteCore.test_eq_iff_decomposition B K hs hnd v w).mpr ⟨k,hw⟩
  refine ⟨k,w,?_,⟨v,hv,ht⟩⟩
  rw [hw]
  simpa only [B,QuadraticMap.toQuadraticMap_associated,restr_toQuad] using
    DefiniteCore.quadratic_add B K hs k w

/-- .                                                                             
                                                                                  -/
theorem neg_rep_of_sigNeg_zero (hnd : (associated Q).Nondegenerate)
    (hz : sigNeg (Q.restrict K) = 0)
    (hU : Nonempty (QuadricCore.Good (LinearMap.BilinForm.restrict (associated Q) U)))
    (hkill : U.map (proj (associated Q) K) ≤ (Q.restrict (polarSpace Q K)).radical.dualAnnihilator) :
    ∃ w : polarSpace Q K, Q.restrict (polarSpace Q K) w < 0 ∧
      associated (Q.restrict (polarSpace Q K)) w ∈ U.map (proj (associated Q) K) := by
  obtain ⟨v,hv,hn⟩ := (signed_vectors ⟨QuadraticMap.associated_isSymm ℝ Q⟩ hU).1
  obtain ⟨k,w,he,hm⟩ := decompose_row hnd hkill hv
  rw [QuadraticMap.associated_eq_self_apply,he] at hn
  exact ⟨w, (le_add_of_nonneg_left (nonneg_of_sigNeg_zero hz k)).trans_lt hn, hm⟩

/-- .                                                                              
                                                                                        -/
theorem neg_rep_of_sigPos_zero (hnd : (associated Q).Nondegenerate)
    (hz : sigPos (Q.restrict K) = 0)
    (hU : Nonempty (QuadricCore.Good (LinearMap.BilinForm.restrict (associated Q) U)))
    (hkill : U.map (proj (associated Q) K) ≤ (Q.restrict (polarSpace Q K)).radical.dualAnnihilator) :
    let A := Q.restrict (polarSpace Q K)
    ∃ w : polarSpace Q K, (-A) w < 0 ∧ associated (-A) w ∈ U.map (proj (associated Q) K) := by
  obtain ⟨v,hv,hp⟩ := (signed_vectors ⟨QuadraticMap.associated_isSymm ℝ Q⟩ hU).2
  obtain ⟨k,w,he,hm⟩ := decompose_row hnd hkill hv
  rw [QuadraticMap.associated_eq_self_apply,he] at hp
  refine ⟨w,neg_lt_zero.mpr (hp.trans_le (add_le_of_nonpos_left (nonpos_of_sigPos_zero hz k))),?_⟩
  rw [map_neg]
  exact (U.map _).neg_mem hm

/-- .                                                                             
                                                                                    
                                                                      -/
theorem star_cases {X : Finset (Space E)} (he : e ≤ d) (hd : finrank ℝ E = 2*d+2)
    (hp : sigPos Q = d+1) (hn : sigNeg Q = d+1) (hK : finrank ℝ K = e+1)
    (hne : X.Nonempty) (hcar : ∀ U ∈ X, QuadricCore.Carrier (associated Q) e U)
    (hstar : ∀ U ∈ X, K ≤ U ∧ finrank ℝ U = e+2) :
    let W := polarSpace Q K
    let A := Q.restrict W
    let r := finrank ℝ A.radical
    r ≤ e ∧ (d-e < min (sigPos A) (sigNeg A) ∨
      ∃ T : QuadraticForm ℝ W, (T = A ∨ T = -A) ∧ T.radical = A.radical ∧
        sigPos T = d-e ∧ sigNeg T = d+1-r ∧
        ∀ U ∈ X, U.map (proj (associated Q) K) ≤ T.radical.dualAnnihilator →
          ∃ w : W, T w < 0 ∧ associated T w ∈ U.map (proj (associated Q) K)) := by
  let B : LinearMap.BilinForm ℝ E := associated Q
  have hgood (U) (hu : U ∈ X) : Nonempty (QuadricCore.Good (B.restrict U)) := by
    obtain ⟨_,hr⟩ | hgood := hcar U hu
    · have h' := (hstar U hu).2
      omega
    · exact hgood.1
  obtain ⟨U₀,hu⟩ := hne
  have hstar' := hstar U₀ hu
  have hnon := not_null_core (B := B) ⟨QuadraticMap.associated_isSymm ℝ Q⟩ hstar'.1
    (by omega) (hgood _ hu)
  obtain ⟨hr,hs | ⟨hz,hP,hN⟩ | ⟨hz,hP,hN⟩⟩ := inertia_cases he hd hp hn hK hnon
  · exact ⟨hr, Or.inl hs⟩
  · exact ⟨hr, Or.inr ⟨_,Or.inl rfl,rfl,hP,hN, fun U hU hk =>
      neg_rep_of_sigNeg_zero (split_nondegenerate hd hp hn) hz (hgood U hU) hk⟩⟩
  · refine ⟨hr, Or.inr ⟨_,Or.inr rfl,radical_neg _,hP,hN, fun U hU hk => ?_⟩⟩
    rw [radical_neg] at hk
    exact neg_rep_of_sigPos_zero (split_nondegenerate hd hp hn) hz (hgood U hU) hk

end Erdos1083.NonNullInertia16
