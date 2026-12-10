import Submission.Proof.QSec17Algebra

/-! .                                  

                                                                                 
                                                                                   
                                                                                  
                                              
-/
noncomputable section
namespace Erdos1083.QuadSec17
open MvPolynomial Module LinearMap Submodule

variable {K V U σ ι : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup U] [Module K U]

theorem SectionCondition.exists_nonnull {B : LinearMap.BilinForm K V} (h : SectionCondition B) :
    ∃ z : V, B z z ≠ 0 := by
  obtain ⟨e,v,_,hv⟩ := h.regular
  obtain ⟨z,_,hz⟩ := h.nonflat (B e) (fun h ↦ hv (DFunLike.congr_fun h v))
  exact ⟨z,hz⟩

theorem SectionCondition.comap_equiv {B : LinearMap.BilinForm K V} (h : SectionCondition B)
    (E : U ≃ₗ[K] V) : SectionCondition (B.compl₁₂ E.toLinearMap E.toLinearMap) := by
  constructor
  · obtain ⟨e,v,he,hv⟩ := h.regular
    exact ⟨E.symm e,E.symm v,by simpa,by simpa⟩
  · intro l hl
    have hl' : l.comp E.symm.toLinearMap ≠ 0 := fun he ↦ hl <| LinearMap.ext fun x ↦ by
      simpa using DFunLike.congr_fun he (E x)
    obtain ⟨z,hz,hzz⟩ := h.nonflat _ hl'
    exact ⟨E.symm z,hz,by simpa⟩

theorem SectionCondition.quadPoly_ne_zero [Fintype σ] {B : LinearMap.BilinForm K (σ → K)}
    (h : SectionCondition B) : quadPoly B ≠ 0 := by
  obtain ⟨z,hz⟩ := h.exists_nonnull
  exact fun he ↦ hz (by simpa using congrArg (eval z) he)

variable [Fintype σ] [Infinite K] [NeZero (2 : K)]

/-- .                                                                             
                                               -/
theorem SectionCondition.cancel_linear {B : LinearMap.BilinForm K (σ → K)}
    (h : SectionCondition B) (hs : B.IsSymm) (l : Dual K (σ → K)) (hl : l ≠ 0)
    (f : MvPolynomial σ K) (hz : ∀ x, B x x = 0 → l x * eval x f = 0) :
    ∀ x, B x x = 0 → eval x f = 0 := by
  obtain ⟨z,hlz,hzz⟩ := h.nonflat l hl
  have hnd : ¬linPoly l ∣ quadPoly B := by
    rintro ⟨j,hj⟩
    exact hzz (by simpa [hlz] using congrArg (eval z) hj)
  have hcop := ((irreducible_linPoly hl).isRelPrime_iff_not_dvd.mpr hnd).symm
  apply (h.dvd_iff hs f).mp
  apply hcop.dvd_of_dvd_mul_left
  apply (h.dvd_iff hs _).mpr
  simpa using hz

/-- .                                                                              
                                                                        -/
theorem peel_section (B : LinearMap.BilinForm K (σ → K)) (hs : B.IsSymm)
    (l : Dual K (σ → K)) (hl : l ≠ 0) (hc : SectionCondition (B.restrict l.ker))
    (f : MvPolynomial σ K) (hz : ∀ x, l x = 0 → B x x = 0 → eval x f = 0) :
    ∃ g j : MvPolynomial σ K, f = linPoly l * g + quadPoly B * j ∧
      (g ≠ 0 → g.totalDegree + 1 ≤ f.totalDegree) := by
  let H := l.ker
  let E := (Module.finBasis K H).equivFun
  let A := H.subtype.comp E.symm.toLinearMap
  let Q := (B.restrict H).compl₁₂ E.symm.toLinearMap E.symm.toLinearMap
  have hA (u v) : Q u v = B (A u) (A v) := rfl
  have hQ : SectionCondition Q := hc.comap_equiv E.symm
  have hqs : LinearMap.BilinForm.IsSymm Q := ⟨fun x y ↦ hs.eq (A x) (A y)⟩
  obtain ⟨j,hj⟩ := (hQ.dvd_iff hqs (pull A f)).mpr (fun x hx ↦ by
    rw [eval_pull]
    exact hz _ (E.symm x).property hx)
  obtain ⟨M,hM⟩ := H.exists_isCompl
  let R := E.toLinearMap.comp (H.projectionOnto M hM)
  have hAR {x} (hx : l x = 0) : A (R x) = x := by
    change ((E.symm (E (H.projectionOnto M hM x)) : H) : σ → K) = x
    rw [E.symm_apply_apply, Submodule.projectionOnto_apply_of_mem_left hM (show x ∈ H from hx)]
  let k := pull R j
  have hdiv : linPoly l ∣ f - quadPoly B * k := by
    obtain ⟨e,he⟩ := surjective_iff_ne_zero.mpr hl 1
    apply linPoly_dvd_of_vanish l e he
    intro x hx
    have heval := congrArg (eval (R x)) hj
    simp only [eval_pull, map_mul, eval_quadPoly, hA, hAR hx] at heval
    simp [k, heval]
  obtain ⟨g,hg⟩ := hdiv
  refine ⟨g,k,sub_eq_iff_eq_add.mp hg, fun hn ↦ ?_⟩
  have hdk : (quadPoly B * k).totalDegree ≤ f.totalDegree := by
    by_cases he : j = 0
    · simp [k,he]
    · have hd := totalDegree_pull_le A f
      rw [hj,totalDegree_mul_of_isDomain hQ.quadPoly_ne_zero he,
        (quadPoly_homogeneous Q).totalDegree hQ.quadPoly_ne_zero] at hd
      exact (totalDegree_mul ..).trans ((Nat.add_le_add (quadPoly_homogeneous B).totalDegree_le
        (totalDegree_pull_le R j)).trans hd)
  have hd := (totalDegree_sub f (quadPoly B * k)).trans (max_le le_rfl hdk)
  rw [hg,totalDegree_mul_of_isDomain (linPoly_ne_zero hl) hn,
    (linPoly_homogeneous l).totalDegree (linPoly_ne_zero hl), Nat.add_comm] at hd
  exact hd

/-- .                                                            -/
theorem cancel_on_section (B : LinearMap.BilinForm K (σ → K)) (hs : B.IsSymm)
    (H : Submodule K (σ → K)) (hc : SectionCondition (B.restrict H))
    (l : Dual K (σ → K)) (hl : ¬ H ≤ l.ker) (f : MvPolynomial σ K)
    (hz : ∀ x ∈ H, B x x = 0 → l x * eval x f = 0) : ∀ x ∈ H, B x x = 0 → eval x f = 0 := by
  let E := (Module.finBasis K H).equivFun
  let A := H.subtype.comp E.symm.toLinearMap
  let Q := (B.restrict H).compl₁₂ E.symm.toLinearMap E.symm.toLinearMap
  have hQ : SectionCondition Q := hc.comap_equiv E.symm
  have hxs (x : H) : A (E x) = x := congrArg Subtype.val (E.symm_apply_apply x)
  have hn : l.comp A ≠ 0 := by
    intro he
    apply hl
    intro x hx
    have h := DFunLike.congr_fun he (E ⟨x,hx⟩)
    simpa only [comp_apply, hxs, LinearMap.zero_apply, mem_ker] using h
  have hzero := hQ.cancel_linear ⟨fun x y ↦ hs.eq (A x) (A y)⟩ (l.comp A) hn (pull A f)
    (fun u hu ↦ by rw [eval_pull]; exact hz _ (E.symm u).property hu)
  intro x hx hxx
  have he := hzero (E ⟨x,hx⟩) (by change B (A _) (A _) = 0; simpa only [hxs] using hxx)
  simpa only [eval_pull, hxs] using he

omit [Infinite K] [NeZero (2 : K)] in
private theorem ker_eq_of_codim_one [FiniteDimensional K V] (H : Submodule K V)
    (hd : finrank K H + 1 = finrank K V) : ∃ l : Dual K V, l ≠ 0 ∧ l.ker = H := by
  obtain ⟨b,hb⟩ : ∃ b, b ∉ H := by
    by_contra! h
    rw [eq_top_iff'.mpr h,finrank_top] at hd
    omega
  obtain ⟨l,hlb,hle⟩ := H.exists_dual_map_eq_bot_of_notMem hb inferInstance
  have hl : l ≠ 0 := fun h ↦ hlb (DFunLike.congr_fun h b)
  refine ⟨l,hl,Eq.symm <| Submodule.eq_of_le_of_finrank_le ?_ ?_⟩
  · intro x hx
    have hm : l x ∈ H.map l := Submodule.mem_map_of_mem hx
    rwa [hle, Submodule.mem_bot] at hm
  · have := l.finrank_ker_add_one_of_ne_zero hl
    omega

omit [Infinite K] [NeZero (2 : K)] in
private theorem same_rank_not_le {L H : Submodule K (σ → K)} (hne : L ≠ H)
    (h : finrank K L = finrank K H) : ¬ L ≤ H :=
  fun hle ↦ hne (Submodule.eq_of_le_of_finrank_le hle h.ge)

/-- .                                                                                   
                                                                                    -/
theorem sections_le_coordinates [Fintype ι] (B : LinearMap.BilinForm K (σ → K)) (hs : B.IsSymm)
    (L : ι → Submodule K (σ → K)) (hL : Function.Injective L)
    (hd : ∀ i, finrank K (L i) + 1 = finrank K (σ → K))
    (hc : ∀ i, SectionCondition (B.restrict (L i))) (f : MvPolynomial σ K)
    (hz : ∀ i, ∀ x ∈ L i, B x x = 0 → eval x f = 0)
    (hw : ∃ b, B b b = 0 ∧ eval b f ≠ 0) : Fintype.card ι ≤ f.totalDegree := by
  classical
  obtain ⟨b,hbb,hbf⟩ := hw
  suffices h : ∀ s : Finset ι, ∀ p : MvPolynomial σ K, eval b p ≠ 0 →
      (∀ i ∈ s, ∀ x ∈ L i, B x x = 0 → eval x p = 0) → s.card ≤ p.totalDegree from
    h .univ f hbf (fun i _ ↦ hz i)
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    intro p hp hvan
    obtain ⟨l,hl,hlL⟩ := ker_eq_of_codim_one (L i) (hd i)
    obtain ⟨g,j,hpj,hdeg⟩ := peel_section B hs l hl (hlL.symm ▸ hc i) p (fun x hx ↦
      hvan i (Finset.mem_insert_self ..) x (hlL ▸ (show x ∈ l.ker from hx)))
    have he (x) (h : B x x = 0) : eval x p = l x * eval x g := by
      simp [hpj,h]
    have hgb : eval b g ≠ 0 := right_ne_zero_of_mul ((he b hbb) ▸ hp)
    have hgs := ih g hgb (by
      intro k hk
      have hki : k ≠ i := fun h ↦ hi (h ▸ hk)
      apply cancel_on_section B hs (L k) (hc k) l
      · rw [hlL]
        exact same_rank_not_le (hL.ne hki) (Nat.add_right_cancel ((hd k).trans (hd i).symm))
      · intro x hx hxx
        rw [← he x hxx]
        exact hvan k (Finset.mem_insert_of_mem hk) x hx hxx)
    have hg := hdeg (fun hg ↦ hgb (by rw [hg, map_zero]))
    rw [Finset.card_insert_of_notMem hi]
    omega

end Erdos1083.QuadSec17
