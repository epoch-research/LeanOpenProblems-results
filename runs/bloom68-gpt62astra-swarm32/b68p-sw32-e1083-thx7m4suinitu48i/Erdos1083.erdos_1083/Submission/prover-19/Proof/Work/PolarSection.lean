import Submission.Proof.Work.RigidSectionFrame
import Submission.Proof.Work.BorderedForm
import Submission.Proof.Work.GenericCoordinates

/-! # Simultaneously generic quadratic restrictions by an ordinary linear section

A bordered determinant cuts out a nonempty principal open set of section maps. On this
set, each prescribed test space retains as much dimension and quadratic rank as possible.
-/

noncomputable section
namespace Erdos1083.PolarSection

open Module Submodule MvPolynomial

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
variable [Fintype ι] {c : ℕ}

abbrev Maps (K V : Type*) [Field K] [AddCommGroup V] [Module K V] (c : ℕ) := V →ₗ[K] (Fin c → K)

/-- A pencil (in arbitrarily many coordinates) of section maps on the ambient space. -/
def pencil (b : ι → Maps K V c) (u : ι → K) : Maps K V c := ∑ i, u i • b i

@[simp] theorem pencil_apply (b : ι → Maps K V c) (u : ι → K) (x : V) :
    pencil b u x = ∑ i, u i • b i x := by simp [pencil, LinearMap.sum_apply]

/-- Entry of a bordered form with scalar part from the fixed form, variable parts from the
section pencil. The variables parameterize genuine linear maps, not arbitrary quadrics. -/
def bordEntry (b : ι → Maps K V c) (B : LinearMap.BilinForm K V) (W : Submodule K V)
    (x y : Dual K (Fin c → K) × W) : MvPolynomial ι K :=
  (∑ i, X i * C (x.1 (b i y.2) + y.1 (b i x.2))) + C (B x.2 y.2)

theorem bordEntry_eval (b : ι → Maps K V c) (B : LinearMap.BilinForm K V) (W : Submodule K V)
    (u : ι → K) (x y : Dual K (Fin c → K) × W) :
    eval u (bordEntry b B W x y) = BorderedForm.border (B.restrict W) ((pencil b u).domRestrict W) x y := by
  simp [bordEntry, BorderedForm.border_apply, LinearMap.BilinForm.restrict_apply, mul_add,
    Finset.sum_add_distrib, LinearMap.domRestrict_apply]

variable [FiniteDimensional K V]

/-- The polynomial certificate for a nondegenerate rank witness in `ker (pencil b u)`. -/
def borderTest (b : ι → Maps K V c) (B : LinearMap.BilinForm K V) (W : Submodule K V) :
    MvPolynomial ι K :=
  let t := finBasis K (Dual K (Fin c → K) × W)
  Matrix.det (Matrix.of fun i j ↦ bordEntry b B W (t i) (t j))

theorem borderTest_eval_ne_zero_iff (b : ι → Maps K V c) (B : LinearMap.BilinForm K V)
    (W : Submodule K V) (u : ι → K) :
    eval u (borderTest b B W) ≠ 0 ↔
    Function.Surjective ((pencil b u).domRestrict W) ∧
      ((B.restrict W).restrict (LinearMap.ker ((pencil b u).domRestrict W))).Nondegenerate := by
  classical
  let t := finBasis K (Dual K (Fin c → K) × W)
  let F := BorderedForm.border (B.restrict W) ((pencil b u).domRestrict W)
  rw [← BorderedForm.border_nondegenerate_iff, LinearMap.BilinForm.nondegenerate_iff_det_ne_zero t,
    borderTest, RingHom.map_det]
  change _ ≠ 0 ↔ (LinearMap.BilinForm.toMatrix t F).det ≠ 0
  congr! 2
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, LinearMap.BilinForm.toMatrix_apply]
  exact bordEntry_eval b B W u (t i) (t j)

/-- Rank of the bilinear form on the actual submodule, not the dimension of its image
under the ambient polarity. -/
abbrev formRank (B : LinearMap.BilinForm K V) (U : Submodule K V) :=
  finrank K (LinearMap.range (B.restrict U))

private theorem rank_pull_le {D : Type*} [AddCommGroup D] [Module K D] (f : D →ₗ[K] V)
    (B : LinearMap.BilinForm K V) : finrank K (LinearMap.range (B.compl₁₂ f f)) ≤
    finrank K (LinearMap.range B) := by
  have hf : B.compl₁₂ f f = f.dualMap.comp (LinearMap.comp B f) := by ext; rfl
  rw [hf]
  rw [LinearMap.range_comp]
  exact (finrank_map_le _ _).trans (finrank_mono (LinearMap.range_comp_le_range f B))

theorem formRank_mono (B : LinearMap.BilinForm K V) {T U : Submodule K V} (h : T ≤ U) :
    formRank B T ≤ formRank B U := rank_pull_le (inclusion h) (B.restrict U)

/-- Identify the kernel of a restricted map with the ambient intersection. -/
def kerEquiv (h : Maps K V c) (U : Submodule K V) :
    LinearMap.ker (h.domRestrict U) ≃ₗ[K] (U ⊓ h.ker : Submodule K V) where
  toFun x := ⟨x.val.val, x.val.property, x.property⟩
  invFun y := ⟨⟨y.val, y.property.1⟩, y.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem dim_cut (h : Maps K V c) (W : Submodule K V)
    (hs : Function.Surjective (h.domRestrict W)) :
    finrank K (W ⊓ h.ker : Submodule K V) + c = finrank K W := by
  have q := (h.domRestrict W).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs, finrank_top, finrank_fin_fun, (kerEquiv h W).finrank_eq] at q
  omega

/-- Dimension and restricted-form rank on a generic section of `U`. Both formulas apply
also to empty projective sections and an identically zero bilinear form. -/
def RegularFor (B : LinearMap.BilinForm K V) (U : Submodule K V) (h : Maps K V c) : Prop :=
  finrank K (U ⊓ h.ker : Submodule K V) = finrank K U - c ∧
    formRank B (U ⊓ h.ker) = min (finrank K U - c) (formRank B U)

private theorem regularFor_of_good (B : LinearMap.BilinForm K V) {W U : Submodule K V}
    (hWU : W ≤ U) (h : Maps K V c) (hd : finrank K W = c + min (finrank K U-c) (formRank B U))
    (hs : Function.Surjective (h.domRestrict W))
    (hn : ((B.restrict W).restrict (LinearMap.ker (h.domRestrict W))).Nondegenerate) :
    RegularFor B U h := by
  have hU : Function.Surjective (h.domRestrict U) := fun y ↦ by
    obtain ⟨w, hw⟩ := hs y
    exact ⟨⟨w.val, hWU w.property⟩, hw⟩
  have d := dim_cut h U hU
  have e := dim_cut h W hs
  have r₁ := ((B.restrict (U ⊓ h.ker)).finrank_range_le)
  have r₂ := formRank_mono B (show U ⊓ h.ker ≤ U from inf_le_left)
  have t := (rank_pull_le ((inclusion (inf_le_inf_right (h.ker) hWU)).comp
    (kerEquiv h W).toLinearMap) (B.restrict (U ⊓ h.ker)))
  change finrank K (LinearMap.range ((B.restrict W).restrict (LinearMap.ker (h.domRestrict W)))) ≤ _ at t
  rw [LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.mp hn.ker_eq_bot),
    (kerEquiv h W).finrank_eq] at t
  change _ ≤ formRank B (U ⊓ h.ker) at t
  change formRank B (U ⊓ h.ker) ≤ _ at r₁
  exact ⟨by omega, by omega⟩

private theorem test_exists_main [Invertible (2 : K)] (b : Basis ι K (Maps K V c))
    (B : LinearMap.BilinForm K V) (hB : B.IsSymm) (U : Submodule K V) (hc : c ≤ finrank K U) :
    ∃ P : MvPolynomial ι K, P ≠ 0 ∧ ∀ u : ι → K, eval u P ≠ 0 → RegularFor B U (pencil b u) := by
  obtain ⟨W, hWU, h, hd, hs, hn⟩ := RigidSectionFrame.exists_frame B hB U hc
  refine ⟨borderTest b B W, ?_, fun u hu ↦ ?_⟩
  · have hw : pencil b (b.repr h) = h := b.sum_repr h
    have good : eval (b.repr h) (borderTest b B W) ≠ 0 :=
      (borderTest_eval_ne_zero_iff b B W _).mpr (by rw [hw]; exact ⟨hs, hn⟩)
    exact fun hz ↦ good (by rw [hz, map_zero])
  · obtain ⟨h₁,h₂⟩ := (borderTest_eval_ne_zero_iff b B W u).mp hu
    exact regularFor_of_good B hWU _ hd h₁ h₂

/-- A nonempty principal open set of section maps preserves the optimal dimension and rank
of the given test space. Arbitrary coordinates on the space of section maps may be used. -/
theorem regular_test [Invertible (2 : K)] (b : Basis ι K (Maps K V c))
    (B : LinearMap.BilinForm K V) (hB : B.IsSymm) (U : Submodule K V) (hc : c ≤ finrank K V) :
    ∃ P : MvPolynomial ι K, P ≠ 0 ∧ ∀ u : ι → K, eval u P ≠ 0 → RegularFor B U (pencil b u) := by
  by_cases h : c ≤ finrank K U
  · exact test_exists_main b B hB U h
  · obtain ⟨W, hUW, -, hd⟩ := RigidSectionFrame.enlarge (U := (⊤ : Submodule K V))
      (S := U) le_top (c := c - finrank K U) (by rw [finrank_top]; omega)
    have hW : finrank K W = c := by omega
    obtain ⟨P, hp, hw⟩ := test_exists_main b B hB W hW.ge
    refine ⟨P, hp, fun u hu ↦ ?_⟩
    obtain ⟨d,-⟩ := hw u hu
    have t := finrank_mono (inf_le_inf_right (LinearMap.ker (pencil b u)) hUW)
    have r := (B.restrict (U ⊓ (pencil b u).ker)).finrank_range_le
    change formRank B _ ≤ _ at r
    exact ⟨by omega, by omega⟩

/-- Simultaneous exact rank certificate for any finite list of spaces, all at the SAME map.
One can combine this with other conditions on the map by taking products of polynomials. -/
theorem regular_test_family [Invertible (2 : K)] {γ : Type*} [Fintype γ]
    (b : Basis ι K (Maps K V c)) (B : γ → LinearMap.BilinForm K V) (hB : ∀ i, (B i).IsSymm)
    (U : γ → Submodule K V) (hc : c ≤ finrank K V) : ∃ P : MvPolynomial ι K, P ≠ 0 ∧
      ∀ u : ι → K, eval u P ≠ 0 → Function.Surjective (pencil b u) ∧
        ∀ i, RegularFor (B i) (U i) (pencil b u) := by
  classical
  choose p hp H using fun i ↦ regular_test b (B i) (hB i) (U i) hc
  obtain ⟨q,hq,Hq⟩ := regular_test b (0 : LinearMap.BilinForm K V) (by constructor; simp) ⊤ hc
  refine ⟨q * ∏ i, p i, mul_ne_zero hq (Finset.prod_ne_zero_iff.mpr (fun i _ ↦ hp i)), ?_⟩
  intro u hu
  rw [map_mul,map_prod] at hu
  refine ⟨?_, fun i ↦ H i u (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hu) _ (Finset.mem_univ i))⟩
  have hker := (Hq u (left_ne_zero_of_mul hu)).1
  rw [inf_of_le_right le_top, finrank_top] at hker
  have r := (pencil b u).finrank_range_add_finrank_ker
  apply LinearMap.range_eq_top.mp (eq_top_of_finrank_eq ?_)
  rw [finrank_fin_fun]
  omega

/-- Over any infinite field of characteristic different from two there exists an orbitally
ordinary section simultaneous for all finite tests, also if no tests are present. -/
theorem exists_section [Infinite K] [Invertible (2 : K)] {γ : Type*} [Finite γ]
    (B : γ → LinearMap.BilinForm K V) (hB : ∀ i, (B i).IsSymm)
    (U : γ → Submodule K V) (hc : c ≤ finrank K V) :
    ∃ h : Maps K V c, Function.Surjective h ∧ ∀ i, RegularFor (B i) (U i) h := by
  classical
  let _ := Fintype.ofFinite γ
  let b := finBasis K (Maps K V c)
  obtain ⟨p,hp,H⟩ := regular_test_family b B hB U hc
  obtain ⟨u,hu⟩ : ∃ u, eval u p ≠ 0 := by
    by_contra! h
    exact hp (MvPolynomial.funext fun u ↦ (h u).trans (map_zero _).symm)
  exact ⟨_, H u hu⟩

end Erdos1083.PolarSection

namespace Erdos1083.PolarSection
open Module Submodule MvPolynomial

/-- Countably many sections and data-provided polynomial nonvanishings can be imposed at a
single ordinary real section, algebraically independent over the given countable field. -/
theorem exists_generic_section {V ι δ γ : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {c : ℕ} [Fintype ι] [Countable γ] [Countable δ]
    (k : Subfield ℝ) [Countable k] (b : Basis ι ℝ (Maps ℝ V c))
    (B : γ → LinearMap.BilinForm ℝ V) (hB : ∀ j, (B j).IsSymm)
    (U : γ → Submodule ℝ V) (hc : c ≤ finrank ℝ V)
    (q : δ → MvPolynomial ι ℝ) (hq : ∀ i, q i ≠ 0) :
    ∃ u : ι → ℝ, AlgebraicIndependent k u ∧ (∀ i, eval u (q i) ≠ 0) ∧
      Function.Surjective (pencil b u) ∧ ∀ j, RegularFor (B j) (U j) (pencil b u) := by
  classical
  choose p hp H using fun i ↦ regular_test b (B i) (hB i) (U i) hc
  let bod := fun _ : Unit ↦ (⊤ : Submodule ℝ V)
  obtain ⟨q₀,h₀,H₀⟩ := regular_test_family b (fun _ : Unit ↦ 0) (by intro; constructor; simp) bod hc
  let P : δ ⊕ (γ ⊕ Unit) → MvPolynomial ι ℝ := Sum.elim q (Sum.elim p (fun _ ↦ q₀))
  obtain ⟨u, hak, hP⟩ := GenericCoordinates.exists_generic_avoiding k P (by
    rintro (i|(j|k))
    · exact hq i
    · exact hp j
    · exact h₀)
  exact ⟨u,hak,(hP <| .inl ·), (H₀ u (hP (.inr (.inr ())))).1,
    fun i ↦ H i u (hP (.inr (.inl i)))⟩

end Erdos1083.PolarSection
