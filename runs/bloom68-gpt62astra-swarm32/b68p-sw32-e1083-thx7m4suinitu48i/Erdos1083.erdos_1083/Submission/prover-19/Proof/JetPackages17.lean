import Submission.Proof.TopQuad17
import Submission.Proof.JetLift17

/-! .                                                                           

                                                                           
                                                                         
                                                                           
                           -/
noncomputable section
namespace Erdos1083.QuadJet17
open Module Submodule LinearMap MvPolynomial FlatDivisor QuadSec17 TopQuad17

variable {σ ι : Type*} [Fintype σ]
open scoped Classical

/-- .                                                                        
                                                                           
                                                                             -/
theorem residual_classes (m D E : ℕ) (S : Set (MvPolynomial σ ℝ))
    (deg : ∀ p ∈ S, p.totalDegree ≤ D) (B : LinearMap.BilinForm ℝ (σ → ℝ)) (hs : B.IsSymm)
    (cert : ProjectionCertificate (m+1) E {z | ∀ p ∈ S, eval z p = 0}) :
    ∃ Z : Finset (Submodule ℝ (σ → ℝ)), Z.card ≤ bound (Fintype.card σ) E ∧
      (∀ W ∈ Z, finrank ℝ W = m+1 ∧ ∀ z ∈ W, B z z = 0 → ∀ p ∈ S, eval z p = 0) ∧
      ∀ (ι : Type*) [Fintype ι] (x : σ → ℝ) (L : ι → Submodule ℝ (σ → ℝ)),
        Function.Injective L → (∀ i, x ∈ L i) → B x x = 0 → finrank ℝ (tangent S x) ≤ m →
        (∀ i, finrank ℝ (L i) = m) → (∀ i, 3 ≤ finrank ℝ (B.restrict (L i)).range) →
        (∀ i, ∃ z ∈ L i, 0 < B z z) → (∀ i, ∃ z ∈ L i, B z z < 0) →
        (∀ i, ∀ z ∈ L i, B z z = 0 → ∀ p ∈ S, eval z p = 0) →
        (∀ i, ∀ W ∈ Z, ¬ L i ≤ W) → ∃ c : ι → (S → ℝ),
          (∀ a, (Finset.univ.filter (fun i ↦ c i = a)).card ≤ max D 1) ∧
          ∀ i j, c i ≠ c j → m-2 ≤ finrank ℝ (L i ⊓ L j : Submodule ℝ (σ → ℝ)) ∧
            ∀ v ∈ L i ⊓ L j, B v v = 0 := by
  classical
  obtain ⟨Z,hZ,hm⟩ := packages m E _ B hs cert
  refine ⟨Z,hZ, fun W hw ↦ ⟨((hm W).mp hw).1, ((hm W).mp hw).2.2⟩, ?_⟩
  intro ι _ x L hi hx hxx ht hd hr hp hn hz hres
  have hC i : SectionCondition (B.restrict (L i)) := by
    obtain ⟨p,hip,hpp⟩ := hp i
    obtain ⟨n,hin,hnn⟩ := hn i
    exact .of_rank_signs ⟨fun u v ↦ hs.eq u.val v.val⟩ (hr i) ⟨⟨p,hip⟩,hpp⟩ ⟨⟨n,hin⟩,hnn⟩
  obtain ⟨c,hclass,hcross⟩ := exists_classes B hs S x hxx L hC hx hz hd ht
  refine ⟨c, fun a ↦ ?_, hcross⟩
  let J := Finset.univ.filter (fun i ↦ c i = a)
  change J.card ≤ max D 1
  obtain ⟨W,hW,hle⟩ := hclass a
  have hsub (i : J) : L i.val ≤ W := hle i.val (Finset.mem_filter.mp i.property).2
  by_cases he : finrank ℝ W = m+1
  · obtain hJ | hJ := J.eq_empty_or_nonempty
    · simp [hJ]
    obtain ⟨i,hiJ⟩ := hJ
    have hcW : NullChart (B.restrict W) := (NullChart.of_sectionCondition (hC i)).mono (hsub ⟨i,hiJ⟩)
    have hv : ¬ ∀ z ∈ W, B z z = 0 → ∀ p ∈ S, eval z p = 0 := fun h ↦
      hres i W ((hm W).mpr ⟨he,hcW,h⟩) (hsub ⟨i,hiJ⟩)
    push Not at hv
    obtain ⟨b,hb,hbb,p,hpS,hpb⟩ := hv
    have bill := real_sections_le_in B hs W (L ∘ (Subtype.val : J → ι))
      (hi.comp Subtype.val_injective) hsub (fun i ↦ by change finrank ℝ (L i.val) + 1 = _; rw [hd, he])
      (fun i ↦ hr i.val) (fun i ↦ hp i.val) (fun i ↦ hn i.val) p
      (fun i z hl hzz ↦ hz i.val z hl hzz p hpS) ⟨b,hb,hbb,hpb⟩
    simpa using bill.trans ((deg p hpS).trans (le_max_left ..))
  · have hall (i : J) : L i.val = W := Submodule.eq_of_le_of_finrank_le (hsub i) (by rw [hd]; omega)
    have hJ : J.card ≤ 1 := Finset.card_le_one.mpr fun i hi' j hj' ↦
      hi ((hall ⟨i,hi'⟩).trans (hall ⟨j,hj'⟩).symm)
    exact hJ.trans (le_max_right ..)

open scoped Classical in
/-- .                                                                               -/
theorem three_classes {κ : Type*} [Fintype ι] (c : ι → κ) {C : ℕ}
    (hcap : ∀ a, (Finset.univ.filter (fun i ↦ c i = a)).card ≤ C) (h : 2*C < Fintype.card ι) :
    ∃ i j k, c i ≠ c j ∧ c i ≠ c k ∧ c j ≠ c k := by
  classical
  let J := Finset.univ.image c
  have hd : 2 < J.card := by
    by_contra! hd
    have ha : Fintype.card ι = ∑ j ∈ J, (Finset.univ.filter fun i ↦ c i = j).card := by
      rw [← Finset.card_univ]; apply Finset.card_eq_sum_card_fiberwise
      exact fun i hi ↦ Finset.mem_image_of_mem _ hi
    have hb := Finset.sum_le_sum (s := J) (fun a _ ↦ hcap a)
    rw [Finset.sum_const, smul_eq_mul] at hb
    exact h.not_ge (ha.le.trans (hb.trans (Nat.mul_le_mul_right C hd)))
  obtain ⟨a,ha,b,hb,c',hc,hab,hac,hbc⟩ := Finset.two_lt_card.mp hd
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hc
  exact ⟨i,j,k,hab,hac,hbc⟩

end Erdos1083.QuadJet17
