import Submission.TuranTheta.Cuts

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! The locally injective label conflict estimate. In a fixed suffix fiber the
missing first vertex, if it exists, is unique. Cauchy--Schwarz for the cut
therefore costs one factor of the maximum degree, not a clone multiplicity. -/
namespace TuranTheta
open Finset SimpleGraph
open scoped Classical
variable {V U : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : V → U) {l : ℕ}

/-- At most one neighbor with each prescribed label. -/
def LocInj : Prop := ∀ ⦃z x x'⦄, G.Adj z x → G.Adj z x' → π x = π x' → x = x'

noncomputable abbrev M (i : Fin (l+1)) (x z y : V) := Fintype.card (Short G π l i x z y)

lemma sum_short (hloc : LocInj G π) (i : Fin (l+1)) (z y : V) :
    ∑ x, M G π i x z y ≤ w G l z y := by
  let forget (p : (x : V) × Short G π l i x z y) := p.2.val
  have hinj : Function.Injective forget := by
    rintro ⟨x,⟨p,hx,hp⟩⟩ ⟨x',⟨q,hx',hq⟩⟩ he
    change p = q at he; subst q
    obtain rfl := hloc hx.symm hx'.symm (hp.trans hq.symm); rfl
  simpa only [Fintype.card_sigma] using Fintype.card_le_of_injective forget hinj

lemma cut_square (hloc : LocInj G π) {D : ℕ} (hd : ∀ x, G.degree x ≤ D) (i : Fin (l+1)) :
    Fintype.card (Cut G π l i) ^ 2 ≤ D * Z G l * Z G (l+1) := by
  let b (xy : V × V) := ∑ z, M G π i xy.1 z xy.2
  have hs (x y : V) : b (x,y)^2 ≤ D * ∑ z, M G π i x z y ^ 2 := by
    let s := G.neighborFinset x
    have hsum : b (x,y) = ∑ z ∈ s, M G π i x z y := by
      apply Eq.symm; apply sum_subset_zero_on_sdiff (subset_univ s) _ (fun _ _ ↦ rfl)
      intro z hz
      apply Fintype.card_eq_zero_iff.mpr
      exact ⟨fun p ↦ (mem_sdiff.mp hz).2 ((G.mem_neighborFinset ..).mpr p.prop.1)⟩
    rw [hsum]; refine (sq_sum_le_card_mul_sum_sq (s := s) (f := fun z ↦ M G π i x z y)).trans ?_
    exact Nat.mul_le_mul ((G.card_neighborFinset_eq_degree x).le.trans (hd x))
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ ↦ Nat.zero_le _))
  have hsum : ∑ xy, b xy ^ 2 ≤ D * Z G l := calc
    _ ≤ ∑ x, ∑ y, D * ∑ z, M G π i x z y ^ 2 := by
      rw [Fintype.sum_prod_type]; exact sum_le_sum fun x _ ↦ sum_le_sum fun y _ ↦ hs x y
    _ = D * ∑ z, ∑ y, ∑ x, M G π i x z y ^ 2 := by
      simp only [mul_sum]
      calc ∑ x, ∑ y, ∑ z, D * M G π i x z y ^ 2 = ∑ x, ∑ z, ∑ y, D * M G π i x z y ^ 2 :=
              sum_congr rfl fun _ _ ↦ sum_comm
           _ = ∑ z, ∑ x, ∑ y, D * M G π i x z y ^ 2 := sum_comm
           _ = _ := sum_congr rfl fun _ _ ↦ sum_comm
    _ ≤ D * Z G l := by
      rw [Z, Fintype.sum_prod_type]; apply Nat.mul_le_mul_left; apply sum_le_sum; intro z _
      apply sum_le_sum; intro y _
      exact (sum_sq_le_sq_sum_of_nonneg (fun _ _ ↦ Nat.zero_le _)).trans
        (Nat.pow_le_pow_left (sum_short G π hloc i z y) 2)
  have hc : Fintype.card (Cut G π l i) = ∑ xy : V × V, b xy * w G (l+1) xy.1 xy.2 := by
    simp only [Cut, b, Fintype.card_sigma, Fintype.card_prod, M, w]
  rw [hc]; exact (sum_mul_sq_le_sq_mul_sq univ b (fun xy ↦ w G (l+1) xy.1 xy.2)).trans
    (Nat.mul_le_mul_right _ hsum)

/-- Number of labelled cyclic walks failing injectivity after projection. -/
noncomputable def badCount (l : ℕ) := Fintype.card {F : Cyc G l // ¬Function.Injective (π ∘ F.val)}

theorem badCount_le (hloc : LocInj G π) {D : ℕ} (hd : ∀ x, G.degree x ≤ D) (l : ℕ) :
    badCount G π l ≤ ((l+1)+(l+1))*(l+1) * Nat.sqrt (D * Z G l * Z G (l+1)) := by
  let B := {F : Cyc G l // ¬Function.Injective (π ∘ F.val)}
  let P (ai : Idx l × Fin (l+1)) (F : B) := Hit π ai.1 ai.2 F.val
  have hb (ai : Idx l × Fin (l+1)) : Fintype.card {F // P ai F} ≤
      Nat.sqrt (D * Z G l * Z G (l+1)) := by
    let f (c : {F // P ai F}) : {F : Cyc G l // Hit π ai.1 ai.2 F} := ⟨c.val.val,c.prop⟩
    have hi : Function.Injective f := by
      intro c d he; apply Subtype.ext; apply Subtype.ext
      exact congrArg (fun p : {F : Cyc G l // Hit π ai.1 ai.2 F} ↦ p.val) he
    refine (Fintype.card_le_of_injective f hi).trans ((hit_card_le_cut π ai.1 ai.2).trans ?_)
    exact Nat.le_sqrt.mpr (by simpa only [← sq] using cut_square G π hloc hd ai.2)
  have hh := (card_of_cover P (fun c ↦ by
    obtain ⟨a,i,hi⟩ := hit_of_not_injective c.prop; exact ⟨(a,i),hi⟩)).trans (sum_le_sum fun ai _ ↦ hb ai)
  simpa only [B, badCount, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul] using hh

end TuranTheta
