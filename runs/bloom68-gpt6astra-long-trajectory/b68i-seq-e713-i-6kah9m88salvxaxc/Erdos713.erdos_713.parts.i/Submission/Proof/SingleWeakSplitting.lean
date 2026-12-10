import Submission.Proof.SingleWeakSquares
import Submission.Proof.SingleWeakGamma

/-! Physical orientation and role splitting, preserving the black shore. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Finset WeakSector
open scoped Classical
namespace SingleWeak
attribute [local instance 2000] WeakSector.graphDecidable
variable {V : Type*} [Fintype V]

/-- Choose which diagonal is thin BEFORE coloring the physical vertices. -/
theorem exists_bipartite_selected (G K : SimpleGraph V) (C H : ℕ) :
    ∃ χ : V → Bool, ((physicalSquares G K C H).card : ℝ)/16 ≤
      (selectedSquares G (bipGraph K χ) χ C H).card := by
  let μ := fairColorLaw V Bool
  have hp (q : SquareKey V) (hq : q ∈ physicalSquares G K C H) :
      (1 : ℝ)/16 ≤ μ.prob (fun χ => q ∈ selectedSquares G (bipGraph K χ) χ C H) := by
    obtain ⟨hq,hcap⟩ := mem_filter.1 hq
    obtain ⟨⟨r,s⟩,hrs,rfl⟩ := mem_image.1 hq
    have hs : IsSquare K r s := by simpa [orientations] using hrs
    have hcap' := (physicalKey_mk G C H r s).1 hcap
    have hfirst (r s : Rung V) (hs : IsSquare K r s)
        (hc : codeg G r.2 s.1 ≤ C) (hh : codeg G r.1 s.2 ≤ H) :
        (1 : ℝ)/16 ≤ μ.prob (fun χ => squareKey r s ∈ selectedSquares G (bipGraph K χ) χ C H) := by
      have he := four_color_probability (![r.1,r.2,s.1,s.2]) hs.frame_injective (![false,true,true,false])
      norm_num at he
      rw [← he]
      apply μ.prob_mono
      intro χ hχ
      refine mem_filter.2 ⟨mem_image.2 ⟨(r,s),?_,rfl⟩,?_⟩
      · simpa [orientations] using square_survives_bip hs χ hχ
      · have h0 : χ r.1 = false := hχ 0
        have h3 : χ s.2 = false := hχ 3
        change (blackPair χ s(r.1,s.2) ∧ codeg G r.1 s.2 ≤ H ∧ codeg G r.2 s.1 ≤ C) ∨ _
        exact Or.inl ⟨(blackPair_mk χ _ _).2 ⟨h0,h3⟩,hh,hc⟩
    rcases hcap'.1 with hc | hc
    · simpa only [squareKey_swap] using hfirst r.swap s.swap hs.swap hc (by exact_mod_cast hcap'.2.2)
    · exact hfirst r s hs hc (by exact_mod_cast hcap'.2.1)
  let F (χ : V → Bool) := (physicalSquares G K C H).filter fun q =>
    q ∈ selectedSquares G (bipGraph K χ) χ C H
  have hmean : ((physicalSquares G K C H).card : ℝ)/16 ≤ μ.expect (fun χ => ((F χ).card : ℝ)) := by
    rw [expect_card_family μ (physicalSquares G K C H) F (fun _ => filter_subset _ _)]
    have he (q : SquareKey V) (hq : q ∈ physicalSquares G K C H) :
        μ.prob (fun χ => q ∈ F χ) = μ.prob (fun χ => q ∈ selectedSquares G (bipGraph K χ) χ C H) := by
      simp only [F,mem_filter,hq,true_and]
    simp_rw [sum_congr rfl (fun q hq => he q hq)]
    have hh := sum_le_sum hp
    simpa [div_eq_mul_inv] using hh
  obtain ⟨χ,hχ⟩ := μ.exists_expect_le (fun χ => ((F χ).card : ℝ))
  refine ⟨χ,(hmean.trans hχ).trans ?_⟩
  exact_mod_cast card_le_card (show F χ ⊆ selectedSquares G (bipGraph K χ) χ C H from fun _ h => (mem_filter.1 h).2)

noncomputable def selectedOrientations (G K : SimpleGraph V) (χ : V → Bool) (C H : ℕ) :=
  (orientations K).filter fun rs => χ rs.1.1 = false ∧
    codeg G rs.1.1 rs.2.2 ≤ H ∧ codeg G rs.1.2 rs.2.1 ≤ C

lemma selectedSquares_card_le_orientations (G K : SimpleGraph V) (χ : V → Bool) (C H : ℕ) :
    (selectedSquares G K χ C H).card ≤ (selectedOrientations G K χ C H).card := by
  apply (card_le_card (show selectedSquares G K χ C H ⊆
    (selectedOrientations G K χ C H).image (fun rs => squareKey rs.1 rs.2) from ?_)).trans card_image_le
  intro q hq
  obtain ⟨hq,hsel⟩ := mem_filter.1 hq
  obtain ⟨⟨r,s⟩,hrs,rfl⟩ := mem_image.1 hq
  have hs : IsSquare K r s := by simpa [orientations] using hrs
  change (blackPair χ s(r.1,s.2) ∧ codeg G r.1 s.2 ≤ H ∧ codeg G r.2 s.1 ≤ C) ∨
    (blackPair χ s(r.2,s.1) ∧ codeg G r.2 s.1 ≤ H ∧ codeg G r.1 s.2 ≤ C) at hsel
  rcases hsel with h | h
  · exact mem_image.2 ⟨(r,s),mem_filter.2 ⟨hrs,((blackPair_mk χ _ _).1 h.1).1,h.2⟩,rfl⟩
  · exact mem_image.2 ⟨(r.swap,s.swap),mem_filter.2 ⟨by simpa [orientations] using hs.swap,
      ((blackPair_mk χ _ _).1 h.1).1,h.2⟩,squareKey_swap r s⟩

/-- P,R lie on the black shore; Q,S lie on the root shore. -/
def Aligned (χ : V → Bool) (role : V → Fin 4) : Prop :=
  (∀ v, role v = 0 ∨ role v = 1 → χ v = false) ∧
  (∀ v, role v = 2 ∨ role v = 3 → χ v = true)

def alignRole (χ : V → Bool) (raw : V → Fin 4) (v : V) : Fin 4 :=
  if χ v = false then (if raw v = 1 then 1 else 0) else (if raw v = 3 then 3 else 2)

lemma alignRole_aligned (χ : V → Bool) (raw : V → Fin 4) : Aligned χ (alignRole χ raw) := by
  constructor <;> intro v hv <;> cases he : χ v <;>
    simp only [alignRole,he,Bool.false_eq_true,↓reduceIte] at hv ⊢ <;>
    split_ifs at hv <;> simp_all

noncomputable def coloredCells (G K : SimpleGraph V) (C H : ℕ) (role : V → Fin 4) : ℕ :=
  ∑ p : V, ∑ A : V, ∑ z : V, (centers G K C H role (fun _ => z) p A).card

lemma coloredCells_eq_orientations (G K : SimpleGraph V) (C H : ℕ) (role : V → Fin 4) :
    coloredCells G K C H role = ((orientations K).filter fun rs =>
      codeg G rs.1.1 rs.2.2 ≤ H ∧ codeg G rs.1.2 rs.2.1 ≤ C ∧
      role rs.1.1 = 0 ∧ role rs.1.2 = 2 ∧ role rs.2.1 = 3 ∧ role rs.2.2 = 1).card := by
  simp only [coloredCells,centers,rootPool,orientations,
    card_eq_sum_ones,sum_filter,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro p _
  apply sum_congr rfl
  intro A _
  apply sum_congr rfl
  intro z _
  apply sum_congr rfl
  intro b _
  have hc := cell_iff_orientation G K C H p A b z
  by_cases ht : Cell G K C H p A b z
  · obtain ⟨hs,hcap⟩ := hc.1 ht
    simp [ht,hs,hcap,and_assoc,and_left_comm,and_comm]
  · have hn : ¬ (IsSquare K (p,A) (z,b) ∧ codeg G p b ≤ H ∧ codeg G A z ≤ C) := fun h => ht (hc.2 h)
    by_cases hs : IsSquare K (p,A) (z,b) <;>
      by_cases hcap : codeg G p b ≤ H ∧ codeg G A z ≤ C <;> simp_all [and_assoc]

/-- Constant density loss, with role alignment proved, not assumed. -/
theorem exists_colored_cells (G K : SimpleGraph V) (χ : V → Bool) (C H : ℕ)
    (hχ : K.IsBipartiteWith {v | χ v = false} {v | χ v = true}) :
    ∃ role : V → Fin 4, Aligned χ role ∧
      ((selectedSquares G K χ C H).card : ℝ)/256 ≤ coloredCells G K C H role := by
  let μ := fairColorLaw V (Fin 4)
  let S := selectedOrientations G K χ C H
  let F (raw : V → Fin 4) := S.filter fun rs =>
    alignRole χ raw rs.1.1 = 0 ∧ alignRole χ raw rs.1.2 = 2 ∧
    alignRole χ raw rs.2.1 = 3 ∧ alignRole χ raw rs.2.2 = 1
  have hprob (rs : Rung V × Rung V) (hrs : rs ∈ S) :
      (1 : ℝ)/256 ≤ μ.prob (fun raw => rs ∈ F raw) := by
    have hs : IsSquare K rs.1 rs.2 := (mem_filter.1 (mem_filter.1 hrs).1).2
    have hb : χ rs.1.1 = false := (mem_filter.1 hrs).2.1
    have ha : χ rs.1.2 = true := hχ.mem_of_mem_adj hb hs.2.2.2.2.2.2.1
    have hv : χ rs.2.1 = true := hχ.mem_of_mem_adj hb hs.2.2.2.2.2.2.2.2.1
    have hu : χ rs.2.2 = false := hχ.mem_of_mem_adj' ha hs.2.2.2.2.2.2.2.2.2.symm
    have he := four_color_probability (![rs.1.1,rs.1.2,rs.2.1,rs.2.2]) hs.frame_injective
      (![0,2,3,1] : Fin 4 → Fin 4)
    norm_num at he
    rw [← he]
    apply μ.prob_mono
    intro raw hr
    have h0 : raw rs.1.1 = 0 := hr 0
    have h1 : raw rs.1.2 = 2 := hr 1
    have h2 : raw rs.2.1 = 3 := hr 2
    have h3 : raw rs.2.2 = 1 := hr 3
    simp [F,hrs,alignRole,hb,ha,hv,hu,h0,h1,h2,h3]
  have hmean : (S.card : ℝ)/256 ≤ μ.expect (fun raw => ((F raw).card : ℝ)) := by
    rw [expect_card_family μ S F (fun _ => filter_subset _ _)]
    have h := sum_le_sum hprob
    simpa [div_eq_mul_inv] using h
  obtain ⟨raw,hraw⟩ := μ.exists_expect_le (fun raw => ((F raw).card : ℝ))
  refine ⟨alignRole χ raw,alignRole_aligned χ raw,?_⟩
  have hsub : (F raw).card ≤ coloredCells G K C H (alignRole χ raw) := by
    rw [coloredCells_eq_orientations]
    apply card_le_card
    intro rs h
    obtain ⟨hrs,hrole⟩ := mem_filter.1 h
    obtain ⟨hor,hcap⟩ := mem_filter.1 hrs
    exact mem_filter.2 ⟨hor,hcap.2.1,hcap.2.2,hrole⟩
  have hs : ((selectedSquares G K χ C H).card : ℝ) ≤ S.card := by
    exact_mod_cast selectedSquares_card_le_orientations G K χ C H
  exact (div_le_div_of_nonneg_right hs (by norm_num : (0 : ℝ) ≤ 256)).trans
    ((hmean.trans hraw).trans (by exact_mod_cast hsub))

end SingleWeak
