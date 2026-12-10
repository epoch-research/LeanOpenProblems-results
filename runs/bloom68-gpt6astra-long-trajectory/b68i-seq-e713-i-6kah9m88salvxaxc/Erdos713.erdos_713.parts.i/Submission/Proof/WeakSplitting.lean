import Submission.Proof.WeakCore
import Submission.Proof.WeakGamma

/-! Physical random vertex partitions. Every graph remains spanning on the
original carrier, and the thinness caps remain frozen in the original G. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Finset
open scoped Classical
namespace WeakSector
attribute [local instance 2000] graphDecidable
variable {V : Type*} [Fintype V]

lemma expect_card_family {Ω α : Type*} [Fintype Ω] [Fintype α]
    (μ : FiniteLaw Ω) (S : Finset α) (F : Ω → Finset α) (hF : ∀ ω, F ω ⊆ S) :
    μ.expect (fun ω => ((F ω).card : ℝ)) = ∑ a ∈ S, μ.prob (fun ω => a ∈ F ω) := by
  have he (ω : Ω) : ((F ω).card : ℝ) = ∑ a ∈ S, if a ∈ F ω then (1 : ℝ) else 0 := by
    rw [← sum_filter]
    simp only [filter_mem_eq_inter,inter_eq_right.mpr (hF ω),sum_const,nsmul_eq_mul,mul_one]
  simp_rw [he,FiniteLaw.expect_sum]
  apply sum_congr rfl
  intro a _
  unfold FiniteLaw.prob FiniteLaw.expect
  apply sum_congr rfl
  intro ω _
  by_cases h : a ∈ F ω <;> simp [h]

noncomputable def fairColorLaw (V α : Type*) [Fintype V] [Fintype α] [Nonempty α] : FiniteLaw (V → α) :=
  FiniteLaw.independent (fun _ => FiniteLaw.uniform (univ : Finset α) univ_nonempty)

lemma four_color_probability {α : Type*} [Fintype α] [Nonempty α]
    (v : Fin 4 → V) (hv : Function.Injective v) (c : Fin 4 → α) :
    (fairColorLaw V α).prob (fun χ => ∀ i, χ (v i) = c i) = (1/(Fintype.card α : ℝ))^4 := by
  rw [fairColorLaw,FiniteLaw.independent_injection _ v hv (fun i x => x = c i)]
  have hp (i : Fin 4) : (FiniteLaw.uniform (univ : Finset α) univ_nonempty).prob (fun x => x = c i) =
      1/(Fintype.card α : ℝ) := by
    rw [FiniteLaw.uniform_prob]
    have he : (univ.filter fun x : α => x = c i) = {c i} := by ext x; simp
    rw [he]
    simp
  simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
    (prod_congr (rfl : (univ : Finset (Fin 4)) = univ) (fun i _ => hp i))

lemma IsSquare.frame_injective {K : SimpleGraph V} {r s : Rung V} (h : IsSquare K r s) :
    Function.Injective (![r.1,r.2,s.1,s.2] : Fin 4 → V) := by
  rcases h with ⟨h1,h2,h3,h4,h5,h6,_⟩
  intro i j he
  fin_cases i <;> fin_cases j <;> simp_all

noncomputable def bipGraph (K : SimpleGraph V) (χ : V → Bool) : SimpleGraph V where
  Adj a b := K.Adj a b ∧ χ a ≠ χ b
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => K.irrefl h.1⟩

lemma bipGraph_le (K : SimpleGraph V) (χ : V → Bool) : bipGraph K χ ≤ K := fun _ _ h => h.1
lemma bipGraph_bipartite (K : SimpleGraph V) (χ : V → Bool) :
    (bipGraph K χ).IsBipartiteWith {v | χ v = false} {v | χ v = true} := by
  constructor
  · rw [Set.disjoint_left]; intro v hv hw; exact Bool.false_ne_true (hv.symm.trans hw)
  · intro a b hab
    change (χ a = false ∧ χ b = true) ∨ (χ a = true ∧ χ b = false)
    cases ha : χ a <;> cases hb : χ b <;> simp_all [bipGraph]

lemma square_survives_bip {K : SimpleGraph V} {r s : Rung V} (hs : IsSquare K r s)
    (χ : V → Bool) (hχ : ∀ i : Fin 4, χ (![r.1,r.2,s.1,s.2] i) = ![false,true,true,false] i) :
    IsSquare (bipGraph K χ) r s := by
  rcases hs with ⟨h1,h2,h3,h4,h5,h6,e1,e2,e3,e4⟩
  have h0 := hχ 0; have h1' := hχ 1; have h2' := hχ 2; have h3' := hχ 3
  change χ r.1 = false at h0
  change χ r.2 = true at h1'
  change χ s.1 = true at h2'
  change χ s.2 = false at h3'
  exact ⟨h1,h2,h3,h4,h5,h6,⟨e1,by simp [h0,h1']⟩,⟨e2,by simp [h2',h3']⟩,
    ⟨e3,by simp [h0,h2']⟩,⟨e4,by simp [h1',h3']⟩⟩

/-- A deliberately loose 1/16 retention bound is enough; the exact 1/8
bipartition probability is not needed by the qualitative endpoint. -/
theorem exists_bipartite_thin (G K : SimpleGraph V) (C : ℕ) :
    ∃ χ : V → Bool,
      ((thinSquares G K C).card : ℝ)/16 ≤ (thinSquares G (bipGraph K χ) C).card := by
  let μ := fairColorLaw V Bool
  have hp (q : SquareKey V) (hq : q ∈ thinSquares G K C) :
      (1 : ℝ)/16 ≤ μ.prob (fun χ => q ∈ thinSquares G (bipGraph K χ) C) := by
    obtain ⟨hq,hthin⟩ := mem_filter.1 hq
    obtain ⟨⟨r,s⟩,hrs,rfl⟩ := mem_image.1 hq
    have hs : IsSquare K r s := by simpa [orientations] using hrs
    have he := four_color_probability (![r.1,r.2,s.1,s.2]) hs.frame_injective (![false,true,true,false])
    norm_num at he
    rw [← he]
    apply μ.prob_mono
    intro χ hχ
    refine mem_filter.2 ⟨mem_image.2 ⟨(r,s),?_,rfl⟩,hthin⟩
    simpa [orientations] using square_survives_bip hs χ hχ
  have hmean : ((thinSquares G K C).card : ℝ)/16 ≤
      μ.expect (fun χ => ((thinSquares G (bipGraph K χ) C).card : ℝ)) := by
    rw [expect_card_family μ (thinSquares G K C) _
      (fun χ => thinSquares_mono G (bipGraph K χ) K C (bipGraph_le K χ))]
    have h := sum_le_sum hp
    simpa [div_eq_mul_inv] using h
  obtain ⟨χ,hχ⟩ := μ.exists_expect_le (fun χ => ((thinSquares G (bipGraph K χ) C).card : ℝ))
  exact ⟨χ,hmean.trans hχ⟩

/-- Four arbitrary disjoint physical roles. They need not be new reservoirs.
The bipartition used for locks is retained separately. -/
noncomputable def coloredCells (G K : SimpleGraph V) (C : ℕ) (role : V → Fin 4) : ℕ :=
  ∑ p : V, ∑ A : V, ∑ z : V, (centers G K C role (fun _ => z) p A).card

lemma coloredCells_eq_orientations (G K : SimpleGraph V) (C : ℕ) (role : V → Fin 4) :
    coloredCells G K C role = ((thinOrientations G K C).filter fun rs =>
      role rs.1.1 = 0 ∧ role rs.1.2 = 2 ∧ role rs.2.1 = 3 ∧ role rs.2.2 = 1).card := by
  simp only [coloredCells,centers,rootPool,thinOrientations,orientations,
    card_eq_sum_ones,sum_filter,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro p _
  apply sum_congr rfl
  intro A _
  apply sum_congr rfl
  intro z _
  apply sum_congr rfl
  intro b _
  have hc := thinCell_iff_orientation G K C p A b z
  by_cases ht : ThinCell G K C p A b z
  · obtain ⟨hs,hcap⟩ := hc.1 ht
    simp [ht,hs,hcap,and_assoc,and_left_comm,and_comm]
  · have hn : ¬ (IsSquare K (p,A) (z,b) ∧ thinKey G C (squareKey (p,A) (z,b))) :=
      fun h => ht (hc.2 h)
    by_cases hs : IsSquare K (p,A) (z,b) <;>
      by_cases hcap : thinKey G C (squareKey (p,A) (z,b)) <;> simp_all

/-- Every counted square uses both frozen thin diagonals. We sacrifice a
constant factor to avoid any hidden shore or favorable-removal premise. -/
theorem exists_colored_cells (G K : SimpleGraph V) (C : ℕ) :
    ∃ role : V → Fin 4,
      ((thinSquares G K C).card : ℝ)/256 ≤ coloredCells G K C role := by
  let μ := fairColorLaw V (Fin 4)
  let S := thinOrientations G K C
  let F (role : V → Fin 4) := S.filter fun rs =>
    role rs.1.1 = 0 ∧ role rs.1.2 = 2 ∧ role rs.2.1 = 3 ∧ role rs.2.2 = 1
  have hprob (rs : Rung V × Rung V) (hrs : rs ∈ S) :
      μ.prob (fun role => rs ∈ F role) = (1 : ℝ)/256 := by
    have hs : IsSquare K rs.1 rs.2 := by
      exact (mem_filter.1 ((mem_filter.1 hrs).1)).2
    have he := four_color_probability (![rs.1.1,rs.1.2,rs.2.1,rs.2.2]) hs.frame_injective
      (![0,2,3,1] : Fin 4 → Fin 4)
    norm_num at he
    simpa [F,hrs,Fin.forall_fin_succ,Matrix.cons_val_zero,Matrix.cons_val_succ] using he
  have hmean : μ.expect (fun role => ((F role).card : ℝ)) = (S.card : ℝ)/256 := by
    rw [expect_card_family μ S F (fun _ => filter_subset _ _)]
    simp_rw [sum_congr rfl hprob]
    simp [div_eq_mul_inv]
  obtain ⟨role,hrole⟩ := μ.exists_expect_le (fun role => ((F role).card : ℝ))
  rw [hmean] at hrole
  have hs : ((thinSquares G K C).card : ℝ) ≤ S.card := by
    rw [thinOrientations_card]
    have h : (0 : ℝ) ≤ (thinSquares G K C).card := Nat.cast_nonneg _
    push_cast; nlinarith
  refine ⟨role,?_⟩
  rw [coloredCells_eq_orientations]
  exact (div_le_div_of_nonneg_right hs (by norm_num : (0 : ℝ) ≤ 256)).trans hrole

end WeakSector
