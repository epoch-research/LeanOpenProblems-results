import Submission.E713.PlaneAxisWedges

/-! Simultaneous choice of a line, two axes, and all remaining typical directions.
Small total score controls the exceptional set; the degree cap controls the number
of incidences with it. -/
open Finset SimpleGraph
open scoped Classical BigOperators
namespace E713.Pencil.PlaneAxisDetail
noncomputable section
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A selected vertex has both a typical degree and few missing joins. -/
structure Typical (G : SimpleGraph V) [DecidableRel G.Adj] (e d : ℝ) (x : V) : Prop where
  deg : (G.degree x : ℝ) ∈ Set.Icc ((1-e)*d) ((1+e)*d)
  holes_le : (holes G x : ℝ) ≤ e*d^2

/-- Local estimates before converting incidences into cells and diagonals. -/
structure Local (A : Axis G) (I : Finset V) (e d : ℝ) : Prop where
  dir_mem : ∀ i ∈ I, G.Adj A.l i ∧ i ≠ A.h ∧ i ≠ A.v
  line : Typical G e d A.l
  horiz : Typical G e d A.h
  vert : Typical G e d A.v
  dir : ∀ i ∈ I, Typical G e d i
  omitted : (((G.neighborFinset A.l) \ I).card : ℝ) ≤ e*d + 2

private theorem sum_inter_neighbors (B : Finset V) :
    ∑ x, ((G.neighborFinset x) ∩ B).card = ∑ y ∈ B, G.degree y := by
  have he (x : V) : G.neighborFinset x ∩ B = B.filter (G.Adj x) := by
    ext y; simp [and_comm]
  simp_rw [he, card_filter]
  rw [sum_comm]
  apply sum_congr rfl; intro y _
  rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter, card_filter]
  apply sum_congr rfl; intro x _; simp only [G.adj_comm x y]

private theorem typical_of_score {d e : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e) (he' : e ≤ 1)
    {x : V} (hx : score G d x ≤ (e*d)^2) : Typical G e d x := by
  unfold score at hx
  have hs : ((G.degree x : ℝ)-d)^2 ≤ (e*d)^2 := by
    linarith only [hx, Nat.cast_nonneg (α := ℝ) (holes G x)]
  obtain ⟨hl,hu⟩ := abs_le_of_sq_le_sq' hs (mul_nonneg he hd)
  refine ⟨⟨by linarith only [hl], by linarith only [hu]⟩, ?_⟩
  have h₂ : e^2 ≤ e := by nlinarith only [mul_nonneg he (sub_nonneg.mpr he')]
  nlinarith only [hx, sq_nonneg ((G.degree x : ℝ)-d), mul_le_mul_of_nonneg_right h₂ (sq_nonneg d)]

/-- The score threshold is `(e d)²`, so at most `e² d²` vertices are atypical.
Some typical vertex then sees at most `e d` of the atypical vertices. -/
theorem exists_local {e d : ℝ} (he : 0 < e) (he' : e ≤ 1/10) (hd : 10 ≤ d)
    (hdn : d^2 = Fintype.card V) (hcap : ∀ x, (G.degree x : ℝ) ≤ 2*d)
    (hscore : ∑ x, score G d x ≤ e^4*d^4) :
    ∃ (A : Axis G) (I : Finset V), Local A I e d := by
  have hd0 : 0 < d := by linarith only [hd]
  let B := univ.filter (fun x => (e*d)^2 < score G d x)
  have hB : (B.card : ℝ) ≤ e^2*d^2 := by
    apply le_of_mul_le_mul_right (a := (e*d)^2) (by
      calc
        (B.card : ℝ) * (e*d)^2 = ∑ _ ∈ B, (e*d)^2 := by simp
        _ ≤ ∑ x ∈ B, score G d x := sum_le_sum fun x hx => (mem_filter.mp hx).2.le
        _ ≤ ∑ x, score G d x := sum_le_univ_sum_of_nonneg (score_nonneg G d)
        _ ≤ e^4*d^4 := hscore
        _ = e^2*d^2 * (e*d)^2 := by ring) (by positivity)
  have typ (x : V) (hx : x ∉ B) : Typical G e d x := by
    apply typical_of_score hd0.le he.le (by linarith only [he'])
    exact le_of_not_gt fun h => hx (mem_filter.mpr ⟨mem_univ _,h⟩)
  have countI : ∑ x, (((G.neighborFinset x ∩ B).card : ℕ) : ℝ) ≤ B.card*(2*d) := by
    rw [← Nat.cast_sum, sum_inter_neighbors, Nat.cast_sum]
    simpa only [sum_const, nsmul_eq_mul] using sum_le_sum (s := B) (fun x _ => hcap x)
  have hbcomp : d^2/2 ≤ (Bᶜ.card : ℝ) := by
    have hs : e^2 ≤ 1/2 := (sq_le_sq₀ he.le (by norm_num : (0:ℝ) ≤ 1/10)).mpr he' |>.trans (by norm_num)
    have hsum : (B.card : ℝ) + Bᶜ.card = Fintype.card V := by exact_mod_cast card_add_card_compl B
    nlinarith only [hsum, hdn, hB, mul_le_mul_of_nonneg_right hs (sq_nonneg d)]
  have ex : ∃ l ∈ Bᶜ, ((G.neighborFinset l ∩ B).card : ℝ) ≤ e*d := by
    by_contra! no
    have h : (Bᶜ.card : ℝ)*(e*d) ≤ B.card*(2*d) := calc
      _ = ∑ _ ∈ Bᶜ, e*d := by simp
      _ ≤ ∑ x ∈ Bᶜ, ((G.neighborFinset x ∩ B).card : ℝ) := sum_le_sum fun x hx => (no x hx).le
      _ ≤ ∑ x, ((G.neighborFinset x ∩ B).card : ℝ) := sum_le_univ_sum_of_nonneg (fun _ => Nat.cast_nonneg _)
      _ ≤ _ := countI
    have hlt : (e^2*d^2)*(2*d) < (d^2/2)*(e*d) := by
      nlinarith only [mul_pos (show 0 < 1/2 - 2*e by linarith only [he']) (mul_pos he (pow_pos hd0 3))]
    linarith only [h, hlt, mul_le_mul_of_nonneg_right hB (by positivity : 0 ≤ 2*d),
      mul_le_mul_of_nonneg_right hbcomp (mul_nonneg he.le hd0.le)]
  obtain ⟨l,hl,hk⟩ := ex
  have T := typ l (mem_compl.mp hl)
  let N := G.neighborFinset l
  let S := N \ B
  have hcount : (S.card : ℝ) + (N ∩ B).card = G.degree l := by
    exact_mod_cast (card_sdiff_add_card_inter N B).trans (G.card_neighborFinset_eq_degree l)
  have hs : 1 < S.card := by
    have h₀ : ((N ∩ B).card : ℝ) ≤ e*d := hk
    have h₁ := T.deg.1
    have h₂ := mul_le_mul_of_nonneg_right he' hd0.le
    have : (1:ℝ) < S.card := by linarith only [hd, h₀, h₁, h₂, hcount]
    exact_mod_cast this
  obtain ⟨h,hh,v,hv,hhv⟩ := one_lt_card.mp hs
  have spec {x : V} (hx : x ∈ S) : G.Adj l x ∧ Typical G e d x :=
    ⟨(G.mem_neighborFinset l x).mp (mem_sdiff.mp hx).1, typ x (mem_sdiff.mp hx).2⟩
  let A : Axis G := ⟨l,h,v,(spec hh).1,(spec hv).1,hhv⟩
  let I := (S.erase h).erase v
  have sub : I ⊆ N := fun x hx => (mem_sdiff.mp (mem_erase.mp (mem_erase.mp hx).2).2).1
  refine ⟨A,I,⟨?_, T, (spec hh).2, (spec hv).2, ?_, ?_⟩⟩
  · intro i hi
    obtain ⟨hiv,hi'⟩ := mem_erase.mp hi
    obtain ⟨hih,hiS⟩ := mem_erase.mp hi'
    exact ⟨(spec hiS).1,hih,hiv⟩
  · intro i hi; exact (spec (mem_erase.mp (mem_erase.mp hi).2).2).2
  · have hv' : v ∈ S.erase h := mem_erase.mpr ⟨hhv.symm,hv⟩
    have h₁ : I.card + 1 = (S.erase h).card := card_erase_add_one hv'
    have h₂ := card_erase_add_one hh
    have h₃ := card_sdiff_add_card_eq_card sub
    have h₄ := card_sdiff_add_card_inter N B
    have heq : (N \ I).card = (N ∩ B).card + 2 := by change S.card + _ = _ at h₄; omega
    change ((N \ I).card : ℝ) ≤ e*d + 2
    rw [heq, Nat.cast_add, Nat.cast_ofNat]
    exact add_le_add_left hk 2

end
end E713.Pencil.PlaneAxisDetail
