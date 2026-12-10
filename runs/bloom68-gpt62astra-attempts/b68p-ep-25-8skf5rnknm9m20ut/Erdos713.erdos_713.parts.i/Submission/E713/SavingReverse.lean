import Submission.E713.SavingTransfer

/-! # Reversing the high-common-degree incidences

Cauchy--Schwarz on all ordered hub pairs replaces successive applications of
popular-row/popular-entry selection. The first moment of `R` is bounded in terms
of the incidence-weighted common degree. **Two** independent band selections
then retain both the common degree and the original codegree.
-/
namespace E713.SavingProof
open Finset SimpleGraph MixedLink MildProof
open scoped Classical
noncomputable section
variable {X Y : Type*} [Fintype X] [Fintype Y]

lemma layer_degree (R : X → Y → Prop) {D k : ℕ} (dx : ∀ x, deg R x ≤ D)
    (dy : ∀ y, deg (tr R) y ≤ D) (p : Y) : k*deg (layer (tr R) k).Adj p ≤ D^2 := by
  let I := layer (tr R) k
  calc
    _ = ∑ _y ∈ nbr I.Adj p, k := by simp [deg,mul_comm,I]
    _ ≤ ∑ y ∈ nbr I.Adj p, code (tr R) (p,y) := sum_le_sum fun y hy ↦ (mem_pool.mp (mem_filter.mp hy).2).2.1
    _ ≤ ∑ y, code (tr R) (p,y) := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by simp)
    _ = ∑ x ∈ nbr (tr R) p, deg R x := by
      simp only [code,both,card_filter,tr]; rw [sum_comm]; simp only [deg,nbr,sum_filter,card_filter,ite_and,sum_ite_irrel,sum_const_zero]
    _ ≤ deg (tr R) p * D := sum_le_card_nsmul _ _ _ (fun x _ ↦ dx x)
    _ ≤ _ := by rw [sq]; gcongr; exact dy p

def weight (d : Data X Y) := ∑ P ∈ (univ : Finset Y).offDiag,
  code d.I.Adj P * rectangles (tr d.G) d.W P

private def choices (d : Data X Y) (p : Y) (V : Pair X) := ((d.N V).filter (d.I.Adj p)).offDiag

omit [Fintype X] in
private lemma choices_swap (d : Data X Y) (V : Pair X) :
    ∑ p, (choices d p V).card = ∑ P ∈ (univ : Finset Y).offDiag,
      if crosses d.G V P then code d.I.Adj P else 0 := by
  have e (p : Y) : choices d p V = univ.offDiag.filter (fun P : Pair Y ↦
      crosses d.G V P ∧ d.I.Adj P.1 p ∧ d.I.Adj P.2 p) := by
    ext P; rw [mem_filter,mem_offDiag]; simp only [mem_univ,true_and]
    rw [choices,mem_offDiag,mem_filter,mem_filter,crosses]
    rw [d.I.adj_comm p P.1,d.I.adj_comm p P.2]
    simp only [Data.N,both]; tauto
  simp only [e,card_filter]; rw [sum_comm]; simp [code,both,card_filter,ite_and]

omit [Fintype X] in
private lemma reach_sq_slot (d : Data X Y) (A V : Pair X) : d.R A V ^ 2 ≤
    d.R A V + ∑ p ∈ d.N A, (choices d p V).card := by
  by_cases hn : (d.N A).Nonempty
  · obtain ⟨p,hp,hm⟩ := exists_mem_eq_sup (d.N A) hn (fun p ↦ ((d.N V).filter (d.I.Adj p)).card)
    change d.R A V = _ at hm
    have h := single_le_sum (f := fun p ↦ (choices d p V).card) (fun _ _ ↦ Nat.zero_le _) hp
    have he : (choices d p V).card = d.R A V * d.R A V - d.R A V := by simp only [choices,offDiag_card,← hm]
    rw [he] at h; rw [sq]; omega
  · simp [Data.R,not_nonempty_iff_eq_empty.mp hn]

/-- No matching of the family is used: the multiplicity of a maximizing point
is bounded by the square of its original degree. -/
theorem reach_moment (d : Data X Y) {D : ℕ} (hD : ∀ p, (d.row p).card ≤ D) :
    reach d ^ 2 ≤ d.W.card^2 * (reach d + D^2*weight d) := by
  have cs := sum_mul_sq_le_sq_mul_sq (d.W ×ˢ d.W) (fun _ ↦ (1:ℕ)) (fun AV ↦ d.R AV.1 AV.2)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,card_product,← sq,sum_product] at cs
  apply cs.trans; apply Nat.mul_le_mul_left
  have h := sum_le_sum (s := d.W) fun A _ ↦ sum_le_sum (s := d.W) fun V _ ↦ reach_sq_slot d A V
  simp only [sum_add_distrib] at h; apply h.trans; apply Nat.add_le_add_left
  let f := fun p V ↦ (choices d p V).card
  calc
    _ = ∑ V ∈ d.W, ∑ p, (d.F p).card * f p V := by
      rw [sum_comm]; apply sum_congr rfl; intro V _
      simp only [Data.F,card_filter,sum_mul,ite_mul,one_mul,zero_mul,f]
      rw [sum_comm]; simp only [sum_ite_mem_eq]
    _ ≤ ∑ V ∈ d.W, ∑ p, D^2 * f p V := by
      gcongr with V _ p _; exact (F_bound d p).trans (Nat.pow_le_pow_left (hD p) _)
    _ = _ := by
      simp only [← mul_sum,f,choices_swap]; congr 1; rw [sum_comm]; apply sum_congr rfl; intro P _
      simp only [rectangles,card_filter,mul_sum,mul_ite,mul_one,mul_zero,crosses_flip d.G]

/-- Two dyadic selections made *on the same incidences*. Reversal counts no
pair as distinct until the second transfer, applied to `W'`, has bounded its
multiplicity. -/
theorem reverse_selection (R : X → Y → Prop) {n k K : ℕ} (hn : 0 < n)
    (hx : Fintype.card X ≤ n) (hy : Fintype.card Y ≤ n) :
    let W := pool R K
    let I := layer (tr R) k
    ∃ c K' : ℕ, ∃ W' : Finset (Pair Y), 0 < c ∧ c ≤ n ∧ 0 < K' ∧ K' ≤ n ∧
      W' ⊆ pool (tr R) K' ∧ (∀ P ∈ W', c ≤ code I.Adj P) ∧
      weight (subData R W k) ≤ levels n * (2*c) * levels n * inc (tr R) W' K ∧
      inc (tr R) W' K ≤ W.card*(2*K)^2 := by
  dsimp only
  let W := pool R K
  let I := layer (tr R) k
  let cnt := rectangles (tr R) W
  let U := (univ : Finset Y).offDiag
  obtain ⟨c,hc,hcn,h1⟩ := select_band U (code I.Adj) (fun P ↦ code I.Adj P*cnt P) hn
    (fun _ _ ↦ (card_le_univ _).trans hy) (fun _ _ h ↦ by simp [h])
  let good := U.filter fun P ↦ band c (code I.Adj P)
  obtain ⟨K',hK',hKn,h2⟩ := select_band good (code (tr R)) cnt hn (fun _ _ ↦ (card_le_univ _).trans hx)
    (fun P _ hz ↦ Nat.eq_zero_of_le_zero (by simpa [hz] using rectangles_le (tr R) W P))
  let W' := good.filter fun P ↦ band K' (code (tr R) P)
  have hW (P) (hP : P ∈ W') := mem_filter.mp hP
  refine ⟨c,K',W',hc,hcn,hK',hKn,fun P hP ↦ mem_filter.mpr ⟨(mem_filter.mp (hW P hP).1).1,(hW P hP).2⟩,
    fun P hP ↦ (mem_filter.mp (hW P hP).1).2.1,?_,?_⟩
  · calc
      _ ≤ _ := h1
      _ ≤ levels n * ∑ P ∈ good, (2*c)*cnt P := by
        gcongr with P hP; exact (mem_filter.mp hP).2.2.le
      _ ≤ levels n*((2*c)*(levels n*inc (tr R) W' K)) := by rw [← mul_sum]; gcongr; exact h2
      _ = _ := by ring
  · change (∑ P ∈ W', rectangles (tr R) W P) ≤ _
    rw [rectangles_reverse]; apply sum_le_card_nsmul; intro V hV
    exact (rectangles_le ..).trans (Nat.pow_le_pow_left (mem_pool.mp hV).2.2.le _)

end
end E713.SavingProof
