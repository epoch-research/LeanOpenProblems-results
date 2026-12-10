import Submission.ShadowMomentBound

/-! Rich turns are controlled in *first* mass. The qualitative hereditary
bound is sufficient: its density parameter can be chosen before the order
cutoff. No moment estimate is asserted for the paths with a rich turn. -/

namespace Shadow713.Moment
open Finset SimpleGraph
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

private def fork (G : SimpleGraph V) (i p j : V) := bit (G.Adj i p ∧ G.Adj i j ∧ ¬Light G p j)
private def via (G : SimpleGraph V) (p z : V) := ∑ i, ∑ j, fork G i p j * bit (G.Adj j z)

private theorem via_nn (p z : V) : 0 ≤ via G p z :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ mul_nonneg (bit_nonneg _) (bit_nonneg _)

private theorem sum_bit (P : V → V → Prop) : ∑ i, ∑ j, bit (P i j) = ((univ.filter fun e : Pair V ↦ P e.1 e.2).card : ℝ) := by
  rw [← Fintype.sum_prod_type (fun e : Pair V ↦ bit (P e.1 e.2))]; exact sum_boole ..

private theorem paths_le (p z : V) : (P3 G p z : ℝ) ≤ cap G p z + via G p z + via G z p := by
  have hp : (P3 G p z : ℝ) = ∑ i, ∑ j, bit (Path3 G p i j z) := by
    have he : paths3 G p z = univ.filter (fun e : Pair V ↦ Path3 G p e.1 e.2 z) := by ext ⟨i,j⟩; simp [paths3]
    rw [P3,he]; exact (sum_bit (fun i j ↦ Path3 G p i j z)).symm
  have hc : cap G p z = ∑ i, ∑ j, bit (Clean G p z (i,j)) := (sum_bit (fun i j ↦ Clean G p z (i,j))).symm
  rw [hp,hc,via,via,sum_comm (f := fun i j ↦ fork G i z j * bit (G.Adj j p))]; simp only [← sum_add_distrib]
  apply sum_le_sum; intro i _; apply sum_le_sum; intro j _
  by_cases h : Path3 G p i j z
  · rcases h with ⟨h1,h2,h3,h4⟩
    by_cases hp : Light G p j <;> by_cases hz : Light G z i <;>
      simp [fork,bit,Clean,Path3,h1,h1.symm,h2,h2.symm,h3,h4,hp,hz]
  · rw [bit,if_neg h]; exact add_nonneg (add_nonneg (bit_nonneg _) (mul_nonneg (bit_nonneg _) (bit_nonneg _))) (mul_nonneg (bit_nonneg _) (bit_nonneg _))

private theorem forks_le (hG : J.Free G) (i : V) (δ : ℝ) (hδ : 0 < δ) :
    ∑ p, ∑ j, fork G i p j ≤ δ * (deg G i : ℝ)^2 + (starCut δ)^2 := by
  let A := univ.filter (G.Adj i)
  let R (u v : A) := ¬ Light G u.val v.val
  have hc : (Fintype.card A : ℝ) = deg G i := by exact_mod_cast Fintype.card_coe A
  have he : ∑ p, ∑ j, fork G i p j = ∑ u : A, ∑ v : A, bit (R u v) := by
    rw [← sum_subtype A (fun _ ↦ Iff.rfl) (fun p ↦ ∑ v : A, bit (¬Light G p v.val)),sum_filter]
    apply sum_congr rfl; intro p _; by_cases hp : G.Adj i p
    · rw [if_pos hp,← sum_subtype A (fun _ ↦ Iff.rfl) (fun j ↦ bit (¬Light G p j)),sum_filter]
      apply sum_congr rfl; intro j _; by_cases hj : G.Adj i j <;> simp [fork,bit,hp,hj]
    · simp [fork,bit,hp]
  rw [he]
  by_cases hlarge : starCut δ < (Fintype.card A : ℝ)
  · have hpos : 0 < (Fintype.card A : ℝ) := lt_trans (by unfold starCut; positivity) hlarge
    have hf (v : V) : (univ.filter fun x : A ↦ x.val = v).card ≤ 64 := by
      refine le_trans (card_le_card_of_injOn (t := {v}) Subtype.val (fun a ha ↦ mem_singleton.mpr (mem_filter.mp ha).2) (Subtype.val_injective.injOn)) ?_; simp
    have hs := star_sparse hG i (fun x : A ↦ x.val) (fun x ↦ ((mem_filter.mp x.2).2).symm) hf δ hδ hlarge
    change edgeProb R ≤ δ at hs
    rw [edgeProb,prob,avg,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,← sq,div_le_iff₀ (sq_pos_of_pos hpos),hc] at hs
    linarith [sq_nonneg (starCut δ)]
  · have hh : ∑ u : A, ∑ v : A, bit (R u v) ≤ ∑ _ : A, ∑ _ : A, (1:ℝ) := by
      gcongr with u _ v _; unfold bit; split <;> norm_num
    simp only [sum_const,card_univ,nsmul_eq_mul,mul_one,← sq] at hh
    have h := pow_le_pow_left₀ (Nat.cast_nonneg (Fintype.card A)) (le_of_not_gt hlarge) 2
    linarith [mul_nonneg hδ.le (sq_nonneg (deg G i : ℝ))]

private theorem via_total (hG : J.Free G) (δ L : ℝ) (hδ : 0 < δ) (hL : 0 ≤ L) (hd : ∀ x, (deg G x : ℝ) ≤ L) :
    ∑ p, ∑ z, via G p z ≤ Fintype.card V * (L * (δ*L^2 + (starCut δ)^2)) := by
  have sum_adj (j : V) : ∑ z, bit (G.Adj j z) = (deg G j : ℝ) := sum_boole ..
  have hper (i : V) : ∑ p, ∑ j, fork G i p j * deg G j ≤ L * (δ * L^2 + (starCut δ)^2) := by
    calc
      _ ≤ ∑ p, ∑ j, L * fork G i p j := by
        apply sum_le_sum; intro p _; apply sum_le_sum; intro j _; rw [mul_comm L]; exact mul_le_mul_of_nonneg_left (hd j) (bit_nonneg _)
      _ = L * (∑ p, ∑ j, fork G i p j) := by simp only [← mul_sum]
      _ ≤ L * (δ * (deg G i : ℝ)^2 + (starCut δ)^2) := mul_le_mul_of_nonneg_left (forks_le hG i δ hδ) hL
      _ ≤ _ := by gcongr; exact hd i
  calc
    _ = ∑ i, ∑ p, ∑ j, fork G i p j * deg G j := by
      unfold via; rw [sum_comm (f := fun i p ↦ ∑ j, fork G i p j * deg G j)]
      apply sum_congr rfl; intro p _; rw [sum_comm]; apply sum_congr rfl; intro i _; rw [sum_comm]; simp only [← mul_sum,sum_adj]
    _ ≤ ∑ _ : V, L * (δ*L^2 + (starCut δ)^2) := sum_le_sum fun i _ ↦ hper i
    _ = _ := by simp

private theorem tail_scalar {s a c P : ℝ} (hs : 0 < s) (ha : 0 ≤ a) (hc : 0 ≤ c) (hp : P ≤ c + a) (h : s < P) :
    P ≤ (4/s)*c^2 + 2*a := by
  by_cases hh : P ≤ 2*a
  · linarith [mul_nonneg (div_nonneg (by norm_num : (0:ℝ) ≤ 4) hs.le) (sq_nonneg c)]
  · have hc' : P ≤ 2*c := by linarith
    have hx : P*s ≤ (2*c)*(2*c) := mul_le_mul hc' (by linarith) hs.le (by positivity)
    have hy : P ≤ (4*c^2)/s := (le_div_iff₀ hs).mpr (by linarith)
    calc P ≤ 4*c^2/s := hy
         _ = (4/s)*c^2 := by ring
         _ ≤ _ := le_add_of_nonneg_right (by positivity)

/-- A finite bound for the actual `Shadow713.tail3`. `δ` is a free star
density tolerance; the last constant depends only on that tolerance. -/
theorem tail3_finite (hG : J.Free G) (δ L : ℝ) (s : ℕ) (hs : 0 < s) (hδ : 0 < δ) (hL : 0 ≤ L)
    (hd : ∀ x, (deg G x : ℝ) ≤ L) : (tail3 G s : ℝ) ≤
    (4/s)*momentConstant*((Fintype.card V : ℝ)^2 + Fintype.card V * L^3) +
    4 * Fintype.card V * (L * (δ*L^2 + (starCut δ)^2)) := by
  have hs' : (0:ℝ) < s := by exact_mod_cast hs
  have hper (p z : V) : (if s < P3 G p z then (P3 G p z : ℝ) else 0) ≤
      (4/s)*cap G p z^2 + 2*(via G p z + via G z p) := by
    by_cases hh : s < P3 G p z
    · rw [if_pos hh]; exact tail_scalar hs' (add_nonneg (via_nn ..) (via_nn ..)) (cap_nonneg ..) (by linarith [paths_le (G := G) p z]) (by exact_mod_cast hh)
    · rw [if_neg hh]; exact add_nonneg (by positivity) (mul_nonneg (by norm_num) (add_nonneg (via_nn ..) (via_nn ..)))
  have hsum := sum_le_sum (s := univ) fun p _ ↦ sum_le_sum (s := univ) fun z _ ↦ hper p z
  have hrev : ∑ p, ∑ z, via G z p = ∑ p, ∑ z, via G p z := sum_comm
  simp only [sum_add_distrib,← mul_sum,hrev] at hsum
  have hdeg : ∑ p, (deg G p : ℝ)^3 ≤ Fintype.card V * L^3 := by
    calc _ ≤ ∑ _ : V, L^3 := sum_le_sum fun p _ ↦ pow_le_pow_left₀ (by positivity) (hd p) _
         _ = _ := by simp
  have hmo := (clean_moment hG).trans (mul_le_mul_of_nonneg_left (add_le_add_right hdeg _) momentConstant_pos.le)
  have hcost := mul_le_mul_of_nonneg_left hmo (show (0:ℝ) ≤ 4/s by positivity)
  have hbad := via_total hG δ L hδ hL hd
  simp only [tail3,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero]; linarith only [hsum,hcost,hbad]

end
end Shadow713.Moment
