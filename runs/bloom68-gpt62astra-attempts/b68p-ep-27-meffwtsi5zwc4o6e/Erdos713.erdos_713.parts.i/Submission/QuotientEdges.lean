import Submission.QuotientVariance
import Submission.QuotientSlots

/-! A dense-block quotient keeps the leading constant in the directed edge count.
Joint-neighbour supply and the gate order control the diagonal-block error. -/
namespace E713.Quotient
open Finset Gate SimpleGraph
open scoped Classical
noncomputable section
set_option maxHeartbeats 500000
variable {X I : Type*} [Fintype X] [Fintype I] {G : SimpleGraph X}

theorem retained [DecidableEq X] (C : I → Finset X) (dis : ∀ i j, i ≠ j → Disjoint (C i) (C j))
    {R U V D : ℝ} (hR : 0 < R) (hU : U ≤ 2*R) (hD : 0 ≤ D)
    (lo : ∀ i, R/2 ≤ (C i).card) (hi : ∀ i, ((C i).card : ℝ) ≤ U)
    (diag : ∀ i, ((C i).card : ℝ) ≤ V)
    (close : ∀ i, ∀ x ∈ C i, ∀ y ∈ C i, ((symmDiff (nb G x) (nb G y)).card : ℝ) ≤ D) :
    mass (cover C) (cover C) (entry G) ≤ U^2*arcs (blockGraph G C) + (cover C).card*V + 32000000*(cover C).card*D := by
  let B := blockGraph G C
  let E (i j : I) := err G (C i) (C j)
  have eh (i j) : 0 ≤ E i j := err_nonneg ..
  have hh (i j) : mass (C i) (C j) (entry G) ≤ U^2*entry B i j + (if j=i then (C i).card*V else 0) + 8000000/R*(E i j+E j i) := by
    have nonneg : 0 ≤ 8000000/R*(E i j+E j i) := mul_nonneg (by positivity) (add_nonneg (eh ..) (eh ..))
    have hm := mass_edges_le (G := G) (C i) (C j)
    by_cases eq : j=i
    · subst j; simp only [if_true]; have d := mul_le_mul_of_nonneg_left (diag i) (Nat.cast_nonneg (α := ℝ) (C i).card)
      linarith only [hm,d,nonneg,mul_nonneg (sq_nonneg U) (entry_nonneg B i i)]
    simp only [if_neg eq,add_zero]; by_cases hd : Dense G (C i) (C j)
    · have adj : B.Adj i j := ⟨Ne.symm eq,hd⟩; rw [entry,if_pos adj,mul_one]
      have u2 := mul_le_mul (hi i) (hi j) (by positivity) ((Nat.cast_nonneg _).trans (hi i))
      nlinarith only [hm,u2,nonneg]
    · have ne : ¬B.Adj i j := fun h => hd h.2; rw [entry,if_neg ne,mul_zero,zero_add]
      have v := nondense_loss _ _ hR (lo i) (lo j) ((hi i).trans hU) ((hi j).trans hU) hd
      apply le_of_mul_le_mul_left (a := R) _ hR
      dsimp only [E]; calc
        _ ≤ _ := v
        _ = _ := by field_simp
  have eb := total_err C dis hD close (fun i => (hi i).trans hU)
  change (∑ i, ∑ j, E i j) ≤ _ at eb
  have eb' := mul_le_mul_of_nonneg_left (add_le_add eb eb) (show 0 ≤ 8000000/R by positivity)
  have eqbudget : 8000000/R*(2*R*(cover C).card*D+2*R*(cover C).card*D) = 32000000*(cover C).card*D := by field_simp; ring
  rw [eqbudget] at eb'
  have flip : ∑ i, ∑ j, E j i = ∑ i, ∑ j, E i j := sum_comm
  have arc : ∑ i, ∑ j, entry B i j = (arcs B : ℝ) := all_edges _
  have bnd := sum_le_sum (s := univ) (fun i _ => sum_le_sum (s := univ) fun j _ => hh i j)
  rw [blocks_cover C dis] at bnd
  simp only [sum_add_distrib,← mul_sum,sum_ite_eq',mem_univ,if_true,← sum_mul,card_cover C dis,arc,flip] at bnd
  exact bnd.trans (add_le_add_right eb' _)

variable {k n N : ℕ} {G₀ : SimpleGraph (Fin n)} {C : Fin N → Finset (Fin n)} {η : ℝ}

private theorem cover_le : ((cover C).card : ℝ) ≤ n := by exact_mod_cast (show (cover C).card ≤ n by simpa only [Fintype.card_fin] using card_le_univ (cover C))

theorem sizes (H : Input (k := k) G₀ C η) :
    (1-η)*(N:ℝ)*r k ≤ n ∧ (1-η)*(n:ℝ) ≤ (1+η)*N*r k := by
  have l := sum_le_sum (s := univ) (fun i _ => H.lo i)
  have u := sum_le_sum (s := univ) (fun i _ => H.hi i)
  simp only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,card_cover C H.dis] at l u
  have ht : ((univ \ cover C).card : ℝ) + (cover C).card = n := by exact_mod_cast (show (univ \ cover C).card + (cover C).card = n by simpa only [card_univ,Fintype.card_fin] using card_sdiff_add_card_eq_card (subset_univ (cover C)))
  constructor <;> nlinarith only [l,u,ht,H.outside,cover_le (C := C)]

theorem diagonal_bound (H : Input (k := k) G₀ C η) (hk : 1000 ≤ k) (hη : 0 ≤ η) (small : η ≤ 1/100)
    (large : 4 ≤ η*k) (i) : ((C i).card : ℝ) ≤ η*d0 k n := by
  have hs : 0 ≤ d0 k n := Real.sqrt_nonneg _
  by_cases he : (C i).Nonempty
  · obtain ⟨x,hx⟩ := he
    have sub : joint G₀ (C i) ⊆ nb G₀ x := by
      intro y hy; simp only [joint,mem_filter,mem_univ,true_and] at hy; simp [nb,hy x hx]
    have ord : (k:ℝ)*r k ≤ (nb G₀ x).card := by exact_mod_cast (guards hk).2.2.2.trans ((H.supply i).le.trans (card_le_card sub))
    have rel := mul_le_mul_of_nonneg_left (ord.trans (H.degree x)) hη
    have kbig := mul_le_mul_of_nonneg_right large (Nat.cast_nonneg (α := ℝ) (r k))
    have v := mul_le_mul_of_nonneg_right (show 1+η ≤ 2 by linarith) (mul_nonneg hη hs)
    have u := mul_le_mul_of_nonneg_right (show 1+η ≤ 2 by linarith) (Nat.cast_nonneg (α := ℝ) (r k))
    nlinarith only [H.hi i,rel,kbig,v,u]
  · rw [not_nonempty_iff_eq_empty.mp he]; simpa using mul_nonneg hη hs

theorem arcs_bound (H : Input (k := k) G₀ C η) (hk : 1000 ≤ k) (hη : 0 ≤ η) (small : η ≤ 1/100)
    (large : 4 ≤ η*k) :
    (1-40000000*η)*n*d0 k n ≤ ((1+η)*r k)^2 * arcs (blockGraph G₀ C) := by
  have rpos : 0 < (r k : ℝ) := by unfold r; exact_mod_cast Nat.mul_pos (by decide : 0<200) (pow_pos (by omega) _)
  have hs : 0 ≤ d0 k n := Real.sqrt_nonneg _
  have u := mul_le_mul_of_nonneg_right (show 1+η ≤ 2 by linarith) rpos.le
  have l := mul_le_mul_of_nonneg_right (show 1/2 ≤ 1-η by linarith) rpos.le
  have low (i) : (r k:ℝ)/2 ≤ (C i).card := by linarith only [l,H.lo i]
  have diag := diagonal_bound H hk hη small large
  have ret := retained (G := G₀) (R := (r k : ℝ)) (U := (1+η)*r k) (V := η*d0 k n) (D := η*d0 k n) C H.dis rpos u (mul_nonneg hη hs) low H.hi diag H.close
  have outside := uncovered_edges (G := G₀) (cover C) H.degree
  have e1 := mul_le_mul H.outside (mul_le_mul_of_nonneg_right (show 1+η ≤ 2 by linarith) hs) (mul_nonneg (by linarith) hs) (mul_nonneg hη (Nat.cast_nonneg _))
  have e2 := mul_le_mul_of_nonneg_right (cover_le (C := C)) (mul_nonneg hη hs)
  have pos := mul_nonneg (mul_nonneg hη (Nat.cast_nonneg (α := ℝ) n)) hs
  nlinarith only [H.many,ret,outside,e1,e2,pos]

end
end E713.Quotient
