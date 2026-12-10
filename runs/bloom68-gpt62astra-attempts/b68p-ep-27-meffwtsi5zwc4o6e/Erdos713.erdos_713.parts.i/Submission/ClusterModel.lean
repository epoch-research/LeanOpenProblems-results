import Submission.ClusterRow

/-! Rounding a recurrent row to a chart of mutually close ordinary vertices. -/
namespace E713.Cluster
open Finset SimpleGraph Gate
open scoped Classical
noncomputable section
variable {n k M : ℕ} {G : SimpleGraph (Fin n)} {τ β a D : ℝ}

/-- Missing incidences are measured one at a time, without any assumption that
all the vertices of a type have the same neighbourhood. -/
private theorem flip_misses (b : Fin n) (S : Finset (Fin n)) :
    ∑ w ∈ S, (nb G b \ nb G w).card = ∑ y ∈ nb G b, (S \ nb G y).card := by
  have row (w : Fin n) : @filter _ (fun y => ¬ G.Adj w y) (fun _ => Classical.propDecidable _) (nb G b) = nb G b \ nb G w := by ext; simp
  have col (y : Fin n) : @filter _ (fun w => ¬ G.Adj w y) (fun _ => Classical.propDecidable _) S = S \ nb G y := by ext w; simp [G.adj_comm w y]
  simpa only [row,col] using Wedge.flip_count S (nb G b) (fun w y => ¬G.Adj w y)

/-- The centre is retained. The supply is a joint neighbourhood of the entire chart. -/
structure Chart (G : SimpleGraph (Fin n)) (k : ℕ) (a D : ℝ) (b : Fin n) (C : Finset (Fin n)) : Prop where
  centre : b ∈ C
  lo : (1-7*a)*r k ≤ (C.card : ℝ)
  hi : (C.card : ℝ) ≤ (1+a)*r k
  radius : ∀ w ∈ C, gap G b w ≤ 4*a*D
  supply : h k < (Quotient.joint G C).card

theorem local_model (H : Bounds G k M τ β a D) {b : Fin n} (hb : b ∈ good G k τ β (a^2) D) :
    ∃ C, Chart G k a D b C := by
  obtain ⟨x,hx,hs,supply,rowBad⟩ := choose_row H hb
  let S := nb G x ∩ near G τ b
  let F := badYs G k τ β b x
  have subF : F ⊆ nb G b := filter_subset ..
  have Smax : (S.card : ℝ) ≤ (1+a^2)*r k := (Nat.cast_le.mpr hs.le).trans H.smax
  have Shi : (S.card : ℝ) ≤ (1+a)*r k :=
    Smax.trans (mul_le_mul_of_nonneg_right (by linarith only [H.sq_le]) H.rpos.le)
  have two : (S.card : ℝ) ≤ 2*r k := Shi.trans (mul_le_mul_of_nonneg_right (by linarith only [H.small]) H.rpos.le)
  have lo := (mem_filter.mp hb).2.1
  have goodY (y) (hy : y ∈ nb G b) (ok : y ∉ F) : (1-β)*r k ≤ ((S ∩ nb G y).card : ℝ) := by
    have hh : (1-β)*r k ≤ (((nb G x ∩ nb G y) ∩ near G τ b).card : ℝ) :=
      le_of_not_gt (fun h => ok (mem_filter.mpr ⟨hy,h⟩))
    simpa only [S,inter_right_comm (nb G x) (near G τ b)] using hh
  have rowlt : (F.card : ℝ) < (nb G b).card := by
    change (F.card : ℝ) ≤ _ at rowBad
    nlinarith only [lo,rowBad,H.dpos,mul_le_mul_of_nonneg_right (show a^2 ≤ 1/4 by linarith only [H.sq_le,H.small]) H.dpos.le]
  obtain ⟨y,hy,yok⟩ := exists_mem_notMem_of_card_lt_card (Nat.cast_lt.mp rowlt)
  have Slo : (1-β)*r k ≤ (S.card : ℝ) := (goodY y hy yok).trans (Nat.cast_le.mpr (card_le_card inter_subset_left))
  have missY (z) (hz : z ∈ nb G b) : ((S \ nb G z).card : ℝ) ≤ 2*a^2*r k + (if z ∈ F then 2*(r k : ℝ) else 0) := by
    split_ifs with bad
    · have l : ((S \ nb G z).card : ℝ) ≤ S.card := Nat.cast_le.mpr (card_le_card sdiff_subset)
      nlinarith only [l,two,mul_nonneg (sq_nonneg a) H.rpos.le]
    · have part : ((S \ nb G z).card : ℝ) + (S ∩ nb G z).card = S.card := by exact_mod_cast card_sdiff_add_card_inter S (nb G z)
      nlinarith only [part,Smax,goodY z hz bad,mul_le_mul_of_nonneg_right H.beta H.rpos.le]
  have total : ∑ w ∈ S, ((nb G b \ nb G w).card : ℝ) ≤ 6*a^2*r k*D := calc
    _ = ∑ z ∈ nb G b, ((S \ nb G z).card : ℝ) := by exact_mod_cast flip_misses (G := G) b S
    _ ≤ ∑ z ∈ nb G b, (2*a^2*r k + (if z ∈ F then 2*(r k : ℝ) else 0)) := sum_le_sum missY
    _ = (nb G b).card*(2*a^2*r k) + F.card*(2*(r k : ℝ)) := by
      rw [sum_add_distrib,sum_ite_mem,inter_eq_right.mpr subF]; simp
    _ ≤ _ := by
      change (F.card : ℝ) ≤ _ at rowBad
      nlinarith only [mul_le_mul_of_nonneg_right (H.deg_two b) (show 0 ≤ 2*a^2*r k by positivity),
        mul_le_mul_of_nonneg_right rowBad H.rpos.le]
  let C := S.filter (fun w => ((nb G b \ nb G w).card : ℝ) ≤ a*D)
  have sub : C ⊆ S := filter_subset ..
  have cut : ((S \ C).card : ℝ) ≤ 6*a*r k := by
    have c := charge (w := fun w => ((nb G b \ nb G w).card : ℝ)) (c := a*D) (sdiff_subset (s := S) (t := C))
      (fun _ _ => Nat.cast_nonneg _) (by
        intro w hw; obtain ⟨hin,hout⟩ := mem_sdiff.mp hw
        exact (lt_of_not_ge (fun h => hout (mem_filter.mpr ⟨hin,h⟩))).le)
    apply le_of_mul_le_mul_right (a := a*D) _ (mul_pos H.pos H.dpos)
    nlinarith only [c,total]
  refine ⟨C,?_,?_,(Nat.cast_le.mpr (card_le_card sub)).trans Shi,?_,?_⟩
  · refine mem_filter.mpr ⟨mem_inter.mpr ⟨Wedge.mem_nb.mpr (Wedge.mem_nb.mp hx).symm,in_near.mpr (Or.inl rfl)⟩,?_⟩
    simpa using mul_nonneg H.pos.le H.dpos.le
  · have part : ((S \ C).card : ℝ) + C.card = S.card := by exact_mod_cast card_sdiff_add_card_eq_card sub
    nlinarith only [Slo,part,cut,mul_le_mul_of_nonneg_right (H.beta.trans H.sq_le) H.rpos.le]
  · intro w hw; have close := (mem_filter.mp hw).2
    nlinarith only [gap_le G b w,close,H.deg w,lo,mul_le_mul_of_nonneg_right H.sq_le H.dpos.le,
      mul_le_mul_of_nonneg_right (H.beta.trans H.sq_le) H.dpos.le]
  · apply supply.trans_le; apply card_le_card
    intro z hz; exact in_joint.mpr fun w hw => in_joint.mp hz w (sub hw)

end
end E713.Cluster
