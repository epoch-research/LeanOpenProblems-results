import Submission.Proof.FiberSweep
import Submission.Proof.FiberSweepScript
import Submission.Proof.FiberSweepContacts

/-! Inserting the window/endpoint, true-pair and polar-location budgets in
the finite partition theorem. Both rounding inequalities on `r` are explicit. -/
namespace Research104.FiberSweep
noncomputable section
open Finset
open scoped Classical
variable {G M X J : Type*} [Fintype G] [Fintype M] [Fintype X] [Fintype J]

structure Stats where
  starts : ℕ
  ends : ℕ
  swaps : ℕ
  seams : ℕ

def Movie.stats {w : List G} : Movie G w → Stats
  | .start u => ⟨u.length,0,0,0⟩
  | .step m (.push ..) | .step m (.pop ..) => { m.stats with ends := m.stats.ends+1 }
  | .step m (.swap ..) => { m.stats with swaps := m.stats.swaps+1 }
  | .step m (.seam _ c ..) => { m.stats with seams := m.stats.seams+c.length }

theorem Movie.budget_stats {w : List G} (m : Movie G w) (p : ℝ) :
    m.budget p=m.stats.starts+2*(m.stats.ends:ℝ)+(3*p)*m.stats.swaps+m.stats.seams/p := by
  induction m with
  | start w => simp [Movie.stats,Movie.budget]
  | step m e ih => cases e <;> simp [Movie.stats,Movie.budget,Edit.cost,ih,add_div] <;> ring

/-- Exactly the two sets of nominated graph names in a nonempty or empty
bin, not all active labels one might have placed in that bin. -/
def Drawing.labels (T : Drawing G M X J) (s : Bits G) (H : ℕ) (j : J) (k : Option G) :=
  (T.bin s H j k).image (fun m => (T.mark m).a) ∪ (T.bin s H j k).image (fun m => (T.mark m).b)

omit [Fintype X] in
theorem Drawing.used_labels (T : Drawing G M X J) (s : Bits G) (H : ℕ) :
    ∑ j, ∑ k, (T.labels s H j k).card ≤ ∑ j, ((T.movie j).used s).card := by
  apply sum_le_sum; intro j _; rw [card_eq_sum_card_fiberwise (t := univ) (f := Prod.fst) (fun _ _ => mem_univ _)]
  apply sum_le_sum; intro k _; apply card_le_card_of_injOn (fun g => (k,g)) _ (fun _ _ _ _ e => congrArg Prod.snd e)
  intro g hg; apply mem_filter.mpr; refine ⟨?_,rfl⟩
  rcases mem_union.mp hg with hg|hg <;> obtain ⟨m,hm,rfl⟩ := mem_image.mp hg
  · exact (T.both_used s H hm).1
  · exact (T.both_used s H hm).2

/-- Loss/visit/cap conclusion, with no parameter involving a scalar
crossing count. `seams` counts outgoing fragments, not the number of slices. -/
theorem partition_at_scale (T : Drawing G M X J) (K t r n C : ℕ) (ht : 0<t) (lo : n≤r*t) (hi : t*r≤2*n)
    (width : ∀ j, (univ.filter fun x => T.window x=j).card ≤ t)
    (start : ∑ j, (T.movie j).stats.starts ≤ C*n*r) (stop : ∑ j, (T.movie j).stats.ends ≤ C*n*r)
    (swap : ∑ j, (T.movie j).stats.swaps ≤ C*n^2) (seam : ∑ j, (T.movie j).stats.seams ≤ C*r^2)
    (ties : T.tieBill ≤ C*n^2) :
    ∃ s : Bits G, ((T.lost s (K*t)).card : ℝ) ≤ 2*(C*(n:ℝ)*r+Fintype.card M*Real.exp (-(K:ℝ))+1) ∧
      (∑ j, (((T.movie j).used s).card : ℝ)) ≤ 2*(8*C*(n:ℝ)*r+1) ∧
      (∀ j k, (T.bin s (K*t) j k).card ≤ K*t^2) ∧
      ∀ j k i, i ∈ T.bin s (K*t) j k → (k,(T.mark i).a) ∈ (T.movie j).used s ∧ (k,(T.mark i).b) ∈ (T.movie j).used s := by
  let p : ℝ := (t:ℝ)⁻¹
  have pt : (0:ℝ)<t := by exact_mod_cast ht
  have hp : 0<p := inv_pos.mpr pt
  have h1 : p≤1 := inv_le_one_of_one_le₀ (by exact_mod_cast ht)
  have sw : (C*(n:ℝ)^2)*p ≤ C*(n:ℝ)*r := by
    rw [←div_eq_mul_inv]; apply (div_le_iff₀ pt).mpr
    have l : (n:ℝ) ≤ r*t := by exact_mod_cast lo
    nlinarith only [mul_le_mul_of_nonneg_left l (show 0≤(C:ℝ)*n by positivity)]
  have se : (C*(r:ℝ)^2)/p ≤ 2*C*(n:ℝ)*r := by
    dsimp [p]; rw [div_inv_eq_mul]
    have h : (t:ℝ)*r ≤ 2*n := by exact_mod_cast hi
    nlinarith only [mul_le_mul_of_nonneg_left h (show 0≤(C:ℝ)*r by positivity)]
  have lb : T.lossBill p (K*t) ≤ C*(n:ℝ)*r+Fintype.card M*Real.exp (-(K:ℝ)) :=
    add_le_add ((mul_le_mul_of_nonneg_right (by exact_mod_cast ties) hp.le).trans sw)
      (mul_le_mul_of_nonneg_left (clipped_tail ht K) (Nat.cast_nonneg _))
  have vb : T.visitBill p ≤ 8*C*(n:ℝ)*r := by
    simp only [Drawing.visitBill,Movie.budget_stats,sum_add_distrib,←mul_sum,←sum_div]
    have a : (∑ j, ((T.movie j).stats.starts:ℝ)) ≤ C*n*(r:ℝ) := by exact_mod_cast start
    have b : (∑ j, ((T.movie j).stats.ends:ℝ)) ≤ C*n*(r:ℝ) := by exact_mod_cast stop
    have c := (mul_le_mul_of_nonneg_right (show (∑ j, ((T.movie j).stats.swaps:ℝ)) ≤ C*(n:ℝ)^2 by exact_mod_cast swap) hp.le).trans sw
    have d := (div_le_div_of_nonneg_right (show (∑ j, ((T.movie j).stats.seams:ℝ)) ≤ C*(r:ℝ)^2 by exact_mod_cast seam) hp.le).trans se
    linarith
  obtain ⟨s,x,y,cap,use⟩ := T.partition t (K*t) width hp h1
  exact ⟨s,by linarith,by linarith,fun j k => (cap j k).trans_eq (by ring),use⟩

end
end Research104.FiberSweep
