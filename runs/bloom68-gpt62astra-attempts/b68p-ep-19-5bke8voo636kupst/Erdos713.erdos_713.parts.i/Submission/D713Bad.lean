import Submission.D713BookStable
import Submission.D713Frame

/-! A saturating sequence cannot occur halfway between consecutive rigid orders. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true
namespace D713
open SimpleGraph Filter BookBounds
open scoped Classical Topology

/-- Delete low positive degrees, charging at most `d` edges per support vertex lost. -/
private theorem peel {m : ℕ} (d : ℕ) (Q : SimpleGraph (Fin m)) :
    ∃ R ≤ Q, (∀ x, R.degree x = 0 ∨ d ≤ R.degree x) ∧
      Q.edgeFinset.card ≤ R.edgeFinset.card + Fintype.card Q.support * d := by
  by_cases good : ∀ x, Q.degree x = 0 ∨ d ≤ Q.degree x
  · exact ⟨Q, le_rfl, good, Nat.le_add_right ..⟩
  push Not at good
  obtain ⟨x, hx, hxd⟩ := good
  have live := (Q.degree_pos_iff_mem_support x).mp (Nat.pos_of_ne_zero hx)
  let S := Q.deleteIncidenceSet x
  have drop : Fintype.card S.support < Fintype.card Q.support := by
    have h : Fintype.card S.support ≤ Fintype.card Q.support - 1 := Q.card_support_deleteIncidenceSet live
    have hp : 0 < Fintype.card Q.support := Fintype.card_pos_iff.mpr ⟨⟨x, live⟩⟩
    omega
  obtain ⟨R, hR, deg, edges⟩ := peel d S
  refine ⟨R, hR.trans (Q.deleteIncidenceSet_le x), deg, ?_⟩
  have budget := Nat.mul_le_mul_right d (Nat.succ_le_of_lt drop)
  rw [Nat.succ_mul] at budget
  have loss : S.edgeFinset.card = Q.edgeFinset.card - Q.degree x := Q.card_edgeFinset_deleteIncidenceSet x
  calc Q.edgeFinset.card ≤ S.edgeFinset.card + d := by rw [loss]; omega
       _ ≤ R.edgeFinset.card + Fintype.card S.support * d + d := by
         convert Nat.add_le_add_right edges d using 1 <;> congr!
       _ ≤ _ := by rw [Nat.add_assoc]; exact Nat.add_le_add_left budget _
termination_by Fintype.card Q.support
decreasing_by convert drop using 1; congr!

private theorem power_gap (j n : ℕ) :
    (4:ℝ)^j / (2*4^n) ≤ 1/2 ∨ 2 ≤ (4:ℝ)^j / (2*4^n) := by
  rcases le_or_gt j n with h | h
  · left; apply (div_le_iff₀ (by positivity)).mpr
    linarith only [pow_right_mono₀ (by norm_num : 1 ≤ (4:ℝ)) h]
  · right; apply (le_div_iff₀ (by positivity)).mpr
    have hh : (4:ℝ)^(n+1) ≤ 4^j := pow_right_mono₀ (by norm_num : 1 ≤ (4:ℝ)) (Nat.succ_le_of_lt h)
    rw [pow_succ] at hh; linarith only [hh]

/-- At the orders `2*k*4^n`, book-free and gadget-free hosts cannot saturate the book bound. -/
theorem no_bad_limit {q k : ℕ} (hk : 0 < k) {H : SimpleGraph (Fin q)} (ht : TestsSplit H k)
    (nseq : ℕ → ℕ) (hn : Tendsto nseq atTop atTop)
    (G : (i : ℕ) → SimpleGraph (Fin (2*k*4^(nseq i)))) (hf : ∀ i, H.Free (G i))
    (bf : ∀ i, (bookCount k).Free (G i))
    (hs : Tendsto (fun i ↦ score (G i)) atTop (𝓝 (bkCoeff k))) : False := by
  have ptop : Tendsto (fun i ↦ (4:ℕ)^nseq i) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (4:ℕ))).comp hn
  have ntop : Tendsto (fun i ↦ 2*k*4^nseq i) atTop atTop :=
    tendsto_atTop_mono (fun _ ↦ Nat.le_mul_of_pos_left _ (by omega : 0 < 2*k)) ptop
  obtain ⟨m, Q, sq, embed, sizeLim, baseLim⟩ := stableBook hk _ ntop G bf hs
  have size : Tendsto (fun i ↦ (m i:ℝ)/(2*4^nseq i)) atTop (𝓝 1) := by
    apply sizeLim.congr; intro i
    push_cast; have hk' : (k:ℝ) ≠ 0 := by positivity
    field_simp
  have dtop : Tendsto (fun i ↦ 2*(4:ℝ)^nseq i) atTop atTop :=
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < (4:ℝ))).comp hn).const_mul_atTop (by norm_num)
  have mtop : Tendsto m atTop atTop := by
    apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
    simpa using size.pos_mul_atTop (by norm_num) dtop
  obtain ⟨d, test⟩ := ht.2
  choose R leR deg edges using fun i ↦ peel d (Q i)
  have sfR (i) : SquareFree (R i) := fun _ _ _ _ ne a b c e ↦
    sq i ne (leR i a) (leR i b) (leR i c) (leR i e)
  have freeR (i) : Split.Free (R i) := by
    intro s
    have sub : blow (R i) k ≤ blow (Q i) k := fun _ _ e ↦ leR i e
    exact hf i ((test _ _ (sfR i) (deg i) s).trans ((IsContained.of_le sub).trans (embed i)))
  have err : Tendsto (fun i ↦ (d:ℝ)/radius (m i)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (radius_top.comp mtop)
  have low := baseLim.sub err
  rw [sub_zero] at low
  have scoreR : Tendsto (fun i ↦ score (R i)) atTop (𝓝 (1/2:ℝ)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low baseLim _ (Eventually.of_forall fun i ↦ score_mono (leR i))
    filter_upwards [mtop.eventually (eventually_gt_atTop 0)] with i hi
    have cap : Fintype.card (Q i).support ≤ m i := by
      simpa using Fintype.card_subtype_le (fun x ↦ x ∈ (Q i).support)
    have he : ((Q i).edgeFinset.card:ℝ) ≤ (R i).edgeFinset.card + (m i:ℝ)*d := by
      exact_mod_cast (edges i).trans (Nat.add_le_add_left (Nat.mul_le_mul_right d cap) _)
    have hm : (0:ℝ) < m i := Nat.cast_pos.mpr hi
    have hr := radius_pos hi
    change score (Q i) - (d:ℝ)/radius (m i) ≤ score (R i)
    rw [score_fin, score_fin]; field_simp; linarith only [he]
  obtain ⟨j, hj⟩ := rigidSplit m mtop R sfR freeR scoreR
  have near : Tendsto (fun i ↦ (4:ℝ)^j i/(2*4^nseq i)) atTop (𝓝 1) := by
    have ratio := size.div hj (by norm_num)
    rw [div_one] at ratio
    apply ratio.congr'
    filter_upwards [mtop.eventually (eventually_gt_atTop 0)] with i hi
    have hm : (m i:ℝ) ≠ 0 := (Nat.cast_pos.mpr hi).ne'
    simp only [Pi.div_apply]; field_simp
  obtain ⟨i, lo, hi⟩ := ((near.eventually_const_lt (by norm_num : (1/2:ℝ) < 1)).and
    (near.eventually_lt_const (by norm_num : (1:ℝ) < 2))).exists
  exact (power_gap (j i) (nseq i)).elim (not_le_of_gt lo) (not_le_of_gt hi)

end D713
