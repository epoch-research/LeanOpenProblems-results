import Submission.RSMajor

/-! # Short edges in a dense subset of the square shell -/
noncomputable section
namespace E773.GM
open Filter Finset

private def axisStep (b : Bool) (h : ℤ) : ZZ := if b then (h,0) else (0,h)

private def edgeStarts (S : Finset ZZ) (b : Bool) (h : ℤ) : Finset ZZ :=
  S.filter fun p => p + axisStep b h ∈ S

/-- The points without a short neighbour have disjoint translates by `0,…,k-1`
along the chosen axis. All those translates fit in the same enlarged box. -/
private theorem pack_isolated (b : Bool) {r k : ℕ} {S : Finset ZZ}
    (hr : 0 < r) (hk : k ≤ r) (hs : S ⊆ shell r) :
    k * (S \ ((bs k).erase 0).biUnion (edgeStarts S b)).card ≤ 49*r^2 := by
  let L := S \ ((bs k).erase 0).biUnion (edgeStarts S b)
  calc
    _ = (range k ×ˢ L).card := by rw [card_product, card_range]
    _ ≤ (box (3*r)).card := by
      refine card_le_card_of_injOn (fun z : ℕ × ZZ => z.2 + axisStep b z.1) ?_ ?_
      · rintro ⟨i,p⟩ hz
        obtain ⟨hi,hp⟩ := mem_product.mp hz
        have hp' := shell_subset_box _ (hs (mem_sdiff.mp hp).1)
        have hi' := mem_range.mp hi
        change p + axisStep b i ∈ box (3*r)
        cases b <;> simp [axisStep, mem_box, mem_bs_bounds] at hp' ⊢ <;> omega
      · rintro ⟨i,p⟩ hz ⟨j,q⟩ hw he
        obtain ⟨hi,hp⟩ := mem_product.mp hz
        obtain ⟨hj,hq⟩ := mem_product.mp hw
        have hi' := mem_range.mp hi
        have hj' := mem_range.mp hj
        change p + axisStep b i = q + axisStep b j at he
        by_cases hij : i = j
        · subst j; exact Prod.ext rfl (add_right_cancel he)
        exfalso
        apply (mem_sdiff.mp hp).2
        have he' : p + axisStep b ((i:ℤ) - j) = q := by
          cases b <;> simp [axisStep, Prod.ext_iff] at he ⊢ <;> omega
        refine mem_biUnion.mpr ⟨(i:ℤ) - j, mem_erase.mpr ⟨by omega, mem_bs_bounds.mpr (by omega)⟩,
          mem_filter.mpr ⟨(mem_sdiff.mp hp).1, ?_⟩⟩
        rw [he']
        exact (mem_sdiff.mp hq).1
    _ ≤ 49*r^2 := by
      rw [card_box, show 49*r^2 = (7*r)^2 by ring]
      exact Nat.pow_le_pow_left (by omega) _

/-- At inverse density scale, the packing bound leaves many non-isolated points.
Pick a step with the largest overlap. -/
private theorem many_edge_starts (b : Bool) {r k : ℕ} {S : Finset ZZ}
    (hr : 0 < r) (hk : k ≤ r) (hs : S ⊆ shell r) (hd : 50*r^2 ≤ k*S.card) :
    ∃ h : ℤ, h ≠ 0 ∧ h ∈ bs k ∧ r^2 ≤ k*(2*k+1)*(edgeStarts S b h).card := by
  let I := (bs k).erase 0
  let G := I.biUnion (edgeStarts S b)
  have hG : G ⊆ S := by
    intro p hp
    obtain ⟨h,_,hh⟩ := mem_biUnion.mp hp
    exact (mem_filter.mp hh).1
  have hpack : k * (S \ G).card ≤ 49*r^2 := pack_isolated b hr hk hs
  rw [← card_sdiff_add_card_eq_card hG, Nat.mul_add] at hd
  have hsize : r^2 ≤ k*G.card := by omega
  have hk' : 0 < k := Nat.pos_of_ne_zero fun e => by
    rw [e, zero_mul] at hsize
    exact (not_le.mpr (pow_pos hr _)) hsize
  obtain ⟨h,hh,hmax⟩ := I.exists_max_image (fun x => (edgeStarts S b x).card)
    ⟨1,mem_erase.mpr ⟨one_ne_zero,mem_bs_bounds.mpr (by omega)⟩⟩
  refine ⟨h,(mem_erase.mp hh).1,(mem_erase.mp hh).2,?_⟩
  rw [mul_assoc]
  refine hsize.trans (Nat.mul_le_mul_left _ ?_)
  calc
    G.card ≤ ∑ x ∈ I, (edgeStarts S b x).card := card_biUnion_le
    _ ≤ ∑ _x ∈ I, (edgeStarts S b h).card := sum_le_sum hmax
    _ ≤ _ := by
      rw [sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (card_erase_le.trans (card_bs k).le)

/-- On either axis a dense set contains a dense family of edges with a common
nonzero step of mild size. -/
theorem shortEdge [Scale] : ShortEdge := by
  intro S hs b
  -- Choose a mild integer at least 50 times the inverse density.
  obtain ⟨c,hc,hd⟩ := hs.1.smul (show Mild 50 by mild)
  obtain ⟨k,hk,hck⟩ := mild_majorant hc
  have hdk : 50*qH ≤ vn k * sz S := by
    rw [abs_of_nonneg (sz_nonneg S)] at hd
    exact (le_abs_self _).trans (hd.trans (mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans hck) (sz_nonneg S)))
  have hstep : ∀ᶠ i in U, ∃ h : ℤ, h ≠ 0 ∧ h ∈ bs (k i) ∧
      (R i)^2 ≤ k i*(2*k i+1)*(edgeStarts (S i) b h).card := by
    filter_upwards [R_pos, vn_le.mp hk.lt_rH.le, hs.2, vle.mp hdk] with i hr hi hsi hdi
    apply many_edge_starts b hr hi hsi
    change (50:ℝ)*(Q i : ℝ) ≤ (k i:ℝ)*(S i).card at hdi
    exact_mod_cast hdi
  obtain ⟨h,hh⟩ := ev_ex.mp hstep
  let T (i : ℕ) := edgeStarts (S i) b (h i)
  refine ⟨T,h,⟨?_,?_⟩,?_,vz_ne.mpr (hh.mono fun _ hi => hi.1),?_⟩
  · refine SLe.intro (show Mild (vn k * (2*vn k+1)) by mild) qH_pos.le ?_
    to_ev
    filter_upwards [hh] with i hi
    exact_mod_cast hi.2.2
  · exact hs.2.mono fun i hi => (filter_subset _ _).trans hi
  · apply hk.mono_abs
    rw [abs_of_nonneg (vn_nonneg k)]
    to_ev
    filter_upwards [hh] with i hi
    exact_mod_cast mem_bs_abs.mp hi.2.1
  · exact .of_forall fun _ _ hp => mem_filter.mp hp

end E773.GM
