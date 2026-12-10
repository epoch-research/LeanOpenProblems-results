import Submission.ThinFramesLocal
import Submission.ThinFramesColor

/-! # Framing one bipartite thin block

Peel full even batches off each matching. Only the final remainder can
require a singleton payment. Sum the color sizes before bounding the price.
-/

namespace EG184.ThinFrames

/-- The largest even batch size not exceeding the maximum clean degree. -/
abbrev width (g : Region) := 2 * (g.D / 2)

private theorem reassemble {g : Region} {A S : Finset Edge} (hA : A ⊆ S) {k k' : ℕ}
    (h : Framed g (S \ A).val k) (h' : Framed g A.val k') : Framed g S.val (k+k') := by
  simpa only [Finset.sdiff_val, Multiset.sub_add_cancel (Finset.val_le_iff.mpr hA)] using h.add h'

/-- A matching costs at most one payment, one partial frame and `|S| / b`
full frames, for any positive even `b ≤ D`. -/
theorem matching_batches {g : Region} {U V : Finset ℕ} (hu : U ∈ g.us) (hv : V ∈ g.us)
    (hd : Disjoint U V) {b : ℕ} (hb : 0 < b) (heb : 2 ∣ b) (hcap : b ≤ g.D)
    (S : Finset Edge) (hs : Valid g.S S) (hc : ∀ e ∈ S, Crosses U V e) (hm : Matching S) :
    Framed g S.val (2 + S.card / b) := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hfull : b ≤ S.card
    · obtain ⟨A, ha, size⟩ := Finset.exists_subset_card_eq hfull
      have hpos : 0 < A.card := size ▸ hb
      have part := even_matching hu hv hd A (fun e he => hc e (ha he)) (hm.mono ha)
        hpos (size ▸ heb) (size ▸ hcap)
      have rest := ih (S \ A) (Finset.sdiff_ssubset ha (Finset.card_pos.mp hpos))
        (fun e he => hs e (Finset.sdiff_subset he)) (fun e he => hc e (Finset.sdiff_subset he))
        (hm.mono Finset.sdiff_subset)
      apply (reassemble ha rest part).mono
      have sum : S.card = (S \ A).card + b := by rw [Finset.card_sdiff_of_subset ha, size]; omega
      conv_rhs => rw [sum, Nat.add_div_right _ hb]
      omega
    · obtain ⟨A, ha, size⟩ := Finset.exists_subset_card_eq (Nat.mul_div_le S.card 2)
      have frame : Framed g A.val 1 := by
        by_cases hpos : 0 < A.card
        · exact even_matching hu hv hd A (fun e he => hc e (ha he)) (hm.mono ha) hpos
            (size ▸ dvd_mul_right ..) ((Finset.card_le_card ha).trans ((Nat.le_of_not_ge hfull).trans hcap))
        · have he : A = ∅ := Finset.card_eq_zero.mp (by omega)
          subst A; exact (Framed.paid cost_nil).mono (by decide)
      have hrest : Valid g.S (S \ A) := fun e he => hs e (Finset.sdiff_subset he)
      apply (reassemble ha (Framed.paid (cost_by_edges hrest)) frame).mono
      rw [Finset.card_sdiff_of_subset ha, size, Nat.div_eq_of_lt (lt_of_not_ge hfull)]; omega

/-- Uniform bound for an arbitrary clean block between two distinct classes. -/
theorem block_framed {g : Region} {U V : Finset ℕ} (hu : U ∈ g.us) (hv : V ∈ g.us)
    (hne : U ≠ V) (hD : 2 ≤ g.D) (S : Finset Edge) (hs : S ⊆ g.thinClean)
    (hc : ∀ e ∈ S, Crosses U V e) : Framed g S.val (4*g.D + S.card / width g) := by
  classical
  have hw : 0 < width g := by unfold width; omega
  obtain ⟨c, hcol⟩ := matching_colors S (by omega : 0 < g.D) (clean_incidence g hs)
  let A (i : Fin (2*g.D)) := S.filter fun e => c e = i
  have hall (i) : Framed g (A i).val (2 + (A i).card / width g) := by
    apply matching_batches hu hv (g.cls.pairwiseDisjoint hu hv hne) hw (dvd_mul_right ..)
      (Nat.mul_div_le ..) (A i) _ _ (hcol i)
    · intro e he; exact g.valid e (Finset.mem_filter.mp (Finset.mem_inter.mp
        (hs (Finset.filter_subset _ _ he))).1).1
    · intro e he; exact hc e (Finset.filter_subset _ _ he)
  have all := Framed.fiberwise S Finset.univ c (fun _ _ => Finset.mem_univ _)
    (fun i => 2 + (A i).card / width g) (fun i _ => hall i)
  apply all.mono
  have hdiv := div_sum_fibers S Finset.univ c (fun _ _ => Finset.mem_univ _) hw
  change (∑ i, (A i).card / width g) ≤ _ at hdiv
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_fin, smul_eq_mul]
  omega

end EG184.ThinFrames
