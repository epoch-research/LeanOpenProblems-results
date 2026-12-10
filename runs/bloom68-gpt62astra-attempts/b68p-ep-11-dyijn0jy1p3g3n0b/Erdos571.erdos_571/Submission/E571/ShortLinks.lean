import Submission.E571.ShortHandoff
import Submission.E571.ShortCherry

/-! # Short actual links on ordinary path scaffolds

Against a fixed finite kernel with **no** `FullAmple` root tuple, two-links
are thin for every bond length `k ≥ 2`. With light two-arms, three-links are
thin at every bond length `k ≥ 6` (in particular at the even lengths).

`thin_of_long_bonds` works for an arbitrary `j ≥ 2`, `2*j ≤ k`: all the
extra steps are on black ends, and each completed bond passes through its
own fresh member of a reserved common-tag reservoir. At `(j,k)=(2,2),(2,3)`
only a single two-link is used; a finite common-tag forest and the degree
count on the white side supply the stars instead. All root tuples are fixed
by labelled placements of `A₀+1` petals before their avoidance test.

The `(3,4)` bounded-tag-degree handoff is
`ShortPrep.sparse_four_of_not_thin`; its sparse routing case is separate.
-/
noncomputable section
open SimpleGraph Function Finset
open scoped Classical
namespace Erdos571.Upper.HostSeq
open ShortPrep ShortRouting ShortCommon
variable {β : ℝ} (H : HostSeq β) (K : Kernel) {k A₀ : ℕ}

/-- Two long links with a fresh reserved mediator, plus `k-2*j` actual
steps on the black end. The result is stated in the original count law. -/
theorem thin_of_long_bonds {j : ℕ} (hj : 2 ≤ j) (hk : 2*j ≤ k) (arm : H.Light (j-1))
    (avoid : ∀ i (v : K.A → H.V i), ¬ K.FullAmple k (H.G i) A₀ v) : H.Thin j j := by
  classical
  rcases j with _ | r
  · omega
  simp only [Nat.succ_sub_one] at arm
  by_contra bad
  let j := r+1
  let h := k-(j+j)
  let t := A₀+1
  let P := K.routeBudget k t 0
  let N := starBudget K t
  let L := max (N+t+1) (P+h+1)
  let m := P+h+1
  have ek : (j+j)+h = k := by dsimp only [h,j]; omega
  obtain ⟨_,_,prepare⟩ := prepared_of_not_thin H (by omega : 1 ≤ r) arm bad m
  obtain ⟨i,A,w,hA,_,⟨prep⟩⟩ := prepare L (P+h+m+j) 1
  have pair (x) (hx : x ∈ prep.J.point) (y) (hy : y ∈ prep.J.point) (hn : x ≠ y) :
      Link (H.G i) (j+j) (P+h) x y :=
    via_tags (by dsimp [j]; omega) (by rw [prep.card_reserved]; dsimp [m]; omega) hn
      (prep.pass_reserved x (prep.point_sub hx)) (prep.pass_reserved y (prep.point_sub hy)) (by simpa only [prep.card_reserved] using hA)
  have complete (x) (hx : x ∈ prep.J.side h) (y) (hy : y ∈ prep.J.point) (ne : x ≠ y) :
      Link (H.G i) k P x y := ek ▸ prep.J.tail h P (le_max_right ..) (fun u hu hne => pair u hu y hy hne) x hx ne
  obtain ⟨v,hv⟩ := fullAmple_of_stars K (prep.J.stars_side h (le_max_left ..))
    (prep.J.stars_point (le_max_left ..)) complete (le_refl P)
  exact avoid i v hv

/-- Common-tag case, including the odd one-step tail at `k=3`. -/
theorem thin_two_of_small_bonds (hk : 2 ≤ k) (hsmall : k ≤ 3)
    (avoid : ∀ i (v : K.A → H.V i), ¬ K.FullAmple k (H.G i) A₀ v) : H.Thin 2 2 := by
  classical
  by_contra bad
  let h := k-2
  let t := A₀+1
  let P := K.routeBudget k t 0
  let N := starBudget K t
  obtain ⟨C,hc,prepare⟩ := prepared_of_not_thin H (r := 1) (by decide) (H.light_of_le_one (by decide)) bad 0
  let L := blackDegree C P h t N
  let F := blackFactor C P h t N
  obtain ⟨i,A,w,hA,hD,⟨prep⟩⟩ := prepare L (P+1+(2*(F*C)*t+N)) (2*(F*C)*N+1)
  let D := H.K*H.d i
  change _ ≤ D at hD
  have pos : 0 < D := by omega
  have hf : 0 < F := blackFactor_pos hc ..
  obtain ⟨W₀,hs,large,B,bs,links⟩ := black_forest prep h P t N (by dsimp [h]; omega) hc (Nat.succ_pos _) pos
    (le_refl L) (by omega)
  have ws : Stars (H.G i) W₀ t N := cherry_stars (C := C) (F := F) (U := prep.pool) (A := A) pos hc hf (Nat.succ_pos _)
    (by omega) (by omega) (fun x => ((H.G i).card_neighborFinset_eq_degree x).le.trans (H.degHi i x))
    (by simpa only [pow_one] using (card_le_card prep.pool_sub).trans (card_points H i 1 w)) large
    (fun b hb => by simpa only [pow_one] using prep.row_deg b (hs hb))
  have ek : (1+1)+h = k := by dsimp only [h]; omega
  obtain ⟨v,hv⟩ := fullAmple_of_stars K bs ws (fun x hx y hy hn => ek ▸ links x hx y hy hn) (le_refl P)
  exact avoid i v hv

/-- The two-link input to `light_le_of_thin_links`, for **every** `k ≥ 2`. -/
theorem thin_two_of_no_fullAmple (hk : 2 ≤ k)
    (avoid : ∀ i (v : K.A → H.V i), ¬ K.FullAmple k (H.G i) A₀ v) : H.Thin 2 2 := by
  by_cases hl : 2*2 ≤ k
  · exact H.thin_of_long_bonds K (by decide) hl (H.light_of_le_one (by decide)) avoid
  · exact H.thin_two_of_small_bonds K hk (by omega) avoid

/-- Long-side three-links, which do not in fact need the parity restriction. -/
theorem thin_three_of_six_le (hk : 6 ≤ k) (arm : H.Light 2)
    (avoid : ∀ i (v : K.A → H.V i), ¬ K.FullAmple k (H.G i) A₀ v) : H.Thin 3 3 :=
  H.thin_of_long_bonds K (by decide) hk arm avoid

/-- Even short-socket case through the six-step boundary. The exceptional
`(j,k)=(3,4)` uses a separate sparse alternative and is not used here. -/
theorem thin_three_of_no_fullAmple (hk : 6 ≤ k) (_he : Even k) (arm : H.Light 2)
    (avoid : ∀ i (v : K.A → H.V i), ¬ K.FullAmple k (H.G i) A₀ v) : H.Thin 3 3 :=
  H.thin_three_of_six_le K hk arm avoid

end Erdos571.Upper.HostSeq
