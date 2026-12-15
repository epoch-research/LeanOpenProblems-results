import Submission.B.Base
noncomputable section
namespace Erdos104.B
open Erdos104 D A M W T Z H P L Filter Topology
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}
variable {l : Line z}

/-- A star edge contributes at most one pair for each of the two other roles. -/
private lemma star_row_le (w : View a) (l : V) (x : ℝ) {r : ℝ} (hr : 0 < r) :
    (∑ p ∈ row w.P l, tent x r (w.X p) * flag (marked w.E) p) ≤
      2 * r * (star w l x r).card := by
  let s := (row w.P l).filter fun p => p ∈ marked w.E ∧ |w.X p - x| < r
  let u : Finset R := Finset.univ.erase l.1
  let f : Edge × R → Pair := fun q => (v q.1 l.1, v q.1 q.2)
  have hs : s ⊆ ((star w l x r) ×ˢ u).image f := by
    intro p hp
    obtain ⟨hp, hm, hx⟩ := Finset.mem_filter.mp hp
    have hpl := (mem_row.mp hp).2
    obtain ⟨e, he, hd⟩ := Finset.mem_biUnion.mp hm
    have hh : w.x p = w.pt e := by
      unfold View.pt View.x
      rw [(dotted w.page.marks).2.1 e he p hd]
    unfold View.X at hx
    rw [hh] at hx
    obtain ⟨i, j, hij, rfl⟩ := dots_iff.mp hd
    have hi : i = l.1 := congrArg Prod.fst hpl
    subst i
    exact Finset.mem_image.mpr ⟨(e, j), Finset.mem_product.mpr
      ⟨mem_star.mpr ⟨he, hpl, hx⟩, Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩⟩, rfl⟩
  have hu : u.card = 2 := by simp [u, Finset.card_erase_of_mem, R]
  have hc := (Finset.card_le_card hs).trans Finset.card_image_le
  rw [Finset.card_product, hu] at hc
  calc
    _ = ∑ p ∈ s, tent x r (w.X p) * flag (marked w.E) p := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun p hp hn => ?_).symm
      by_cases hm : p ∈ marked w.E
      · have hle : r ≤ |w.X p - x| := le_of_not_gt fun hx =>
          hn (Finset.mem_filter.mpr ⟨hp, hm, hx⟩)
        rw [tent, max_eq_left (sub_nonpos.mpr hle), zero_mul]
      · simp [flag, hm]
    _ ≤ ∑ _p ∈ s, r := by
      refine Finset.sum_le_sum fun p hp => ?_
      rw [flag, if_pos (Finset.mem_filter.mp hp).2.1, mul_one]
      exact max_le hr.le (sub_le_self _ (abs_nonneg _))
    _ = (s.card : ℝ) * r := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (star w l x r).card * 2 * r :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hr.le
    _ = _ := by ring

theorem reach (hτ : 0 < τ) (he : Equipped Y C) (hl : l.Active) (x : ℝ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ i in z.U, τ * l.θ 0 1 * r * (k i:ℝ) ≤ 4 * (star (z.atI i) (l.seq i) x r).card := by
  obtain ⟨hθ, hflat⟩ := H.flat he z l hl
  have h := H.hit hl x r hr
  rw [hflat x r hr] at h
  have hw : Bounded Y.s Y.w := by
    refine ⟨1, one_pos, Eventually.of_forall fun i p _ => ?_⟩
    unfold Pulse.w flag
    split <;> simp
  have hlim := (Z.ray_loc l x r hw).tend
  have hhalf : τ * (l.θ 0 1 * r^2) / 2 < massL z (ray l x r Y.w) :=
    (half_lt_self (by positivity : 0 < τ * (l.θ 0 1 * r^2))).trans_le h
  filter_upwards [l.mem, hlim.eventually (lt_mem_nhds hhalf)] with i hi hlow
  change τ * (l.θ 0 1 * r^2) / 2 < tot z (ray l x r Y.w) i at hlow
  unfold tot at hlow
  rw [Z.ray_sum l x r Y.w i hi] at hlow
  have hk : 0 < (k i : ℝ) := by unfold k; positivity
  have hbound := ((lt_div_iff₀ hk).mp hlow).le.trans (star_row_le (z.atI i) (l.seq i) x hr)
  apply le_of_mul_le_mul_right _ hr
  linarith only [hbound]

end Erdos104.B
