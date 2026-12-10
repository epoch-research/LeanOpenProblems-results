import Submission.E101.Model.NormalizeRows

/-! # Many different partners of one calibrated first wire

Use the CoreMoment-based crop on the ratio mask. Peeling makes *every*
incident wire rich, so any Borel choice of a surviving row suffices. Its
first role fixes the scale for the entire experiment. -/
namespace E101.Model.Normalize
open Process Core MeasureTheory Finset Set Filter
open scoped Classical
noncomputable section

private theorem row_eq {x : Code} {gap : ℝ} (V : Valid gap x) (hg : 0 < gap) {p q : Cell}
    (hp : x.live p = true) (hq : x.live q = true) {i j : Role} (ne : i ≠ j)
    (ei : repOf x (p,i) = repOf x (q,i)) (ej : repOf x (p,j) = repOf x (q,j)) : p = q := by
  have eqn (k : Role) (e : repOf x (p,k) = repOf x (q,k)) :
      (x.pos p).2 - x.vel (p,k)*(x.pos p).1 = (x.pos q).2 - x.vel (p,k)*(x.pos q).1 := by
    obtain ⟨_,_,hv,ho⟩ := V.same_data ((V.nameLaw.same_iff_repOf_eq hp hq).mpr e)
    simpa only [Code.off,← hv] using ho
  have e : (x.vel (p,i)-x.vel (p,j))*((x.pos p).1-(x.pos q).1) = 0 := by linear_combination eqn j ej - eqn i ei
  have ht := sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr (fun h => ne (V.role_of_vel_eq hg hp hp h))))
  have h := eqn i ei; rw [ht] at h
  have same := Prod.ext ht (sub_left_inj.mp h)
  by_contra diff; simpa only [same,dist_self,not_le.mpr zero_lt_one] using V.separated hp hq diff

variable {Ω : Type*} [MeasurableSpace Ω] [AddAction Cell Ω] {μ : Measure Ω} {gap : ℝ} {w : Ω → Flag → ℝ}
namespace Bank
variable (B : Bank μ gap w) (Q : Source B.drawing)

private def first (S : Finset Cell) : Cell := if h : S.Nonempty then h.choose else 0
private theorem first_mem {S : Finset Cell} (h : S.Nonempty) : first S ∈ S := by simpa [first,h] using h.choose_spec

/-- Zero on failure. The reciprocal is signed and is taken from one slot,
not from the norm in the frame at the current root. -/
def seed (n : ℕ) (z : Ω) : ℝ := if (Q.cells n z).Nonempty then (w z (first (Q.cells n z),B.i))⁻¹ else 0

theorem measurable_seed (mw : ∀ i, Measurable fun z => w z i) (n : ℕ) : Measurable (B.seed Q n) := by
  have m : Measurable fun u : Ω × Finset Cell => w u.1 (first u.2,B.i) := measurable_from_prod_countable_left fun s => mw (first s,B.i)
  exact Measurable.ite ((Set.to_countable {s : Finset Cell | s.Nonempty}).measurableSet.preimage (Q.measurable_cells n))
    ((m.comp (measurable_id.prodMk (Q.measurable_cells n))).inv) measurable_const

/-- The seed really calibrates a surviving first-role flag to `+1` (rather
than just fixing its absolute value). -/
theorem seed_calibrates : ∀ᵐ z ∂μ, ∀ n, (Q.cells n z).Nonempty →
    ∃ p ∈ Q.cells n z, w z (p,B.i) * B.seed Q n z = 1 := by
  filter_upwards [B.rows] with z rows n hon
  let p := first (Q.cells n z)
  have hp : p ∈ Q.cells n z := first_mem hon
  have live := (mem_liveRows.mp (Q.sub_liveRows n z hp)).2
  exact ⟨p,hp,by rw [seed,if_pos hon]; exact mul_inv_cancel₀ (rows p live).1⟩

theorem partners : ∀ᵐ z ∂μ, ∀ n, (Q.cells n z).Nonempty → ∃ J : Finset Flag, Q.θ*n ≤ (J.card : ℝ) ∧
    ∀ k ∈ J, isRep (B.Y z) k ∧ |(B.Y z).off k| ≤ 2*(n:ℝ) ∧ |w z k * B.seed Q n z| ∈ Icc (1/(B.M:ℝ)) B.M := by
  filter_upwards [B.drawing.valid,B.rows,B.named] with z V rows named n on
  let x := B.Y z
  let S := Q.cells n z
  let p := first S
  have hp : p ∈ S := first_mem on
  have site {q : Cell} (hq : q ∈ S) : q ∈ square n ∧ x.live q = true := mem_liveRows.mp (Q.sub_liveRows n z hq)
  let l := repOf x (p,B.i)
  have hl : l ∈ names (table n x) S := mem_names.mpr ⟨p,hp,mem_table.mpr ⟨(site hp).1,B.i,rfl⟩⟩
  let H := hits (table n x) S l
  have occurs {q : Cell} (hq : q ∈ H) : q ∈ S ∧ repOf x (q,B.i) = l := by
    obtain ⟨hs,he⟩ := mem_hits.mp hq
    obtain ⟨_,j,hj⟩ := mem_table.mp he
    have bit : x.same (q,j) (p,B.i) = true := (V.nameLaw.same_iff_repOf_eq (site hs).2 (site hp).2).mpr hj
    have ej : j = B.i := V.role_of_same Q.gap_pos bit
    exact ⟨hs,by simpa only [ej] using hj⟩
  let k (q : Cell) := repOf x (q,B.j)
  have inj : InjOn k H := by
    intro a ha b hb h
    obtain ⟨sa,ea⟩ := occurs ha; obtain ⟨sb,eb⟩ := occurs hb
    exact row_eq V Q.gap_pos (site sa).2 (site sb).2 B.ne (ea.trans eb.symm) h
  refine ⟨H.image k,by rw [card_image_of_injOn inj]; exact Q.degree n z l hl,?_⟩
  intro i hi; obtain ⟨q,hq,rfl⟩ := mem_image.mp hi
  obtain ⟨hs,he⟩ := occurs hq
  obtain ⟨hq',live⟩ := site hs
  have bit : x.same (q,B.j) (k q) = true := V.nameLaw.same_repOf live
  have eq₁ := named (q,B.i) (p,B.i) ((V.nameLaw.same_iff_repOf_eq live (site hp).2).mpr he)
  have eq₂ := named (q,B.j) (k q) bit
  refine ⟨V.nameLaw.isRep_repOf live,?_,?_⟩
  · change |x.off (k q)| ≤ _; rw [← (V.same_data bit).2.2.2]; exact off_bound x hq' _
  · rw [seed,if_pos on]; change |w z (k q) * (w z (p,B.i))⁻¹| ∈ _
    rw [← eq₁,← eq₂,← div_eq_mul_inv]; exact (rows q live).2

end Bank
end
end E101.Model.Normalize
