import Submission.E101.Camera.BreadthMoving
import Submission.E101.Camera.BreadthColors

/-! # Rank descent or a stationary hyperplane with one port at infinity -/
namespace E101.Camera.Breadth
open Process Stationary MeasureTheory Module Submodule Finset Filter Function
open scoped Classical
noncomputable section
variable {Ω : Type} [MeasurableSpace Ω] [AddAction Cell Ω] {μ : Measure Ω} {gap : ℝ} {X : Ω → Code}
variable {k : Subfield ℝ} [Countable k] {m r : ℕ} (M : Model k m μ gap X)

/-- Actual hyperplane *in the actual carrier*. All remaining cells are true
positive-intensity cells; the exceptional (inside) port is fixed. -/
structure Hyper (r : ℕ) where
  space : Ω → Flat k m
  meas : Measurable space
  move (g : Cell) : ∀ᵐ z ∂μ, space (g +ᵥ z) = (space z).map (M.move g z).toLinearMap
  sub : ∀ᵐ z ∂μ, space z ≤ M.carrier z
  rank : ∀ᵐ z ∂μ, finrank k (M.carrier z) = r
  codim : ∀ᵐ z ∂μ, finrank k (space z) + 1 = r
  port : Role
  one : ∀ᵐ z ∂μ, ∀ p, (X z).live p = true → ∀ a, M.q z (p,a) ∈ space z ↔ a = port

omit [Countable k] in
theorem Model.two_le (h : ∀ᵐ z ∂μ, finrank k (M.carrier z) = r) : 2 ≤ r := by
  have freq : ∃ᵐ z ∂μ, (X z).live 0 = true := frequently_ae_iff.mpr M.drawing.liveEvent_pos.ne'
  obtain ⟨z,h0,pair,hz⟩ := (freq.and_eventually (M.pairs.and h)).exists
  obtain ⟨li,_⟩ := pair 0 h0 0 1 (by decide)
  have le : span k (Set.range ![M.q z (0,0),M.q z (0,1)]) ≤ M.carrier z := by
    apply span_le.mpr; rintro _ ⟨a,rfl⟩; fin_cases a <;> exact mem_rowSpan (q := M.q z) (p := 0) h0 (mem_univ _)
  have := Submodule.finrank_mono le; rw [hz,finrank_span_eq_card li,Fintype.card_fin] at this; omega

/-- Stationarity makes a root-null row test absent at every indexed cell,
even though its version need not translate on exceptional samples. -/
theorem never [MeasurableConstVAdd Cell Ω] [IsProbabilityMeasure μ] (D : IsDrawing μ gap X) {P : Ω → Cell → Prop}
    (he : ∀ g : Cell, ∀ᵐ z ∂μ, ∀ p, P (g +ᵥ z) p ↔ P z (g+p)) (hn : ¬ 0 < μ.real {z | P z 0}) :
    ∀ᵐ z ∂μ, ∀ p, ¬ P z p := by
  let := (pairInvariant_iff_z2 μ).mp D.erg.toPairInvariant
  have hz : μ {z | P z 0} = 0 := (measureReal_eq_zero_iff (by finiteness)).mp (le_antisymm (le_of_not_gt hn) measureReal_nonneg)
  have h0 : ∀ᵐ z ∂μ, ¬ P z 0 := by simpa only [ae_iff,not_not] using hz
  apply ae_all_iff.mpr; intro p
  filter_upwards [(measurePreserving_vadd (α := Ω) p μ).quasiMeasurePreserving.tendsto_ae h0,he p] with z h0 hp
  exact fun h => h0 ((hp 0).2 (by simpa using h))

variable [StandardBorelSpace Ω] [MeasurableConstVAdd Cell Ω] [IsProbabilityMeasure μ]

def rowCut {P : Ω → Cell → Prop} (mp : ∀ p, Measurable fun z => P z p)
    (shift : ∀ g : Cell, ∀ᵐ z ∂μ, ∀ p, P (g +ᵥ z) p ↔ P z (g+p))
    (hl : ∀ᵐ z ∂μ, ∀ p, P z p → (X z).live p = true) (mass : 0 < μ.real {z | P z 0}) : Cut μ gap X :=
  Cut.mask M.drawing (measurable_mark mp) (fun g => (shift g).mono fun z h => funext fun p =>
    Bool.eq_iff_iff.mpr <| (mark_read.trans (h p)).trans mark_read.symm) (hl.mono fun z h p hp => h p (mark_read.mp hp))
    (by simpa only [mark_read] using mass)

/-- One induction step, with the proper hyperplane alternative explicitly
codimension one, not merely bounded above by the old rank minus one. -/
theorem descend (hg : 0 < gap) (rank : ∀ᵐ z ∂μ, finrank k (M.carrier z) = r) (bad : ¬ Broad M (r-1)) :
    (∃ C : Cut μ gap X, ∀ᵐ z ∂C.law, finrank k ((C.model M).carrier z) < r) ∨
    ∃ C : Cut μ gap X, Nonempty (Hyper (C.model M) r) := by
  obtain ⟨a,ν,H⟩ := select_of_not_broad M hg bad
  let C := H.cut
  let N := C.model M
  let S : C.Base → Flat k m := H.space
  have mS : Measurable S := H.measurable_space
  have shiftS (g : Cell) : ∀ᵐ z ∂C.law, S (g +ᵥ z) = (S z).map (N.move g z).toLinearMap := H.space_move g
  have hit : ∀ᵐ z ∂C.law, ∀ p, (C.Y z).live p = true → N.q z (p,a) ∈ S z := .of_forall fun z p hp =>
    mem_rowSpan (q := M.q z.1) (b := z.2) (p := p) (Code.mask_live_iff.mp hp).1 (mem_singleton_self a)
  obtain ⟨s,hs,hS⟩ := H.rank
  have hS' : ∀ᵐ z ∂C.law, finrank k (S z) = s := hS
  have hr := M.two_le rank
  let Whole z p := (C.Y z).live p = true ∧ ∀ j : Role, N.q z (p,j) ∈ S z
  have mW p : Measurable fun z => Whole z p := (((measurable_pi_apply p).comp N.measurable_live).eq_const true).and
    (.forall fun j => (measurable_of_countable (fun x : V k m × Flat k m => x.1 ∈ x.2)).comp ((N.read (p,j)).prodMk mS))
  have sh (g : Cell) : ∀ᵐ z ∂C.law, ∀ p, Whole (g +ᵥ z) p ↔ Whole z (g+p) := by
    filter_upwards [shiftS g,N.drawing.equivariant g,N.transport g] with z hs hx hq p
    dsimp only [Whole]; rw [hx,Code.shift_live,hs]; apply and_congr_right; intro _
    apply forall_congr'; intro j; rw [ray_mem_iff (hq (p,j))]
    exact ⟨fun ⟨v,hv,e⟩ => (N.move g z).injective e ▸ hv,fun h => ⟨_,h,rfl⟩⟩
  by_cases pos : 0 < C.law.real {z | Whole z 0}
  · let B := rowCut N mW sh (.of_forall fun _ _ h => h.1) pos
    left; refine ⟨C.comp B,?_⟩
    have sub (z : C.Base) : ((C.comp B).model M).carrier z ≤ S z := by
      apply rowSpan_le.mpr; intro p hp j _
      exact (mark_read.mp (Code.mask_live_iff.mp hp).1 : Whole z p).2 j
    exact hS'.mono fun z hz => (Submodule.finrank_mono (sub z)).trans_lt (by omega)
  by_cases small : s+1 < r
  · obtain ⟨ξ,K⟩ := select_color N hg (hS'.mono fun _ h => h.le) hit
    left; refine ⟨C.comp K.cut,?_⟩
    filter_upwards [K.cut_span,K.bound] with z he hb
    exact (he.symm ▸ hb : finrank k ((K.cut.model N).carrier z) ≤ s+1).trans_lt small
  obtain ⟨r',h'⟩ := N.rank
  have upper : r' ≤ r := by
    have hproj : ∀ᵐ z ∂C.law, finrank k (M.carrier (C.π z)) = r := C.projection.quasiMeasurePreserving.tendsto_ae rank
    obtain ⟨z,hle,he,h⟩ := ((C.carrier_le M).and (hproj.and h')).exists
    change finrank k ((C.model M).carrier z) = r' at h; rw [← h,← he]; exact Submodule.finrank_mono hle
  by_cases lt : r' < r
  · exact Or.inl ⟨C,h'.mono fun _ e => e.trans_lt lt⟩
  right; refine ⟨C,⟨S,mS,shiftS,?_,by simpa only [le_antisymm upper (le_of_not_gt lt)] using h',hS'.mono fun _ h => by omega,a,?_⟩⟩
  · filter_upwards [H.cut_span] with z h; change _ ≤ (H.cut.model M).carrier z; rw [h]
    exact rowSpan_le.mpr fun p hp j _ => mem_rowSpan (q := M.q z.1) (b := z.2) hp (mem_univ j)
  · filter_upwards [hit,N.pairs,never N.drawing sh pos] with z ht hp no p hl j
    refine ⟨fun hj => ?_,fun e => e ▸ ht p hl⟩
    by_contra ne
    have le := pencil_le (hp p hl a j (Ne.symm ne)).2 (ht p hl) hj
    exact no p ⟨hl,fun t => le (subset_span ⟨t,rfl⟩)⟩

/-- Whole-row minimality can be imposed once, over arbitrary stationary
extensions. This is the model in which the weld or one-port exit is made. -/
theorem dichotomy (hg : 0 < gap) : ∃ (C : Cut μ gap X) (r : ℕ), 2 ≤ r ∧
    (∀ᵐ z ∂C.law, finrank k ((C.model M).carrier z) = r) ∧
    (Broad (C.model M) (r-1) ∨ ∃ B : Cut C.law gap C.Y, Nonempty (Hyper (B.model (C.model M)) r)) := by
  obtain ⟨C,r,rank,minimal⟩ := minimize M
  refine ⟨C,r,(C.model M).two_le rank,rank,?_⟩
  by_cases hb : Broad (C.model M) (r-1)
  · exact Or.inl hb
  · obtain ⟨B,lt⟩ | exit := descend (C.model M) hg rank hb
    · have le := minimal (C.comp B) (r-1) (lt.mono fun _ h => Nat.le_pred_of_lt h)
      have := (C.model M).two_le rank; omega
    · exact Or.inr exit

end
end E101.Camera.Breadth
