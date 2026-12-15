import Submission.G.Base

noncomputable section
namespace Erdos104.G
open Erdos104 D A M W T Z H P L B Filter Topology
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}
variable {ι : Type} [Fintype ι] {h : Lab Y ι}

theorem dense_pair {w : Crop z} {S : ℕ → Finset Pair} (hs : Heavy w.pulse S) :
    Thick fun l : Line z => l.Active ∧ |l.b| ≤ giant a * (a.K+3) ∧
      ∃ p, Probe l p ∧ ∀ᶠ i in z.U, p i ∈ S i := by
  obtain ⟨δ,hδ,hs⟩ := hs
  change ∀ᶠ i in w.pulse.U, S i ⊆ keep z i ∧ δ * w.B.size i ^ 2 ≤ (S i).card at hs
  simp only [w.Ueq,w.size] at hs
  let s (i : ℕ) := (S i).image Prod.fst
  have hz : ∀ᶠ i in z.U, s i ⊆ (z.atI i).zone (giant a * (a.K+3)) := by
    filter_upwards [hs,z.good] with i hi hw
    exact (Finset.image_mono Prod.fst (hi.1.trans Finset.inter_subset_right)).trans
      (CropAux.zone (z.atI i) hw)
  refine ⟨s,⟨?_,_,hz⟩,?_⟩
  · obtain ⟨L,hL,hc⟩ := w.B.count
    rw [w.time] at hc
    have hL' := zero_lt_one.trans_le hL
    refine ⟨δ/L,div_pos hδ hL',?_⟩
    filter_upwards [hs,hc] with i hi hci
    -- Each first projection has at most the cropped line count many partners.
    have hsub : S i ⊆ s i ×ˢ (w.B.p i).n.L := by
      rw [w.curves]
      rintro ⟨l,m⟩ hp
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem Prod.fst hp,
        Finset.mem_image_of_mem Prod.fst (core_swap (Finset.mem_inter.mp (hi.1 hp)).2)⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_product] at hcard
    rw [w.size] at hci
    rw [div_mul_eq_mul_div,div_le_iff₀ hL']
    apply le_of_mul_le_mul_right _ (show 0 < (k i : ℝ) by unfold k; positivity)
    rw [mul_assoc δ,← pow_two,mul_assoc]
    refine hi.2.trans ((Nat.cast_le.mpr hcard).trans ?_)
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left hci (by positivity)
  · intro l hl
    obtain ⟨p,hp⟩ := Time.choose (t := z.time) (hl.mono fun _ h => Finset.mem_image.mp h)
    have hk : ∀ᶠ i in z.U, p i ∈ keep z i := by
      filter_upwards [hs,hp] with i hi hpi using hi.1 hpi.1
    have hpr : Probe l p := by
      constructor
      · filter_upwards [hk,hp] with i hi hpi
        exact mem_row.mpr ⟨(mem_core.mp (Finset.mem_inter.mp hi).2).1,hpi.2⟩
      · exact ⟨a.K+3,hk.mono fun _ hi => box_out (mem_core.mp (Finset.mem_inter.mp hi).2).2⟩
    refine ⟨hpr.active.mp (hk.mono fun _ hi => (Finset.mem_inter.mp hi).1),
      le_of_tendsto l.intercept.abs ?_,p,hpr,hp.mono fun _ hi => hi.1⟩
    filter_upwards [hz,hl] with i hi hli using (View.mem_zone.mp (hi hli)).2

theorem restrict_bound (w : Crop z) {f : Pay} (hb : Bounded Y.s f) : Bounded w.pulse.s (inner z f) := by
  obtain ⟨B,hB,hb⟩ := hb
  refine ⟨B,hB,?_⟩
  change ∀ᶠ i in w.pulse.U, ∀ p ∈ (w.B.s i).P, |inner z f i p| ≤ B
  rw [w.Ueq]
  filter_upwards [Y.t.inherit.eventually hb] with i hi p hp
  by_cases hc : p ∈ core (z.atI i)
  · simpa [P.inner,flag,hc] using hi p ((w.inside i).2 hp)
  · simpa [P.inner,flag,hc] using hB.le

theorem carry (w : Crop z) {f g : Pay} (hp : Predict Y.s C f g) :
    Watch w.pulse.s (inner z g) ∧ Bounded w.pulse.s (inner z f) ∧
    Cheap w.pulse.s (inner z f-inner z g) ∧ Cheap w.pulse.s (-(inner z f-inner z g)) := by
  have hd : inner z (f-g) = inner z f - inner z g := by
    funext i p; simp only [P.inner,Pi.sub_apply,mul_sub]
  have hn : inner z (-(f-g)) = -(inner z (f-g)) := by
    funext i p; simp only [P.inner,Pi.neg_apply,mul_neg]
  rw [← hd,← hn]
  exact ⟨⟨restrict_bound w hp.pred,w.slow hp.pred hp.steady⟩,restrict_bound w hp.b,
    w.move hp.err.1,w.move hp.err.2⟩

lemma inner_ask (hh : EquippedLab h C) (w : Crop z) (r : R) (φ : Vec ι → ℝ) :
    inner z (h.ask r φ) = (h.pass hh w).ask r φ := by
  funext i p
  rcases p with ⟨l,m⟩
  have hs : (m,l) ∈ core (z.atI i) ↔ (l,m) ∈ core (z.atI i) := ⟨core_swap,core_swap⟩
  unfold Lab.ask Lab.vec
  by_cases hp : (l,m) ∈ core (z.atI i) <;>
    simp [Lab.pass,P.inner,Pulse.z,Crop.pulse,keep,flag,hs,hp]

end Erdos104.G
