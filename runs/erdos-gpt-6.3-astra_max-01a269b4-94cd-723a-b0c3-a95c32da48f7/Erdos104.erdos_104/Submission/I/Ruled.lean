import Submission.I.Repair
import Submission.I.Compact
import Submission.I.Thin
import Submission.I.Quick
import Submission.I.Slots
import Submission.I.Forest

noncomputable section
namespace Erdos104.I
open Erdos104 D A M W T Z H P L B G Filter Topology
open scoped Classical
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}
variable {ι : Type} [Fintype ι] {w : Crop z} {h : Lab Y ι}

lemma triple_inj {X : Type} : Function.Injective (triple (X := X)) := by
  intro f g h
  funext j
  rcases Prod.mk.inj h with ⟨h1,h23⟩
  rcases Prod.mk.inj h23 with ⟨h2,h3⟩
  fin_cases j
  exact h1
  exact h2
  exact h3

theorem slots_exact (h : Lab Y ι) : ∀ᶠ i in Y.U, ∀ e ∈ Y.E i, ∀ j,
    h.tag i e j h.o = 1 ∧ h.tag i e j h.m = (Y.p i).b.m (v e j) := by
  filter_upwards [Y.live.sub,h.normed] with i hi hh e he j
  exact hh _ (hi.1 (Finset.mem_biUnion.mpr ⟨e,he,in_dots e j⟩))

lemma no_thick (ht : tied h) {S : Set (Triple (Vec ι))} (hp : Patch S) :
    thin h (triple ⁻¹' S) := by
  intro δ hd
  by_contra! hbad
  have hc : IsCompact (triple ⁻¹' S) := by
    have he : triple ⁻¹' S = unpack '' S := by
      ext t
      constructor
      · intro ht; exact ⟨_,ht,triple_inj rfl⟩
      · rintro ⟨y,hy,rfl⟩;exact hy
    rw [he]
    apply hp.1.image
    apply continuous_pi;intro j;fin_cases j
    exact continuous_fst
    exact continuous_snd.fst
    exact continuous_snd.snd
  obtain ⟨γ,hγ,hg⟩ := grow hd Y
  obtain ⟨η,hη,hc'⟩ := cut_size a hγ
  apply no_patch hp
  refine ⟨η,hη,fun n => ?_⟩
  obtain ⟨M,L,hs⟩ := hc' n
  obtain ⟨ε,he,hh⟩ := constant_slopes a M
  obtain ⟨d,hpd,hr⟩ := repair hc M he
  let U := Metric.thickening d (triple ⁻¹' S)
  have hm : mass h U δ := hbad U Metric.isOpen_thickening (Metric.self_subset_thickening hpd _)
  obtain ⟨i,ha,hj,hb,hd',hn⟩ :=
    (hm.and ((hg L).and ((Y.tiny.eventually_le_const he).and ((ht _ hpd).and (slots_exact h))))).exists
  have hsub : labelsAt h U i ⊆ Y.E i := Finset.filter_subset _ _
  obtain ⟨hs1,hs2⟩ := hj _ hsub ha
  obtain ⟨G,hG,hN,hM,hη'⟩ := hs _ (Y.p i).small _ (hsub.trans (Y.p i).sub) hs1 hs2
  have hE := hG.trans hsub
  obtain ⟨g,hpg⟩ := hr _ hM (h.tag i) (by
    intro e he
    obtain ⟨x,hx,hc⟩ := Metric.mem_thickening_iff.mp (Finset.mem_filter.mp (hG he)).2
    exact ⟨_,hx,hc.le⟩) (fun _ he _ hf => hd' _ (hE he) _ (hE hf))
  have hu := hE.trans (Y.p i).sub
  have hgood := (Y.p i).b.good
  refine ⟨G,hgood.slim.sub hu,hgood.real.sub hu,⟨fun n => g (0,n),fun n => g (1,n),fun n => g (2,n),
    fun _ he => (hpg _ he).1,?_⟩,hN,hη'⟩
  intro E hs hx
  rcases E.eq_empty_or_nonempty with rfl|⟨e,he⟩
  · intro F hf hF; simp [(Finset.subset_empty.mp hf)] at hF
  apply hh _ _ (hs.trans hu) hb ((Finset.card_le_card hs).trans hM) (fun j => tuple g e j h.m)
  intro f hf j
  have ht' : tuple g e = tuple g f := triple_inj (hx e he f hf)
  rw [ht', ← (hn f (hE (hs hf)) j).2, ← Real.dist_eq]
  exact (dist_le_pi_dist _ _ _).trans ((dist_le_pi_dist _ _ _).trans (hpg f (hs hf)).2)

theorem ruled (ht : tied h) (hg : ∀ x ∈ loci h, ∀ i j, i ≠ j → x i h.m ≠ x j h.m) :
    Ruled h.m (loci h) := by
  intro P ha hp x hx t
  by_contra hne
  have hq : Continuous (fun x : TrioV ι => P (x 0 + t • (x 1 - x 0))) :=
    ha.continuous.comp (by fun_prop)
  obtain ⟨ε,he,hs⟩ := Metric.eventually_nhds_iff.mp (hq.continuousAt.eventually_ne hne)
  let m : Vec ι →L[ℝ] ℝ := ContinuousLinearMap.proj h.m
  obtain ⟨S,hS,hu⟩ := secant_cover m P ha
  apply thickC hx (half_pos he) (I.compact h) (fun _ hc _ hd hm => I.hit hc hd hm)
  apply avoid ((I.compact h).inter_right Metric.isClosed_closedBall) (fun n => no_thick ht (hS n))
  rintro y ⟨hy,hb⟩
  apply hu (y 0) (y 1) (y 2)
  refine ⟨hg y hy 0 1 (by decide),hg y hy 1 2 (by decide),hg y hy 2 0 (by decide),?_,
    hp y hy 0,hp y hy 1,hp y hy 2,t,hs ((Metric.mem_closedBall.mp hb).trans_lt (half_lt_self he))⟩
  ext k; exact col hy k
end Erdos104.I
