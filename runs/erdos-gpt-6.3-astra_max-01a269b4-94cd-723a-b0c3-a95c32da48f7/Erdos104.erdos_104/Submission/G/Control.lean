import Submission.G.Maps

noncomputable section
namespace Erdos104.G
open Erdos104 D A M W T Z H P L B Filter Topology
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}
variable {ι : Type} [Fintype ι] {h : Lab Y ι}

theorem norming (hf : Full h z) (B : ℝ) : ∃ D : ℝ, 0 < D ∧ Norming h z B D := by
  -- At a sufficiently large scale each unit direction violates some bound.
  let U (d : ℝ) := {u : Vec ι | ∃ r x, h.Supp z r x ∧ B < d * |u ⬝ᵥ x|}
  have ho (d : ℝ) : IsOpen (U d) := by
    apply isOpen_iff_forall_mem_open.mpr
    rintro u ⟨r,x,hx,hlt⟩
    refine ⟨{v : Vec ι | B < d * |v ⬝ᵥ x|}, fun _ hv => ⟨r,x,hx,hv⟩, ?_, hlt⟩
    exact isOpen_lt continuous_const
      (continuous_const.mul (continuous_id.dotProduct continuous_const).abs)
  have hm : Monotone U := by
    rintro d e hde u ⟨r,x,hx,hlt⟩
    exact ⟨r,x,hx,hlt.trans_le (mul_le_mul_of_nonneg_right hde (abs_nonneg _))⟩
  have hc : Metric.sphere (0 : Vec ι) 1 ⊆ ⋃ d, U d := by
    intro u hu
    have hne : u ≠ 0 := by
      intro he
      simpa [he] using mem_sphere_zero_iff_norm.mp hu
    have hex : ∃ r x, h.Supp z r x ∧ u ⬝ᵥ x ≠ 0 := by
      by_contra! hn
      exact hne (hf u hn)
    obtain ⟨r,x,hx,hn⟩ := hex
    obtain ⟨d,hd⟩ := exists_gt (B / |u ⬝ᵥ x|)
    exact Set.mem_iUnion.mpr ⟨d,r,x,hx,(div_lt_iff₀ (abs_pos.mpr hn)).mp hd⟩
  obtain ⟨d,hd⟩ := (isCompact_sphere _ _).elim_directed_cover U ho hc hm.directed_le
  refine ⟨max d 1, lt_max_of_lt_right one_pos, fun t ht => ?_⟩
  by_contra! hlt
  have hne := norm_pos_iff.mp (one_pos.trans ((le_max_right d 1).trans_lt hlt))
  have hu := hd (mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize hne))
  obtain ⟨r,x,hx,hbad⟩ := hm ((le_max_left d 1).trans hlt.le) hu
  have hgood := ht r x hx
  rw [← NormedSpace.norm_smul_normalize t, smul_dotProduct, smul_eq_mul, abs_mul,
    abs_of_nonneg (norm_nonneg t)] at hgood
  exact hbad.not_ge hgood

private lemma solves_closed (B : ℝ) : IsClosed {w : Item ι | solves B w} := by
  let K := Metric.closedBall (0 : Vec ι) B
  let S := {p : Item ι × K | p.1.2.1 = p.2.val ⬝ᵥ p.1.1 ∧
    p.1.2.2.2 = prod p.1.2.2.1 p.2.val}
  have hs : IsClosed S := by
    refine (isClosed_eq continuous_fst.snd.fst
      (continuous_snd.subtype_val.dotProduct continuous_fst.fst)).inter ?_
    refine isClosed_eq continuous_fst.snd.snd.snd (continuous_pi fun j => ?_)
    exact ((continuous_apply j).comp continuous_fst.snd.snd.fst).dotProduct
      continuous_snd.subtype_val
  have he : {w : Item ι | solves B w} = Prod.fst '' S := by
    ext w
    constructor
    · rintro ⟨t,ht,h1,h2⟩
      exact ⟨(w,⟨t,by simpa only [K, Metric.mem_closedBall, dist_zero_right] using ht⟩),⟨h1,h2⟩,rfl⟩
    · rintro ⟨⟨w,t⟩,⟨h1,h2⟩,rfl⟩
      exact ⟨t.val,by simpa only [K, Metric.mem_closedBall, dist_zero_right] using t.property,h1,h2⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace S hs

lemma loss_zero {B : ℝ} (hb : 0 < B) (w : Item ι) : loss B w = 0 ↔ solves B w := by
  have hn : {v : Item ι | solves B v}.Nonempty := by
    exact ⟨(0,0,0,0), 0, by simpa using hb.le, by simp, by ext; simp [prod]⟩
  exact ((solves_closed B).mem_iff_infDist_zero (x := w) hn).symm

lemma loss_cont (B : ℝ) : Continuous (loss (ι := ι) B) :=
  Metric.continuous_infDist_pt _

end Erdos104.G
