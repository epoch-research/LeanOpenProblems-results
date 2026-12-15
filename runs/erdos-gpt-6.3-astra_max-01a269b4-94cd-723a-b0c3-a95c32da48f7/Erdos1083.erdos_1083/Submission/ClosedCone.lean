import Submission.Ultra
import Submission.NSimplex
import Submission.Frame
import Submission.Patch
import Submission.Pivot
import Submission.Euclid
import Submission.LowPatch
import Submission.Hard

/-! # Excluding a nonpositive cone at a ridge by constructing a null bridge -/

noncomputable section
namespace Erdos1083
open Module Filter
variable {I E J : Type} [Fintype I] [Fintype J] {V : Ultrafilter (ℕ × E)}
    {B : LinearMap.BilinForm (Star V) (I → Star V)} {G H X Y M W : Plane I (Star V)}
    {x y : Finset (Star V)} {d a b : ℕ} {z w : I → Star V}

lemma Ridge.no_cone (h : Ridge (base V) B G H X Y x y d a b)
    (hm : DefOver (base V) M) (hi : IsoPlane B M) (hd : finrank (Star V) M = d+1)
    (hW : DefOver (base V) W) (hHW : Disjoint H W) (hh : H ⊔ W = ann B G)
    (hGW : Disjoint G W) (hg : G ⊔ W = ann B H) (hnd : W ⊓ ann B W = ⊥)
    (hz : z ∈ X ⊓ W) (hzq : B z z = -1) (hw : w ∈ Y ⊓ W) (hw' : w ≠ 0)
    (v : J → I → Star V) (c : J → Star V)
    (hv : ∀ j, Over (base V) (v j)) (hvW : ∀ j, v j ∈ W)
    (hc : ∀ j, 0 ≤ c j) (he : (∑ j, c j • v j) = z)
    (hcone : ∀ r : J → Star V, (∀ j, 0 ≤ r j) → B (∑ j, r j • v j) (∑ j, r j • v j) ≤ 0) :
    False := by
  -- The bounded Gram decomposition gives a frame with the prescribed signature.
  have hF := euclid_star V
  have hb := h.bright hF hm hi hd hHW hh hGW hg hz (by rw [hzq]; exact neg_one_lt_zero)
  obtain ⟨u, t, hu, huW, hsum, hpair⟩ := cone_gram h.form h.sym hzq v c hv hvW hc he hcone
  have steps := gram_steps hF h.form h.sym hW hnd u t hu huW hsum hpair
  obtain ⟨f⟩ := steps.frame h.sym hb
  obtain ⟨p⟩ := f.patch hF h.form h.sym hb.dim (Nat.le_of_succ_le h.ha)
    (Nat.sub_pos_of_lt (Nat.lt_succ_of_lt h.ab)) hz.2 hw.2 hzq
    (h.iso _ hw.1 _ hw.1) (h.edge _ hz.1 _ hw.1) hw'
  obtain ⟨A, hAW, hdA, hiA, hvA, hcut, hshort⟩ := p.low h.big hF h.form h.sym h.nd h.ha
  -- Adjoining the fixed core preserves the parameter bound and adds its dimension.
  have hWH : W ≤ ann B H := le_sup_right.trans hg.le
  have hAH : Perp B A H := hAW.trans hWH
  have hAG : H ⊔ A ≤ ann B G := (sup_le_sup le_rfl hAW).trans hh.le
  refine h.no_bridge ⟨H ⊔ A, ?_, hshort.add_fixed h.hy.1,
    (h.iso.sub h.hy.2.1).sup h.sym hiA (hAH.swap h.sym), le_sup_left, hAG, ?_, ?_⟩
  · have hdHA := H.finrank_sup_add_finrank_inf_eq A
    rwa [(hHW.mono_right hAW).eq_bot, finrank_bot, add_zero, hdA] at hdHA
  · intro hle
    apply p.nonzero
    rw [h.sym.eq]
    exact mem_ann.mp (hle (Submodule.mem_sup_right hvA)) _ hw.1
  · have hzG : z ∉ G := by
      intro hz'
      have h0 := Submodule.disjoint_def.mp hGW z hz' hz.2
      simp [h0] at hzq
    -- On the bridge the pairing with z is a multiple of that with w.
    have hcut' : z - p.t • w ∈ ann B (H ⊔ A) := by
      rw [ann_sup]
      exact ⟨hWH (W.sub_mem hz.2 (W.smul_mem _ hw.2)), hcut⟩
    intro q hq
    have hqz : B q (z - p.t • w) = 0 := by
      rw [h.sym.eq]
      exact mem_ann.mp hcut' _ hq.1
    rw [B.sub_right, B.smul_right, mem_ann.mp hq.2 _ hw.1, mul_zero, sub_zero] at hqz
    change X ≤ LinearMap.ker (B q)
    rw [← h.gx.plus hz.1 hzG]
    exact sup_le (show G ≤ LinearMap.ker (B q) from hAG hq.1)
      ((Submodule.span_singleton_le_iff_mem _ _).mpr hqz)

end Erdos1083
