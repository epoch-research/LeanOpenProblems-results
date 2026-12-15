import Submission.U.Blow
noncomputable section
namespace Erdos104.U
open Erdos104 D A M W T Z H P L B G I J Filter Topology
open scoped Classical
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}
variable {ι : Type} [Fintype ι] {h : Lab Y ι} {l : Line z} {p : Dots}
variable {s : Seed h z} {x : Source h z} {α δ k' : ℝ}

namespace Best

lemma polynomial (ht : 0 < τ) (hs : Sane h z) (b : Best s x α) (hr : Abundant z α δ)
    (hk : Tendsto b.ratio z.U (𝓝 k')) (hl : central l) :
    ∃ u : Code, Spec a.s x.T k' l.role l.m l.b u ∧ ∀ t : Touch l,
      Tendsto (fun i => b.speed i (l.seq i) (t.e i)) z.U (𝓝 (ev u t.X)) := by
  obtain ⟨t,hi,_,_,htb⟩ := b.samples ht hs hr hl
  let w := fun i => (s.val i (l.seq i)).1
  let a' := fun i => (s.val i (l.seq i)).2
  let m := fun i => w i h.m
  let v := fun (j : Fin 6) i => b.A i j ⬝ᵥ w i
  let B := fun i => -(a' i) - v 0 i
  let c := fun i => -(m i) - v 1 i - a' i * (v 4 i + m i * v 5 i)
  let d := fun i => 1 - v 2 i - a' i * v 5 i
  have hy (t : Touch l) (i) : coeff B c d x.p t i / b.σ i = b.speed i (l.seq i) (t.e i) := by
    dsimp [coeff,B,c,d,v,a',m,w,speed,residual,affine];ring
  have hl' := s.conv _ hl
  have hc (j) : Tendsto (v j) z.U (𝓝 0) := by
    have h0 := ((b.tend_zero ht hs hr).apply_nhds j).prodMk_nhds hl'.fst_nhds
    have H := ((continuous_fst.dotProduct continuous_snd).tendsto _).comp h0
    simpa only [Pi.zero_apply,zero_dotProduct] using! H
  have hm : Tendsto m z.U (𝓝 l.m) := by
    rw [← (L.normed hs.eq hl.active).2]; exact hl'.fst_nhds.apply_nhds _
  have h1 : Tendsto c z.U (𝓝 (-l.m)) := by
    simpa only [mul_zero, add_zero, sub_zero] using (hm.neg.sub (hc 1)).sub
      (hl'.snd_nhds.mul ((hc 4).add (hm.mul (hc 5))))
  have h2 : Tendsto d z.U (𝓝 1) := by
    simpa only [mul_zero, sub_zero] using ((hc 2).const_sub 1).sub (hl'.snd_nhds.mul (hc 5))
  have hb (j) : Bd z.time (fun i => coeff B c d x.p (t j) i / b.σ i) := by
    refine ⟨4*a.K^2,?_⟩
    simpa only [hy,Real.norm_eq_abs] using htb j
  have he := x.good _ hl B c d b.σ k' h1 h2 b.pos hk t hi hb
  simpa only [hy] using he

lemma bend_law (ht : 0 < τ) (hs : Sane h z) {b : Best s x α} {u : Line z → Code}
    (hb : b.bends u) (t : Trio z) (hc : ∀ j, central (t.lines j)) :
    L.rel (fun j => (t.lines j).m) (fun j => ev (u (t.lines j)) t.pt.1) = 0 := by
  have hm (j) : Tendsto (fun i => (s.val i ((t.lines j).seq i)).1 h.m) z.U (𝓝 (t.lines j).m) := by
    rw [← (L.normed hs.eq (t.active j)).2]
    exact (s.conv _ (hc j)).fst_nhds.apply_nhds _
  have hv (j) := hb _ (hc j) (branch t j)
  apply tendsto_nhds_unique_of_eventuallyEq
    (((((hm 1).sub (hm 2)).mul (hv 0)).add (((hm 2).sub (hm 0)).mul (hv 1))).add
      (((hm 0).sub (hm 1)).mul (hv 2))) tendsto_const_nhds
  filter_upwards [b.rel ht hs,eventually_all.mpr hc,t.mem,t.matchV] with i hi hci he hv
  have hx := (hi _ (Finset.mem_filter.mpr ⟨he,fun j => by rw [hv];exact hci j⟩)).1
  simpa only [hv,L.rel] using hx

theorem motion (ht : 0 < τ) (hs : Sane h z) (b : Best s x α) (hr : Abundant z α δ) :
    ∃ (k' : ℝ) (g : Motion x k'), Tendsto b.ratio z.U (𝓝 k') ∧ b.bends g.Q.val := by
  have hb : Bd z.time b.ratio := Bd.of_le (Eventually.of_forall fun i => (div_pos (x.pos i) (b.pos i)).le)
    (b.nice.mono fun i hi => (div_le_one (b.pos i)).mpr hi.2.2.1)
  let k' := limU z.time b.ratio
  choose! u hu hv using fun l => fun hl : central l => b.polynomial ht hs hr hb.tend hl
  let q : Line z → Code := fun l => if central l then u l else 0
  have hq (l : Line z) (hl : central l) : q l = u l := if_pos hl
  have bend : b.bends q := by intro l hl; rw [hq l hl]; exact hv l hl
  have hbd : ∃ A : ℝ, 0 < A ∧ ∀ l, ‖q l‖ ≤ A := by
    obtain ⟨R,hR,h⟩ := uniform (width a) (4*a.K^2) δ hr.2.1
    refine ⟨R,hR,fun l => ?_⟩
    by_cases hl : central l
    · obtain ⟨t,_,htb,hts,hb⟩ := b.samples ht hs hr hl
      exact h _ _ htb hts fun i => le_of_tendsto (bend _ hl (t i)).abs (hb i)
    simp only [q,if_neg hl,norm_zero]; exact hR.le
  have hobs : Observed q := by
    choose E hE using fun j => sample (z := z) ht hs.eq.equip (node j)
    refine ⟨fun i v j => if v ∈ center z i then b.speed i v (E j i v) else 0,fun l =>
      tendsto_pi_nhds.mpr fun j => ?_⟩
    by_cases hl : central l
    · obtain ⟨t,he,hte⟩ := hE j l hl.active
      have H := bend l hl t
      rw [he,ev_node] at H
      refine H.congr' ?_
      filter_upwards [hl] with i hi
      simp only [hi,if_true,hte]
    simp only [q,if_neg hl,Pi.zero_apply]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ultrafilter.eventually_not.mpr hl] with i hi
    simp only [hi,if_false]
  let Q : N.Film z Node := ⟨q,hobs,hbd,fun u p => fade a p * ev u p.1,by
    have hf : Continuous (fun x : Code × Pt => fade a x.2) := by unfold fade;fun_prop
    exact hf.mul (ev_cont.comp (continuous_fst.prodMk continuous_snd.fst))⟩
  have hspec (l) (hl : central l) : Spec a.s x.T k' l.role l.m l.b (q l) := by
    rw [hq l hl]; exact hu l hl
  exact ⟨k',⟨Q,fun _ _ => rfl,hspec,bend_law ht hs bend⟩,hb.tend,bend⟩
end Best
end Erdos104.U
