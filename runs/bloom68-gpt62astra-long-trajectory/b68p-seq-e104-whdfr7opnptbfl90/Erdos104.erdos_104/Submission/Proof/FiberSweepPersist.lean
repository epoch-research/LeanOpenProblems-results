import Submission.Proof.FiberSweepStrand

/-! Persistence with MOVING endpoints, including two endpoints coinciding at
the central slice. Continuing a strip without identifying its endpoints with
the given paths would not prove persistence of the labeled order. -/
namespace Research104.FiberSweep.Polar
noncomputable section
open Set Filter MvPolynomial
open scoped Classical Topology
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 600000

private theorem move_frame (b : ℝ×ℝ) (u v r : ℝ) : shift (frame b u v) r=frame b u (v+r) := by funext i; fin_cases i <;> rfl

/-- The horizontal order may reverse exactly at a meeting. The conclusion
is conditional ONLY on the order at the new slice. An oppositely ordered
pair at a collision can use the reverse trivial link at the center. -/
theorem link_persists (F : P4) (base a c : ℝ → ℝ×ℝ) (cb : Continuous base) (ca : Continuous a) (cc : Continuous c)
    (t₀ : ℝ) (L : Link F (base t₀) (a t₀) (c t₀)) : ∀ᶠ t in 𝓝 t₀,
    (a t).1≤(c t).1 → eval (frame (base t) (a t).1 (a t).2) F=0 → eval (frame (base t) (c t).1 (c t).2) F=0 →
    Nonempty (Link F (base t) (a t) (c t)) := by
  let lo := (a t₀).1-1; let hi := (c t₀).1+1; let K := Icc lo hi
  let x (z : ℝ×K) := frame (base z.1) (clampU (a z.1).1 (c z.1).1 z.2) (L.v z.2)
  have lc := L.continuous
  have cx : Continuous x := continuous_frame.comp (by dsimp only [clampU]; fun_prop : Continuous (fun z : ℝ×K => (base z.1,clampU (a z.1).1 (c z.1).1 z.2,L.v z.2)))
  obtain ⟨b,hb,d,hd,r,cr,ok⟩ := regular_band F x cx t₀ (fun k => L.zero k) (fun k => L.pos k) (by norm_num : (0:ℝ)<1)
  have lim₁ : Tendsto (fun t => (a t).2 - L.v (a t).1) (𝓝 t₀) (𝓝 0) := by
    have cont : Continuous (fun t => (a t).2 - L.v (a t).1) := ca.snd.sub (lc.comp ca.fst)
    simpa only [L.start,sub_self] using cont.tendsto t₀
  have lim₂ : Tendsto (fun t => (c t).2 - L.v (c t).1) (𝓝 t₀) (𝓝 0) := by
    have cont : Continuous (fun t => (c t).2 - L.v (c t).1) := cc.snd.sub (lc.comp cc.fst)
    simpa only [L.stop,sub_self] using cont.tendsto t₀
  have h₁ : lo<(a t₀).1 := sub_lt_self _ one_pos
  have h₂ : (c t₀).1<hi := lt_add_one _
  filter_upwards [Ioo_mem_nhds (sub_lt_self t₀ hd) (lt_add_of_pos_right t₀ hd),ca.fst.continuousAt.eventually_const_lt h₁,
    cc.fst.continuousAt.eventually_lt_const h₂,lim₁ (Ioo_mem_nhds (neg_lt_zero.mpr hb.1) hb.1),lim₂ (Ioo_mem_nhds (neg_lt_zero.mpr hb.1) hb.1)] with t ht hlt hrt lft rgt
  intro ord ea ec
  let t' : Icc (t₀-d) (t₀+d) := ⟨t,Ioo_subset_Icc_self ht⟩
  have inrange (u : ℝ) : clampU (a t).1 (c t).1 u ∈ Icc (a t).1 (c t).1 := ⟨le_max_left ..,max_le ord (min_le_left ..)⟩
  let k (u : ℝ) : K := ⟨clampU (a t).1 (c t).1 u,hlt.le.trans (inrange u).1,(inrange u).2.trans hrt.le⟩
  have ck : Continuous k := Continuous.subtype_mk (by unfold clampU; fun_prop) _
  let h (u : ℝ) := L.v (k u)+r (t',k u)
  have ch : Continuous h := (L.continuous.comp (continuous_subtype_val.comp ck)).add (cr.comp (continuous_const.prodMk ck))
  have read (u : ℝ) (v : ℝ) : shift (x (t,k u)) v=frame (base t) (k u) (L.v (k u)+v) := by simp only [x,move_frame,clampU_of_mem (inrange u),k]
  have ends (u z : ℝ) (hu : u ∈ Icc (a t).1 (c t).1) (eq : eval (frame (base t) u z) F=0) (small : z-L.v u ∈ Ioo (-b) b) : h u=z := by
    have same : (k u:ℝ)=u := clampU_of_mem hu
    have root : eval (shift (x (t,k u)) (z-L.v u)) F=0 := by rw [read,same,add_sub_cancel]; exact eq
    have e := (ok (t',k u)).2.2.2 _ (Ioo_subset_Icc_self small) root; dsimp only [h]; rw [←e,same,add_sub_cancel]
  refine ⟨⟨h,ch,ord,ends _ _ (left_mem_Icc.mpr ord) ea lft,ends _ _ (right_mem_Icc.mpr ord) ec rgt,fun u => ?_,fun u => ?_⟩⟩
  · exact (read u _ ▸ (ok (t',k u)).2.1 : eval (frame (base t) (k u) (h u)) F=0)
  · exact (read u _ ▸ (ok (t',k u)).2.2.1 : 0<eval (frame (base t) (k u) (h u)) (pderiv 3 F))

end
end Research104.FiberSweep.Polar
