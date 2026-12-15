import Submission.N.Unique

noncomputable section
namespace Erdos104.N
open Erdos104 D A M W T Z H P L B G Filter Topology
open scoped Classical
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}
variable {ι κ : Type} [Fintype ι] [Fintype κ] {w : Crop z} {h : Lab Y ι} {D f : Pay}
variable {l : Line z} {x r : ℝ} {Q : Film z κ} {g : Chart ι} {b d : ι → Pay}

private lemma small_visit (ht : 0 < τ) (hm : maximal a τ ι) (hh : EquippedLab h C) (hf : Full h z)
    (ho : Shows Q w f) (ha : Ahead (h.pass hh w) f D (route z g) d) (hs : Saved h hh w D)
    (hw : Tiny w.pulse.s D (waste h Q w hh f)) {B N : ℝ} (hb : Bounds w.pulse.s f B) (hn : Norming h z B N)
    {p : Pt} (hp : ‖p‖ < radius a) (n : ℕ) : ∃ t : Vec ι, ‖t‖ ≤ N ∧
      ∀ j x, h.Supp z j x → ∃ v q, dist v x ≤ small n ∧ dist q p ≤ precision a * small n ∧
        ∃ u, Visit h Q v q u ∧ |u-t ⬝ᵥ v| ≤ (1+N*Fintype.card ι)*small n := by
  obtain ⟨F',hF⟩ := target ht hh w hp (small_pos n)
  obtain ⟨u⟩ := focus ha.eq.bank hF.1
  obtain ⟨h',t,hc,h1,h2,hb',hr,_⟩ := consequences hm ha (hs.full hf u) hb (hs.bound hn u)
  refine ⟨t,hb',fun j x hx => ?_⟩
  obtain ⟨v,hv,rfl⟩ := project ha.eq hc h2 (hs u j x hx)
  let y := fun v : Vec (Option ι) => v none - t ⬝ᵥ liftVec v
  have cy : Continuous y := (continuous_apply none).sub (continuous_const.dotProduct
    (continuous_pi fun j => continuous_apply (some j)))
  obtain ⟨δ,hd,hδ⟩ := Metric.continuousAt_iff.mp (cy.continuousAt (x := v)) _ (small_pos n)
  obtain ⟨l,hl,_,hlb,hlv⟩ := (L.cover hc hv 0 (lt_min (lt_min (small_pos n) hd) one_pos)).witness
  obtain ⟨q,hq,hv'⟩ := home_track hh ho hw u (nearby (small_pos n) hF u) l hl
    (by simpa using (lt_min_iff.mp hlb).2.le) h' hc h1 h2
  have hi := lt_min_iff.mp (lt_min_iff.mp hlv).1
  refine ⟨_,_,?_,hq,_,hv',?_⟩
  · exact (dist_pi_le_iff (small_pos n).le).mpr fun j =>
      (dist_le_pi_dist (h'.val l) v (some j)).trans hi.1.le
  · have hy := hδ hi.2
    simp only [y,hr j v hv,sub_self,Real.dist_eq,sub_zero] at hy
    exact hy.le.trans (le_mul_of_one_le_left (small_pos n).le
      (le_add_of_nonneg_right (mul_nonneg ((norm_nonneg t).trans hb') (Nat.cast_nonneg _))))

theorem compatible (ht : 0 < τ) (hm : maximal a τ ι) (hh : EquippedLab h C) (hf : Full h z)
    (hs : Strong h z) (hg : Known h C g) (ho : Shows Q w f) :
    ∃ (N : ℝ) (t : Pt → Vec ι), 0 < N ∧ ∀ p, ‖p‖ < radius a → ‖t p‖ ≤ N ∧
      ∀ x u, Visit h Q x p u ↔ (∃ r, h.Supp z r x) ∧ u = t p ⬝ᵥ x := by
  obtain ⟨d,D,B,N,ha,hsv,hw,hN,hb,hn,h0⟩ := G.mix ht hm hh hf hg w ho.ok (waste_free hh ho)
  obtain ⟨b,D',hbound,hD⟩ := fit ha hN h0
  have hc : Counts h Q N := by
    intro P hp
    obtain ⟨l,hl,hl'⟩ := paid_line hp hD.budget
    exact ⟨l,hl,fun h₁ _ _ h₂ h₃ => account hh hg ho hD hN hbound hl' h₁ h₂ h₃⟩
  suffices ht' : ∀ p : Pt, ‖p‖ < radius a → ∃ t : Vec ι, ‖t‖ ≤ N ∧
      ∀ r x, h.Supp z r x → Visit h Q x p (t ⬝ᵥ x) by
    choose! t htb hv using ht'
    refine ⟨N,t,hN,fun p hp => ⟨htb p hp,fun x u => ?_⟩⟩
    constructor
    · intro hu
      have hx : ∃ r, h.Supp z r x := by
        obtain ⟨y,hy,_⟩ := hu
        exact ((spot_bound hh Q).choose_spec.2 _ hy).2
      obtain ⟨r,hr⟩ := hx
      exact ⟨⟨r,hr⟩,visit_unique hh hs hc hp hu (hv p hp r x hr)⟩
    · rintro ⟨⟨r,hr⟩,rfl⟩; exact hv p hp r x hr
  intro p hp
  choose t hn' he using small_visit ht hm hh hf ho ha hsv hw hb hn hp
  have ht'' := Bd.tend (t := time0) (f := t) ⟨N,Eventually.of_forall hn'⟩
  refine ⟨_,le_of_tendsto ht''.norm (Eventually.of_forall hn'),fun r x hx => ?_⟩
  choose v q hv hq u hu hi using fun n => he n r x hx
  have hv' := approach (p := x) (s := v) (d := 1) fun n => by rw [one_mul]; exact hv n
  have hqu := approach hq
  have htv : Tendsto (fun i => t i ⬝ᵥ v i) time0.U (𝓝 (limU time0 t ⬝ᵥ x)) :=
    ((continuous_fst.dotProduct continuous_snd).tendsto _).comp (ht''.prodMk_nhds hv')
  have he' := shrink.const_mul (1+N*Fintype.card ι)
  rw [mul_zero] at he'
  have hu' : Tendsto (fun i => u i - t i ⬝ᵥ v i) time0.U (𝓝 0) :=
    squeeze_zero_norm (by simpa using hi) he'
  have hl := hu'.add htv
  simp only [sub_add_cancel,zero_add] at hl
  exact (track_closed hh Q).mem_of_tendsto (hv'.prodMk_nhds (hqu.prodMk_nhds hl))
    (Eventually.of_forall hu)

end Erdos104.N
