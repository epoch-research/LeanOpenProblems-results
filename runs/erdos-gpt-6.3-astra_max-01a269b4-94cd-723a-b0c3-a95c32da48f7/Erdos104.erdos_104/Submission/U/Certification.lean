import Submission.U.Motion
noncomputable section
namespace Erdos104.U
open Erdos104 D A M W T Z H P L B G I J Filter Topology
open scoped Classical
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}
variable {ι : Type} [Fintype ι] {h : Lab Y ι} {l : Line z} {p : Dots}
variable {x : Source h z} {b k' : ℝ} {u : Code} {y : Vec ι} {j : R}

private lemma central_small (hl : l.Active) (hb : |l.b| < 1) : central l := by
  have hsq : l.b^2 < 1 := by simpa using hb
  exact central_of hl (hsq.trans_le (le_add_of_nonneg_right (sq_nonneg l.m)))

lemma Motion.shows (g : Motion x k') : ∃ (w : Crop z) (f : Pay), N.Shows g.Q w f := by
  obtain ⟨w⟩ := P.crop z
  obtain ⟨f,hf,hv⟩ := U.display g.Q w
  refine ⟨w,f,U.shows hf hv ?_⟩
  intro t
  -- The cutoff is common to all three values at a contact.
  calc
    _ = fade a t.pt * L.rel (fun j => (t.lines j).m)
        (fun j => ev (g.Q.val (t.lines j)) t.pt.1) := by
      simp only [L.rel,g.eval]; ring
    _ = 0 := by
      by_cases hp : ‖t.pt‖ < radius a
      · apply mul_eq_zero_of_right
        apply g.law t
        intro j
        apply central_small (t.active j)
        have hr : (a.K+4)*radius a = 1 := mul_inv_cancel₀ (by linarith [a.hk])
        rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_lt_iff] at hp
        rw [show (t.lines j).b = t.pt.2 - (t.lines j).m*t.pt.1 by rw [t.inc j]; ring]
        refine (abs_sub _ _).trans_lt ?_
        rw [abs_mul]
        linarith only [hr,hp.2,P.radius_pos a,mul_le_mul (t.lines j).mag hp.1.le
          (abs_nonneg _) (zero_le_one.trans a.hk)]
      · have hd : 2 ≤ 2*‖t.pt‖ / radius a := (le_div_iff₀ (P.radius_pos a)).mpr
          (mul_le_mul_of_nonneg_left (le_of_not_gt hp) (by norm_num))
        rw [fade,max_eq_left (sub_nonpos.mpr hd),min_eq_right zero_le_one,zero_mul]

lemma Motion.spot_spec (ht : 0 < τ) (hs : Sane h z) (g : Motion x k') (hy : h.Supp z j y)
    (hu : N.Spot h g.Q (y,b,u)) (hb : |b| < 1) : Spec a.s x.T k' j (y h.m) b u := by
  choose l ha hd using fun n => (hu _ (N.small_pos n)).witness
  have hv := N.approach (s := fun n => N.data h g.Q (l n)) (p := (y,b,u)) (d := 1)
    fun n => by rw [one_mul]; exact (hd n).le
  have hm : Tendsto (fun n => (l n).m) time0.U (𝓝 (y h.m)) :=
    (tendsto_pi_nhds.mp hv.fst_nhds h.m).congr fun n => (L.normed hs.eq (ha n)).2
  -- Different roles have separated slopes on the support.
  have hj : ∀ᶠ n in time0.U, (l n).role = j := by
    have hgap := (hm.sub_const (y h.m)).abs.const_mul a.K
    rw [sub_self,abs_zero,mul_zero] at hgap
    filter_upwards [hgap.eventually_lt_const one_pos] with n hn
    by_contra hne
    obtain ⟨v,hv,he⟩ := on_locus ht hs (ha n)
    have hsup := hs.thick v hv (l n).role
    rw [he] at hsup
    have hle := Lab.gap hs.eq hsup hy hne
    rw [(L.normed hs.eq (ha n)).2] at hle
    exact hn.not_ge hle
  intro hden X r
  have hd' : Tendsto (fun n => den a.s (l n).m) time0.U (𝓝 (den a.s (y h.m))) :=
    (hm.const_mul a.s).const_sub 1
  have he (s : ℝ) : Tendsto (fun n => ev (g.Q.val (l n)) s) time0.U (𝓝 (ev u s)) :=
    (ev_cont.tendsto (u,s)).comp (hv.snd_nhds.snd_nhds.prodMk_nhds tendsto_const_nhds)
  have hc := (x.closed j _ hden X r b).tendsto.comp (hm.prodMk_nhds hv.snd_nhds.fst_nhds)
  refine tendsto_nhds_unique_of_eventuallyEq
    (((he (X+r)).sub ((he X).const_mul 2)).add (he (X-r))) (hc.const_mul k') ?_
  filter_upwards [hj, hv.snd_nhds.fst_nhds.abs.eventually_lt_const hb,
    hd'.eventually_ne hden] with n hn hb' hne
  have heq := g.spec (l n) (central_small (ha n) hb') hne X r
  rw [hn] at heq
  exact heq

end Erdos104.U
