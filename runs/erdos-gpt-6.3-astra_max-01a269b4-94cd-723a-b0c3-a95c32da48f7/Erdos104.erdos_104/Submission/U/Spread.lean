import Submission.U.Motion
noncomputable section
namespace Erdos104.U
open Erdos104 D A M W T Z H P L B G I J Filter Topology
open scoped Classical
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}
variable {ι : Type} [Fintype ι] {h : Lab Y ι} {l : Line z} {p : Dots}
variable {x : Source h z} {b k' : ℝ} {u : Code} {y : Vec ι} {j : R}

-- With distinct slopes, any two entries determine the remaining one.
private lemma rel_agree {m u v : R → ℝ} (hm : Function.Injective m)
    (hu : L.rel m u = 0) (hv : L.rel m v = 0) (i : R)
    (he : ∀ j, j ≠ i → u j = v j) : u i = v i := by
  unfold L.rel at hu hv
  fin_cases i
  · rw [he 1 (by decide), he 2 (by decide)] at hu
    exact mul_left_cancel₀ (sub_ne_zero.mpr (hm.ne (by decide : (1:R) ≠ 2)))
      (add_right_cancel (add_right_cancel (hu.trans hv.symm)))
  · rw [he 0 (by decide), he 2 (by decide)] at hu
    exact mul_left_cancel₀ (sub_ne_zero.mpr (hm.ne (by decide : (2:R) ≠ 0)))
      (add_left_cancel (add_right_cancel (hu.trans hv.symm)))
  · rw [he 0 (by decide), he 1 (by decide)] at hu
    exact mul_left_cancel₀ (sub_ne_zero.mpr (hm.ne (by decide : (0:R) ≠ 1)))
      (add_left_cancel (hu.trans hv.symm))

private lemma Motion.agree_at (ht : 0 < τ) (hs : Sane h z) (g : Motion x k') {A : Params ι}
    (ha : Free h.m (loci h) A) {t : Trio z} (hl : central l) (hal : Along t l)
    (hc : ∀ j, j ≠ l.role → central (t.lines j))
    (he : ∀ j, j ≠ l.role → through h.m A (h.val (t.lines j)) (t.lines j).b (g.Q.val (t.lines j))) :
    ev (g.Q.val l) t.pt.1 = affine h.m A (h.val l) l.b (t.pt.1,h.val l h.m*t.pt.1+l.b) := by
  have hseq : ∀ᶠ i in z.U, (t.lines l.role).seq i = l.seq i := by
    filter_upwards [t.matchV,hal] with i hi hi'
    exact (hi l.role).symm.trans hi'
  have hall (j) : central (t.lines j) := by
    by_cases hj : j = l.role
    · subst j
      filter_upwards [hseq,hl] with i hi hi'
      rwa [hi]
    · exact hc j hj
  have hval : g.Q.val (t.lines l.role) = g.Q.val l := by
    obtain ⟨f,hf⟩ := g.Q.seen
    exact tendsto_nhds_unique_of_eventuallyEq (hf _) (hf _) (hseq.mono fun i hi => congrArg (f i) hi)
  have hm (j) := (L.normed hs.eq (t.active j)).2
  have hb (j) : t.pt.2 - (t.lines j).m*t.pt.1 = (t.lines j).b := by
    rw [t.inc j, add_sub_cancel_left]
  have hv := J.affine_rel (I.pencils ht hs) ha (I.marked hs t) t.pt t.pt
  simp only [hm,hb] at hv
  have hinj : Function.Injective (fun j => (t.lines j).m) := by
    intro i j hij
    by_contra hn
    exact Line.ne (l := t.lines i) (t := t.lines j) (by rwa [t.role,t.role]) hij
  rw [← hval, ← hal.data.2.2 h, ← hal.data.2.1, hm, ← t.inc]
  refine rel_agree hinj (g.law t hall) hv l.role fun j hj => ?_
  simpa only [hm, ← t.inc] using he j hj t.pt.1

lemma Motion.spread (ht : 0 < τ) (hs : Sane h z) (g : Motion x k') {A : Params ι} {r : ℝ}
    (ha : Free h.m (loci h) A) (hr : 0 < r) (hi : Inner h g.Q A r)
    (he : ∀ α : ℝ, 0 < α → ∃ E, smallRows z E α ∧ ∀ l : Line z, central l → (∀ᶠ i in z.U, l.seq i ∉ E i) →
      N.Spot h g.Q (N.data h g.Q l)) : ∀ l : Line z, central l → through h.m A (h.val l) l.b (g.Q.val l) := by
  obtain ⟨d,hd,hd',hg⟩ := gather ht hs
  let fits (l : Line z) := through h.m A (h.val l) l.b (g.Q.val l)
  -- Only the two inward arms must be spots: the base row can be arbitrary.
  have step (s : ℝ) (hs₀ : 0 < s) (hs₁ : s ≤ 1)
      (ih : ∀ l : Line z, central l → near l (d*s) → N.Spot h g.Q (N.data h g.Q l) → fits l) :
      ∀ l : Line z, central l → near l s → fits l := by
    obtain ⟨α,δ,hα,hδ,hts⟩ := hg s hs₀ hs₁
    obtain ⟨E,hE,hspot⟩ := he α hα
    intro l hl hn X
    obtain ⟨t,ht',htn⟩ := hts E hE l hl hn
    refine congrFun (code_ext (ev_poly _) (poly_affine h.m A (h.val l) l.b) (ht'.inj hδ) ?_) X
    intro i
    have hc (j) (hj : j ≠ l.role) := ht'.2.2.2 i j hj
    refine g.agree_at ht hs ha hl (ht'.1 i) (fun j hj => (hc j hj).1) fun j hj => ?_
    exact ih _ (hc j hj).1 (htn i j hj) (hspot _ (hc j hj).1 (hc j hj).2)
  have hK : 0 < a.K+1 := by linarith [a.hk]
  -- Iterate outwards from a scale at which the intercept lies in the inner interval.
  have boot (n : ℕ) (s : ℝ) (hs₀ : 0 < s) (hs₁ : s ≤ 1) (hn : d^n*s < r/(a.K+1)) :
      ∀ l : Line z, central l → near l s → fits l := by
    induction n generalizing s with
    | zero =>
      rw [pow_zero,one_mul] at hn
      refine step s hs₀ hs₁ fun l _ hl hv => hi _ _ _ hv ?_
      have hdisk : disk (l.b/(d*s)) l.m := by
        rw [disk, div_pow, div_le_iff₀ (by positivity), mul_comm]
        exact hl
      have hb := bd_disk hdisk l.mag
      have hds := mul_pos hd hs₀
      rw [abs_div, abs_of_pos hds, div_le_iff₀ hds, mul_comm] at hb
      exact hb.trans_lt ((lt_div_iff₀ hK).mp ((mul_le_of_le_one_left hs₀.le hd'.le).trans_lt hn))
    | succ n ih =>
      rw [pow_succ, mul_assoc] at hn
      refine step s hs₀ hs₁ fun l hl hn' _ => ?_
      exact ih (d*s) (mul_pos hd hs₀) (mul_le_one₀ hd'.le hs₀.le hs₁) hn l hl hn'
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (div_pos hr hK) hd'
  intro l hl
  exact boot n 1 one_pos le_rfl (by rwa [mul_one]) l hl (by simpa [near] using hl.disk)
end Erdos104.U
