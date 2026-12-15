import Submission.V.Round
import Submission.V.Bridge
import Submission.V.Mixed
import Submission.V.Normal
import Submission.V.Flat
noncomputable section
namespace Erdos104.Ve
open Erdos104 D A M W T Z H P L B G I J U Filter Topology
open scoped Classical
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}
variable {ι : Type} [Fintype ι] {h : Lab Y ι} {l : Line z} {p : Dots} {j : R} {t : R → Face}

private lemma round_poly (c u : ℝ) : Poly (fun X => c / 2 * (X-u)^2) := by
  have hh : Poly (fun x => x^2) := ⟨Polynomial.X^2,by simp,by simp⟩
  simpa only [zero_mul,add_zero,zero_add,one_mul,neg_add_eq_sub] using
    add_linear (poly_pull hh (-u) 1) 0 0 (c/2)

private lemma round_source (hτ : 0 < τ) (hs : Sane h z) (hf : straight z)
    {u : R → ℝ} (hu : Oriented z u) {Q : ℝ} (hq : Tendsto (q z) z.U (𝓝 Q))
    (ha : Allowed a.s h.m (loci h) (roundTune a.s Q u)) : Nonempty (Source h z) := by
  have hr (i) : 0 < roundScale z i := div_pos (z.pos i) (qpos z i)
  have hp := flat_correct hf
  refine ⟨⟨Ve.flat z,roundScale z,roundTune a.s Q u,hr,round_zero hτ hs hf,hp,ha,?_,?_⟩⟩
  · intro j m _ x r b
    unfold centralDiff second roundTune raw signRoot form den; dsimp;fun_prop
  intro l hl
  obtain ⟨f,_⟩ := touch_at hτ hs hl.active 0
  refine develop hp hr (round_lift hp hq f (u:=u) (normalX hf f) (gamma_limit hf hu hq f))
    (round_poly _ _) ?_
  intro _ x r; simp only [centralDiff,second,roundTune];ring

theorem ordinary (hτ : 0 < τ) (hs : Sane h z) (hn : a.T = none) : False := by
  have hb : Bd z.time (q z) := Bd.of_le (Eventually.of_forall fun i => (qpos z i).le)
    (Eventually.of_forall (qle z))
  let Q := limU z.time (q z)
  have hpos : 0 < Q := by
    have hk : 1 ≤ a.K * Q := by
      refine ge_of_tendsto (hb.tend.const_mul _) (Eventually.of_forall fun i => ?_)
      have hh := (scene z i).arc
      conv at hh => arg 6;rw [hn]
      exact hh.kind
    exact pos_of_mul_pos_right (one_pos.trans_le hk) (zero_le_one.trans a.hk)
  obtain ⟨u,hu⟩ := oriented z
  have ha : Allowed a.s h.m (loci h) (roundTune a.s Q u) := by
    left;refine ⟨Q,hpos,?_⟩;intro x _ j p
    simp only [second,roundTune,signRoot,form,zero_mul,add_zero]
    rw [mul_pow,mul_pow,hu.1,Real.sq_sqrt (by positivity)];ring
  obtain ⟨x⟩ := round_source hτ hs (straight_none z hn) hu hb.tend ha
  exact exclude_source hτ hs x

theorem mixed (hτ : 0 < τ) (hs : Sane h z) (ht : a.T = some t) (hm : Mixed t) : False := by
  obtain ⟨u,hu⟩ := oriented z
  have hf := straight_mix z ht hm
  have hq := small_q z ht
  have ha := mixed_allowed hτ hs ht hm hu fun _ => gamma_limit hf hu hq
  obtain ⟨x⟩ := round_source hτ hs hf hu hq ha
  exact exclude_source hτ hs x
end Erdos104.Ve
