import Submission.G.Register
import Submission.G.Depend
import Submission.G.Loss
import Submission.G.Relation
import Submission.G.Control

noncomputable section
namespace Erdos104.G
open Erdos104 D A M W T Z H P L B Filter Topology
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}
variable {ι : Type} [Fintype ι] {h : Lab Y ι} {f : Pay} {g : Chart ι} {d : ι → Pay}

lemma Saved.full {hh : EquippedLab h C} {w : Crop z} {D : Pay} (hs : Saved h hh w D)
    (hf : Full h z) {F'} (u : Lens w.pulse D F') : Full (h.pass hh w) u :=
  fun t ht => hf t fun j x hx => ht j x (hs u j x hx)

lemma Saved.bound {hh : EquippedLab h C} {w : Crop z} {D : Pay} (hs : Saved h hh w D)
    {B N : ℝ} (hn : Norming h z B N) {F'} (u : Lens w.pulse D F') : Norming (h.pass hh w) u B N :=
  fun t ht => hn t fun j x hx => ht j x (hs u j x hx)

lemma consequences (hm : maximal a τ ι) (ha : Ahead h f C g d) (hf : Full h z)
    {B N : ℝ} (hb : Bounds Y.s f B) (hn : Norming h z B N) :
    ∃ (h' : Lab Y (Option ι)) (t : Vec ι), EquippedLab h' C ∧ h'.h none = f ∧
      (∀ j, h'.h (some j) = h.h j) ∧ ‖t‖ ≤ N ∧
      (∀ j u, h'.Supp z j u → u none = t ⬝ᵥ liftVec u) ∧
      (∀ l : Line z, l.Active → (fun j => mean l (d j)) = prod (gm g l) t) := by
  obtain ⟨h',pn,pr,hh⟩ := ha.eq'
  obtain ⟨t,he⟩ := depend hm ha.eq hh pr hf
  refine ⟨_,_,hh,pn,pr,hn t ?_,he,predicted ha hh pr pn t he⟩
  intro j x hx
  obtain ⟨u,hu,rfl⟩ := project ha.eq hh pr hx
  rw [← he j u hu]
  by_contra! hbad
  obtain ⟨l,_,_,_,hl⟩ := (hu.choose_spec _ (sub_pos.mpr hbad)).witness
  have hl' : |h'.val l none| ≤ B := by
    apply le_of_tendsto (tendsto_pi_nhds.mp (observe hh l.home_probe) none).abs
    filter_upwards [Y.t.inherit.eventually hb,l.home_probe.mem] with i hi hj
    unfold Lab.vec; rw [pn]; exact hi _ (mem_row.mp hj).1
  have ht := (dist_le_pi_dist _ _ none).trans_lt hl
  rw [Real.dist_eq] at ht
  linarith [abs_sub_abs_le_abs_sub (u none) (h'.val l none), abs_sub_comm (u none) (h'.val l none)]

abbrev gapFee (h : Lab Y ι) (f : Pay) (g : Chart ι) (d : ι → Pay) (N : ℝ) : Pay :=
  fun i p => -loss N (item h f g d i p)

theorem law (ht : 0 < τ) (hm : maximal a τ ι) (ha : Ahead h f C g d)
    (hf : ∀ {F} (z : Lens Y C F), Full h z) {B N : ℝ} (hb : Bounds Y.s f B) (_hN : 0 < N)
    (hn : ∀ {F} (z : Lens Y C F), Norming h z B N) (hwatch : See Y.s C (gapFee h f g d N)) :
    Null Y.s (fun i p => Y.z i p * loss N (item h f g d i p)) := by
  have hneg : Null Y.s (minus Y (gapFee h f g d N)) := by
    apply negative ht ha.eq.bank hwatch (Watch.null_of hwatch ha.eq.bank.pos).slow
    intro F z ε he hs
    obtain ⟨h',t,hh,pn,pr,hb',he',hd⟩ := consequences hm ha (hf z) hb (hn z)
    let S := {u : Vec (Option ι) | ε ≤ |u none - t ⬝ᵥ liftVec u|}
    suffices hh' : Thick fun l : Line z => l.Active ∧ h'.val l ∈ S by
      obtain ⟨j,u,hu,hw⟩ := G.supported hh (S := S) (isClosed_le continuous_const (by unfold liftVec; fun_prop)) hh'
      simp [S,he' j u hu] at hw
      exact he.not_ge hw
    apply hs.mono
    rintro l ⟨hl,hl'⟩
    have heq : mean l (gapFee h f g d N) = -loss N (gItem h f g d l) :=
      (((loss_cont N).tendsto _).comp (item_limit ha l.home_probe)).neg.limUnder_eq
    rw [heq, neg_le_neg_iff] at hl'
    refine ⟨hl,?_⟩
    have h1 : liftVec (h'.val l) = h.val l := by ext j; simp only [liftVec, Lab.val, pr]
    have h2 : h'.val l none = mean l f := by simp only [Lab.val,pn]
    simp only [S,Set.mem_setOf_eq,h1,h2]
    let v' : Item ι := (h.val l,t ⬝ᵥ h.val l,gm g l,fun j => mean l (d j))
    have hv : solves N v' := ⟨t,hb',rfl,hd l hl⟩
    refine hl'.trans ((Metric.infDist_le_dist_of_mem (s := {v | solves N v}) hv).trans ?_)
    simp [gItem,v',Prod.dist_eq,Real.dist_eq]
  apply hneg.congr' (Eventually.of_forall fun i => ?_)
  refine congrArg (fun x => x / _) (Finset.sum_congr rfl fun p _ => ?_)
  simp only [minus,gapFee,mul_neg]
  have h0 : 0 ≤ Y.z i p * loss N (item h f g d i p) :=
    mul_nonneg (by unfold Pulse.z flag;split <;> simp) Metric.infDist_nonneg
  rw [min_eq_right (neg_nonpos.mpr h0),abs_neg]

theorem mix (ht : 0 < τ) (hm : maximal a τ ι) (hh : EquippedLab h C) (hf : Full h z)
    (hg : Known h C g) (w : Crop z) {f : Pay} (hu : Scalar w.pulse f) {e : Pay} (he : Null w.pulse.s e) :
    ∃ (d : ι → Pay) (D : Pay) (B N : ℝ),
      Ahead (h.pass hh w) f D (route z g) d ∧ Saved h hh w D ∧ Tiny w.pulse.s D e ∧
      0 < N ∧ Bounds w.pulse.s f B ∧ Norming h z B N ∧
      Null w.pulse.s (fun i p => w.pulse.z i p * loss N (item (h.pass hh w) f (route z g) d i p)) := by
  obtain ⟨B,_,hb⟩ := hu.bound
  obtain ⟨N,hN,hn⟩ := norming hf B
  have hp (j : ι) := partner_bound w.pulse ((h.pass hh w).ok j).bound hu.bound
  choose d hd₁ hd₂ hd₃ hd₄ using fun j => forecast w.B.lim (hp j)
  have hw : Watch w.pulse.s (gapFee (h.pass hh w) f (route z g) d N) :=
    watch_loss (fun j => ⟨((h.pass hh w).ok j).bound,((h.pass hh w).ok j).slow⟩) ⟨hu.bound,hu.slow⟩
      (fun j k => (carry w (hg j k)).1) (fun j => ⟨hd₁ j,hd₂ j⟩) N
  obtain ⟨D,ha,hs,ht',hsee⟩ := register hh hg w hu d (fun j =>
    ⟨⟨hd₁ j,hd₂ j⟩,hp j,hd₃ j,hd₄ j⟩) (m := fun _ : Unit => _) (fun _ => hw) he
  exact ⟨d,D,B,N,ha,hs,ht',hN,hb,hn,law ht hm ha (hs.full hf) hb hN (hs.bound hn) (hsee ())⟩
end Erdos104.G
