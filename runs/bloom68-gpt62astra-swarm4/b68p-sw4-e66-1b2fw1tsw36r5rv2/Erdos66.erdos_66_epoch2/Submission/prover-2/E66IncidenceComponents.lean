import Submission.E66IncidenceGrid
import Submission.E66IncidenceRoutes

/-! Pair the two terminal arms at each promoted old y. The contracted transition at
an unpromoted old x follows its old edge to y and the *inverse new* edge back to x.
It is a partial injection. Its internal y vertices are restored, not identified with x. -/
noncomputable section
namespace E66Incidence.Overlay
open E66Layout
open scoped Classical
variable {L M : Layout} {w : ℕ} (D : Overlay L M w)
abbrev B := min D.b (2*D.a)
abbrev Node := Fin D.B
abbrev V := Fin (2*D.a)

theorem leB : D.a ≤ D.B := le_min D.nested (by omega)

def Live (x : D.Node) := x.val < D.a ∧ D.b ≤ D.p.y x.val

def step (x : {x : D.Node // D.Live x}) : D.Node :=
  ⟨D.q.x (D.p.y x.val.val), by
    have yr := (D.p.yr _ x.2.1).2; have hab := D.nested
    have hr := D.q.xr _ x.2.2 (by omega)
    apply lt_min hr
    have := x.2.2; omega⟩

theorem step_inj : Function.Injective D.step := by
  intro x y h
  have H := congrArg Fin.val h
  change D.q.x (D.p.y _) = D.q.x (D.p.y _) at H
  have bnd (z : {x : D.Node // D.Live x}) : D.p.y z.val < 2*D.b :=
    ((D.p.yr _ z.2.1).2).trans_le (Nat.mul_le_mul_left _ D.nested)
  apply Subtype.ext; apply Fin.ext; apply D.p.injY x.2.1 y.2.1
  rw [← D.q.yx _ x.2.2 (bnd x),H,D.q.yx _ y.2.2 (bnd y)]

private theorem extension_exists : ∃ σ : Equiv.Perm D.Node, ∀ x : {x : D.Node // D.Live x}, σ x = D.step x :=
  Equiv.Perm.exists_extending_pair _ _ Subtype.val_injective D.step_inj

def routes : Routes D.Node := ⟨D.Live,D.extension_exists.choose⟩

theorem next_val {x : D.Node} (hx : D.Live x) :
    (D.routes.σ x).val = D.q.x (D.p.y x.val) := congrArg Fin.val (D.extension_exists.choose_spec ⟨x,hx⟩)

theorem new_at {x : D.Node} (h : D.Live x) : D.q.y (D.routes.σ x).val = D.p.y x.val := by
  rw [D.next_val h]; exact D.q.yx _ h.2 (((D.p.yr _ h.1).2).trans_le (Nat.mul_le_mul_left _ D.nested))

/-- The source of any arm is pinned by a new link whose whole output is high. -/
theorem source_iff (x : D.Node) : (¬∃ z, D.Live z ∧ D.routes.σ z = x) ↔ 2*D.a ≤ D.q.y x.val := by
  have xb := (lt_min_iff.mp x.isLt).1
  have yb := (D.q.yr _ xb).1
  constructor
  · intro h; by_contra! hy
    let j := D.q.y x.val
    have hja : D.a ≤ j := D.nested.trans yb
    have ix := D.p.xr j hja hy
    let i : D.Node := ⟨D.p.x j,ix.trans_le D.leB⟩
    have ei : D.p.y i.val = j := D.p.yx j hja hy
    have hl : D.Live i := ⟨ix,ei ▸ yb⟩
    apply h; refine ⟨i,hl,Fin.ext ?_⟩
    rw [D.next_val hl,ei]; exact D.q.xy _ xb
  · rintro hh ⟨z,hz,rfl⟩; rw [D.new_at hz] at hh; exact (D.p.yr _ hz.1).2.not_ge hh

/-- Physical promoted *units*, in order from the old y boundary. Each has two terminal
ports (old x and promoted old y), even when the old edge contains two scalar monitors. -/
abbrev Hole := Fin (D.B - D.a)

def holeY (i : D.Hole) : D.Node := ⟨D.a+i.val,by have := i.isLt; omega⟩
def holeX (i : D.Hole) : D.Node := ⟨D.p.x (D.holeY i).val,(D.p.xr _ (by simp [holeY])
  ((D.holeY i).isLt.trans_le (min_le_right ..))).trans_le D.leB⟩

theorem holeXY (i : D.Hole) : D.p.y (D.holeX i).val = (D.holeY i).val :=
  D.p.yx _ (by simp [holeY]) ((D.holeY i).isLt.trans_le (min_le_right ..))

def left (i : D.Hole) : D.routes.Sink := ⟨D.holeX i,fun h => by
  have hy := h.2; rw [D.holeXY] at hy; exact ((D.holeY i).isLt.trans_le (min_le_left ..)).not_ge hy⟩
def right (i : D.Hole) : D.routes.Sink := ⟨D.holeY i,fun h => by
  have hx := h.1; change D.a+i.val < D.a at hx; omega⟩

theorem holeX_lo (i : D.Hole) : (D.holeX i).val < D.a :=
  D.p.xr _ (by simp [holeY]) ((D.holeY i).isLt.trans_le (min_le_right ..))

def ports : D.Hole × Bool ≃ D.routes.Sink := Equiv.ofBijective
    (fun z => if z.2 then D.right z.1 else D.left z.1) (by
  constructor
  · rintro ⟨i,p⟩ ⟨j,q⟩ e
    have he := congrArg (fun t : D.routes.Sink => t.val.val) e
    have hi := D.holeX_lo i; have hj := D.holeX_lo j
    cases p <;> cases q <;> simp only [Bool.false_eq_true, if_false, if_true,left,right] at he
    · have eq := congrArg D.p.y he; rw [D.holeXY,D.holeXY] at eq
      have : i=j := Fin.ext (by change D.a+i.val=D.a+j.val at eq; omega); subst j; rfl
    · change (D.holeX i).val = D.a+j.val at he; omega
    · change D.a+i.val = (D.holeX j).val at he; omega
    · have : i=j := Fin.ext (by change D.a+i.val=D.a+j.val at he; omega); subst j; rfl
  · intro t
    by_cases hx : t.val.val < D.a
    · have h : ¬D.Live t.val := t.property
      have hb : D.p.y t.val.val < D.b := by unfold Live at h; omega
      have hy := D.p.yr _ hx
      let i : D.Hole := ⟨D.p.y t.val.val-D.a,by change _ < min _ _ - _; omega⟩
      have eq : (D.holeY i).val = D.p.y t.val.val := by dsimp [i,holeY]; omega
      exact ⟨(i,false),Subtype.ext (Fin.ext (by change D.p.x (D.holeY i).val = _; rw [eq,D.p.xy _ hx]))⟩
    · let i : D.Hole := ⟨t.val.val-D.a,by have := t.val.isLt; omega⟩
      exact ⟨(i,true),Subtype.ext (Fin.ext (by change D.a+(t.val.val-D.a)=t.val.val; omega))⟩)

@[simp] theorem ports_false (i : D.Hole) : D.ports (i,false)=D.left i := rfl
@[simp] theorem ports_true (i : D.Hole) : D.ports (i,true)=D.right i := rfl

theorem sink_count : Fintype.card D.routes.Sink = 2*(D.B-D.a) := by
  rw [← Fintype.card_congr D.ports,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,mul_comm]

/-- Reinsert the intermediate old-y slot on each contracted arrow. -/
def low (x : D.Node) : D.V := ⟨x,x.isLt.trans_le (min_le_right ..)⟩
def mid (x : D.Node) (hl : D.Live x) : D.V := ⟨D.p.y x,(D.p.yr _ hl.1).2⟩

def owner (v : D.V) : D.Node := if h : v.val < D.B then ⟨v.val,h⟩ else
  ⟨D.p.x v,(D.p.xr _ (by have := D.leB; omega) v.isLt).trans_le D.leB⟩

@[simp] theorem owner_low (x : D.Node) : D.owner (D.low x) = x := by simp [low,owner,x.isLt]
@[simp] theorem owner_mid (x : D.Node) (h : D.Live x) : D.owner (D.mid x h) = x := by
  have no : ¬D.p.y x.val < D.B := not_lt.mpr ((min_le_left ..).trans h.2)
  apply Fin.ext; simp [owner,mid,no,D.p.xy _ h.1]

theorem low_lt (x : D.Node) : (D.low x).val < D.B := x.isLt
theorem mid_ge (x : D.Node) (h : D.Live x) : D.B ≤ (D.mid x h).val := (min_le_left ..).trans h.2

theorem low_or_mid (v : D.V) : D.low (D.owner v) = v ∨ ∃ h : D.Live (D.owner v), D.mid (D.owner v) h = v := by
  by_cases he : v.val < D.B
  · exact .inl (Fin.ext (by simp [low,owner,he]))
  · have hb : D.b ≤ v.val := by have := v.isLt; change ¬_ < min _ _ at he; omega
    have yr := D.p.yx v.val (D.nested.trans hb) v.isLt
    have xo : (D.owner v).val = D.p.x v.val := by simp [owner,he]
    have xl : D.Live (D.owner v) := ⟨xo ▸ D.p.xr _ (D.nested.trans hb) v.isLt,by rw [xo,yr]; exact hb⟩
    exact .inr ⟨xl,Fin.ext (by change D.p.y _ = _; rw [xo,yr])⟩

abbrev armLen (t : D.routes.Sink) := 2*D.routes.len t

def arm (t : D.routes.Sink) (i : Fin (D.armLen t+1)) : D.V :=
  if he : i.val%2 = 0 then D.low (D.routes.atArm t ⟨i.val/2,by have := i.isLt; dsimp [armLen] at *; omega⟩)
  else
    let k : Fin (D.routes.len t) := ⟨i.val/2,by have := i.isLt; dsimp [armLen] at *; omega⟩
    D.mid (D.routes.atArm t k.succ) (D.routes.at_succ t k).1

theorem arm_even (t : D.routes.Sink) (i : Fin (D.armLen t+1)) (k : Fin (D.routes.len t+1)) (h : i.val=2*k.val) :
    D.arm t i = D.low (D.routes.atArm t k) := by simp [arm,h]

theorem arm_odd (t : D.routes.Sink) (i : Fin (D.armLen t+1)) (k : Fin (D.routes.len t)) (h : i.val=2*k.val+1) :
    D.arm t i = D.mid (D.routes.atArm t k.succ) (D.routes.at_succ t k).1 := by
  simp [arm,h,show (2*k.val+1)%2=1 by omega,show (2*k.val+1)/2=k.val by omega]

theorem arm_inj : Function.Injective (fun z : Σ t : D.routes.Sink, Fin (D.armLen t+1) => D.arm z.1 z.2) := by
  have ne {x y : D.Node} (hy : D.Live y) : D.low x ≠ D.mid y hy :=
    fun e => (D.low_lt x).not_ge (e.symm ▸ D.mid_ge y hy)
  have mi {x y : D.Node} {hx : D.Live x} {hy : D.Live y} (e : D.mid x hx = D.mid y hy) : x = y :=
    Fin.ext (D.p.injY hx.1 hy.1 (congrArg Fin.val e))
  have aux {t s : D.routes.Sink} {i : Fin (D.routes.len t+1)} {j : Fin (D.routes.len s+1)}
      (h : D.routes.atArm t i = D.routes.atArm s j) : t=s ∧ i.val=j.val :=
    D.routes.trace_unique (h ▸ D.routes.at_trace t i) (D.routes.at_trace s j)
  rintro ⟨t,i⟩ ⟨s,j⟩ eq
  change D.arm t i = D.arm s j at eq
  unfold arm at eq
  split at eq <;> split at eq
  all_goals try dsimp only at eq
  · have eq' := congrArg D.owner eq; simp only [owner_low] at eq'
    obtain ⟨rfl,h⟩ := aux eq'; congr 1; apply Fin.ext; change i.val/2=j.val/2 at h; omega
  · exact (ne _ eq).elim
  · exact (ne _ eq.symm).elim
  ·
    have eq' := mi eq
    obtain ⟨rfl,h⟩ := aux eq'; congr 1; apply Fin.ext; change i.val/2+1=j.val/2+1 at h; omega

/-- At every noncentral step of a path both literal scalar tests occur. A shared pair
of compounds fixes its contracted vertex; it therefore cannot occur inside an arm. -/
theorem arm_scalar (t : D.routes.Sink) (k : Fin (D.routes.len t)) :
    let x := D.routes.atArm t k.succ
    let z := D.routes.atArm t k.castSucc
    One L w x (D.p.y x) ∧ One M w z (D.p.y x) := by
  let x := D.routes.atArm t k.succ
  let z := D.routes.atArm t k.castSucc
  obtain ⟨hl,he⟩ := D.routes.at_succ t k
  have hx : D.Live x := hl
  have hy : D.q.x (D.p.y x.val) = z.val := (D.next_val hx).symm.trans (congrArg Fin.val he)
  rcases D.internal x hx.1 hx.2 with h | ⟨h,_⟩
  · exact ⟨h.1,hy ▸ h.2⟩
  · have ex : x=z := Fin.ext (h.symm.trans hy)
    have H1 : D.routes.Trace t (k.val+1) x := D.routes.at_trace t k.succ
    have H := D.routes.trace_unique (x := z) (ex ▸ H1) (D.routes.at_trace t k.castSucc)
    simp at H

theorem arm_high (t : D.routes.Sink) : 2*D.a ≤ D.q.y (D.routes.atArm t (Fin.last _)).val :=
  (D.source_iff _).mp (D.routes.at_last t)

def Scalar (o : D.routes.Orbit) := ∀ x ∈ o.val,
  One L w x.val (D.p.y x) ∧ One M w (D.routes.σ x).val (D.p.y x)

theorem loop_cases (o : D.routes.Orbit) : D.Scalar o ∨ ∃ x h,
    o.val = {x} ∧ w = 2*h ∧ TwinAt L h x.val (D.p.y x) ∧ TwinAt M h x.val (D.p.y x) := by
  by_cases all : D.Scalar o
  · exact .inl all
  · unfold Scalar at all; push Not at all
    obtain ⟨x,hx,bad⟩ := all
    have live : D.Live x := o.live hx
    rcases D.internal x live.1 live.2 with h | ⟨he,s,hs,h1,h2⟩
    · exact (bad h.1 ((D.next_val live).symm ▸ h.2)).elim
    · have fix : D.routes.σ x = x := Fin.ext ((D.next_val live).trans he)
      refine .inr ⟨x,s,?_,hs,h1,h2⟩
      ext y; rw [Finset.mem_singleton]; exact ⟨fun hy => ((o.same hx hy).eq_of_left fix).symm, fun e => e ▸ hx⟩

end E66Incidence.Overlay
