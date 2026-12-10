import Submission.Proof.PlaceAntiAnchor
import Submission.Proof.PlaceOrderExperiments

/-! # The quadratic middle-star experiment
The high probe is a common root in one valued algebraic closure. It is not
an auxiliary solution of a truncated jet. Both the equal-depth apex and the
least of three distinct vertex depths use the same two unary readings. -/
namespace PlaceAnti
noncomputable section
open SecantZoom PlaceOrder PlaceEqual Finset
open scoped Classical
variable {K L Γ : Type*} [Field K] [Field L] [LinearOrderedCommGroupWithZero Γ] {D : Gauge L Γ} {s : L}
variable {f g k m p q a b : Point L} {u n i j h k' : ℤ}
set_option backward.isDefEq.respectTransparency false

/-- `i,j` are the two tested middle secant orders *in addition* to the
horizontal difference. The low is strictly flatter, including a constant. -/
theorem probe [IsAlgClosed L] (fm : Bar f m) (gm : Bar g m) (km : Bar k m) (gp : Bar g p) (kq : Bar k q) (fa : Bar f a) (fb : Bar f b)
    (fs : D.At 0 (f.1-s)) (gs : D.At 0 (g.1-s)) (ks : D.At 0 (k.1-s)) (ms : D.At 0 (s-m.1))
    (fl : D.At 0 (f.1-m.1)) (gl : D.At 0 (g.1-m.1)) (kl : D.At 0 (k.1-m.1))
    (pa : D.Deep j (p.1-s)) (aa : D.Deep i (a.1-s)) (hi : D.At h (f.1-b.1)) (hk : D.At k' (k.1-q.1))
    (fh : 0<h) (kh : 0<k') (ip : 0 < i) (jp : 0 < j) (up : 0<u) (un : u≤n) (ij : i≤j)
    (fg : D.At u (f.1-g.1)) (fk : D.At u (f.1-k.1)) (kg : D.At n (k.1-g.1))
    (su : D.At i (f.1+g.1-s-m.1)) (sn : D.At j (k.1+g.1-s-m.1)) :
    ∃ o∈probeList p q, D.Near (n+j+2*k') (o.1-k.1) ∧ D.At (u+i) (graph a o.1-o.2) ∧ D.At u (back b o.2-o.1) := by
  have mid {v w : Point L} {t l : ℤ} (vr : Bar v m) (wr : Bar w m) (vs : D.At 0 (v.1-s)) (ws : D.At 0 (w.1-s))
      (vm : D.At 0 (v.1-m.1)) (wm : D.At 0 (w.1-m.1)) (dx : D.At t (v.1-w.1)) (sum : D.At l (v.1+w.1-s-m.1)) : D.At (t+l) (ry s v-ry s w) := by
    have e := bend_value (p:=m) vs ws vm wm; unfold jj at e; rw [vr.read,wr.read,dx,ms,sum,zpow_zero,mul_one,←zpow_add₀ D.pos.ne'] at e; exact e
  have denom {x y : L} (z : D.At 0 (x-s)) (v : D.Deep 0 (y-s)) : D.At 0 (x-y) := by simpa only [sub_sub_sub_cancel_right] using z.sub_small v
  have p₀ : D.Deep 0 (p.1-s) := pa.trans (D.anti jp); have a₀ : D.Deep 0 (a.1-s) := aa.trans (D.anti ip)
  have mk := mid km gm ks gs kl gl kg sn; have mf := mid fm gm fs gs fl gl fg su
  have low := flat_deep (p:=p) ks gs (denom ks p₀) (denom gs p₀) kg pa
  unfold jj at low; rw [gp.read] at low; have err := mk.sub_small low
  rw [show (ry s k-ry s g)-(graph p k.1-rx s k.1-(g.2-rx s g.1))=k.2-graph p k.1 by unfold ry; ring] at err
  obtain ⟨pq,o,op,oq,near,_⟩ := residual_probe kq (denom ks p₀) hk kh (by omega : -k'<n+j) err.flip.le
  have os := ks.changeLeft (near.deep (by omega)); have og := kg.changeLeft (near.deep (by omega)); have of' := fk.flip.changeLeft (near.deep (by omega))
  have vg := flat_deep (p:=p) os gs (denom os p₀) (denom gs p₀) og pa
  unfold jj at vg; rw [op.read,gp.read] at vg
  have yo := mf.flip.changeLeft (vg.trans_le (D.anti.antitone (show u+i≤n+j by omega)))
  have va := flat_deep (p:=a) os fs (denom os a₀) (denom fs a₀) of' aa
  unfold jj at va; rw [fa.read] at va
  have lo := yo.flip.changeLeft va
  rw [show (graph a o.1-rx s o.1)-(o.2-rx s o.1)=graph a o.1-o.2 by ring] at lo
  have raw := (show D.At u (rx s o.1-rx s f.1) by simpa using rx_at os fs of').add_small (yo.deep (by omega : u<u+i))
  rw [show (rx s o.1-rx s f.1)+(ry s o-ry s f)=o.2-f.2 by unfold ry; ring] at raw
  have backAt := graph_shift fb.swap (hi.opp fb) raw (by omega)
  exact ⟨o,probeList_mem pq op oq,near,lo,of'.flip.changeLeft (backAt.deep (by omega))⟩

variable {T : Table} {C : Clock K} {B : Raw K T}
structure StrictRef (C : Clock K) (B : Raw K T) (s : K) : Prop where
  packet : Packet C B
  nz : ∀ f∈T.sites,B.defect f≠0
  strict : ∀ f∈T.sites,(G C).Deep (B.depth C f) (B.pole f 0-s)

theorem StrictRef.cut {s : K} (H : StrictRef C B s) {S} (hs : S⊆T.sites) : StrictRef C (B.cut hs) s :=
  ⟨H.packet.cut hs,fun _ hh => H.nz _ (hs hh),fun _ hh => H.strict _ (hs hh)⟩

theorem StrictRef.base {s : K} (H : StrictRef C B s) {f} (hf:f∈T.sites) : 0<B.depth C f ∧ (G C).At 0 (B.z f-s) ∧ (G C).At (B.depth C f) (vertex s B f) := by
  have v := clock_at C _ (H.nz f hf); have d := H.strict f hf; have p := H.packet.mark _ hf
  have gt := (G C).anti.lt_iff_gt.mp (v.symm.trans_lt p.opp)
  exact ⟨gt,by simpa only [Raw.sp,sub_add_sub_cancel] using p.left.add_small (d.trans ((G C).anti gt)),vertex_at v d⟩

/-- A single sector selection suffices to prevent antipodal cancellation in
sums of two equal-depth offsets. No ambient residue-field embedding needed. -/
def NonCancel (C : Clock K) (B : Raw K T) (s : K) := ∀ f∈T.sites, ∀ g∈T.sites,
  (G C).At (min (B.depth C f) (B.depth C g)) (vertex s B f+vertex s B g)

theorem sign_cut [CharZero C.k] {s : K} (H : StrictRef C B s) : ∃ S : Finset ℂ, ∃ hs : S⊆T.sites, T.sites.card≤4*S.card ∧ NonCancel C (B.cut hs) s := by
  let x := vertex s B; let d := B.depth C; let c f := lc C (d f) (x f)
  have v {f} (hf:f∈T.sites) : (G C).At (d f) (x f) := (H.base hf).2.2
  have diff f (hf:f∈T.sites) : c f≠ -c f := by
    intro e; have z : (2:C.k)*c f=0 := by linear_combination e
    exact (mul_ne_zero (by norm_num) (lc_nz (v hf))) z
  obtain ⟨S,hs,cap,apart⟩ := separate T.sites c (fun h => -c h) diff
  refine ⟨S,hs,cap,fun f hf g hg => ?_⟩; change (G C).At (min (d f) (d g)) (x f+x g)
  by_cases eq : d f=d g
  · rw [eq,min_self]; have r := res_add (lc_read (v (hs hf)).le) (lc_read (v (hs hg)).le)
    change Res C (x f/C.π^d f+x g/C.π^d g) (c f+c g) at r; rw [eq,← add_div] at r
    have at0 := at_res r (fun e => apart _ hf _ hg (eq_neg_of_add_eq_zero_left e))
    simpa [zpow_ne_zero _ C.pi_ne] using at0.mul (pi_scale C (d g))
  · exact sum_at_min (v (hs hf)) (v (hs hg)) eq
end
end PlaceAnti
