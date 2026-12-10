import Submission.Proof.PlaceEqualBasic

/-! # Unequal calibrated depths: comparison at a true global two-pin root -/
namespace PlaceEqual
noncomputable section
open PlaceOrder
open scoped Classical
variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
variable {D : Gauge K Γ} {s : K} {f g k o p q m l h : Point K}
variable {af ag ak b bf tm tp tl d n : ℤ}

/-- One high label at a fixed (reference,root,pin). The inverse-graph
reading is used only in the equal-base-depth branch. -/
def highReading (D : Gauge K Γ) (s : K) (o q : Point K) : K :=
  if D.tag (q.1-s)=D.tag (o.1-s) then rz s (back q o.2)-rz s o.1 else rz s q.1-rz s o.1

def highTag (D : Gauge K Γ) (s : K) (o q : Point K) : ℤ := D.tag (highReading D s o q)

private theorem sq_at {x : K} {a : ℤ} (h : D.At a (x-s)) : D.At (-2*a) (rz s x) := by
  simpa only [mul_neg,neg_mul] using at_sq h.inv

/-- Read the apex high label. If the raw base depths differ, using a
perturbation of the inverse graph at the apex would not be justified. -/
theorem read_high (fh : Bar f h) (base : D.At af (f.1-s)) (pin : D.At af (h.1-s))
    (root : D.At ak (o.1-s)) (hi : D.At bf (f.1-h.1)) (gap : af<bf) (flat : af<tm)
    (dx : D.At d (rz s o.1-rz s f.1)) (dy : D.At (tm+d) (ry s o-ry s f))
    (su : D.At (min (-ak) (-af)) (rx s o.1+rx s f.1)) : D.At d (highReading D s o h) := by
  unfold highReading; rw [pin.tag,root.tag]
  by_cases eq : af=ak
  · subst ak; rw [if_pos rfl,min_self] at *
    have subx : D.At (d+af) (rx s o.1-rx s f.1) := by
      have u := dx.div su; rw [show rz s o.1-rz s f.1=(rx s o.1+rx s f.1)*(rx s o.1-rx s f.1) from sq_sub_sq ..,mul_div_cancel_left₀ _ su.nz] at u
      simpa only [sub_neg_eq_add] using u
    have wy := subx.add_small (dy.deep (by omega : d+af<tm+d))
    rw [show (rx s o.1-rx s f.1)+(ry s o-ry s f)=o.2-f.2 by dsimp [ry]; ring] at wy
    have lb := D.fork (z:=0) (by simpa using sq_at root) (by simpa using sq_at base) dx
    have gy := graph_shift fh.swap (hi.opp fh) wy (by omega : -bf<d+af)
    change D.At (d+af-(-bf + -bf)) (back h o.2-f.1) at gy
    have z := (square_ball base gy.le (by omega)).2.2
    exact dx.flip.changeLeft (z.deep (by omega))
  · rw [if_neg eq]
    have dif : -2*af≠ -2*ak := by omega
    have sub {x y : K} (a : D.At (-2*af) x) (b : D.At (-2*ak) y) := by
      simpa only [← sub_eq_add_neg] using sum_at_min a b.neg dif
    rw [← (sub (sq_at base) (sq_at root)).unique dx.flip]; exact sub (sq_at pin) (sq_at root)

/-- Full three-site experiment. `f` is the contact apex, `a_g ≤ a_k`.
No common raw order on the middle star, nor a point on the calibrated graphs
at an arbitrary tabulated square, is an input. -/
theorem root_comparison [IsAlgClosed K]
    (fm : Bar f m) (gm : Bar g m) (km : Bar k m) (gp : Bar g p) (kq : Bar k q) (fl : Bar f l) (fh : Bar f h)
    (vF : D.At af (f.1-s)) (vG : D.At ag (g.1-s)) (vK : D.At ak (k.1-s))
    (vM : D.At tm (m.1-s)) (vP : D.At tp (p.1-s)) (vL : D.At tl (l.1-s))
    (kB : D.At b (k.1-q.1)) (fB : D.At bf (f.1-h.1)) (hA : D.At af (h.1-s))
    (fM : af<tm) (ordGK : ag≤ak) (kM : ak<tm) (mP : tm<tp) (mL : tm<tl) (hiK : ak<b) (hiF : af<bf)
    (fg : D.At d (rz s f.1-rz s g.1)) (fk : D.At d (rz s f.1-rz s k.1)) (kg : D.At n (rz s k.1-rz s g.1)) (dn : d≤n)
    (sFG : D.At (min (-af) (-ag)) (rx s f.1+rx s g.1)) (sKG : D.At (min (-ak) (-ag)) (rx s k.1+rx s g.1))
    (sKF : D.At (min (-ak) (-af)) (rx s k.1+rx s f.1)) :
    ∃ o ∈ probeList p q, D.Near (tm+n+2*b) (o.1-k.1) ∧ D.At ak (o.1-s) ∧
      D.At d (rz s o.1-rz s f.1) ∧ D.At (tm+d) (ry s o-ry s f) ∧
      D.At (tm+d) (graph l o.1-o.2) ∧ D.At d (highReading D s o h) := by
  have mid := J_at vM vK.inv vG.inv (by omega) (by omega) sKG kg
  rw [← bar_J km vK.nz,← bar_J gm vG.nz] at mid
  have low := J_at vP vK.inv vG.inv (by omega) (by omega) sKG kg
  rw [← bar_J gp vG.nz,← graph_J vK.nz (low_denom vK vP (by omega)).nz] at low
  have err := mid.sub_small (low.deep (by omega : tm+n<tp+n))
  rw [show (ry s k-ry s g)-(graph p k.1-rx s k.1-ry s g)=k.2-graph p k.1 by dsimp [ry]; ring] at err
  have lb := D.fork (z:=0) (by simpa using sq_at vK) (by simpa using sq_at vG) kg
  obtain ⟨pq,o,op,oq,near,_⟩ := residual_probe kq (low_denom vK vP (by omega)) kB hiK (by omega : -b<tm+n) err.flip.le
  obtain ⟨vO,rxOK,rzOK⟩ := square_ball vK near (by omega)
  have zG := kg.changeLeft (rzOK.deep (by omega))
  have zF := fk.flip.changeLeft (rzOK.deep (by omega))
  have replace {a : ℤ} {x : K} (su : D.At (min (-ak) a) (rx s k.1+x)) : D.At (min (-ak) a) (rx s o.1+x) := by
    have q := su.add_small (rxOK.deep (by omega : min (-ak) a < tm+n+2*b-2*ak))
    rwa [show rx s k.1+x+(rx s o.1-rx s k.1)=rx s o.1+x by ring] at q
  have og := J_at vP vO.inv vG.inv (by omega) (by omega) (replace sKG) zG
  rw [← bar_J op vO.nz,← bar_J gp vG.nz] at og
  have gf := J_at vM vF.inv vG.inv (by omega) (by omega) sFG fg
  rw [← bar_J fm vF.nz,← bar_J gm vG.nz] at gf
  have yF := gf.flip.changeLeft (og.deep (by omega : tm+d<tp+n))
  have jl := J_at vL vO.inv vF.inv (by omega) (by omega) (replace sKF) zF
  rw [← bar_J fl vF.nz,← graph_J vO.nz (low_denom vO vL (by omega)).nz] at jl
  have lowRead := yF.flip.changeLeft (jl.deep (by omega : tm+d<tl+d))
  have e : graph l o.1-rx s o.1-ry s o=graph l o.1-o.2 := by dsimp [ry]; ring
  rw [e] at lowRead
  exact ⟨o,probeList_mem pq op oq,near,vO,zF,yF,lowRead,read_high fh vF hA vO fB hiF fM zF yF (replace sKF)⟩

end
end PlaceEqual
