import Submission.E101.Additive.PivotIncidence

/-! The exact homogeneous model and its differential. Divisions are only
used on the neighborhood where the indicated chart normalizers are nonzero.
The inner tile alone has three extra tangent directions; it is *not* claimed
that its fixed-ratio additive model fills a neighborhood. -/
noncomputable section
namespace E101.Terminal.Pivot
open Role Matrix LinearMap Module Filter Set Topology

def Shared (p q : Point ℝ) (r : Role) : Prop := p.z=q.z ∧ p.h=q.h ∧ p.eval (start r)=q.eval (start r)

private theorem atom_congr {p q : Point ℝ} (hz : p.z=q.z) (a : Atom) :
    p.eval a.val=q.eval a.val ∧ p.eval a.der=q.eval a.der := by cases a <;> simp [Atom.val,Atom.der,Point.eval,hz]

theorem Shared.phi {p q : Point ℝ} {r} (h : Shared p q r) (j f) : p.eval (phi r j f)=q.eval (phi r j f) :=
  (atom_congr h.1 _).1

theorem Shared.level {p q : Point ℝ} {r} (h : Shared p q r) (j) : p.eval (level r j)=q.eval (level r j) := by
  simp [Pivot.level,levelAt,sum5,h.phi,h.2.2,Point.eval,h.2.1]

/-- The private measurement does not need either of the other starts. -/
theorem Shared.packet {p q : Point ℝ} {r} (h : Shared p q r) : matrix p (packet r) = matrix q (packet r) := by
  have D (j) : p.eval (derivKey r j) = q.eval (derivKey r j) := by
    simp [derivKey,sum5,(atom_congr h.1 _).2,Point.eval,h.2.1]
  have L (j) : p.eval (levelAt (start r) r j) = q.eval (levelAt (start r) r j) := h.level j
  apply Matrix.ext; intro i c
  simp only [matrix,Pivot.packet,packetAt]
  cases r <;> simp +decide [chart,reading,qWire,pWire,dq] <;> split_ifs <;>
    simp [Point.eval,h.1,h.phi,L,D]

theorem shared_unique {p q : Point ℝ} (hp : Regular p) {r} (S : Shared p q r) {a b}
    (e : profiles p a r = profiles q b r) : params p r a = params q r b := by
  apply packet_unique hp r (U := params p r a) (V := params q r b) rfl
  change (matrix p (packet r)).mulVec _ = (matrix q (packet r)).mulVec _ at e
  rwa [← S.packet] at e

def shift (p : Point ℝ) (r) (j : Slot r) (Q : Raw) : Vec := fun k =>
  block Q 0 k + sum5 (fun f => p.eval (phi r j f)*block Q (f.val+1) k)

def ordinary (v : Parameters) : Prop := common 18 v=0 ∧ common 19 v=0 ∧ common 20 v=0

theorem ordinary_read (p : Point ℝ) (r) (j : Slot r) (X Y v) (hv : ordinary v) :
    read p r j X Y (params p r v) = nrm (shift p r j (params p r v)) (p.eval X) (p.eval Y) := by
  rw [read_eq]; simp [shift,nrm,sum5,show params p r v 18 = 0 from hv.1,
    show params p r v 19 = 0 from hv.2.1,show params p r v 20 = 0 from hv.2.2]; ring

def homogeneous (p : Point ℝ) (v : Parameters) (r) (j : Slot r) := wire p 0 r j + shift p r j (params p r v)
def normIndex (r : Role) : Fin 3 := if r=B then 1 else 0

def normFactor (p : Point ℝ) (v : Parameters) (r) (j : Slot r) := 1+shift p r j (params p r v) (normIndex r)
def chartOK (p : Point ℝ) (v : Parameters) : Prop := ∀ r j, normFactor p v r j ≠ 0

private def scaleForm (p : Point ℝ) (r) (j : Slot r) : Form :=
  let k := normIndex r
  privateW p r k + sum5 (fun f => p.eval (phi r j f) • common (Fin.ofNat 21 (3*(f.val+1)+k.val)))

private theorem norm_eq (p : Point ℝ) (v : Parameters) (r) (j : Slot r) :
    normFactor p v r j = 1+scaleForm p r j v := by
  simp only [normFactor,shift,base_block,gen_block]; simp [scaleForm,generator,sum5]

@[simp] theorem norm_zero (p : Point ℝ) (r) (j : Slot r) : normFactor p 0 r j = 1 := by simp [norm_eq]

theorem chart_near (p : Point ℝ) : ∀ᶠ v in 𝓝 0, chartOK p v := by
  apply eventually_all.mpr; intro r; apply eventually_all.mpr; intro j
  simp only [norm_eq]; apply ContinuousAt.eventually_ne
  · exact continuousAt_const.add (scaleForm p r j).toContinuousLinearMap.continuous.continuousAt
  · simp

def draw (p : Point ℝ) (v : Parameters) : State := fun r i =>
  profiles p v r i / normFactor p v r ⟨i.val/2,by omega⟩

@[simp] theorem draw_zero (p : Point ℝ) : draw p 0 = 0 := by funext r i; simp [draw]

theorem draw_derivative (p : Point ℝ) : HasStrictFDerivAt (draw p) (profiles p).toContinuousLinearMap 0 := by
  apply hasStrictFDerivAt_pi''; intro r; apply hasStrictFDerivAt_pi''; intro i
  let j : Slot r := ⟨i.val/2,by omega⟩
  let L := ((ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.proj r).comp (profiles p).toContinuousLinearMap))
  let D := (scaleForm p r j).toContinuousLinearMap
  have hd := (hasStrictFDerivAt_const (𝕜 := ℝ) 1 (0:Parameters)).add D.hasStrictFDerivAt
  have hh := L.hasStrictFDerivAt.mul ((hasStrictFDerivAt_inv' (𝕜 := ℝ) (x := (1 + D 0 : ℝ)) (by simp)).comp 0 hd)
  simpa [draw,div_eq_mul_inv,norm_eq,L,D,j,Function.comp_def,Pi.mul_def] using! hh

/-- A redraw in the model really has the claimed representative at *every*
named slot, with a nonzero normalization on the chart neighborhood. -/
theorem homogeneous_eq (p : Point ℝ) (v : Parameters) (hv : ordinary v) (ok : chartOK p v)
    (r) (j : Slot r) : normFactor p v r j • wire p (draw p v) r j = homogeneous p v r j := by
  have E (k : Fin 2) : endL r j k (draw p v) =
      nrm (shift p r j (params p r v)) (p.eval (chart r (level r j) (if k=0 then 0 else 1)).1)
        (p.eval (chart r (level r j) (if k=0 then 0 else 1)).2) / normFactor p v r j := by
    have eqj : (⟨(endIdx j k).val/2,by have := (endIdx j k).isLt; omega⟩ : Slot r)=j := Fin.ext (by dsimp [endIdx]; omega)
    change (matrix p (packet r)).mulVec _ (endIdx j k) / _ = _
    rw [packet_end,eqj]; exact congrArg (·/normFactor p v r j) (ordinary_read p r j _ _ v hv)
  have hn := ok r j
  rw [homogeneous,wire_origin]
  generalize he : shift p r j (params p r v) = T at E ⊢
  have hu : normFactor p v r j = 1+T (normIndex r) := by rw [normFactor,he]
  rw [hu] at hn E ⊢
  cases r <;> funext k <;> fin_cases k <;> simp +decide [wire,slope,E,chart,normIndex,nrm,pWire,qWire] at hn ⊢ <;>
    field_simp [hn] <;> ring

theorem homogeneous_law (p : Point ℝ) (v : Parameters) (hv : ordinary v) (b : Bool) (i : Cell) :
    homogeneous p v (out b) (slot (out b) i) = homogeneous p v A (slot A i) +
      p.eval (rho b) • homogeneous p v B (slot B i) := by
  funext k
  simp only [homogeneous,wire_origin,shift,base_block,gen_block,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,phi_law,level_law]
  cases b <;> fin_cases k <;> simp +decide [out,rho,privateW,defect,hv.1,hv.2.1,hv.2.2,
    qWire,pWire,x,y,sum5,Point.eval] <;> ring

private theorem triple_vanish (a b c : Vec) (u v w z : ℝ) (hn : w≠0) (h : w • c = u • a + z • (v • b)) :
    Matrix.det (Matrix.of ![a,b,c]) = 0 := by
  have e : c = w⁻¹ • (u • a + z • (v • b)) := by rw [← h,inv_smul_smul₀ hn]
  rw [e,Matrix.det_fin_three]; simp; ring

theorem draw_exact (p : Point ℝ) (v : Parameters) (hv : ordinary v) (ok : chartOK p v) : incidences p (draw p v) = 0 := by
  funext b i
  apply triple_vanish _ _ _ (normFactor p v A (slot A i)) (normFactor p v B (slot B i)) _ (p.eval (rho b)) (ok (out b) (slot (out b) i))
  simp only [homogeneous_eq p v hv ok]; exact homogeneous_law p v hv b i

end E101.Terminal.Pivot
