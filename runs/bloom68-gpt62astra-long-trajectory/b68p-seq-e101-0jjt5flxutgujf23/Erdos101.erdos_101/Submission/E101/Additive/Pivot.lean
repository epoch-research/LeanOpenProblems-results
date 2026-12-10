import Submission.E101.Additive.PivotFamily
import Submission.E101.Additive.PivotReadings

/-! # Terminal inner pivots and local additive image

`inner_certificate` is uniform over the real punctured ratio line. For a
single core the tangent has **three more** directions than the ordinary
fixed-ratio additive parametrization. `terminal_local_image` is the exact
neighborhood result for that parametrization, after the three-state circuit
has removed those directions. `motion_packet_data` exposes (1) in physical
units, and `regular_in_box` gives occurrences even on independently prescribed
infinite lists of steps and starts. All assertions concern the marked triples at
the given physical configuration; no limit of derivatives of redraws occurs.
-/
noncomputable section
namespace E101.Terminal.Pivot
open Role Matrix Module Filter Set Topology

/-- Uniform exact ranks, tangent image, and private gauged recovery, with a
single proper exceptional polynomial in `(h₁,…,h₅,s,t)`. -/
theorem inner_certificate {z : ℝ} (hz : z ≠ 0) (h1 : z ≠ 1) :
    goodPoly z ≠ 0 ∧ ∀ v, MvPolynomial.eval v (goodPoly z) ≠ 0 → let p := coords z v
      (matrix p axis).rank = 157 ∧ (∀ r, (matrix p (packet r)).rank = 20) ∧
      finrank ℝ (fderiv ℝ (incidences p) 0).range = 373 ∧
      (fderiv ℝ (incidences p) 0).ker = (profiles p).range ∧
      (∀ w ∈ (fderiv ℝ (incidences p) 0).ker, ∃! a, profiles p a = w) ∧
      ∀ r (a b : Raw), a 14=b 14 → (matrix p (packet r)).mulVec a=(matrix p (packet r)).mulVec b → a=b := by
  refine ⟨goodPoly_ne hz h1,fun v hv => ?_⟩; intro p
  have h : Regular p := regular_of_generic hz h1 hv
  rw [(incidence_derivative p).hasFDerivAt.fderiv]
  exact ⟨axis_rank h, packet_rank h, jac_rank h, (image_eq_tangent h).symm,
    fun _ => unique_parameters h, fun r _ _ => packet_unique h r⟩

def baseColumn (p : Point ℝ) (v : Parameters) (r : Role) : Vec :=
  ![p.eval (pWire r),p.eval (qWire r),p.eval (start r)] + fun k => privateW p r k v

def genColumn (p : Point ℝ) (v : Parameters) (f : Factor) : Vec := ![0,0,p.h f] + generator v f

theorem homogeneous_form (p : Point ℝ) (v) (r) (j : Slot r) :
    homogeneous p v r j = baseColumn p v r + ∑ f : Factor, p.eval (phi r j f) • genColumn p v f := by
  funext k
  simp only [homogeneous,wire_origin,Pi.add_apply,shift,base_block,gen_block]
  fin_cases k <;> simp [baseColumn,genColumn,vecHead,vecTail,Fin.sum_univ_succ,sum5,level,levelAt,Point.eval] <;> ring

theorem base_law (p : Point ℝ) (v : Parameters) (h : ordinary v) (b : Bool) :
    baseColumn p v (out b) = baseColumn p v A + p.eval (rho b) • baseColumn p v B := by
  funext k; cases b <;> fin_cases k <;> simp +decide [baseColumn,vecHead,vecTail,out,qWire,pWire,start,rho,privateW,
    defect,h.1,h.2.1,h.2.2,Point.eval] <;> ring

theorem base_shared {p q : Point ℝ} {v w r} (h : Shared p q r) (e : params p r v = params q r w) :
    baseColumn p v r = baseColumn q w r := by
  have eqn := congrArg (block · 0) e; rw [base_block,base_block] at eqn
  unfold baseColumn; rw [eqn,h.2.2]; cases r <;> simp [pWire,qWire,Point.eval,h.1]

abbrev Banks := (r : Role) → Slot r → Vec

/-- Formula (5) on all named projective columns. `G` is global. `U` is
private to a packet start and satisfies both **exact** outer laws. -/
def HasColumns {I : Type} (p : I → Point ℝ) (Y : I → Banks) : Prop :=
  ∃ (G : Factor → Vec) (U : I → Role → Vec),
    (∀ i j r, Shared (p i) (p j) r → U i r = U j r) ∧
    (∀ i b, U i (out b) = U i A + (p i).eval (rho b) • U i B) ∧
    ∀ i r (j : Slot r), ∃ a : ℝ, a ≠ 0 ∧ a • Y i r j =
      U i r + ∑ f : Factor, (p i).eval (phi r j f) • G f

def AdditiveImage {I : Type} (p : I → Point ℝ) (v : I → State) := HasColumns p (fun i => wire (p i) (v i))

theorem local_grid_image {S : Finset ℝ} {z : ℝ} (hz : z ≠ 0) (h1 : z ≠ 1)
    (zS : 0 ∈ S) (symm : ∀ x ∈ S, -x ∈ S) (kill : Kills z S) {v : Values S}
    (good : MvPolynomial.eval v (gridPoly z S) ≠ 0) :
    let p := occurrence z v
    ∀ᶠ w in 𝓝 (0 : Occ S → State), Agrees p w → (∀ i, incidences (p i) (w i) = 0) → AdditiveImage p w := by
  intro p
  obtain ⟨h0,reg⟩ := regular_grid hz h1 good
  have pin : Pinned p := grid_pinned hz h1 h0 zS symm kill
  filter_upwards [local_pinned p reg pin] with w hw; intro agree inc
  obtain ⟨a,ok,eqn⟩ := hw agree inc
  let ref : Occ S := (zeroTrip zS,zeroTrip zS,0)
  have gen (i : Occ S) (f : Factor) : genColumn (p i) (a.val i) f = genColumn (p ref) (a.val ref) f := by
    funext k; change _ + common _ (a.val i) = _ + common _ (a.val ref)
    have hc : 3 ≤ (Fin.ofNat 21 (3*(f.val+1)+k.val)).val := by revert f k; decide
    rw [grid_common zS a _ hc i]; rfl
  refine ⟨genColumn (p ref) (a.val ref),fun i => baseColumn (p i) (a.val i),
    fun i j r hs => base_shared hs (a.property i j r hs),fun i => base_law _ _ (pin a i),?_⟩
  intro i r j; refine ⟨_,ok i r j,?_⟩
  dsimp only
  rw [← eqn i,homogeneous_eq _ _ (pin a i) (ok i),homogeneous_form]; simp only [gen i]

/-- For every fixed algebraic ratio given by a simple integer root, the
alphabet and proper exceptional polynomial precede the physical steps and
starts. Every sufficiently close simultaneous realization, not just a path
with a specified velocity, has the common additive representation. -/
theorem terminal_local_image {z : ℝ} (hz : z ≠ 0) (h1 : z ≠ 1) (P : Polynomial ℤ)
    (root : P.eval₂ (Int.castRingHom ℝ) z = 0) (simple : P.derivative.eval₂ (Int.castRingHom ℝ) z ≠ 0) :
    ∃ S : Finset ℝ, (∀ x ∈ S, x ∈ Subfield.closure ({z} : Set ℝ)) ∧ 0 ∈ S ∧ 1 ∈ S ∧
      gridPoly z S ≠ 0 ∧ ∀ v : Values S, MvPolynomial.eval v (gridPoly z S) ≠ 0 →
        ∀ᶠ w in 𝓝 (0 : Occ S → State), Agrees (occurrence z v) w →
          (∀ i, incidences (occurrence z v i) (w i) = 0) → AdditiveImage (occurrence z v) w := by
  obtain ⟨S,inK,zS,oS,symm,kill⟩ := E101.Terminal.three_state_circuit z P root simple
  exact ⟨S,inK,zS,oS,gridPoly_ne hz h1 S,fun _ => local_grid_image hz h1 zS symm kill⟩

end E101.Terminal.Pivot
