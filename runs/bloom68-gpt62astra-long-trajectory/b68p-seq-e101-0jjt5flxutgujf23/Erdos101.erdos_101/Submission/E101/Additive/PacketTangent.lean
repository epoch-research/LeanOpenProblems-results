import Submission.E101.Additive.PacketCircuit

/-! User-facing joint inner-tile contract, in the physical units of (1),
and the corresponding outer tangent. These statements expose the private
`W`, common `G`, common `H`, fourth-generator gauge, both packet laws, and
the actual slot and row readings. No raw array offsets in the interface. -/
noncomputable section
namespace E101.Terminal.Packet
open Pivot Pivot.Role

def data (p : Point ℝ) (a : Parameters) (r : Role) : PacketData :=
  ⟨fun k => privateW p r k a,generator a,fun k => defect p k a⟩

private theorem data_value (p : Point ℝ) (hn : den p ≠ 0) (a : Parameters) (r) (j : Slot r) (X Y : Expr) :
    read p r j X Y (params p r a) = (data p a r).value p r j (p.eval X) (p.eval Y) := by
  simp only [read_eq,base_block,gen_block,PacketData.value,data]
  have h18 : params p r a 18 = common 18 a := rfl
  have h19 : params p r a 19 = common 19 a := rfl
  have h20 : params p r a 20 = common 20 a := rfl
  simp [nrm,sum5,Fin.sum_univ_succ,defect,h18,h19,h20]
  field_simp [hn]; ring

/-- A whole-tile (not independently per-packet) fit of a physical motion. -/
structure TileFit (p : Point ℝ) (v : State) (d : Role → PacketData) : Prop where
  gauge : ∀ r, (d r).G 3 2 = 0
  gens : ∀ r, (d r).G = (d A).G
  defect : ∀ r, (d r).H = (d A).H
  sum : (d C).W = (d A).W + (d B).W
  mix : (d D).W = (d A).W + p.z • (d B).W + p.t • (d A).H
  ends : ∀ r j k, (d r).sample p r j k = v r (endIdx j k)
  rows : ∀ r c, (d r).value p r (slot r c) (p.eval (x c)) (p.eval (y c)) = site p r c v

private theorem data_fit (p : Point ℝ) (hn : den p ≠ 0) (a : Parameters) :
    TileFit p (profiles p a) (data p a) where
  gauge _ := rfl
  gens _ := rfl
  defect _ := rfl
  sum := rfl
  mix := rfl
  ends r j k := by
    change _ = (matrix p (packet r)).mulVec _ (endIdx j k)
    rw [packet_end]; exact (data_value p hn ..).symm
  rows r c := by rw [site_profiles]; exact (data_value p hn ..).symm

/-- Exact Pivot handoff without encoding details. Uniqueness already holds
on a single packet (`Pivot.packet_data_unique`); `TileFit` records the two
necessary cross-packet vector equations, including the B-start defect. -/
theorem joint_tile_fit {p : Point ℝ} (reg : Regular p) {v : State}
    (hv : v ∈ (fderiv ℝ (incidences p) 0).ker) : ∃! d, TileFit p v d := by
  obtain ⟨a,rfl⟩ := (innerExact reg).cover hv
  have fit := data_fit p (mul_ne_zero reg.z0 (sub_ne_zero.mpr reg.z1)) a
  refine ⟨_,fit,?_⟩; intro d hd; funext r
  apply packet_data_unique reg reg ⟨rfl,rfl,rfl⟩ ((hd.gauge r).trans (fit.gauge r).symm)
  exact fun j k => (hd.ends r j k).trans (fit.ends r j k).symm

/-- On the three-state array every such fit has global generator velocities
and identically zero `H`. Private bases are equal on shared packets, and
`TileFit.rows` describes the normal at each marked site. -/
theorem outer_tile_fit {z : ℝ} (hz : z ≠ 0) (h1 : z ≠ 1) {S : Finset ℝ}
    (zS : 0 ∈ S) (symm : ∀ s ∈ S, -s ∈ S) (kill : Kills z S) {q : Values S}
    (good : MvPolynomial.eval q (gridPoly z S) ≠ 0) {v : Occ S → State}
    (rows : ∀ i, v i ∈ (fderiv ℝ (incidences (occurrence z q i)) 0).ker)
    (same : Agrees (occurrence z q) v) :
    let p := occurrence z q
    ∃ (d : Occ S → Role → PacketData) (G : Factor → Vec), (∀ i, TileFit (p i) (v i) (d i)) ∧
      (∀ i r, (d i r).G = G ∧ (d i r).H = 0) ∧ ∀ i j r, Shared (p i) (p j) r → d i r = d j r := by
  intro p
  obtain ⟨hu,reg⟩ := regular_grid hz h1 good
  obtain ⟨a,G,h⟩ := glued_tangent hz h1 zS symm kill hu (fun i => innerExact (reg i)) rows same
  let d i := data (p i) (a.val i)
  have fit (i) : TileFit (p i) (v i) (d i) := (h i).1 ▸ data_fit (p i) (mul_ne_zero hz (sub_ne_zero.mpr h1)) _
  refine ⟨d,G,fit,fun i _ => (h i).2,?_⟩
  intro i j r hs
  apply packet_data_unique (reg i) (reg j) hs (((fit i).gauge r).trans ((fit j).gauge r).symm)
  intro l k; rw [(fit i).ends,(fit j).ends,same i j r hs]

end E101.Terminal.Packet
