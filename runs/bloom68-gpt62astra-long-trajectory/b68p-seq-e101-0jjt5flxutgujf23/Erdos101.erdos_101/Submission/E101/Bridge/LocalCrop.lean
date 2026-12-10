import Submission.E101.Bridge.LocalTiles
import Submission.E101.Weld.Tile

/-! # Finite complete crops and actual frame placements

The good predicate is cut off outside the requested halo. No random
selection of a measurable crop, chart comparison or seed is necessary.
The paid event is measurable and works for **every** complete crop there. -/
namespace E101.Bridge.Local
open Camera Weld Arithmetic Process Stationary MeasureTheory Filter Finset
open scoped Classical ENNReal
noncomputable section

/-- Exact geometric data inherited from `Weld.complete_crop`. -/
structure Complete (x : Code) (gap A : ℝ) (s : ℕ) (H : Finset Weld.Tile) (P : Patch Flag Cell) : Prop where
  pos : P.pos = x.pos
  vel : P.vel = x.vel
  off : P.off = x.off
  role : P.role = Prod.snd
  slot : ∀ p j, P.slot p j = repOf x (p,j)
  portGap : ∀ d : ℕ, 4 ≤ (d:ℝ)*gap → P.PortGap d
  rep : ∀ i ∈ P.bank, isRep x i
  rows_eq : ∀ u ∈ H, P.rows s u = rows s u x
  wires_eq : ∀ u ∈ H, P.wires A s u = wires A s u x

theorem exists_complete {x : Code} {gap : ℝ} (valid : Valid gap x) (hg : 0 < gap) (loc : LocallyFinite x)
    (A : ℝ) {s : ℕ} (hs : 0 < s) (H : Finset Weld.Tile) : ∃ P, Complete x gap A s H P := by
  obtain ⟨P,pos,vel,off,role,slot,gap,rep,full⟩ := complete_crop valid hg loc A hs H
  refine ⟨P,pos,vel,off,role,slot,gap,rep,?_,?_⟩
  · intro u hu; ext p; exact (Set.ext_iff.mp (full _ hu).1 p).trans (mem_rows hs u x p).symm
  · intro u hu; ext i; exact (Set.ext_iff.mp (full _ hu).2 i).trans (mem_wires loc A s u i).symm

variable {Ω : Type} [MeasurableSpace Ω] [AddAction Cell Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {gap : ℝ} {X : Ω → Code} {m : ℕ} {k : Subfield ℝ} [Countable k] {L : Law k μ gap X m}
  {A a B ε β : ℝ} {s : ℕ} {d : Data L A a B ε β s} {z : Ω} {H : Finset Weld.Tile} {P : Patch Flag Cell}

namespace Data

def cut (d : Data L A a B ε β s) (H : Finset Weld.Tile) (z : Ω) (u : Weld.Tile) : Bool :=
  decide (u ∈ H) && d.G z u

theorem cut_iff (u : Weld.Tile) : d.cut H z u = true ↔ u ∈ H ∧ d.G z u = true := by simp [cut]

abbrev r (_d : Data L A a B ε β s) := ⌈a*(s:ℝ)^2⌉₊
abbrev N (_d : Data L A a B ε β s) := ⌊B*s⌋₊
abbrev e (d : Data L A a B ε β s) := m*d.b

/-- Labels are the actual local list key and slot number; no post-hoc
permutation matching the menus of two tiles is required. -/
def At.labeling (hz : d.At z) (C : Complete (X z) gap A s H P) : Labeling P A s (d.cut H z) d.cat where
  key := d.key z
  num := d.num z
  member u hu := d.member_at ((cut_iff u).1 hu).2
  maps u hu := by rw [C.wires_eq _ ((cut_iff u).1 hu).1]; exact (hz.slots u).mapsTo
  inj u hu := by rw [C.wires_eq _ ((cut_iff u).1 hu).1]; exact (hz.slots u).injOn

def At.atlas (hz : d.At z) (C : Complete (X z) gap A s H P) : Weld.Atlas P A s (d.cut H z) d.cat (RingHom.id k) :=
  Weld.Atlas.ofFrames _ (hz.labeling C) (d.frame z) (L.view z).q
    (fun i hi => hz.geom.nonzero (C.rep i hi).1)
    (fun u hu i hi => hz.placed u i ((C.wires_eq _ ((cut_iff u).1 hu).1) ▸ hi))

theorem At.atlas_read (hz : d.At z) (C : Complete (X z) gap A s H P) (w : Weld.Tile) (i : Flag) :
    (hz.atlas C).read w i = (L.lift (corner s w) z : Matrix (Fin m) (Fin m) k).mulVec ((L.view z).q i) := by
  change ((↑(((L.lift _ z)⁻¹)⁻¹) : Matrix (Fin m) (Fin m) k)).mulVec _ = _
  rw [inv_inv]

theorem At.quality (hz : d.At z) (C : Complete (X z) gap A s H P) (ha : 0 ≤ a) (paidNames : (m:ℝ)*ε ≤ a) :
    P.Quality A s (d.cut H z) d.r d.N d.e := by
  refine ⟨d.hA,d.hs,?_,?_⟩
  · intro u hu; obtain ⟨inH,good⟩ := (cut_iff u).1 hu
    rw [C.rows_eq _ inH,← Nat.ceil_add_natCast (mul_nonneg ha (sq_nonneg (s:ℝ))),Nat.ceil_le]
    have sl : (d.e:ℝ) ≤ a*s := calc
      _ = (m:ℝ)*d.b := Nat.cast_mul ..
      _ ≤ (m:ℝ)*(ε*s) := mul_le_mul_of_nonneg_left d.few (Nat.cast_nonneg _)
      _ ≤ a*s := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right paidNames (Nat.cast_nonneg _)
    rw [Nat.cast_mul d.e s]; linarith only [hz.density u good,mul_le_mul_of_nonneg_right sl (Nat.cast_nonneg (α := ℝ) s)]
  · intro u hu; obtain ⟨inH,good⟩ := (cut_iff u).1 hu; rw [C.wires_eq _ inH]; exact Nat.le_floor (hz.width _ good)

theorem At.run (hz : d.At z) (C : Complete (X z) gap A s H P) (ha : 0 ≤ a) (hB : 0 ≤ B)
    {D R : ℕ} {η : ℝ} (port : 4 ≤ (D:ℝ)*gap) (hr : 0 < R) (pos : 0 < η) (cutoff : η ≤ 1/32)
    (paidNames : (m:ℝ)*ε ≤ a) (slack : (Patch.areaFactor D:ℝ)*(B*(m*ε)+η) < a^2*((1-η)/64)) :
    P.Run A s (d.cut H z) d.r d.N d.e D R η := by
  refine ⟨hz.quality C ha paidNames,C.portGap _ port,hr,pos,cutoff,Patch.slack_of_rates d.hs ha (by linarith)
    (Nat.le_ceil _) (Nat.floor_le (mul_nonneg hB (Nat.cast_nonneg s))) ?_ slack⟩
  change ((m*d.b:ℕ):ℝ) ≤ _; push_cast; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left d.few (Nat.cast_nonneg _)

theorem At.weight_le (hz : d.At z) (C : Complete (X z) gap A s H P) {u : Weld.Tile} (hu : u ∈ H) :
    P.weight s (d.cut H z) u ≤ d.Y u z := by
  rw [hz.cost_eq]; simp only [Patch.weight,cut,decide_eq_true hu,Bool.true_and]
  split <;> first | exact le_rfl | skip
  unfold bill; apply add_le_add_right; apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  simpa only [ENNReal.toReal_natCast] using ENNReal.toReal_mono (hz.finiteMass u).ne (contacts_le_pairMass P C.role C.off C.vel C.rep s u)

variable [MeasurableConstVAdd Cell Ω]

/-- One first-pass paid event with radius-independent failure probability.
On it `At.run` and `At.atlas` work for the *same* `Complete` patch. -/
theorem paid_event (d : Data L A a B ε β s) {η loss : ℝ} (pos : 0 < η) (ht : 0 < loss) (hb : 0 ≤ β)
    (D R : ℕ) (o : Weld.Tile) (budget : 9*(Patch.haloFactor D:ℝ)*β ≤ η*loss^2) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1-loss ≤ μ.real E ∧ ∀ᵐ z ∂μ, z ∈ E →
      let H := square o (R+Patch.halo D R)
      d.At z ∧ ∀ P, Complete (X z) gap A s H P → P.Paid s (d.cut H z) o R D η loss := by
  let H := square o (R+Patch.halo D R)
  let fail := {z | η*(loss*(square o R).card) < 9 * ∑ u ∈ H, d.Y u z}
  have mf : MeasurableSet fail := measurableSet_lt measurable_const (measurable_const.mul (H.measurable_fun_sum fun u _ => d.measurable_Y u))
  have pf : μ.real fail ≤ loss := Patch.rare_unpaid pos ht hb budget (fun u _ => d.integrable_Y u)
    (fun u _ => ae_of_all _ (d.Y_nonneg u)) (fun u _ => d.mean_Y u)
  refine ⟨failᶜ,mf.compl,by rw [probReal_compl_eq_one_sub mf]; linarith,?_⟩
  filter_upwards [d.ae_tiles] with z hz pass
  exact ⟨hz,fun P C => (mul_le_mul_of_nonneg_left (sum_le_sum (fun _ hu => hz.weight_le C hu)) (by norm_num : (0:ℝ) ≤ 9)).trans (le_of_not_gt pass)⟩

end Data
end
end E101.Bridge.Local
