import Submission.Cu.Shapes

/-! Recovering independent fields and lifting a motion of the third input of a cube. -/

noncomputable section
namespace Erdos104.Cu.Motion

variable {K : Type} [Field K] [CharZero K]
variable {k X Y Z U V S : Subfield K} {D E F G : Dr K} {a : Pt K}

/-- The relative algebraic closure of the compositum, presented using its derivations. -/
def axis (X Y : Subfield K) : Subfield K where
  carrier := {x | ∀ D : Dr K, kill X D → kill Y D → D x = 0}
  zero_mem' := fun D _ _ ↦ map_zero D
  one_mem' := fun D _ _ ↦ D.map_one_eq_zero
  add_mem' := by
    intro x y hx hy D hX hY
    rw [map_add, hx D hX hY, hy D hX hY, add_zero]
  neg_mem' := by
    intro x hx D hX hY
    rw [map_neg, hx D hX hY, neg_zero]
  mul_mem' := by
    intro x y hx hy D hX hY
    rw [D.leibniz, hx D hX hY, hy D hX hY, smul_zero, smul_zero, add_zero]
  inv_mem' := by
    intro x hx D hX hY
    rw [D.leibniz_inv, hx D hX hY, smul_zero]

theorem left : X ≤ axis X Y := fun x hx _ h _ ↦ h x hx

theorem right : Y ≤ axis X Y := fun x hx _ _ h ↦ h x hx

theorem third (tri : Tri X Y U) : U ≤ axis X Y :=
  fun x hx D hX hY ↦ (tri D).1 hX hY x hx

theorem first (tri : Tri X Y U) : X ≤ axis Y U :=
  fun x hx D hY hU ↦ (tri D).2.1 hY hU x hx

omit [CharZero K] in
theorem expand (le : X ≤ S) (ha : contained a X) : contained a S := ⟨le ha.1, le ha.2⟩

theorem extend_agree (hx : agrees X D E) (hy : agrees Y D E) : agrees (axis X Y) D E := by
  intro x h
  exact sub_eq_zero.mp (h (D - E) (fun z hz ↦ sub_eq_zero.mpr (hx z hz))
    (fun z hz ↦ sub_eq_zero.mpr (hy z hz)))

theorem flip (sep : Separate k X Y) : Separate k Y X := by
  refine ⟨sep.2.1, sep.1, ?_⟩
  intro D E hd he
  obtain ⟨F, fx, fy⟩ := sep.2.2 E D he hd
  exact ⟨F, fy, fx⟩

/-- If `Z` is independent of the entire field `S`, adjoining `Z` to two
independent subfields of `S` preserves their independence over the enlarged base. -/
theorem extend_sep (sep : Separate k Z S) (pair : Separate k X Y)
    (hx : X ≤ S) (hy : Y ≤ S) : Separate Z (axis Z X) (axis Z Y) := by
  refine ⟨left, left, ?_⟩
  intro D E hd he
  obtain ⟨F, fx, fy⟩ := pair.2.2 D E (fun z hz ↦ hd z (sep.1 hz)) (fun z hz ↦ he z (sep.1 hz))
  have hf : kill k F := fun z hz ↦ (fx z (pair.1 hz)).trans (hd z (sep.1 hz))
  obtain ⟨G, gz, gs⟩ := sep.2.2 0 F (fun _ _ ↦ rfl) hf
  exact ⟨G, extend_agree (fun z hz ↦ (gz z hz).trans (hd z hz).symm)
      (fun x h ↦ (gs x (hx h)).trans (fx x h)),
    extend_agree (fun z hz ↦ (gz z hz).trans (he z hz).symm)
      (fun y h ↦ (gs y (hy h)).trans (fy y h))⟩

theorem extend_generic (sep : Separate k Z S) (ha : contained a S) (ga : generic k a) :
    generic Z a := by
  have gen (x : K) (hx : x ∈ S) (g : ¬ Alg k x) : ¬ Alg Z x := by
    intro alg
    apply g
    apply (alg_iff_der k x).mpr
    intro D hd
    obtain ⟨F, fz, fs⟩ := sep.2.2 0 D (fun _ _ ↦ rfl) hd
    exact (fs x hx).symm.trans ((alg_iff_der Z x).mp alg F (fun z hz ↦ fz z hz))
  exact ⟨gen _ ha.1 ga.1, gen _ ha.2 ga.2⟩

theorem horizontal (d : Diagram K) : Separate d.k d.X d.Y := by
  refine ⟨d.cube.base.1, d.cube.base.2.1, ?_⟩
  intro D E hd he
  obtain ⟨F, fx, fy, _⟩ := d.cube.ind D E 0 hd he (fun _ _ ↦ rfl)
  exact ⟨F, fx, fy⟩

theorem vertical (d : Diagram K) : Separate d.k d.Z (axis d.X d.Y) := by
  refine ⟨d.cube.base.2.2.1, d.cube.base.1.trans left, ?_⟩
  intro D E hd he
  obtain ⟨F, fx, fy, fz⟩ := d.cube.ind E E D he he hd
  exact ⟨F, fz, extend_agree fx fy⟩

/-- Two lifts of a motion of `Z`, keeping respectively `V,Y` and `W,X` fixed. -/
structure Lifts (d : Diagram K) (D F G : Dr K) : Prop where
  fz : agrees d.Z F D
  gz : agrees d.Z G D
  fy : kill d.Y F
  gx : kill d.X G
  fv : kill d.V F
  gw : kill d.W G

theorem lift_pair (d : Diagram K) (hd : kill d.k D) : ∃ F G : Dr K, Lifts d D F G := by
  have zero : kill d.k (0 : Dr K) := fun _ _ ↦ rfl
  obtain ⟨P, pz, pv⟩ := d.cube.xz'.2.2.2 D 0 hd zero
  obtain ⟨Q, qz, qw⟩ := d.cube.yz'.2.2.2 D 0 hd zero
  have hp : kill d.k P := fun x hx ↦ pv x (d.cube.xz'.2.2.1 hx)
  have hq : kill d.k Q := fun x hx ↦ qw x (d.cube.yz'.2.2.1 hx)
  obtain ⟨F, fx, fy, fz⟩ := d.cube.ind P 0 P hp zero hp
  obtain ⟨G, gx, gy, gz⟩ := d.cube.ind 0 Q Q zero hq hq
  exact ⟨F, G, fun z hz ↦ (fz z hz).trans (pz z hz), fun z hz ↦ (gz z hz).trans (qz z hz),
    fun y hy ↦ fy y hy, fun x hx ↦ gx x hx,
    fun v hv ↦ (extend_agree fx fz v (third d.cube.xz hv)).trans (pv v hv),
    fun w hw ↦ (extend_agree gy gz w (third d.cube.yz hw)).trans (qw w hw)⟩

variable {d : Diagram K}

theorem Lifts.ft (h : Lifts d D F G) : kill d.T F := (d.cube.vy F).1 h.fv h.fy

theorem Lifts.gt (h : Lifts d D F G) : kill d.T G := (d.cube.wx G).1 h.gw h.gx

/-- Both lifts fix `T`, so their common values on `Z` also determine their values on `U`. -/
theorem Lifts.same (h : Lifts d D F G) : agrees d.U F G := by
  have hz : agrees d.Z F G := fun z t ↦ (h.fz z t).trans (h.gz z t).symm
  have ht : agrees d.T F G := fun z t ↦ (h.ft z t).trans (h.gt z t).symm
  exact fun u hu ↦ extend_agree hz ht u (first d.cube.uz hu)

/-- A lift preserving `Z` and killing `V` takes `X` into the closed axis of `Z,X`.
Indeed, a derivation over that axis also kills `V`, so its bracket with the lift
still kills `Z,V` and hence `X`. -/
theorem derivative_mem (tri : Tri X Z V) (hz : respects Z F) (hv : kill V F)
    {x : K} (hx : x ∈ X) : F x ∈ axis Z X := by
  intro E ez ex
  have ev := (tri E).1 ex ez
  have bz : kill Z ⁅E,F⁆ := by
    intro z h
    rw [Derivation.commutator_apply, ez _ (hz z h), ez z h, map_zero, sub_zero]
  have bv : kill V ⁅E,F⁆ := by
    intro v h
    rw [Derivation.commutator_apply, hv v h, ev v h, map_zero, map_zero, sub_zero]
  have e := (tri ⁅E,F⁆).2.1 bz bv x hx
  rwa [Derivation.commutator_apply, ex x hx, map_zero, sub_zero] at e

def act (D : Dr K) (a : Pt K) : Pt K := (D a.1, D a.2)

theorem act_mem (tri : Tri X Z V) (hz : respects Z F) (hv : kill V F)
    (ha : contained a X) : contained (act F a) (axis Z X) :=
  ⟨derivative_mem tri hz hv ha.1, derivative_mem tri hz hv ha.2⟩

end Erdos104.Cu.Motion
