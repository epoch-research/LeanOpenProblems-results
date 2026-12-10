import Submission.ActiveChart8

/-! # Geometry of the actual active chart

The chart takes values over the fixed number field `M.1`, but its decoder takes values
in the *primary* homogeneous plane. In particular pair-span upper bounds must be read
there, not imposed on a projection of the number-field chart to a real plane.
-/
namespace Erdos101.ActiveChart8
open PrimaryType8 Stencil8 Set Submodule
open scoped Classical
noncomputable section

/-- The determinant equation used by `Coordinates.ternary`, including vertical lines. -/
def Aligned {R : Type*} [CommRing R] (p q t : Fin 2 → R) : Prop :=
  (p 1 - t 1) * (q 0 - t 0) = (p 0 - t 0) * (q 1 - t 1)

variable {Ω ι Γ : Type*} [MeasurableSpace Ω] {A : FieldFamily Ω ι} {C : Coordinates A Γ}

/-- Slots of true (marked) sites at one sample. Different slots may name the same row. -/
abbrev TrueSlot (C : Coordinates A Γ) (x : Ω) := {z : Γ // x ∈ C.marked z} × Fin 4

abbrev TrueSlot.raw {x : Ω} (a : TrueSlot C x) : Row Γ := (a.1.val,a.2)

/-- The genuine affine point, in the product convention used by the finite primary drawings. -/
def primaryXY (C : Coordinates A Γ) (x : Ω) (a : TrueSlot C x) : F (A := A) x × F (A := A) x :=
  (C.point a.raw x 0,C.point a.raw x 1)

theorem primaryXY_eq_iff {x : Ω} {a b : TrueSlot C x} :
    primaryXY C x a = primaryXY C x b ↔ C.point a.raw x = C.point b.raw x := by
  constructor
  · intro h; funext i; fin_cases i; exacts [congrArg Prod.fst h,congrArg Prod.snd h]
  · intro h; exact Prod.ext (congrFun h 0) (congrFun h 1)

/-- No five distinct true primaries on *any* primary line. This is the signature
of `PrimaryGeo12.FinitelyDrawn.nonfive` at `primaryXY C x`. -/
def PrimaryNoFive (C : Coordinates A Γ) (x : Ω) : Prop :=
  ∀ s : Set (F (A := A) x × F (A := A) x), s ⊆ range (primaryXY C x) → s.Finite →
    s.ncard = 5 → ¬ Collinear (F (A := A) x) s

variable [Countable ι] [Countable Γ] [AddCommGroup Γ] [∀ x, NumberField (E C x)]
  {M : OrderModel30.Model} [MeasurableSpace Γ] {d : ℕ}

namespace Atlas
variable (H : Atlas C M d)

private local instance planeModule (w : fiber C M) : Module M.1 (Plane C M w) :=
  Module.compHom (Plane C M w) (coeff C M w)

/-- The faithful semilinear decoder. This is `OrderModel30.syn` from `Atlas.read` itself,
with its scalar restriction displayed as the actual coefficient embedding. -/
def evalLinear (w : dimFiber C M d) : (Fin d → M.1) →ₛₗ[coeff C M w.val] Plane C M w.val :=
  let f := OrderModel30.syn (V := Plane C M w.val) (k := M.1) (live C w.val.val) (H.basis w)
  { toFun := f, map_add' := map_add f, map_smul' := fun c v => f.map_smul c v }

theorem evalLinear_injective (w : dimFiber C M d) : Function.Injective (H.evalLinear w) :=
  (H.good w).injective

@[simp] theorem evalLinear_q (w : dimFiber C M d) (u : Row Γ) :
    H.evalLinear w (H.q u w) = live C w.val.val u := H.read u w

theorem active_ne_zero (w : dimFiber C M d) {u : Row Γ} (hu : w.val.val ∈ C.marked u.1) :
    H.q u w ≠ 0 := by
  intro h
  have e := H.evalLinear_q w u
  rw [h,map_zero,live,if_pos hu] at e
  have hz := congrFun e 2
  change 0 = C.gauge u w.val.val * 1 at hz
  exact C.gauge_ne _ _ (by simpa only [mul_one] using hz.symm)

/-- No two distinct true primaries give proportional columns. Conversely occurrences
of the same primary have *equal columns*, because the path gauge is constant on names
of that primary. There is no choice of normalizing coordinate in the number field. -/
theorem active_smul_iff (w : dimFiber C M d) {u v : Row Γ} (hu : w.val.val ∈ C.marked u.1)
    (hv : w.val.val ∈ C.marked v.1) (s : M.1) :
    H.q u w = s • H.q v w ↔ C.point u w.val.val = C.point v w.val.val ∧ s = 1 := by
  constructor
  · intro h
    have e := congrArg (H.evalLinear w) h
    simp only [map_smulₛₗ,evalLinear_q,live,if_pos hu,if_pos hv,Coordinates.ray,smul_smul] at e
    have hz := congrFun e 2
    change C.gauge u w.val.val * 1 = (coeff C M w.val s * C.gauge v w.val.val) * 1 at hz
    simp only [mul_one] at hz
    rw [← hz] at e
    have ep := smul_right_injective (Plane C M w.val) (C.gauge_ne u w.val.val) e
    have hp : C.point u w.val.val = C.point v w.val.val := by
      funext i; fin_cases i; exacts [congrFun ep 0, congrFun ep 1]
    refine ⟨hp,(coeff C M w.val).injective ?_⟩
    rw [map_one]; apply mul_right_cancel₀ (C.gauge_ne v w.val.val)
    rw [one_mul,← hz,C.gauge_same hp]
  · rintro ⟨hp,rfl⟩
    apply H.evalLinear_injective w
    simp only [one_smul,evalLinear_q,live,if_pos hu,if_pos hv,Coordinates.ray,C.gauge_same hp,hp]

theorem active_eq_iff (w : dimFiber C M d) {u v : Row Γ} (hu : w.val.val ∈ C.marked u.1)
    (hv : w.val.val ∈ C.marked v.1) :
    H.q u w = H.q v w ↔ C.point u w.val.val = C.point v w.val.val := by
  simpa only [one_smul,and_true] using H.active_smul_iff w hu hv 1

end Atlas

omit [MeasurableSpace Γ] in
/-- On a good arrow the concrete coefficient really decodes to the switched weight. -/
theorem coeff_kGain {w : fiber C M} {a : Arrow Γ} (ha : C.good a w.val) :
    coeff C M w (Moves.kGain M C a w) = C.switched a w.val := by
  rw [Moves.kGain,dif_pos ha]
  exact congrArg Subtype.val (AlgEquiv.symm_apply_apply _ _)

omit [MeasurableSpace Γ] in
theorem kGain_ne_zero {w : fiber C M} {a : Arrow Γ} (ha : C.good a w.val) :
    Moves.kGain M C a w ≠ 0 := by
  apply (map_ne_zero (coeff C M w)).mp
  rw [coeff_kGain ha]; exact C.switched_ne ha

namespace Atlas
variable [MeasurableSingletonClass Γ] (H : Atlas C M d)

/-- The first coefficient is the *given* measurable `kGain`, not an independently
chosen scalar in a projective picture. Both coefficients are nonzero. -/
theorem ternary (w : dimFiber C M d) {z : Γ} (hz : w.val.val ∈ C.marked z)
    (sep : Function.Injective (fun i => C.point (z,i) w.val.val 0))
    {i j b : Fin 4} (hij : i ≠ j) (hib : i ≠ b) (hjb : j ≠ b)
    (line : Aligned (C.point (z,i) w.val.val) (C.point (z,j) w.val.val) (C.point (z,b) w.val.val)) :
    let g := Moves.kGain M C ⟨z,i,j,b⟩ w.val
    g ≠ 0 ∧ ∃ h : M.1, h ≠ 0 ∧ H.q (z,i) w = g • H.q (z,j) w + h • H.q (z,b) w := by
  let a : Arrow Γ := ⟨z,i,j,b⟩
  have ha : C.good a w.val.val := ⟨hz,hij,sep.ne hib,sep.ne hjb⟩
  exact ⟨kGain_ne_zero ha,H.actual_coeff w a ha (sep.ne hij) line⟩

/-- The `Web.line` incidence for every ordered pair of distinct slots, including when
the queried third slot is one of that pair. The span is over `M.1`, not the primary field. -/
theorem quartet_line (w : dimFiber C M d) {z : Γ} (hz : w.val.val ∈ C.marked z)
    (sep : Function.Injective (fun i => C.point (z,i) w.val.val 0))
    (line : ∀ i j b, Aligned (C.point (z,i) w.val.val) (C.point (z,j) w.val.val) (C.point (z,b) w.val.val))
    {i j : Fin 4} (hij : i ≠ j) (b : Fin 4) :
    H.q (z,b) w ∈ span M.1 {H.q (z,i) w,H.q (z,j) w} := by
  by_cases hbi : b = i
  · subst b; exact subset_span (Set.mem_insert _ _)
  by_cases hbj : b = j
  · subst b; exact subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  obtain ⟨_,h,_,e⟩ := H.ternary w hz sep hbi hbj hij (line b i j)
  exact mem_span_pair.mpr ⟨_,h,e.symm⟩

end Atlas

omit [MeasurableSpace Γ] in
/-- The shape in endpoint orientation `q₀ = g_b • q₁ + h_b • q_b` is `g₂/g₃`.
The unary factors at 0 and 1 cancel: decoding this ratio gives the cross ratio
of the four *actual* abscissas. Distinct abscissas suffice, even before using collinearity. -/
theorem quartet_shape (w : dimFiber C M d) {z : Γ} (hz : w.val.val ∈ C.marked z)
    (sep : Function.Injective (fun i => C.point (z,i) w.val.val 0)) :
    let g := fun b => Moves.kGain M C ⟨z,0,1,b⟩ w.val
    let x := fun i => C.point (z,i) w.val.val 0
    coeff C M w.val (g 2 / g 3) = ((x 0 - x 2) * (x 1 - x 3)) / ((x 1 - x 2) * (x 0 - x 3)) ∧
      g 2 ≠ 0 ∧ g 3 ≠ 0 ∧ g 2 ≠ g 3 ∧ g 2 / g 3 ≠ 0 ∧ g 2 / g 3 ≠ 1 := by
  let x := fun i => C.point (z,i) w.val.val 0
  let a := fun b : Fin 4 => (⟨z,0,1,b⟩ : Arrow Γ)
  let g := fun b => Moves.kGain M C (a b) w.val
  have apart {i j : Fin 4} (hij : i ≠ j) : x i - x j ≠ 0 := sub_ne_zero.mpr (sep.ne hij)
  have good {b} (h0 : (0 : Fin 4) ≠ b) (h1 : (1 : Fin 4) ≠ b) : C.good (a b) w.val.val :=
    ⟨hz,(by decide : (0 : Fin 4) ≠ 1),sep.ne h0,sep.ne h1⟩
  have h₂ := good (b := 2) (by decide) (by decide)
  have h₃ := good (b := 3) (by decide) (by decide)
  have n₂ : g 2 ≠ 0 := kGain_ne_zero h₂
  have n₃ : g 3 ≠ 0 := kGain_ne_zero h₃
  have d₁₂ := apart (i := 1) (j := 2) (by decide)
  have d₁₃ := apart (i := 1) (j := 3) (by decide)
  have d₀₃ := apart (i := 0) (j := 3) (by decide)
  have value : coeff C M w.val (g 2 / g 3) = ((x 0-x 2)*(x 1-x 3)) / ((x 1-x 2)*(x 0-x 3)) := by
    rw [map_div₀,coeff_kGain h₂,coeff_kGain h₃]
    change (C.gauge (z,0) w.val.val * ((x 0-x 2)/(x 1-x 2)) / C.gauge (z,1) w.val.val) /
      (C.gauge (z,0) w.val.val * ((x 0-x 3)/(x 1-x 3)) / C.gauge (z,1) w.val.val) = _
    field_simp [C.gauge_ne,d₁₂,d₁₃,d₀₃]
  have n₁ : g 2 / g 3 ≠ 1 := by
    intro he
    rw [he,map_one,eq_comm,div_eq_one_iff_eq (mul_ne_zero d₁₂ d₀₃)] at value
    exact mul_ne_zero (apart (i := 0) (j := 1) (by decide)) (apart (i := 2) (j := 3) (by decide))
      (by linear_combination value)
  exact ⟨value,n₂,n₃,fun h => n₁ ((div_eq_one_iff_eq n₃).mpr h),div_ne_zero n₂ n₃,n₁⟩

namespace Atlas
variable (H : Atlas C M d)

/-- A pair-span membership in the arithmetic chart always decodes to a genuine
affine-line membership in the primary field. No slope, nonverticality, distinctness,
or collinearity assumption about the three rows is required. -/
theorem primary_mem_line (w : dimFiber C M d) (a b c : TrueSlot C w.val.val)
    (hc : H.q c.raw w ∈ span M.1 {H.q a.raw w,H.q b.raw w}) :
    primaryXY C w.val.val c ∈ line[F (A := A) w.val.val, primaryXY C w.val.val a, primaryXY C w.val.val b] := by
  obtain ⟨r,s,e⟩ := mem_span_pair.mp hc
  have h := congrArg (H.evalLinear w) e
  have hot (u : TrueSlot C w.val.val) : w.val.val ∈ C.marked u.raw.1 := u.1.2
  simp only [map_add,map_smulₛₗ,evalLinear_q,live,if_pos (hot _),Coordinates.ray,smul_smul] at h
  let R := coeff C M w.val r * C.gauge a.raw w.val.val
  let S := coeff C M w.val s * C.gauge b.raw w.val.val
  let G := C.gauge c.raw w.val.val
  have nz : G ≠ 0 := C.gauge_ne _ _
  have h₁ := congrFun h 2
  change R * 1 + S * 1 = G * 1 at h₁
  simp only [mul_one] at h₁
  let P := fun (u : TrueSlot C w.val.val) => C.point u.raw w.val.val
  have coord (i : Fin 2) : R * P a i + S * P b i = G * P c i := by
    fin_cases i; exacts [congrFun h 0, congrFun h 1]
  have aff (i : Fin 2) : (1 - S/G) * P a i + S/G * P b i = P c i := by
    field_simp [nz]; linear_combination coord i - P a i * h₁
  exact mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨S/G, by
    rw [AffineMap.lineMap_apply_module]; exact Prod.ext (aff 0) (aff 1)⟩

/-- `CapOn` for an arbitrary finite catalog of abstract IDs. Only the catalog itself
has to be covered by actual slots. Its IDs count distinct *primaries*, not occurrences.
The two generators need not even be distinct. -/
theorem catalog_cap (w : dimFiber C M d) (no5 : PrimaryNoFive C w.val.val)
    {L : Type*} (T : Finset L) (Q : L → Fin d → M.1) (rep : ↥T → TrueSlot C w.val.val)
    (read : ∀ l : T, Q l.val = H.q (rep l).raw w)
    (distinct : Function.Injective (primaryXY C w.val.val ∘ rep)) (a b : T) :
    (T.filter fun l => Q l ∈ span M.1 {Q a.val,Q b.val}).card ≤ 4 := by
  classical
  by_contra! hn
  obtain ⟨U,hU,hcard⟩ := Finset.exists_subset_card_eq (show 5 ≤ _ from hn)
  let inc (u : U) : T := ⟨u.val,(Finset.mem_filter.mp (hU u.2)).1⟩
  let p := primaryXY C w.val.val ∘ rep ∘ inc
  have hi : Function.Injective p := distinct.comp (fun _ _ h => Subtype.ext (congrArg (fun x : T => x.val) h))
  apply no5 (range p) (Set.range_comp_subset_range _ _) (Set.finite_range p)
    (by rw [Set.ncard_range_of_injective hi,Nat.card_eq_fintype_card,Fintype.card_coe]; exact hcard)
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨primaryXY C w.val.val (rep a),primaryXY C w.val.val (rep b) - primaryXY C w.val.val (rep a),?_⟩
  rintro _ ⟨u,rfl⟩
  have mem : Q (inc u).val ∈ span M.1 {Q a.val,Q b.val} := (Finset.mem_filter.mp (hU u.2)).2
  rw [read,read,read] at mem
  obtain ⟨r,hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (H.primary_mem_line w _ _ _ mem)
  exact ⟨r,by simpa only [AffineMap.lineMap_apply_module',vadd_eq_add,p,Function.comp_apply] using hr.symm⟩

/-- Descend the actual atlas to arbitrary true row IDs. `name` may identify many slot
occurrences. `Q` is an injection with literal slot readout, nonzero columns, and the
projective separation required by `Web.apart`. For this *same* `Q` every finite
catalog satisfies the pair cap as soon as the global primary no-five law holds. -/
theorem rows (w : dimFiber C M d) {L : Type*} (name : TrueSlot C w.val.val → L)
    (covers : Function.Surjective name)
    (same : ∀ a b, name a = name b ↔ primaryXY C w.val.val a = primaryXY C w.val.val b) :
    ∃ Q : L ↪ (Fin d → M.1), (∀ u, Q (name u) = H.q u.raw w) ∧ (∀ a, Q a ≠ 0) ∧
      (∀ a b (s : M.1), Q a = s • Q b → a = b) ∧
      (PrimaryNoFive C w.val.val → ∀ T : Finset L, ∀ a ∈ T, ∀ b ∈ T,
        (T.filter fun l => Q l ∈ span M.1 {Q a,Q b}).card ≤ 4) := by
  choose rep hr using covers
  let Q := fun l => H.q (rep l).raw w
  have hi : Function.Injective (primaryXY C w.val.val ∘ rep) := fun a b h =>
    (hr a).symm.trans (((same _ _).mpr h).trans (hr b))
  have apart (a b : L) (s : M.1) (h : Q a = s • Q b) : a = b :=
    hi (primaryXY_eq_iff.mpr ((H.active_smul_iff w (rep a).1.2 (rep b).1.2 s).mp h).1)
  have inj : Function.Injective Q := fun a b h => apart a b 1 (by simpa only [one_smul] using h)
  refine ⟨⟨Q,inj⟩,?_,fun a => H.active_ne_zero w (rep a).1.2,apart,?_⟩
  · intro u; exact (H.active_eq_iff w (rep (name u)).1.2 u.1.2).mpr
      (primaryXY_eq_iff.mp ((same _ _).mp (hr _)))
  · intro h5 T a ha b hb
    exact H.catalog_cap w h5 T Q (fun l => rep l.val) (fun _ => rfl) (hi.comp Subtype.val_injective) ⟨a,ha⟩ ⟨b,hb⟩

end Atlas

end
end Erdos101.ActiveChart8
