import Submission.Propagation

/-!
# Common coordinates and local absolute values

Membership in a fixed number-field chart is a binary test to which agreement applies:
an intersection large enough to contain a frame forces agreement of the charts. With
a common chart chosen, study the coordinate maximum norm at each place. Images of
spanning families control operator norms, so the wires where a norm is anomalously
small lie in a hyperplane.
-/

/- Template norms and uniformly bounded coefficient lists. -/
namespace Four
noncomputable section
open Finset

variable {K : FieldR} {J : Type}
abbrev Abs (K : FieldR) := AbsoluteValue K ℝ

/-- A nondegenerate relation on three vectors. -/
def Rel (u v w : KV K J) (a b : K) :=
  a ≠ 0 ∧ b ≠ 0 ∧ u = a • v + b • w ∧
    ∀ c d : K, u = c • v + d • w → a = c ∧ b = d

/-- Coefficients over K for a finite system spanning over the reals. -/
def ExpandLemma := ∀ {K : FieldR} {J : Type} (Y : Finset (KV K J)),
  Submodule.span ℝ (castVec '' (Y : Set (KV K J))) = ⊤ →
  ∀ z : KV K J, ∃ a : KV K J → K, (∑ v ∈ Y, a v • v) = z

open scoped Classical in
def Covers (A : Finset ℝ) (K : FieldR) (J : Type) (D : Finset K) :=
  (∀ w : KV K J, Based A w → ∀ j, w j ∈ D) ∧
  (∀ Y : Finset (KV K J), (∀ w ∈ Y, Based A w) →
     Submodule.span ℝ (castVec '' (Y : Set (KV K J))) = ⊤ →
     ∀ j : J, ∃ a : KV K J → K, (∀ v ∈ Y, a v ∈ D) ∧
        (∑ v ∈ Y, a v • v) = Pi.single j 1) ∧
  (∀ x y z : KV K J, Based A x → Based A y → Based A z → ∀ a b : K,
      Rel x y z a b → a ∈ D ∧ b ∈ D ∧ a⁻¹ ∈ D ∧ b⁻¹ ∈ D)

def CoverLemma := ∀ (A : Finset ℝ) (K : FieldR) (J : Type) [Fintype J],
    ∃ D : Finset K, Covers A K J D

/-- A finite symmetric catalogue of template vectors. -/
def BasedFinite := ∀ (A : Finset ℝ) (K : FieldR) (J : Type) [Fintype J],
  {w : KV K J | Based A w}.Finite

section Mass
variable [Fintype J] [Nonempty J]

def mass (v : Abs K) (x : KV K J) : ℝ := univ.sup' univ_nonempty (fun j => v (x j))

open scoped Classical in
def peak (v : Abs K) (G : Op K J) : ℝ :=
  univ.sup' univ_nonempty (fun j => mass v (G (Pi.single j 1)))

/-- `capacity` controls the loss in changing coordinates. At all but finitely
many places we can use the sharp value one. -/
structure Capacity (A : Finset ℝ) (v : Abs K) (J : Type) [Fintype J] [Nonempty J] (C : ℝ) : Prop where
  one : 1 ≤ C
  upper : ∀ (G : Op K J) (w : KV K J), Based A w → mass v (G w) ≤ C * peak v G
  lower : ∀ (G : Op K J) (Y : Finset (KV K J)), (∀ w ∈ Y, Based A w) →
    (∀ w ∈ Y, C * mass v (G w) < peak v G) →
     Submodule.span ℝ (castVec '' (Y : Set (KV K J))) ≠ ⊤
  coeff : ∀ x y z : KV K J, Based A x → Based A y → Based A z → ∀ a b : K,
      Rel x y z a b → v a ≤ C ∧ 1 ≤ C * v a ∧ v b ≤ C ∧ 1 ≤ C * v b

structure ExactPlace (A : Finset ℝ) (v : Abs K) (J : Type) [Fintype J] [Nonempty J] : Prop where
  strictBound : ∀ (G : Op K J) (w : KV K J), mass v (G w) ≤ peak v G * mass v w
  units : ∀ w : KV K J, Based A w → w ≠ 0 → mass v w = 1
  sharp : Capacity A v J 1

end Mass

def ExactLemma := ∀ {K : FieldR} [NumberField K] (A : Finset ℝ) (J : Type) [Fintype J] [Nonempty J],
    ∃ S : Finset (Place K), ∀ v ∉ S, ExactPlace A (modulus v) J

def BoundLemma := ∀ {K : FieldR} [NumberField K] (A : Finset ℝ) (J : Type) [Fintype J] [Nonempty J]
    (S : Finset (Place K)), ∃ C : ℝ, 1 ≤ C ∧ ∀ v ∈ S, Capacity A (modulus v) J C

/-- Sparse incidence of a linear hyperplane on a template. -/
def DefectLemma := ∀ {d : ℕ} {K : FieldR} {A : Finset ℝ} {W : Finset Wire} {r C : ℝ}
    {T : Coord (Ext d)} {w : Wire → KV K (Ext d)} {v : Abs K},
  Capacity A v (Ext d) C → Sparse (pointLift d) W r → Coded (pointLift d) W T w →
  (∀ l ∈ W, Based A (w l)) → ∀ G : Op K (Ext d),
    ((W.filter fun l => C * mass v (G (w l)) < peak v G).card:ℝ) ≤ r
end
end Four

/- Three-point relations in a chart and bounds on their transport factors. -/
namespace Four
noncomputable section
open Finset
variable {K : FieldR} {J : Type} [Fintype J] [Nonempty J]

def Compared (D x y : ℝ) := x ≤ D * y ∧ y ≤ D * x

def Balanced (v : Abs K) (D : ℝ) (x y z : KV K J) (a b : K) :=
  Compared D (mass v x) (v a * mass v y) ∧ Compared D (mass v x) (v b * mass v z)

def Controlled (v : Abs K) (D : ℝ) (w : Wire → KV K J) (L : Finset Wire) :=
  ∀ i ∈ L, ∀ j ∈ L, ∀ k ∈ L, ∀ a b, Rel (w i) (w j) (w k) a b →
    Balanced v D (w i) (w j) (w k) a b

def ControlLemma := ∀ {K : FieldR} {J : Type} [Fintype J] [Nonempty J] {A : Finset ℝ}
    {C : ℝ} {v : Abs K}, Capacity A v J C →
  ∀ {V w : Wire → KV K J} {L : Finset Wire} {G : Iso K J}, (∀ l ∈ L, Based A (V l)) →
   (∀ l ∈ L, ∃ r : K, r ≠ 0 ∧ G (V l) = r • w l) →
   (∀ l ∈ L, peak v G.toLinearMap ≤ C * mass v (G (V l))) →
   Controlled v (C^3) w L

namespace Scene

def RelLemma := ∀ {g : ℝ} {d : ℕ} {x : Scene g} {i : Z} {K : FieldR}
    {T : Coord (Ext d)} {w : Wire → KV K (Ext d)}, 0 < g → Fits d x → x.live i →
    (∀ k, Shows T (pointLift d (x.line i k)) (w (x.line i k))) →
    ∃ a b, Rel (w (x.line i 0)) (w (x.line i 1)) (w (x.line i 2)) a b

end Scene
end
end Four

/- Unique three-point relations on a live pencil, in a subfield chart. -/
namespace Four.Scene
noncomputable section

variable {J : Type} {K : FieldR}

private def RealLink (u v w : Vec J) : Prop :=
  ∃ a b : ℝ, a ≠ 0 ∧ b ≠ 0 ∧ ∀ c e : ℝ, u = c • v + e • w ↔ a = c ∧ b = e

/-- The unit and velocity coordinates force the coefficients. Affineness in the
velocity then gives the same relation in every coordinate. -/
private lemma pointLink {g : ℝ} {d : ℕ} {x : Scene g} {i : Z}
    (hg : 0 < g) (hf : Fits d x) (hi : x.live i) :
    RealLink (pointLift d (x.line i 0)) (pointLift d (x.line i 1)) (pointLift d (x.line i 2)) := by
  let v := x.vel i
  have hv : StrictMono v := fun j k hjk =>
    (lt_add_of_pos_right _ hg).trans_le (x.gap (x.line_mem hi j) (x.line_mem hi k) hjk)
  have dv {j k : Slot} (hjk : j ≠ k) : v j - v k ≠ 0 :=
    sub_ne_zero.mpr (hv.injective.ne hjk)
  have hd : v 2 - v 1 ≠ 0 := dv (by decide)
  refine ⟨(v 2 - v 0) / (v 2 - v 1), (v 0 - v 1) / (v 2 - v 1),
    div_ne_zero (dv (by decide)) hd, div_ne_zero (dv (by decide)) hd, ?_⟩
  intro c e
  constructor
  · intro h
    have h₁ : (1 : ℝ) = c * 1 + e * 1 := congrFun h (some none)
    have h₂ : v 0 = c * v 1 + e * v 2 := congrFun h (some (some none))
    rw [div_eq_iff hd, div_eq_iff hd]
    constructor
    · linear_combination v 2 * h₁ - h₂
    · linear_combination h₂ - v 1 * h₁
  · rintro ⟨rfl, rfl⟩
    funext j
    obtain ⟨r, s, hu⟩ : Flat v (fun k => pointLift d (x.line i k) j) := hf.point hi j
    dsimp only at hu
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hu]
    field_simp
    ring

/-- Pull a proposed relation back through the chart, accounting for the
individual scales of all three representatives. -/
private lemma showsLink {T : Coord J} {u v w : Vec J} {x y z : KV K J}
    (h : RealLink u v w) (hx : Shows T u x) (hy : Shows T v y) (hz : Shows T w z) :
    RealLink (castVec x) (castVec y) (castVec z) := by
  obtain ⟨a, b, ha, hb, hu⟩ := h
  obtain ⟨s, hs, hx⟩ := hx
  obtain ⟨t, ht, hy⟩ := hy
  obtain ⟨r, hr, hz⟩ := hz
  refine ⟨a * s / t, b * s / r, div_ne_zero (mul_ne_zero ha hs) ht,
    div_ne_zero (mul_ne_zero hb hs) hr, fun c e => ?_⟩
  rw [hx, hy, hz, ← mul_smul, ← mul_smul, ← eq_inv_smul_iff₀ hs, smul_add,
    ← mul_smul, ← mul_smul, ← div_eq_inv_mul, ← div_eq_inv_mul,
    ← map_smul, ← map_smul, ← map_add, T.injective.eq_iff, hu,
    eq_div_iff hs, eq_div_iff hs, div_eq_iff ht, div_eq_iff hr]

/-- Project a real relation coordinatewise to `K`. Real uniqueness identifies
its projected coefficients after casting back, so neither can vanish. -/
private lemma descendLink {x y z : KV K J}
    (h : RealLink (castVec x) (castVec y) (castVec z)) : ∃ a b, Rel x y z a b := by
  obtain ⟨a, b, ha, hb, hu⟩ := h
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero : (1 : ℝ) ≠ 0)
  have hmul (r : ℝ) (u : K) : f (r * (u : ℝ)) = f r * u := by
    rw [mul_comm r, mul_comm (f r)]
    exact f.map_smul u r
  have hfix (u : K) : f (u : ℝ) = u := by
    simpa only [one_mul, hf] using hmul 1 u
  have hproj : x = f a • y + f b • z := by
    funext j
    have hj := congrArg f (congrFun ((hu a b).mpr ⟨rfl, rfl⟩) j)
    change f (x j : ℝ) = f (a * (y j : ℝ) + b * (z j : ℝ)) at hj
    rw [hfix, map_add, hmul, hmul] at hj
    exact hj
  have hcast (c e : K) (heq : x = c • y + e • z) : a = (c : ℝ) ∧ b = (e : ℝ) := by
    apply (hu _ _).mp
    rw [heq, castVec_add, castVec_smul, castVec_smul]
  obtain ⟨hfa, hfb⟩ := hcast _ _ hproj
  refine ⟨f a, f b, ?_, ?_, hproj, fun c e heq => ?_⟩
  · intro hzero
    rw [hzero] at hfa
    exact ha hfa
  · intro hzero
    rw [hzero] at hfb
    exact hb hfb
  · obtain ⟨hc, he⟩ := hcast c e heq
    exact ⟨Subtype.ext (hfa.symm.trans hc), Subtype.ext (hfb.symm.trans he)⟩

theorem relLemma : RelLemma := by
  intro g d x i K T w hg hf hi hw
  exact descendLink (showsLink (pointLink hg hf hi) (hw 0) (hw 1) (hw 2))

end
end Four.Scene

/- Descent of spanning systems and finite coefficient sets for template vectors. -/
namespace Four
noncomputable section
open Finset

/-- A linear projection fixing the subfield descends the real expansion coordinatewise. -/
theorem expandLemma : ExpandLemma := by
  intro K J Y hY z
  have hz : castVec z ∈ Submodule.span ℝ (castVec '' (Y : Set (KV K J))) := by
    rw [hY]
    exact Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' ℝ).mp hz
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero : (1 : ℝ) ≠ 0)
  have hmul (r : ℝ) (x : K) : f (r * (x : ℝ)) = f r * x := by
    rw [mul_comm r, mul_comm (f r)]
    exact f.map_smul x r
  have hfix (x : K) : f (x : ℝ) = x := by simpa [hf] using hmul 1 x
  refine ⟨fun v => f (c v), ?_⟩
  funext j
  have he := congrArg f (congrFun hc j)
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, castVec, map_sum, hmul, hfix] using he

/-- Each coordinate lies in the finite preimage of the alphabet under the inclusion. -/
theorem basedFinite : BasedFinite := by
  intro A K J _
  have h : {x : K | (x : ℝ) ∈ A}.Finite :=
    A.finite_toSet.preimage (f := fun x : K => (x : ℝ)) Set.injOn_subtype_val
  exact Set.Finite.pi' (t := fun _ : J => {x : K | (x : ℝ) ∈ A}) (fun _ => h)

/-- The uniqueness clause in `Rel` makes four entries suffice for each triple. -/
private lemma relCoeffs {K : FieldR} {J : Type} (x y z : KV K J) :
    ∃ D : Finset K, ∀ a b, Rel x y z a b → a ∈ D ∧ b ∈ D ∧ a⁻¹ ∈ D ∧ b⁻¹ ∈ D := by
  by_cases h : ∃ a b, Rel x y z a b
  · obtain ⟨a, b, hab⟩ := h
    refine ⟨{a, b, a⁻¹, b⁻¹}, ?_⟩
    intro c d hcd
    obtain ⟨rfl, rfl⟩ := hab.2.2.2 c d hcd.2.2.1
    simp
  · exact ⟨∅, fun a b hab => (h ⟨a, b, hab⟩).elim⟩

theorem coverLemma : CoverLemma := by
  classical
  intro A K J _
  let B := (basedFinite A K J).toFinset
  have hB {w : KV K J} (hw : Based A w) : w ∈ B := (Set.Finite.mem_toFinset _).mpr hw
  have hexp (Y : Finset (KV K J)) (j : J)
      (hs : Submodule.span ℝ (castVec '' (Y : Set (KV K J))) = ⊤) :
      ∃ a : KV K J → K, (∑ v ∈ Y, a v • v) = Pi.single j 1 :=
    expandLemma Y hs _
  choose! e he using hexp
  choose r hr using relCoeffs (K := K) (J := J)
  -- Include coordinates, one expansion per spanning subset and index, and all relations.
  let D₁ := B.biUnion fun w => univ.image w
  let D₂ := B.powerset.biUnion fun Y => univ.biUnion fun j => Y.image (e Y j)
  let D₃ := B.biUnion fun x => B.biUnion fun y => B.biUnion fun z => r x y z
  refine ⟨D₁ ∪ D₂ ∪ D₃, ?_, ?_, ?_⟩
  · intro w hw j
    exact mem_union_left _ <| mem_union_left _ <| mem_biUnion.mpr
      ⟨w, hB hw, mem_image_of_mem w (mem_univ j)⟩
  · intro Y hY hs j
    have hy : Y ∈ B.powerset := mem_powerset.mpr fun w hw => hB (hY w hw)
    refine ⟨e Y j, ?_, he Y j hs⟩
    intro v hv
    exact mem_union_left _ <| mem_union_right _ <| mem_biUnion.mpr
      ⟨Y, hy, mem_biUnion.mpr ⟨j, mem_univ j, mem_image_of_mem (e Y j) hv⟩⟩
  · intro x y z hx hy hz a b hab
    have sub : r x y z ⊆ D₁ ∪ D₂ ∪ D₃ := by
      intro t ht
      exact mem_union_right _ <| mem_biUnion.mpr
        ⟨x, hB hx, mem_biUnion.mpr ⟨y, hB hy, mem_biUnion.mpr ⟨z, hB hz, ht⟩⟩⟩
    obtain ⟨ha, hb, ha', hb'⟩ := hr x y z a b hab
    exact ⟨sub ha, sub hb, sub ha', sub hb'⟩

end
end Four

/- Coordinate maxima and the nonarchimedean operator bound. -/
namespace Four
noncomputable section
open Finset

variable {K : FieldR} {J : Type} [Fintype J] [Nonempty J]

lemma mass_le {v : Abs K} {x : KV K J} {C : ℝ} :
    mass v x ≤ C ↔ ∀ j, v (x j) ≤ C := by
  simp [mass]

private lemma apply_le_mass (v : Abs K) (x : KV K J) (j : J) : v (x j) ≤ mass v x :=
  mass_le.mp le_rfl j

lemma mass_nn (v : Abs K) (x : KV K J) : 0 ≤ mass v x :=
  (v.nonneg _).trans (apply_le_mass v x (Classical.choice ‹Nonempty J›))

lemma mass_pos (v : Abs K) {x : KV K J} (hx : x ≠ 0) : 0 < mass v x := by
  obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := Function.ne_iff.mp hx
  exact (v.pos hj).trans_le (apply_le_mass v x j)

@[simp] lemma mass_zero (v : Abs K) : mass v (0 : KV K J) = 0 := by
  simp [mass]

lemma mass_smul (v : Abs K) (a : K) (x : KV K J) : mass v (a • x) = v a * mass v x := by
  simp only [mass, Pi.smul_apply, smul_eq_mul, map_mul]
  exact (apply_sup'_eq_sup'_comp univ_nonempty (f := fun j => v (x j)) (v a * ·)
    (fun b c => mul_max_of_nonneg b c (v.nonneg a))).symm

lemma mass_sum {ι : Type} (v : Abs K) (L : Finset ι) (x : ι → KV K J) :
    mass v (∑ i ∈ L, x i) ≤ ∑ i ∈ L, mass v (x i) := by
  refine mass_le.mpr fun j => ?_
  rw [Finset.sum_apply]
  exact (v.sum_le L (fun i => x i j)).trans (sum_le_sum fun i _ => apply_le_mass v (x i) j)

lemma mass_ultra {ι : Type} {v : Abs K} (hv : IsNonarchimedean v) (L : Finset ι)
    (x : ι → KV K J) {C : ℝ} (hC : 0 ≤ C) (h : ∀ i ∈ L, mass v (x i) ≤ C) :
    mass v (∑ i ∈ L, x i) ≤ C := by
  rcases L.eq_empty_or_nonempty with rfl | hL
  · simpa using hC
  refine mass_le.mpr fun j => ?_
  rw [Finset.sum_apply]
  exact (hv.apply_sum_le_sup hL (l := fun i => x i j)).trans
    (sup'_le _ _ fun i hi => mass_le.mp (h i hi) j)

open scoped Classical in
lemma peak_le {v : Abs K} {G : Op K J} {C : ℝ} :
    peak v G ≤ C ↔ ∀ j, mass v (G (Pi.single j 1)) ≤ C := by
  simp [peak]

lemma peak_nn (v : Abs K) (G : Op K J) : 0 ≤ peak v G := by
  obtain ⟨j⟩ := ‹Nonempty J›
  exact (mass_nn v _).trans (peak_le.mp le_rfl j)

lemma peak_id (v : Abs K) : peak v (LinearMap.id : Op K J) = 1 := by
  classical
  unfold peak
  refine sup'_eq_of_forall _ _ fun j _ => ?_
  change mass v (Pi.single j 1 : KV K J) = 1
  apply le_antisymm
  · refine mass_le.mpr fun i => ?_
    by_cases hi : i = j <;> simp [hi]
  · simpa using apply_le_mass v (Pi.single j 1 : KV K J) j

lemma mass_bound {v : Abs K} (hv : IsNonarchimedean v) (G : Op K J) (w : KV K J) :
    mass v (G w) ≤ peak v G * mass v w := by
  classical
  conv_lhs => rw [pi_eq_sum_univ' w, map_sum]
  refine mass_ultra hv univ _ (mul_nonneg (peak_nn v G) (mass_nn v w)) ?_
  intro j _
  rw [map_smul, mass_smul, mul_comm]
  exact mul_le_mul (peak_le.mp le_rfl j) (apply_le_mass v w j) (v.nonneg _) (peak_nn v G)

end
end Four

/- Sparse incidence bounds for vectors contracted in a chart. -/
namespace Four
noncomputable section
open Finset

lemma pointLift_ne (d : ℕ) (l : Wire) : pointLift d l ≠ 0 := by
  intro h
  exact (one_ne_zero : (1 : ℝ) ≠ 0) (congrFun h (some none))

lemma Shows.ne_zero {K : FieldR} {J : Type} {u : Vec J} {T : Coord J} {v : KV K J}
    (h : Shows T u v) (hu : u ≠ 0) : v ≠ 0 := by
  obtain ⟨c, hc, he⟩ := h
  rintro rfl
  exact smul_ne_zero hc (T.map_ne_zero_iff.mpr hu) he.symm

lemma Sparse.sub {ι J : Type} [Fintype J] {u : ι → Vec J} {L M : Finset ι} {r : ℝ}
    (h : Sparse u L r) (hs : M ⊆ L) : Sparse u M r := by
  intro a ha
  exact le_trans (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hs))) (h a ha)

/-- All the contracted chart vectors lie in one proper hyperplane. Pulling it
back through the chart lets sparsity bound the number of original wires. -/
theorem defectLemma : DefectLemma := by
  intro d K A W r C T w v hcap hsparse hcode hbased G
  let B := W.filter fun l => C * mass v (G (w l)) < peak v G
  have hspan := hcap.lower G (B.image w) (by
    intro y hy
    obtain ⟨l, hl, rfl⟩ := mem_image.mp hy
    exact hbased l (mem_filter.mp hl).1) (by
    intro y hy
    obtain ⟨l, hl, rfl⟩ := mem_image.mp hy
    exact (mem_filter.mp hl).2)
  obtain ⟨a, ha, han⟩ := exists_annihilator _ hspan
  let E := dotProductEquiv ℝ (Ext d)
  obtain ⟨b, hb⟩ := E.surjective (T.dualMap (E a))
  have hb₀ : b ≠ 0 := by
    apply E.map_ne_zero_iff.mp
    rw [hb]
    exact T.dualMap.map_ne_zero_iff.mpr (E.map_ne_zero_iff.mpr ha)
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (hsparse b hb₀)
  intro l hl
  have hlW := (mem_filter.mp hl).1
  refine mem_filter.mpr ⟨hlW, ?_⟩
  obtain ⟨c, hc, he⟩ := hcode l hlW
  have hz := han (castVec (w l)) ⟨w l, mem_image_of_mem w hl, rfl⟩
  rw [he, dotProduct_smul] at hz
  change E b (pointLift d l) = 0
  rw [hb, LinearEquiv.dualMap_apply]
  exact (smul_eq_zero.mp hz).resolve_left hc

end
end Four

/- Selection of coded windows with agreement on the regular centers. -/
namespace Four.Scene
noncomputable section
open Filter Finset

/-- Choose a common scale and alphabet for the good windows. The regular
centers also have modest exceptional debit and shape at every larger scale. -/
theorem boardLemma (hcode : CodeLemma) : BoardLemma := by
  intro g d μ h
  obtain ⟨c, C, hc, hC, hgood⟩ := goodWindows h
  obtain ⟨η, hη, hηc, hreach⟩ := reach h.pos c C hc hC
  -- Match the agreement threshold to the one in the crossing bound.
  let ε := η / ((dim d : ℝ) + 2)
  have hε : 0 < ε := by unfold ε; positivity
  have hscale : ((dim d : ℝ) + 2) * ε = η := mul_div_cancel₀ _ (by positivity)
  have hdim : dim d * ε < c := by
    rw [add_mul] at hscale
    linarith only [hscale, hε, hηc, hc]
  -- Allow each of the three exceptional sets one sixth of the density.
  have hd : 0 < density μ / 6 := div_pos h.density (by norm_num)
  obtain ⟨δ, hδ, hmod⟩ := modestLemma h η (density μ / 6) hη hd
  have hw := hgood ε hε hdim (min δ (density μ / 6)) (lt_min hδ hd)
  obtain ⟨m, hm, hmodm, hshape, A, K, hK, hAK, hready⟩ :=
    ((eventually_gt_atTop 0).and (hmod.and hw)).exists
  let G := GoodSet g d c C ε m A
  let H := G ∩ ({x | Modest m G η x} ∩
    {x | x.Fine ∧ ∀ n ≥ m, Shape (x.viewAt n) c C n})
  have hmodest := hmodm G (hready.weaken (min_le_left _ _))
  have hH : High μ (density μ / 2) H := by
    apply (hready.inter (hmodest.inter hshape)).weaken
    linarith only [min_le_right δ (density μ / 6)]
  refine ⟨K, A, ε * m, m, G, H, hK, hm, hH, ?_⟩
  intro x hx
  have ready (i : Z) (hi : i ∈ x.centers G) : Ready d c C ε m A (x.sight i m) :=
    sight_ready hi
  refine ⟨by positivity, fun _ hi => hi.1, fun i hi => (ready i hi).2.1, ?_,
    fun i hi => hcode hAK (ready i hi).2.2, ?_⟩
  · intro i hi
    rw [← mul_assoc]
    exact (mul_lt_mul_of_pos_right hdim (Nat.cast_pos.mpr hm)).trans_le
      (((ready i hi).1.1 0).trans (Nat.cast_le.mpr (card_filter_le _ _)))
  · rw [← mul_assoc, hscale]
    apply agreeLemma hx hc hηc hm
    · intro i hi n hn
      exact (sight_shape (hi.2.2.2 n hn)).1
    · intro f hf i hi
      exact hreach m hm x hx G f (fun j hj => ⟨(ready j hj).1.2, hf j hj⟩) i hi.2.1

end
end Four.Scene

/- Coding real templates and grounding regular windows in a single chart. -/
namespace Four
noncomputable section
open Finset

/-- Lift the coordinates of a written template to the field containing its alphabet. -/
theorem codeLemma : CodeLemma := by
  classical
  intro d K A L hA h
  obtain ⟨T, hT⟩ := h
  choose c hc ha using hT
  let v (l : ↥L) : KV K (Ext d) := fun j => ⟨c l * T (pts d L l) j, hA (ha l j)⟩
  let w (l : Wire) : KV K (Ext d) := if hl : l ∈ L then v ⟨l, hl⟩ else 0
  have hw (l : Wire) (hl : l ∈ L) : w l = v ⟨l, hl⟩ := dif_pos hl
  refine ⟨T, w, ?_, ?_⟩
  · intro l hl
    rw [hw l hl]
    exact ⟨c ⟨l, hl⟩, hc _, rfl⟩
  · intro l hl
    rw [hw l hl]
    exact fun j => ha ⟨l, hl⟩ j

lemma Coded.written {d : ℕ} {K : FieldR} {L : Finset Wire} {T : Coord (Ext d)}
    {w : Wire → KV K (Ext d)} (h : Coded (pointLift d) L T w) :
    Written (pts d L) (↑K : Set ℝ) := by
  refine ⟨T, fun l => ?_⟩
  obtain ⟨c, hc, hw⟩ := h l l.property
  refine ⟨c, hc, fun j => ?_⟩
  change (c • T (pointLift d l)) j ∈ (↑K : Set ℝ)
  rw [← hw]
  exact (w l j).property

open scoped Classical in
/-- If the common subfamily is too large to lie on a union of coordinate
hyperplanes, the local chart descends to the chosen one on the entire window. -/
private lemma chart_dichotomy {ι J : Type} [Fintype J] {K : FieldR} {A : Finset ℝ}
    {u : ι → Vec J} {L : Finset ι} {ρ : ℝ} {T : Coord J} {w : ι → KV K J}
    (hs : Sparse u L ρ) (hc : Code K u L A)
    (hw : ∀ l, InChart K T (u l) → Shows T (u l) (w l)) :
    Coded u L T w ∨ ((L.filter fun l => InChart K T (u l)).card : ℝ) ≤ Fintype.card J * ρ := by
  let E := L.filter fun l => InChart K T (u l)
  by_cases h : (E.card : ℝ) ≤ Fintype.card J * ρ
  · exact Or.inr h
  obtain ⟨S, v, hv, _⟩ := hc
  have hsub : E ⊆ L := filter_subset _ _
  have hS : Coded u E S v := fun l hl => hv l (hsub hl)
  have hT : Coded u E T w := fun l hl => hw l (mem_filter.mp hl).2
  have hb := broadLemma hs hsub (lt_of_not_ge h)
  have transfer := (descentLemma hb hS hT).1
  exact Or.inl fun l hl => hw l (transfer _ ⟨v l, hv l hl⟩)

/-- Anchor the chart at one regular site. Agreement propagates chart membership
from this site to every regular window. -/
theorem groundLemma : GroundLemma := by
  classical
  intro d K A ρ W G H B hH
  obtain ⟨i₀, hi₀⟩ := hH
  obtain ⟨T, v, hv, hbase⟩ := B.code i₀ (B.sub hi₀)
  let f : Paint := fun l => InChart K T (pointLift d l)
  -- Retain the template on the anchor window; use zero outside the chart.
  have extend (l : Wire) : ∃ x : KV K (Ext d), (l ∈ W i₀ → x = v l) ∧
      (f l → Shows T (pointLift d l) x) ∧ (x ≠ 0 → f l) := by
    by_cases hl : l ∈ W i₀
    · exact ⟨v l, fun _ => rfl, fun _ => hv l hl, fun _ => ⟨v l, hv l hl⟩⟩
    by_cases hf : f l
    · obtain ⟨x, hx⟩ := hf
      exact ⟨x, fun h => (hl h).elim, fun _ => hx, fun _ => ⟨x, hx⟩⟩
    · exact ⟨0, fun h => (hl h).elim, fun h => (hf h).elim, fun h => (h rfl).elim⟩
  choose w hw hshow hvalid using extend
  have dichotomy (i : Z) (hi : i ∈ G) : Coded (pointLift d) (W i) T w ∨
      (((W i).filter f).card : ℝ) ≤ dim d * ρ :=
    chart_dichotomy (B.light i hi) (B.code i hi) hshow
  let r : ℝ := (dim d + 2) * ρ
  have hr : dim d * ρ ≤ r := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_two) B.nn
  have near_const {i : Z} {b : Prop} (h : ∀ l ∈ W i, f l = b) : Near (W i) f b r := by
    unfold Near
    rw [filter_false_of_mem, card_empty, Nat.cast_zero]
    · exact (mul_nonneg (Nat.cast_nonneg _) B.nn).trans hr
    · exact fun l hl hne => hne (h l hl)
  have nearT {i : Z} {y : Wire → KV K (Ext d)} (h : Coded (pointLift d) (W i) T y) :
      Near (W i) f True r := near_const fun l hl => eq_true ⟨y l, h l hl⟩
  have nearF {i : Z} (h : (((W i).filter f).card : ℝ) ≤ dim d * ρ) :
      Near (W i) f False r := by
    simpa [Near, Ne] using h.trans hr
  have uniform (i : Z) (hi : i ∈ G) : ∃ b : Prop, Near (W i) f b r := by
    rcases dichotomy i hi with h | h
    · exact ⟨True, nearT h⟩
    · exact ⟨False, nearF h⟩
  refine ⟨T, w, ⟨i₀, hi₀, ?_⟩, ?_, ?_⟩
  · intro l hl
    rw [hw l hl]
    exact hbase l hl
  · intro i hi
    rcases dichotomy i (B.sub hi) with h | h
    · exact h
    · have he := B.agree f uniform i₀ hi₀ i hi True False (nearT hv) (nearF h)
      exact (he.mp trivial).elim
  · intro i hi
    rcases dichotomy i hi with h | h
    · exact Or.inl h
    · right
      refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) h
      intro l hl
      obtain ⟨hl, hn⟩ := mem_filter.mp hl
      exact mem_filter.mpr ⟨hl, hvalid l hn⟩

end
end Four

/- Propagating norm control, first exactly at almost all places, then with
uniform losses on a sufficiently large subconfiguration at the remaining ones. -/
namespace Four
noncomputable section
open Filter Finset MeasureTheory

lemma Coded.mono {K : FieldR} {J : Type} {u : Wire → Vec J} {L M : Finset Wire}
    {T : Coord J} {w : Wire → KV K J} (h : Coded u L T w) (hs : M ⊆ L) : Coded u M T w :=
  fun i hi => h i (hs hi)

lemma Controlled.sub {K : FieldR} {J : Type} [Fintype J] [Nonempty J]
    {v : Abs K} {D : ℝ} {w : Wire → KV K J} {L M : Finset Wire}
    (h : Controlled v D w L) (hs : M ⊆ L) : Controlled v D w M :=
  fun i hi j hj k hk => h i (hs hi) j (hs hj) k (hs hk)

def MatchTest {K : FieldR} {J : Type} [Fintype J] [Nonempty J] (v : Abs K) (P : Op K J)
    (w : Wire → KV K J) (l : Wire) := mass v (P (w l)) = peak v P * mass v (w l)

def MatchLemma := ∀ {d : ℕ} {K : FieldR} {A : Finset ℝ} {ρ : ℝ} {v : Abs K},
  ExactPlace A v (Ext d) → ∀ {L : Finset Wire}, Sparse (pointLift d) L ρ →
  ∀ {U : Coord (Ext d)} {V w : Wire → KV K (Ext d)},
  Coded (pointLift d) L U V → (∀ l ∈ L, Based A (V l)) → ∀ B : Iso K (Ext d),
  (∀ l ∈ L, ∃ r : K, r ≠ 0 ∧ B (V l) = r • w l) →
  ∀ P : Op K (Ext d), Near L (MatchTest v P w)
    (peak v (P.comp B.toLinearMap) = peak v P * peak v B.toLinearMap) (2*ρ)

def ShieldLemma := ∀ {d : ℕ} {K : FieldR} {A : Finset ℝ} {ρ : ℝ}
    {W : Z → Finset Wire} {G H : Set Z} {T : Coord (Ext d)} {w : Wire → KV K (Ext d)},
    Board d K A ρ W G H → Grounded d K A ρ W G H T w →
    ∀ {v : Abs K}, ExactPlace A v (Ext d) → ∀ i ∈ H, Controlled v 1 w (W i)

open scoped Classical in
def ShelterLemma := ∀ {d : ℕ} {K : FieldR} [NumberField K] {B : Finset ℝ} {r : ℝ}
    {S : Finset (Place K)} {C : ℝ}, (↑B : Set ℝ) ⊆ (↑K : Set ℝ) →
    (∀ v ∈ S, Capacity B (modulus v) (Ext d) C) →
    ∀ {L : Finset Wire} {T : Coord (Ext d)} {w : Wire → KV K (Ext d)},
    Sparse (pointLift d) L r → Catalog d (↑K : Set ℝ) ↑B L →
    ∀ M ⊆ L, dim d * r < (M.card:ℝ) → Coded (pointLift d) M T w →
    ∃ D : Finset Wire, (D.card:ℝ) ≤ S.card * r ∧ ∀ v ∈ S, Controlled (modulus v) (C^3) w (M \ D)

namespace Scene

theorem board : BoardLemma := boardLemma codeLemma

variable {g : ℝ}

open scoped Classical in
def team (x : Scene g) (H : Set (Scene g)) (i : Z) (n : ℕ) :=
  (sqAt i n).filter fun j => x.live j ∧ j ∈ x.centers H

def TeamLemma := ∀ {g : ℝ} {d : ℕ} {μ : Law g}, Cloud d μ →
  ∀ {H}, High μ (density μ / 2) H → ∀ (K : FieldR), NumberField K → ∀ s : ℕ,
    ∃ (ε : ℝ) (n : ℕ) (B : Finset ℝ) (E : Set (Scene g)),
      0 < ε ∧ 0 < n ∧ (↑B : Set ℝ) ⊆ (↑K : Set ℝ) ∧ Frequent μ E ∧
      ∀ x i, (act g).shift i x ∈ E → Listed d K ε n B (x.sight i n) ∧
        (2*(n:ℝ)+1)*((dim d + (s:ℝ))*(ε*n)) < ((x.team H i n).card:ℝ)

end Scene
end
end Four
