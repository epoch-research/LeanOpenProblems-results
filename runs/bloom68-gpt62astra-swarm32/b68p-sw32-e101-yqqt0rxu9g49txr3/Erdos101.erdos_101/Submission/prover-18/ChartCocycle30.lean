import Submission.FrameDescent19
import Mathlib.LinearAlgebra.Projectivization.Action

/-!
# The arithmetic chart cocycle on a strict rerooting base
-/

noncomputable section
open Set MeasureTheory Matrix
open scoped MatrixGroups
namespace E101ChartCocycle30
open E101FrameDescent

variable {k L r I X G : Type*} [Field k] [Fintype r] [DecidableEq r]

def lin : GL r k ≃* ((r → k) ≃ₗ[k] (r → k)) :=
  GeneralLinearGroup.toLin.trans (LinearMap.GeneralLinearGroup.generalLinearEquiv k (r → k))

@[simp] theorem lin_apply (A : GL r k) (v : r → k) : lin A v = A • v := rfl

@[simp] theorem scalar_act (a : kˣ) (v : r → k) :
    GeneralLinearGroup.scalar r a • v = (a : k) • v := by
  simp [Units.smul_def, GeneralLinearGroup.coe_scalar]

abbrev Active (q : I → r → k) := {i : I // q i ≠ 0}

def Full (L : Type*) [Field L] [Algebra k L] (q : I → r → k) : Prop :=
  let p := fun i : Active q => up k L (q i)
  ∃ s : Active q, Submodule.span L (range p) = ⊤ ∧
    ∀ j, Relation.ReflTransGen (Joined (k := L) p) s j

omit [Fintype r] [DecidableEq r] in
/-- No extension is required for rigidity already known over the arithmetic field itself. -/
theorem full_self_iff (q : I → r → k) : Full k q ↔
    ∃ s : Active q, Submodule.span k (range (fun i : Active q => q i)) = ⊤ ∧
      ∀ j, Relation.ReflTransGen (Joined (k := k) (fun i : Active q => q i)) s j := by
  have hu (v : r → k) : up k k v = v := by ext; simp
  simp only [Full, hu]

def RayMatch (A : GL r k) (q t : I → r → k) : Prop :=
  ∀ i, q i ≠ 0 → ∃ a : k, a ≠ 0 ∧ A • q i = a • t i

section Rigidity
variable [Field L] [Algebra k L]

theorem common_scalar {q t : I → r → k} (h : Full L q) {A B : GL r k}
    (hA : RayMatch A q t) (hB : RayMatch B q t) :
    ∃ a : kˣ, A * GeneralLinearGroup.scalar r a = B := by
  classical
  obtain ⟨s, hs, hc⟩ := h
  choose u hu hU using fun i : Active q => hA i i.2
  choose v hv hV using fun i : Active q => hB i i.2
  let d := fun i : Active q => v i / u i
  let C := (lin (A⁻¹ * B)).toLinearMap
  have fix (i : Active q) : C (q i) = d i • q i := by
    apply (lin A).injective
    rw [map_smul, lin_apply A (q i), hU i, smul_smul]
    change A • ((A⁻¹ * B) • q i) = (v i / u i * u i) • t i
    simpa [mul_smul, div_mul_cancel₀ _ (hu i)] using hV i
  have e := (only_scalars _ s hs hc (upMap (L := L) C) (fun i => algebraMap k L (d i))
    (fun i => by rw [upMap_up, fix, map_smul, IsScalarTower.algebraMap_smul])).1
  have ev (w : r → k) : C w = d s • w := by
    apply up_inj (L := L)
    rw [← upMap_up, e, LinearMap.smul_apply, LinearMap.id_apply,
      map_smul, IsScalarTower.algebraMap_smul]
  let a := Units.mk0 (d s) (div_ne_zero (hv s) (hu s))
  have hC : A⁻¹ * B = GeneralLinearGroup.scalar r a := by
    apply lin.injective
    ext w : 1
    rw [lin_apply, lin_apply, scalar_act]
    exact ev w
  exact ⟨a, by rw [← hC, mul_inv_cancel_left]⟩

theorem mk_eq_of_match {q t : I → r → k} (h : Full L q) {A B : GL r k}
    (hA : RayMatch A q t) (hB : RayMatch B q t) : ProjGenLinGroup.mk A = ProjGenLinGroup.mk B :=
  ProjGenLinGroup.mk_eq_mk_iff.mpr (common_scalar h hA hB)

omit [Fintype r] [DecidableEq r] in
/-- Conjugate a real (more generally `L`-linear) physical match by the two already chosen
chart frames. Each chart equation is the one for a single column from a GL matrix and a
nonzero rescaling, as in f492. The two per-column scalings need not be equivariant. -/
theorem extension_match_of_charts {q t : I → r → k} (p w : I → r → L)
    (U V T : (r → L) ≃ₗ[L] (r → L))
    (hq : ∀ i, q i ≠ 0 → ∃ b : L, b ≠ 0 ∧ up k L (q i) = b • U (p i))
    (ht : ∀ i, q i ≠ 0 → ∃ c : L, c ≠ 0 ∧ up k L (t i) = c • V (w i))
    (hm : ∀ i, q i ≠ 0 → ∃ a : L, a ≠ 0 ∧ T (p i) = a • w i) :
    ∃ B : (r → L) ≃ₗ[L] (r → L), ∀ i, q i ≠ 0 → ∃ a : L, a ≠ 0 ∧
      B (up k L (q i)) = a • up k L (t i) := by
  refine ⟨(U.symm.trans T).trans V, fun i hi => ?_⟩
  obtain ⟨b, hb, hbi⟩ := hq i hi
  obtain ⟨c, hc, hci⟩ := ht i hi
  obtain ⟨a, ha, hai⟩ := hm i hi
  refine ⟨b * a / c, div_ne_zero (mul_ne_zero hb ha) hc, ?_⟩
  simp only [hbi, hci, map_smul, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
    hai, smul_smul, div_mul_cancel₀ _ hc]

end Rigidity

structure Reroot (G X I : Type*) [Group G] where
  base : G → X → X
  move : G → X → Equiv.Perm I
  base_one : ∀ x, base 1 x = x
  base_mul : ∀ g h x, base (g * h) x = base g (base h x)
  move_one : ∀ x i, move 1 x i = i
  move_mul : ∀ g h x i, move (g * h) x i = move g (base h x) (move h x i)

namespace Reroot
variable [Group G] (D : Reroot G X I) {q : X → I → r → k}

def ofAdd {Γ : Type*} [AddGroup Γ] (T : Γ → X → X) (move : Γ → X → Equiv.Perm I)
    (h0 : ∀ x, T 0 x = x) (hadd : ∀ g h x, T (g + h) x = T g (T h x))
    (p0 : ∀ x i, move 0 x i = i) (padd : ∀ g h x i, move (g+h) x i = move g (T h x) (move h x i)) :
    Reroot (Multiplicative Γ) X I where
  base g := T g.toAdd
  move g := move g.toAdd
  base_one := h0
  base_mul g h := hadd g.toAdd h.toAdd
  move_one := p0
  move_mul g h := padd g.toAdd h.toAdd


abbrev Carries (A : G → X → GL r k) (q : X → I → r → k) : Prop :=
  ∀ g x, RayMatch (A g x) (q x) (fun i => q (D.base g x) (D.move g x i))

abbrev pImage (A : G → X → GL r k) (g : G) (x : X) : PGL(r, k) := ProjGenLinGroup.mk (A g x)

variable {D} {A : G → X → GL r k}

lemma active_forward (hm : D.Carries A q) {g x i} (hi : q x i ≠ 0) :
    q (D.base g x) (D.move g x i) ≠ 0 := by
  obtain ⟨a, _, ha⟩ := hm g x i hi
  intro hz
  exact ((smul_ne_zero_iff_ne (A g x)).2 hi) (by simpa [hz] using ha)

lemma active_iff (hm : D.Carries A q) (g x i) :
    q (D.base g x) (D.move g x i) ≠ 0 ↔ q x i ≠ 0 := by
  refine ⟨fun hi => ?_, active_forward hm⟩
  have hj := active_forward hm (g := g⁻¹) hi
  rwa [← D.move_mul, ← D.base_mul, inv_mul_cancel, D.move_one, D.base_one] at hj

theorem old_to_new (hm : D.Carries A q) (g x i) :
    ∃ a : k, a ≠ 0 ∧ A g x • q x i = a • q (D.base g x) (D.move g x i) := by
  by_cases hi : q x i ≠ 0
  · exact hm g x i hi
  · have hj := mt (active_iff hm g x i).1 hi
    exact ⟨1, one_ne_zero, by simp [not_ne_iff.mp hi, not_ne_iff.mp hj]⟩

theorem new_to_old (hm : D.Carries A q) (g x j) :
    ∃ b : k, b ≠ 0 ∧ q (D.base g x) j = b • lin (A g x) (q x ((D.move g x).symm j)) := by
  obtain ⟨a, ha, he⟩ := old_to_new hm g x ((D.move g x).symm j)
  rw [Equiv.apply_symm_apply] at he
  exact ⟨a⁻¹, inv_ne_zero ha, by rw [lin_apply, he, inv_smul_smul₀ ha]⟩




section Laws
variable [Field L] [Algebra k L] (hfull : ∀ x, Full L (q x)) (hm : D.Carries A q)
include hfull hm

theorem pImage_one (x : X) : pImage A 1 x = 1 := by
  rw [← ProjGenLinGroup.mk_one (n := r) (R := k)]
  apply mk_eq_of_match (hfull x) (hm 1 x)
  exact fun i _ => ⟨1, one_ne_zero, by simp [D.base_one, D.move_one]⟩

theorem pImage_mul (g h : G) (x : X) :
    pImage A (g * h) x = pImage A g (D.base h x) * pImage A h x := by
  change _ = ProjGenLinGroup.mk _ * ProjGenLinGroup.mk _
  rw [← map_mul]
  apply mk_eq_of_match (hfull x) (hm (g * h) x)
  intro i hi
  obtain ⟨a, ha, h₁⟩ := hm h x i hi
  obtain ⟨b, hb, h₂⟩ := hm g (D.base h x) (D.move h x i) (active_forward hm hi)
  refine ⟨a * b, mul_ne_zero ha hb, ?_⟩
  rw [mul_smul, h₁, ← lin_apply, map_smul, lin_apply, h₂, smul_smul]
  simp only [D.base_mul, D.move_mul]
end Laws
end Reroot

theorem countable_GL [Countable k] : Countable (GL r k) :=
  Function.Injective.countable (f := fun (A : GL r k) i j => A.val i j)
    (fun _ _ h => GeneralLinearGroup.ext fun i j => congrFun (congrFun h i) j)



private theorem unique_pinned [Field L] [Algebra k L] {q t : I → r → k} (h : Full L q)
    (s : I) (hs : q s ≠ 0) (A : GL r k)
    (hm : ∀ i, ∃ a : k, a ≠ 0 ∧ A • q i = a • t i) :
    ∃! B, Matches (fun o : Option I => q (o.getD s)) (fun o => t (o.getD s)) none B := by
  obtain ⟨a, ha, has⟩ := hm s
  let u := (Units.mk0 a ha)⁻¹
  let N := GeneralLinearGroup.scalar r u * A
  have hn (i : I) : ∃ c : k, c ≠ 0 ∧ N • q i = c • t i := by
    obtain ⟨b, hb, he⟩ := hm i
    exact ⟨(u : k) * b, mul_ne_zero u.ne_zero hb, by
      dsimp only [N]; rw [mul_smul, scalar_act, he, smul_smul]⟩
  have hns : N • q s = t s := by
    simp only [N, mul_smul, scalar_act, has]
    exact inv_smul_smul₀ ha _
  refine ⟨lin N, ⟨hns, fun i => hn (i.getD s)⟩, ?_⟩
  rintro B ⟨h1, hB⟩
  have hb : RayMatch (lin.symm B) q t := by
    intro i _
    simpa only [← lin_apply, MulEquiv.apply_symm_apply, Option.getD_some] using hB (some i)
  obtain ⟨c, hc⟩ := common_scalar h (fun i _ => hn i) hb
  have hbs : (lin.symm B) • q s = N • q s := by rw [← lin_apply, MulEquiv.apply_symm_apply, hns]; exact h1
  rw [← hc, mul_smul, scalar_act] at hbs
  have he : (c : k) • q s = (1 : k) • q s := ((lin N).injective hbs).trans (one_smul _ _).symm
  have hc1 : c = 1 := Units.ext (smul_left_injective k hs he)
  rw [hc1, map_one, mul_one] at hc
  exact (lin.apply_symm_apply B).symm.trans (congrArg lin hc.symm)

section Selection
variable [Countable k] [MeasurableSpace k] [MeasurableSingletonClass k]
variable [MeasurableSpace X] [MeasurableSpace I] [Countable I] [MeasurableSingletonClass I]

theorem measurable_read {Y : Type*} [MeasurableSpace Y] {f : X → I → Y} {n : X → I}
    (hf : ∀ i, Measurable fun x => f x i) (hn : Measurable n) : Measurable fun x => f x (n x) :=
  (measurable_from_prod_countable_left (f := fun p : X × I => f p.1 p.2) hf).comp
    (measurable_id.prodMk hn)

theorem choose_GL [Nonempty I] [Field L] [Algebra k L] [MeasurableSpace (GL r k)]
    (q t : X → I → r → k) (hq : ∀ i, Measurable fun x => q x i)
    (ht : ∀ i, Measurable fun x => t x i) (hf : ∀ x, Full L (q x))
    (he : ∀ x, ∃ A : GL r k, ∀ i, ∃ a : k, a ≠ 0 ∧ A • q x i = a • t x i) :
    ∃ A : X → GL r k, Measurable A ∧ ∀ x, RayMatch (A x) (q x) (t x) := by
  classical
  obtain ⟨e, he'⟩ := exists_surjective_nat I
  have hn (x : X) : ∃ n, q x (e n) ≠ 0 := by
    obtain ⟨i, _⟩ := hf x
    obtain ⟨n, hn⟩ := he' i
    exact ⟨n, hn ▸ i.2⟩
  let s := fun x => e (Nat.find (hn x))
  have hms : Measurable s := (measurable_of_countable e).comp <| measurable_find hn
    (fun n => (measurableSet_eq_fun (hq (e n)) measurable_const).compl)
  let pin (f : X → I → r → k) (x : X) (o : Option I) := f x (o.getD (s x))
  have mpin (f : X → I → r → k) (hm : ∀ i, Measurable fun x => f x i) :
      ∀ o, Measurable fun x => pin f x o := by
    rintro (_ | i)
    · change Measurable (fun x => f x (s x))
      exact measurable_read hm hms
    · exact hm i
  let : MeasurableSpace ((r → k) ≃ₗ[k] (r → k)) := ⊤
  obtain ⟨B, hB, hmatch⟩ := measurable_choose_transitions (pin q) (pin t) (mpin q hq) (mpin t ht)
    none (fun x => by obtain ⟨A, hA⟩ := he x; exact unique_pinned (hf x) (s x) (Nat.find_spec (hn x)) A hA)
  refine ⟨fun x => lin.symm (B x), Measurable.of_discrete.comp hB, fun x i _ => ?_⟩
  simpa only [← lin_apply, MulEquiv.apply_symm_apply, pin, Option.getD_some] using (hmatch x).2 (some i)
end Selection

namespace Reroot
variable [Group G] (D : Reroot G X I) [MeasurableSpace X]
variable [MeasurableSpace G] [Countable G] [MeasurableSingletonClass G]

structure Strict (P : G → X → PGL(r, k)) [MeasurableSpace PGL(r, k)] : Prop where
  measurable : Measurable (Function.uncurry P)
  one : ∀ x, P 1 x = 1
  mul : ∀ g h x, P (g * h) x = P g (D.base h x) * P h x

variable {D} {q : X → I → r → k} {A : G → X → GL r k} [Countable k]

section Given
variable [MeasurableSpace (GL r k)] [MeasurableSingletonClass (GL r k)]

omit [Group G] in
theorem measurable_pImage [MeasurableSpace PGL(r, k)]
    (hA : ∀ g, Measurable (A g)) : Measurable (Function.uncurry (pImage A)) := by
  have := countable_GL (r := r) (k := k)
  exact measurable_from_prod_countable_right fun g => (measurable_of_countable _).comp (hA g)

theorem strict_of_GL [Field L] [Algebra k L] [MeasurableSpace PGL(r, k)]
    (hf : ∀ x, Full L (q x)) (hm : D.Carries A q) (hA : ∀ g, Measurable (A g)) :
    D.Strict (pImage A) := ⟨measurable_pImage hA, pImage_one hf hm, pImage_mul hf hm⟩

omit [Group G] in
/-- No intrinsic scalar factors need to be observable to test membership in transported flats. -/
theorem measurable_flat [MeasurableSpace (Submodule k (r → k))]
    (hA : ∀ g, Measurable (A g)) (W : Submodule k (r → k)) :
    Measurable (fun p : G × X => Submodule.orderIsoMapComap (lin (A p.1 p.2)) W) := by
  have := countable_GL (r := r) (k := k)
  exact measurable_from_prod_countable_right fun g => (measurable_of_countable
    (fun B : GL r k => Submodule.orderIsoMapComap (lin B) W)).comp (hA g)
end Given


section Construct
variable [MeasurableSpace k] [MeasurableSingletonClass k]
variable [MeasurableSpace I] [Countable I] [MeasurableSingletonClass I]
variable (D)

omit [MeasurableSpace G] [Countable G] [MeasurableSingletonClass G] in
theorem measurable_move_symm (hm : ∀ g i, Measurable fun x => D.move g x i) (g : G) (j : I) :
    Measurable fun x => (D.move g x).symm j := by
  apply measurable_to_countable'
  intro i
  convert (hm g i) (measurableSet_singleton j) using 1
  ext x
  exact (D.move g x).symm_apply_eq.trans eq_comm

omit [Field k] [Fintype r] [DecidableEq r] [Countable k] [MeasurableSingletonClass k] in
/-- Jointly Borel reads at both kinds of name. Neither uses measurability of a map into a
*discrete* infinite permutation group. -/
theorem measurable_reindexed (hq : ∀ i, Measurable fun x => q x i)
    (hb : ∀ g, Measurable (D.base g)) (hm : ∀ g i, Measurable fun x => D.move g x i) (i : I) :
    Measurable (fun z : G × X => q (D.base z.1 z.2) (D.move z.1 z.2 i)) ∧
      Measurable (fun z : G × X => q z.2 ((D.move z.1 z.2).symm i)) :=
  ⟨measurable_from_prod_countable_right fun g => measurable_read (fun j => (hq j).comp (hb g)) (hm g i),
   measurable_from_prod_countable_right fun g => measurable_read hq (D.measurable_move_symm hm g i)⟩

variable [Nonempty I] [Field L] [Algebra k L] [MeasurableSpace (GL r k)]

theorem exists_measurable_GL (hf : ∀ x, Full L (q x)) (hq : ∀ i, Measurable fun x => q x i)
    (hb : ∀ g, Measurable (D.base g)) (hm : ∀ g i, Measurable fun x => D.move g x i)
    (he : ∀ g x, ∃ B, RayMatch B (q x) (fun i => q (D.base g x) (D.move g x i))) :
    ∃ A : G → X → GL r k, Measurable (Function.uncurry A) ∧ D.Carries A q := by
  choose B hB using he
  have hC : D.Carries B q := hB
  have per (g : G) := choose_GL q (fun x i => q (D.base g x) (D.move g x i)) hq
    (fun i => measurable_read (fun j => (hq j).comp (hb g)) (hm g i)) hf
    (fun x => ⟨B g x, old_to_new hC g x⟩)
  choose A hA hcarry using per
  exact ⟨A, measurable_from_prod_countable_right hA, hcarry⟩

end Construct
end Reroot
end E101ChartCocycle30
