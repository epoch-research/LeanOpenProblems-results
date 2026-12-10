import Submission.Proof.BillWallsRetained
import Submission.Proof.BillWallsSpecialize
import Submission.Proof.StaticPayoffCount

/-! # Matched physical jets and the ordinary density obstruction
No extension of the regular-subring reading to `F`, and no commutation of
conjugation with differentiation in `F`. Only at the physical mark do the
minus slots read as conjugates of the actual position and velocity. -/
namespace BillWalls
noncomputable section
open Audit104 Audit104.FollowForce Audit104.FollowLocal Audit104.PoleLayer Audit104.SpanWall Audit104.LocalDeriv
open HeightCalibrate HeightCalibrate.Reading Finset Module
open scoped Classical ComplexConjugate
universe u i j t
variable {F : Type u} {I : Type i} {E : Type j} [Field F] [Algebra ℂ F] [Algebra (RatFunc ℂ) F]
  [IsScalarTower ℂ (RatFunc ℂ) F] [FunctionField ℂ F] {R : Reading I E F} {T : Slots I E} {Y : Finset E}

/-- Positions already belong to the reading. The extra input is the actual
unscaled velocity in BOTH split slots on the participating labels. -/
def Synced (R : Reading I E F) (U : Finset I) (v : ℂ → ℂ) := ∀ i ∈ U, ∃ w : Pt R.reg,
  (w.x:F) = clockDeriv ℂ F (R.pin i).x ∧ (w.y:F) = clockDeriv ℂ F (R.pin i).y ∧
    R.atMark w.x = v (R.pos i) ∧ R.atMark w.y = conj (v (R.pos i))

private def orient : Axis → (ℂ →+* ℂ) | .direct => starRingEnd ℂ | .other => RingHom.id ℂ
private theorem orient_twice (ax : Axis) (z : ℂ) : orient ax (orient ax z) = z := by cases ax <;> simp [orient]

/-- Transfer the exact same restricted label set, on exactly the nominated
roles. For the minus reading only the final numerical coefficients are starred. -/
theorem read_walls (g : R.Good T Y) (r : Hub) (ax : Axis) {v : ℂ → ℂ} (sync : Synced R (used T Y) v)
    {S : Finset Y} {d : ℕ} (field : Carries (g.frame.nominate r).T S d (ordinate g.frame ax) (velocity g.frame ax)) :
    Carries (g.frame.nominate r).T S d R.pos (v ∘ R.pos) := by
  have read := field.regular R.reg R.atMark (orient ax ∘ R.pos) (orient ax ∘ v ∘ R.pos) (by
    intro i hi
    have h := (g.frame.nominate r).within (mem_union_right _ hi)
    rw [Frame.nominate_pool] at h
    obtain ⟨w,hx,hy,rx,ry⟩ := sync i h
    cases ax with
    | direct => exact ⟨(R.pinR i).y,w.y,Prod.ext rfl hy,Prod.ext (R.pin_real i) ry⟩
    | other => exact ⟨(R.pinR i).x,w.x,Prod.ext rfl hx,Prod.ext rfl rx⟩)
  simpa only [Function.comp_def,orient_twice] using read.map (orient ax)

/-- Permute the numerical `(q,r,p)` wires, rather than guessing an order
of the other two pins after choosing a pivot. In both layouts the right
endpoint is numerical wire 1. -/
def layout (U : MesoPack.Table) (r : Hub) : MateGate.Layout U where
  pivot z := U.w z (if r = .first then 2 else 0)
  left z := U.w z (if r = .first then 0 else 2)
  right z := U.w z 1
  key_eq z _ := by
    ext x; simp only [MesoPack.Table.key,mem_image,mem_univ,true_and,mem_insert,mem_singleton]
    cases r <;> simp only [if_true,reduceCtorEq,if_false] <;> constructor
    all_goals first | (rintro ⟨a,ha⟩; fin_cases a <;> tauto) | (rintro (h|h|h) <;> first | exact ⟨0,h.symm⟩ | exact ⟨1,h.symm⟩ | exact ⟨2,h.symm⟩)
  distinct z hz := by cases r <;> exact ⟨(U.distinct z hz).ne (by decide),(U.distinct z hz).ne (by decide),(U.distinct z hz).ne (by decide)⟩

omit [Algebra ℂ F] [Algebra (RatFunc ℂ) F] [IsScalarTower ℂ (RatFunc ℂ) F] [FunctionField ℂ F] in
/-- Passing from old labels to actual marks costs no multiplicity. -/
theorem physical_count (g : R.Good T Y) (r : Hub) (jet : StaticPayoff.Jet g.ordinary) {S : Finset Y} {d : ℕ}
    (on : Carries (g.frame.nominate r).T S d R.pos (jet.pinVel ∘ R.pos)) :
    ∃ p q : PlanePoly ℂ, p ≠ 0 ∧ q ≠ 0 ∧ p.totalDegree ≤ d ∧ q.totalDegree ≤ d ∧
      S.image (R.center ∘ Subtype.val) ⊆ StaticPayoff.captured (layout g.ordinary r) jet p q ∧
      S.card ≤ (StaticPayoff.captured (layout g.ordinary r) jet p q).card := by
  obtain ⟨p,q,hp,hq,dp,dq,h⟩ := on
  have sub : S.image (R.center ∘ Subtype.val) ⊆ StaticPayoff.captured (layout g.ordinary r) jet p q := by
    intro x hx; obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    refine mem_filter.mpr ⟨mem_image_of_mem _ e.property,?_⟩
    have atE := h e he
    cases r with
    | first => simpa only [layout,if_true,Function.comp_apply,g.wires e.property] using! atE
    | second => simpa only [layout,reduceCtorEq,if_false,Function.comp_apply,g.wires e.property] using! atE
  refine ⟨p,q,hp,hq,dp,dq,sub,?_⟩
  have inj : Function.Injective (R.center ∘ (Subtype.val : Y → E)) := fun a b eq ↦ Subtype.ext (g.sites a.property b.property eq)
  rw [← card_image_of_injective S inj]; exact card_le_card sub

namespace AtDensity
variable {P : Prices} {N B : ℕ} {f : ℕ → ℝ} (s : AtDensity.{u,i,j} B f P N)
  {A : Finset E} (O : Calibrated B T A R) (g : R.Good T A)
include s

/-- The same labelled sites on both field walls AND both physical walls;
moreover their injective ordinary keys occur in the actual captured filter.
`G,r,ax` can be frozen before `k` as in `field_walls`. -/
theorem matched_walls (hB : 0 < B) (hn : N ≤ T.pins.card) (mix : (O.frame g).UniformMixed ℂ f)
    (jet : StaticPayoff.Jet (O.ordinary g)) (sync : Synced R (used T O.keep) jet.pinVel) :
    ∃ (r : Hub) (ax : Axis) (G : Finset O.keep), ∀ {k : ℕ}, P.start ≤ k → k ≤ T.pins.card →
      ∀ {ι : Type t} [Fintype ι] (b : Basis ι (RatFunc ℂ) F), ((basisDiv b).degree:ℝ) ≤ P.seedCoeff*k.sqrt*O.J →
      ∃ S ⊆ G, P.captured*(T.pins.card:ℝ)^2 ≤ S.card ∧
        Carries ((O.frame g).nominate r).T S (8*k.sqrt) (ordinate (O.frame g) ax) (velocity (O.frame g) ax) ∧
        ∃ p q : PlanePoly ℂ, p ≠ 0 ∧ q ≠ 0 ∧ p.totalDegree ≤ 8*k.sqrt ∧ q.totalDegree ≤ 8*k.sqrt ∧
          S.image (R.center ∘ Subtype.val) ⊆ StaticPayoff.captured (layout (O.ordinary g) r) jet p q ∧
          S.card ≤ (StaticPayoff.captured (layout (O.ordinary g) r) jet p q).card := by
  obtain ⟨r,ax,G,c⟩ := s.field_walls O g hB hn mix
  refine ⟨r,ax,G,?_⟩; intro k hk kn ι _ b small
  obtain ⟨S,sub,large,h⟩ := c hk kn b small
  exact ⟨S,sub,large,h,physical_count (g.mono O.keep_sub) r jet (read_walls _ _ ax sync h)⟩

/-- A size threshold for each chosen degree. It is not uniform over an
unbounded degree menu. The pin threshold of the ordinary theorem is paid
on the **used** physical pool, using retained mass at original width. -/
theorem obstruction (hB : 0 < B) : ∃ cutoff : ℕ → ℕ, ∀ k {F : Type u} {I : Type i} {E : Type j}
    [Field F] [Algebra ℂ F] [Algebra (RatFunc ℂ) F] [IsScalarTower ℂ (RatFunc ℂ) F] [FunctionField ℂ F]
    {T : Slots I E} {A : Finset E} {R : Reading I E F} (O : Calibrated B T A R) (g : R.Good T A),
    cutoff k ≤ T.pins.card → P.start ≤ k → k ≤ T.pins.card → (O.frame g).UniformMixed ℂ f →
    ∀ jet : StaticPayoff.Jet (O.ordinary g), Synced R (used T O.keep) jet.pinVel →
    ∀ {ι : Type t} [Fintype ι] (b : Basis ι (RatFunc ℂ) F), P.seedCoeff*k.sqrt*O.J < ((basisDiv b).degree:ℝ) := by
  obtain ⟨cut,_,bound⟩ := StaticPayoff.degree_thresholds (fun k ↦ 8*k.sqrt) (fun _ ↦ P.captured/2) (fun _ ↦ half_pos P.captured_pos)
  refine ⟨fun k ↦ max N (ambientStart P.η (cut k)),?_⟩
  intro k F I E _ _ _ _ _ T A R O g big hk kn mix jet sync ι _ b
  by_contra! small
  obtain ⟨r,_,_,h⟩ := s.matched_walls O g hB ((le_max_left ..).trans big) mix jet sync
  obtain ⟨S,_,large,_,p,q,hp,hq,dp,dq,_,count⟩ := h hk kn b small
  have eq : (O.ordinary g).pins.card = (O.frame g).n := card_image_of_injOn (g.mono O.keep_sub).pins
  have active : P.η*(T.pins.card:ℝ)^2 ≤ ((O.frame g).n:ℝ)^2 := by
    rw [s.mass_eq]; apply (retained_mass O hB).trans
    exact_mod_cast (Fintype.card_coe O.keep ▸ site_capacity (O.frame g))
  have starts := active_large P.hη ((le_max_right ..).trans big) active
  have cap := bound k (layout (O.ordinary g) r) jet (eq ▸ starts) p q hp hq dp dq
  rw [eq] at cap
  have price : P.captured/2*((O.frame g).n:ℝ)^2 ≤ P.captured/2*(T.pins.card:ℝ)^2 := by
    gcongr; exacts [(half_pos P.captured_pos).le,width O g]
  have pos := P.start_pos.trans_le (hk.trans kn)
  have gap := mul_pos P.captured_pos (pow_pos (Nat.cast_pos.mpr pos : 0 < (T.pins.card:ℝ)) 2)
  linarith only [large.trans ((Nat.cast_le.mpr count).trans (cap.trans price)),gap]

end AtDensity
end
end BillWalls
