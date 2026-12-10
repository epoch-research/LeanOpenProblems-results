import Submission.MovingPencil11
import Submission.TauCeti.FieldTheory.FunctionField.Differential.Kaehler

/-! # From homogeneous function-field motions to uniformly guarded affine pencils -/
namespace Erdos101.MotionRows
open TauCeti IntermediateField MovingPencil
open scoped IntermediateField
variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- In an intrinsic function field in characteristic zero (no fixed embedding
of `k(T)` needed), one derivation detects every transcendental function. -/
theorem exists_probe [CharZero k] (hF : IsFunctionField k F) :
    ∃ D : Derivation k F F, ∀ x : F, Transcendental k x → D x ≠ 0 := by
  obtain ⟨t,ht⟩ := hF.exists_transcendental
  let := hF.finiteDimensional_adjoin ht
  refine ⟨derivativeOfSeparating ht,fun x hx hz => ?_⟩
  let := hF.finiteDimensional_adjoin hx
  have e := derivativeOfSeparating_smul_D ht x
  rw [hz,zero_smul] at e
  exact D_ne_zero_of_separating hx e.symm

lemma trans_of_noconst [IsAlgClosed k] {z : F} (h : ∀ c : k, z ≠ algebraMap k F c) :
    Transcendental k z := by
  intro hz
  have := mem_algebraicClosure_iff.mpr hz
  rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure k F)] at this
  obtain ⟨c,hc⟩ := IntermediateField.mem_bot.mp this
  exact h c hc.symm

/-- Nonsingularity over constants is *not* independence over the motion
field. All three coefficient variables in this test belong to `k`. -/
lemma zero_test (q : Fin 3 → F) (hq : LinearIndependent k q) (a b c : k)
    (e : algebraMap k F a*q 0 + algebraMap k F b*q 1 + algebraMap k F c*q 2 = 0) :
    a=0 ∧ b=0 ∧ c=0 := by
  have h := Fintype.linearIndependent_iff.mp hq ![a,b,c]
  have hz : ∑ j, (![a,b,c] j) • q j = 0 := by simpa [Fin.sum_univ_three,Algebra.smul_def] using e
  exact ⟨h hz 0,h hz 1,h hz 2⟩

noncomputable abbrev xcoord (h : k) (q : Fin 3 → F) : F := (q 0 - algebraMap k F h*q 1)/q 2
noncomputable abbrev ycoord (q : Fin 3 → F) : F := q 1/q 2

/-- After *any* horizontal shear, the affine triple `(x,y,1)` still admits
no constant-coefficient relation. No simultaneous generic choice over rows. -/
lemma no_relation (h : k) (q : Fin 3 → F) (hq : LinearIndependent k q) (a b c : k)
    (e : algebraMap k F a*xcoord h q + algebraMap k F b*ycoord q + algebraMap k F c = 0) :
    a=0 ∧ b=0 ∧ c=0 := by
  have h2 := hq.ne_zero (2 : Fin 3)
  have eq : algebraMap k F a * q 0 + algebraMap k F (b-a*h) * q 1 + algebraMap k F c * q 2 =
      (algebraMap k F a*xcoord h q + algebraMap k F b*ycoord q + algebraMap k F c) * q 2 := by
    unfold xcoord ycoord; rw [map_sub,map_mul]; field_simp [h2]; ring
  rw [e,zero_mul] at eq
  obtain ⟨ha,hb,hc⟩ := zero_test q hq a (b-a*h) c eq
  exact ⟨ha,by simpa [ha] using hb,hc⟩

lemma x_ne_const (h : k) (q : Fin 3 → F) (hq : LinearIndependent k q) (c : k) :
    xcoord h q ≠ algebraMap k F c := by
  intro eq
  have e := no_relation h q hq 1 0 (-c) (by simp [eq])
  exact one_ne_zero e.1

/-- In one bounded seed catalogue, every non-linear moving row has a guard
of shared size, for every shear parameter, for the same derivation. -/
theorem shear_guards [CharZero k] [IsAlgClosed k] (hF : IsFunctionField k F)
    {ι : Type*} [Fintype ι] (seed : ι → F) :
    ∃ (D : Derivation k F F) (C : ℕ), ∀ (h : k) (q : Fin 3 → F), LinearIndependent k q →
      (∀ j, q j ∈ Submodule.span k (Set.range seed)) →
      ∃ L : Guard hF D (xcoord h q) (ycoord q), L.points.card ≤ C ∧ L.slopes.card ≤ C := by
  obtain ⟨D,hD⟩ := exists_probe (k:=k) hF
  obtain ⟨C,hC⟩ := bounded_guards hF D seed
  refine ⟨D,C,?_⟩; intro h q hq mem
  have hc := hD _ (trans_of_noconst (x_ne_const h q hq))
  apply hC _ _ _ _ (mem 1) (mem 2) (hq.ne_zero _) hc
  simpa only [← Algebra.smul_def] using (Submodule.span k _).sub_mem (mem 0) ((Submodule.span k _).smul_mem h (mem 1))


/-- Homogeneous collinearity via a `3×3` determinant of one fixed site and
two moving positions. No common normalization of all labels is assumed. -/
noncomputable abbrev bracket (s t : k) (p q : Fin 3 → F) : F :=
  Matrix.det (Matrix.of ![![algebraMap k F s,algebraMap k F t,1],p,q])

def Separate (p q : Fin 3 → F) : Prop := ∃ i j, p i*q j ≠ p j*q i

lemma bracket_eq (s t : k) (p q : Fin 3 → F) : bracket s t p q =
    (p 0-algebraMap k F s*p 2)*(q 1-algebraMap k F t*q 2) -
      (p 1-algebraMap k F t*p 2)*(q 0-algebraMap k F s*q 2) := by
  rw [bracket,Matrix.det_fin_three]; simp; ring

lemma shear_inc (h s t : k) (p q : Fin 3 → F) (hp : p 2 ≠ 0) (hq : q 2 ≠ 0)
    (e : bracket s t p q = 0) :
    (xcoord h p - algebraMap k F (s-h*t))*(ycoord q-algebraMap k F t) =
      (ycoord p-algebraMap k F t)*(xcoord h q-algebraMap k F (s-h*t)) := by
  rw [bracket_eq] at e
  unfold xcoord ycoord; rw [map_sub,map_mul]; field_simp [hp,hq]
  linear_combination e

lemma same_ray_of_xy (h : k) {p q : Fin 3 → F} (hp : p 2 ≠ 0) (hq : q 2 ≠ 0)
    (hx : xcoord h p = xcoord h q) (hy : ycoord p = ycoord q) :
    ∀ i j, p i*q j = p j*q i := by
  unfold xcoord at hx; unfold ycoord at hy
  field_simp [hp,hq] at hx hy
  have h₀ : p 0*q 2 = p 2*q 0 := by linear_combination hx + algebraMap k F h*hy
  have h₁ : p 1*q 2 = p 2*q 1 := by linear_combination hy
  have eq (i : Fin 3) : p i * q 2 = p 2*q i := by
    fin_cases i
    · exact h₀
    · exact h₁
    · rfl
  intro i j
  apply mul_right_cancel₀ hq
  calc
    _ = (p i*q 2) * q j := by ring
    _ = p 2*q i*q j := by rw [eq]
    _ = (p 2*q j)*q i := by ring
    _ = _ := by rw [←eq j]; ring

lemma xcoord_eq (h : k) (q : Fin 3 → F) : xcoord h q = q 0/q 2 - algebraMap k F h*ycoord q := by
  unfold xcoord ycoord; ring

/-- One actual quartet in homogeneous function-field coordinates supplies
all incidence and distinctness arguments of `guarded_contradiction`, and
the slope is a nonconstant function (for the low-degree slice argument). -/
theorem true_pencil [IsAlgClosed k] (h s t : k) (q : Fin 3 → Fin 3 → F)
    (nonline : ∀ i, LinearIndependent k (q i)) (sep : Pairwise fun i j => Separate (q i) (q j))
    (inc : ∀ i, bracket s t (q 0) (q i) = 0) :
    ∃ u : F, Transcendental k u ∧ Function.Injective (fun i => xcoord h (q i)) ∧
      ∀ i, ycoord (q i) = u*(xcoord h (q i)-algebraMap k F (s-h*t))+algebraMap k F t := by
  let X := fun i => xcoord h (q i)
  let Y := fun i => ycoord (q i)
  let a := algebraMap k F (s-h*t)
  let b := algebraMap k F t
  let u := (Y 0-b)/(X 0-a)
  have hx : X 0-a ≠ 0 := sub_ne_zero.mpr (x_ne_const h (q 0) (nonline 0) _)
  have good (i) := shear_inc h s t (q 0) (q i) ((nonline 0).ne_zero _) ((nonline i).ne_zero _) (inc i)
  have line (i) : Y i = u*(X i-a)+b := by
    dsimp only [u]; field_simp [hx]
    linear_combination good i
  refine ⟨u,?_,?_,line⟩
  · apply trans_of_noconst; intro c hc
    have e := no_relation h (q 0) (nonline 0) (-c) 1 (c*(s-h*t)-t) (by
      change algebraMap k F (-c) * X 0 + algebraMap k F 1*Y 0 + _ = 0
      simp only [map_neg,map_sub,map_mul,map_one,one_mul]; rw [line,hc]; dsimp only [a,b]; simp only [map_sub,map_mul]; ring)
    exact one_ne_zero e.2.1
  · intro i j hij; by_contra hne
    change X i = X j at hij
    have eqY : Y i=Y j := by rw [line,line,hij]
    obtain ⟨k,l,ne⟩ := sep hne
    exact ne (same_ray_of_xy h ((nonline i).ne_zero _) ((nonline j).ne_zero _) hij eqY k l)


/-- Assign a guard only as a function of the shear and the row label. This
does *not* choose separate guards for different occurrences of a row in a
quartet. The same `C` works for every shear, not only a finite palette. -/
theorem register [CharZero k] [IsAlgClosed k] (hF : IsFunctionField k F)
    {ι α : Type*} [Fintype ι] (seed : ι → F) (Q : α → Fin 3 → F)
    (nonline : ∀ i, LinearIndependent k (Q i)) (catalog : ∀ i j, Q i j ∈ Submodule.span k (Set.range seed)) :
    ∃ (D : Derivation k F F) (C : ℕ) (L : ∀ (h : k) i, Guard hF D (xcoord h (Q i)) (ycoord (Q i))),
      ∀ h i, (L h i).points.card ≤ C ∧ (L h i).slopes.card ≤ C := by
  obtain ⟨D,C,get⟩ := shear_guards hF seed
  choose L good using fun h i => get h (Q i) (nonline i) (catalog i)
  exact ⟨D,C,L,good⟩

/-- The geometric and algebraic halves combined on an *actual homogeneous
quartet*. Caller supplies a tangent certificate, not any hidden function-
field slope, point lifting, coordinate separation or derivative hypothesis. -/
theorem registered_collision [IsAlgClosed k] (hF : IsFunctionField k F) (D : Derivation k F F)
    (h s t m z : k) (q : Fin 3 → Fin 3 → F) (p : Fin 3 → Polynomial (Polynomial k))
    (L : ∀ i, Guard hF D (xcoord h (q i)) (ycoord (q i))) (nonline : ∀ i, LinearIndependent k (q i))
    (sep : Pairwise fun i j => Separate (q i) (q j)) (inc : ∀ i, bracket s t (q 0) (q i) = 0)
    (onp : ∀ i, Polynomial.aevalAeval (xcoord h (q i)) (ycoord (q i)) (p i) = 0)
    (gen : ∀ f, Polynomial.aevalAeval (xcoord h (q 0)) (ycoord (q 0)) f = 0 → p 0 ∣ f)
    (hoff : z ≠ s-h*t) (b : k) (lin : m*(s-h*t)+b=t)
    (onq : (cut (p 0) m b).eval z = 0) (hys : (cut (p 0).derivative m b).eval z ≠ 0)
    (tan : (cut (p 0) m b).derivative.eval z = 0) (ord : (cut (p 0) m b).derivative.derivative.eval z ≠ 0)
    (simple : ∀ i a, (cut (p i) m b).eval a = 0 → (cut (p i) m b).derivative.eval a = 0 → a = z ∧ p i = p 0)
    (avoid : ∀ i w, w ∈ (L i).points → w.2 ≠ m*w.1+b) (hv : ∀ i, m ∉ (L i).slopes) : False := by
  obtain ⟨u,_,hxuline,hline⟩ := true_pencil h s t q nonline sep inc
  have hb : t-m*(s-h*t) = b := by linear_combination -lin
  have hc := guarded_contradiction hF D (s-h*t) t m z u (fun i => xcoord h (q i)) (fun i => ycoord (q i))
    p L hxuline hline onp (x_ne_const h (q 0) (nonline 0) z) gen hoff
  rw [hb] at hc
  exact hc onq hys tan ord simple avoid hv

end Erdos101.MotionRows
#print axioms Erdos101.MotionRows.shear_guards
#print axioms Erdos101.MotionRows.true_pencil
#print axioms Erdos101.MotionRows.register
#print axioms Erdos101.MotionRows.registered_collision
