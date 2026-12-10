import Submission.Proof.FiberSweepAlgebra

/-! A wall is a finite sum `B_ij(z,w) U^i V^j` in two real fiber coordinates,
with `w=conj z` at evaluation. Clear a common graph denominator *before*
specializing. First nonidentically zero Taylor coefficient, not the fiber
discriminant: this also works for paths of multiple roots of a repeated wall. -/
namespace Research104.FiberSweep
noncomputable section
open Polynomial Finset
open scoped Classical ComplexConjugate
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

theorem Box.mono {a b : ℕ} {P : Bi} (h : Box a P) (e : a ≤ b) : Box b P :=
  ⟨h.1.trans e,fun i => (h.2 i).trans e⟩

theorem Box.zero (d : ℕ) : Box d 0 := by simp [Box]
theorem Box.scalar (c : ℂ) : Box 0 (C (C c)) := by simp [Box,coeff_C]; intros; split <;> simp
theorem Box.add {d : ℕ} {P Q : Bi} (h : Box d P) (k : Box d Q) : Box d (P+Q) :=
  ⟨natDegree_add_le_of_degree_le h.1 k.1,fun i => by rw [coeff_add]; exact natDegree_add_le_of_degree_le (h.2 i) (k.2 i)⟩
theorem Box.mul {a b : ℕ} {P Q : Bi} (h : Box a P) (k : Box b Q) : Box (a+b) (P*Q) := by
  refine ⟨natDegree_mul_le.trans (Nat.add_le_add h.1 k.1),fun i => ?_⟩
  rw [coeff_mul]; exact natDegree_sum_le_of_forall_le _ _ fun _ _ => natDegree_mul_le.trans (Nat.add_le_add (h.2 _) (k.2 _))
theorem Box.sum {J : Type*} (s : Finset J) {f : J → Bi} {d : ℕ} (h : ∀ j ∈ s, Box d (f j)) : Box d (∑ j ∈ s, f j) := by
  induction s using Finset.induction_on with
  | empty => simpa using Box.zero d
  | insert i s hi ih => rw [sum_insert hi]; exact (h _ (by simp)).add (ih (fun j hj => h j (by simp [hj])))
theorem Box.pow {d : ℕ} {P : Bi} (h : Box d P) (m : ℕ) : Box (m*d) (P^m) := by
  induction m with
  | zero => simpa using Box.scalar 1
  | succ m ih => simpa [pow_succ,Nat.succ_mul] using ih.mul h

structure Coord where
  den : Bi
  hor : Bi
  vert : Bi

def Coord.bounded (T : Coord) (D : ℕ) := Box D T.den ∧ Box D T.hor ∧ Box D T.vert

def Coord.Read (T : Coord) (x u v : ℂ) := atBase x T.den ≠ 0 ∧
  atBase x T.hor = atBase x T.den*u ∧ atBase x T.vert = atBase x T.den*v

private def barPoly (P : Polynomial ℂ) : Bi := (P.map (starRingEnd ℂ)).map C

private theorem bar_eval (P : Polynomial ℂ) (z : ℂ) : atBase z (barPoly P) = conj (P.eval z) := by
  change ((P.map (starRingEnd ℂ)).map C |>.map (evalRingHom z)).eval (conj z) = _
  rw [Polynomial.map_map,show (evalRingHom z).comp C = RingHom.id ℂ by ext; simp,Polynomial.map_id,eval_map_apply]

/-- The two split ordinates are `f,conj f`. Linear combinations below give
`Re f, Im f` (or any other fixed real-linear chart), with the same denominator. -/
def Graph.chart (f : Graph) (a b c e : ℂ) : Coord :=
  let A : Bi := C f.num * barPoly f.den
  let B : Bi := C f.den * barPoly f.num
  ⟨C f.den * barPoly f.den, C (C a)*A+C (C b)*B, C (C c)*A+C (C e)*B⟩

private theorem prod_bar_box (P Q : Polynomial ℂ) {D : ℕ} (h : P.natDegree ≤ D) (k : Q.natDegree ≤ D) :
    Box D (C P * barPoly Q) := by
  refine ⟨(natDegree_C_mul_le ..).trans (natDegree_map_le.trans (natDegree_map_le.trans k)),?_⟩
  intro i; simp only [barPoly,coeff_C_mul,coeff_map]; exact (natDegree_mul_le.trans (by simpa using h))

theorem Graph.chart_bounded (f : Graph) (a b c e : ℂ) {D : ℕ}
    (h : f.num.natDegree ≤ D ∧ f.den.natDegree ≤ D) : (f.chart a b c e).bounded D := by
  have add (r s : ℂ) : Box D (C (C r)*(C f.num*barPoly f.den) + C (C s)*(C f.den*barPoly f.num)) := by
    simpa using ((Box.scalar r).mul (prod_bar_box _ _ h.1 h.2)).add
      ((Box.scalar s).mul (prod_bar_box _ _ h.2 h.1))
  exact ⟨prod_bar_box _ _ h.2 h.2,add _ _,add _ _⟩

theorem Graph.chart_read (f : Graph) (a b c e z : ℂ) (h : f.den.eval z ≠ 0) :
    (f.chart a b c e).Read z (a*f.val z+b*conj (f.val z)) (c*f.val z+e*conj (f.val z)) := by
  have ev (P : Polynomial ℂ) : atBase z (C P) = P.eval z := by simp [atBase]
  have ev' (r : ℂ) : atBase z (C (C r)) = r := by simp [atBase]
  simp only [Coord.Read,Graph.chart,map_add,map_mul,ev,ev',bar_eval,eval_C,Graph.val,map_div₀]
  have hc : conj (f.den.eval z) ≠ 0 := (_root_.map_ne_zero _).2 h
  refine ⟨mul_ne_zero h hc,?_,?_⟩ <;> field_simp [h,hc]

structure Wall where
  terms : Finset (ℕ × ℕ)
  base : ℕ × ℕ → Bi

def Wall.Bounded (P : Wall) (L : ℕ) := ∀ j ∈ P.terms, j.1+j.2 ≤ L ∧ Box L (P.base j)

/-- Actual polynomial along the ray `(u,v) + h*(1,c)` at the fiber `x`. -/
def Wall.ray (P : Wall) (x u v c : ℂ) : Polynomial ℂ :=
  ∑ j ∈ P.terms, C (atBase x (P.base j))*(C u+X)^j.1*(C v+C c*X)^j.2

private abbrev scalar (s : ℂ) : Bi := C (C s)

def Wall.cleared (P : Wall) (L : ℕ) (T : Coord) (c : ℂ) : Polynomial Bi :=
  ∑ j ∈ P.terms, C (P.base j*T.den^(L-(j.1+j.2))) *
    (C T.hor + C T.den * X)^j.1 * (C T.vert+C (scalar c*T.den)*X)^j.2

private def BCoef (d : ℕ) (f : Polynomial Bi) := ∀ i, Box d (f.coeff i)
private theorem bC {d : ℕ} {f : Bi} (h : Box d f) : BCoef d (C f) := by
  intro i; rw [coeff_C]; split; exact h; exact Box.zero d
private theorem bLin {d : ℕ} {f g : Bi} (h : Box d f) (k : Box d g) : BCoef d (C f+C g*X) := by
  intro i; rw [coeff_add]; apply (bC h _).add; rw [coeff_C_mul,coeff_X]; split <;> simp [k,Box.zero]
private theorem bMul {d e : ℕ} {f g : Polynomial Bi} (h : BCoef d f) (k : BCoef e g) : BCoef (d+e) (f*g) := by
  intro i; rw [coeff_mul]; apply Box.sum; exact fun _ _ => (h _).mul (k _)
private theorem bPow {d : ℕ} {f : Polynomial Bi} (h : BCoef d f) (m : ℕ) : BCoef (m*d) (f^m) := by
  induction m with
  | zero => simpa using bC (Box.scalar 1)
  | succ m ih => simpa [pow_succ,Nat.succ_mul] using bMul ih h

theorem cleared_box (P : Wall) (T : Coord) (c : ℂ) {D L : ℕ} (h : P.Bounded L) (k : T.bounded D) (i : ℕ) :
    Box (L+L*D) ((P.cleared L T c).coeff i) := by
  rw [Wall.cleared,finsetSum_coeff]; apply Box.sum; intro j hj
  have H := bMul (bMul (bC ((h j hj).2.mul (k.1.pow (L-(j.1+j.2)))))
    (bPow (bLin k.2.1 k.1) j.1)) (bPow (bLin k.2.2 (by simpa using (Box.scalar c).mul k.1)) j.2)
  apply (H i).mono
  have eq := Nat.sub_add_cancel (h j hj).1
  nlinarith only [congrArg (· * D) eq]

theorem specialize_ray (P : Wall) (T : Coord) (c x u v : ℂ) {L : ℕ} (h : P.Bounded L) (e : T.Read x u v) :
    (P.cleared L T c).map (atBase x) = C ((atBase x T.den)^L) * P.ray x u v c := by
  let den := atBase x T.den
  simp only [Wall.cleared,Wall.ray,Polynomial.map_sum,mul_sum]
  apply sum_congr rfl; intro j hj
  simp only [Polynomial.map_mul,Polynomial.map_add,Polynomial.map_pow,map_C,map_X,map_mul,map_pow,e.2.1,e.2.2]
  have sc : atBase x (scalar c) = c := by simp [scalar,atBase]
  rw [sc]
  rw [show C den*C u+C den*X = C den*(C u+X) by ring,
    show C den*C v+C c*C den*X = C den*(C v+C c*X) by ring,mul_pow,mul_pow]
  conv_rhs => rw [← Nat.sub_add_cancel (h j hj).1,pow_add,pow_add]
  ring

/-- `First k` is the multiplicity of the root on the measured ray; it is
pointwise unique and so cannot differ between two good paths at a meeting. -/
def First {K : Type*} [Semiring K] (k : ℕ) (p : Polynomial K) := p.coeff k ≠ 0 ∧ ∀ j<k, p.coeff j=0

theorem First.unique {K : Type*} [Semiring K] {p : Polynomial K} {i j : ℕ} (h : First i p) (k : First j p) : i=j := by
  rcases lt_trichotomy i j with lt|eq|gt
  · exact (h.1 (k.2 _ lt)).elim
  · exact eq
  · exact (k.1 (h.2 _ gt)).elim

/-- The cost for regularizing one path on a whole irreducible component,
including every one of its windows. One genuine nonzero ray test suffices.
Containment is only required on an infinite set of finite bases. -/
theorem first_off_cuts {q : Bi} {d D L : ℕ} (hi : Irreducible q) (pos : 0<q.natDegree)
    (hq : Box d q) (P : Wall) (T : Coord) (c : ℂ) (h : P.Bounded L) (b : T.bounded D)
    (contained : Set.Infinite {x : ℂ | atBase x q = 0 ∧ atBase x ((P.cleared L T c).coeff 0)=0})
    (test : ∃ x u v, atBase x q=0 ∧ T.Read x u v ∧ P.ray x u v c ≠ 0) :
    ∃ k>0, ∃ E : Finset ℂ, E.card ≤ 2*d*(L+L*D) ∧
      ∀ x ∉ E, ∀ u v, atBase x q=0 → T.Read x u v → First k (P.ray x u v c) := by
  let R := P.cleared L T c
  have divzero (F : Bi) (dvd : q ∣ F) (x : ℂ) (hx : atBase x q=0) : atBase x F=0 := by
    obtain ⟨g,rfl⟩ := dvd; rw [map_mul,hx,zero_mul]
  have somek : ∃ k, ¬q ∣ R.coeff k := by
    obtain ⟨x,u,v,hx,rd,nz⟩ := test
    by_contra! all
    have zero : R.map (atBase x)=0 := by ext i; simp [divzero _ (all i) _ hx]
    exact (mul_ne_zero (C_ne_zero.mpr (pow_ne_zero L rd.1)) nz) ((specialize_ray P T c x u v h rd).symm.trans zero)
  let k := Nat.find somek
  have low (j : ℕ) (hj : j<k) : q ∣ R.coeff j := not_not.mp (Nat.find_min somek hj)
  obtain ⟨E,card,cover⟩ := base_eliminant hi pos hq (cleared_box P T c h b k) (Nat.find_spec somek)
  have hk : k≠0 := by
    rintro hk
    exact contained (E.finite_toSet.subset (fun x hx => cover x hx.1 (by rw [hk]; exact hx.2)))
  refine ⟨k,Nat.pos_of_ne_zero hk,E,card,?_⟩
  intro x ne u v hqz rd
  have sp (i : ℕ) : atBase x (R.coeff i) = (atBase x T.den)^L*(P.ray x u v c).coeff i := by
    simpa only [coeff_map,coeff_C_mul,R] using congrArg (fun p : Polynomial ℂ => p.coeff i) (specialize_ray P T c x u v h rd)
  constructor
  · intro eq; exact ne (cover x hqz (by rw [sp,eq,mul_zero]))
  · intro j hj; exact (mul_eq_zero.mp ((sp j).symm.trans (divzero _ (low j hj) _ hqz))).resolve_left (pow_ne_zero _ rd.1)

end
end Research104.FiberSweep
