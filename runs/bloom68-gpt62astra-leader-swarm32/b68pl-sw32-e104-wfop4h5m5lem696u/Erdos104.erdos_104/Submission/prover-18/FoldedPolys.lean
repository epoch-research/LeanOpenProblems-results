import Submission.RadicalDegree

/-! Bivariate pullback polynomials for the folded unit-circle correspondence. -/

namespace Erdos104.FoldedPolys
noncomputable section
open MvPolynomial Radical SignType
abbrev Plane (R : Type*) := Fin 2 → R
abbrev Slot := Fin 3 × Fin 3

def turn {R : Type*} [Neg R] (w : Plane R) (i : Fin 2) : R := if i = 0 then -(w 1) else w 0

def sqD {R : Type*} [CommRing R] (b h : Plane R) := (b 0-h 0)^2 + (b 1-h 1)^2

def rad {R : Type*} [CommRing R] (b h : Plane R) := sqD b h * (4 - sqD b h)

def H {R : Type*} [CommRing R] (a g b : Plane R) := 2*sqD b a*sqD b g

/-- Both rotation terms use `b - h`. Changing that sign for either term only changes
which signed root realizes the branch. -/
def output {L : Type*} [Field L] (a g b : Plane L) (r t : L) : Plane L := fun i =>
  ((a i+g i)*sqD b a*sqD b g + turn (b-a) i * sqD b g*r + turn (b-g) i * sqD b a*t) /
    H a g b

def disp (h : Plane ℝ) (i : Fin 2) : P := X i - C (h i)

def D (h : Plane ℝ) : P := (disp h 0)^2 + (disp h 1)^2

def U (h : Plane ℝ) : P := D h*(C 4-D h)

def den (a g : Plane ℝ) : P := C 2*D a*D g

def coord (a g : Plane ℝ) (i : Fin 2) : Twin (U a) (U g) :=
  ⟨⟨C (a i+g i)*D a*D g, turn (disp a) i*D g⟩, ⟨turn (disp g) i*D a,0⟩⟩

def test (a g : Plane ℝ) (p : P) (k : Slot) : P := bank (pull (den a g) (coord a g) p) k

def elim (a g : Plane ℝ) (p : P) : P := Radical.norm (pull (den a g) (coord a g) p)

/-- Explicit constant, independent of the parameters or the tested polynomial. -/
theorem cost_le (a g : Plane ℝ) : cost (den a g) (coord a g) ≤ 188 := by
  have hp (h : Plane ℝ) (i : Fin 2) : (disp h i).totalDegree ≤ 1 :=
    (totalDegree_sub ..).trans (by simp [totalDegree_C, totalDegree_X])
  have hD (h : Plane ℝ) : (D h).totalDegree ≤ 2 := by
    apply (totalDegree_add ..).trans
    apply max_le <;> apply (totalDegree_pow ..).trans <;>
      exact (Nat.mul_le_mul_left _ (hp ..)).trans (by decide)
  have hU (h : Plane ℝ) : (U h).totalDegree ≤ 4 := by
    apply (totalDegree_mul ..).trans
    have hh := totalDegree_sub (C (4 : ℝ)) (D h)
    simp only [totalDegree_C, Nat.zero_max] at hh
    have hd := hD h; omega
  have ht (h : Plane ℝ) (i : Fin 2) : (turn (disp h) i).totalDegree ≤ 1 := by
    unfold turn; split <;> simp [totalDegree_neg, hp]
  have hm (x : ℝ) : (C x*D a*D g).totalDegree ≤ 4 := by
    have hd1 := hD a
    have hd2 := hD g
    have h1 := totalDegree_mul (C x) (D a)
    have h2 := totalDegree_mul (C x*D a) (D g)
    simp only [totalDegree_C, zero_add] at h1; omega
  have hd : (den a g).totalDegree ≤ 4 := hm 2
  have htD (h h' : Plane ℝ) (i : Fin 2) : (turn (disp h) i * D h').totalDegree ≤ 3 := by
    have h1 := ht h i
    have h2 := hD h'
    exact (totalDegree_mul ..).trans (by omega)
  have hc (i : Fin 2) : (polyBudget.twin (U a) (U g)).deg (coord a g i) ≤ 4 := by
    exact max_le (max_le (hm _) ((htD a g i).trans (by decide)))
      (max_le ((htD g a i).trans (by decide)) (by change (0 : P).totalDegree ≤ 4; simp))
  have hA : (polyBudget.quad (U a)).charge ≤ 4 := by simpa [Budget.quad,polyBudget] using hU a
  have hT : (polyBudget.twin (U a) (U g)).charge ≤ 12 := by
    rw [Budget.twin_charge]
    have hg : polyBudget.deg (U g) ≤ 4 := hU g
    omega
  have c0 := hc 0
  have c1 := hc 1
  simp only [cost, chartSize]; omega

theorem test_degree (a g : Plane ℝ) (p : P) (k : Slot) :
    (test a g p k).totalDegree ≤ 188*p.totalDegree :=
  (bankPull_degree ..).trans (Nat.mul_le_mul_right _ (cost_le a g))

theorem elim_degree (a g : Plane ℝ) (p : P) : (elim a g p).totalDegree ≤ 188*p.totalDegree :=
  test_degree a g p (2,2)

theorem tests_total_degree {J : Type*} [Fintype J] (a g : Plane ℝ) (p : J → P) :
    (∑ k : J × Slot, (test a g (p k.1) k.2).totalDegree) ≤ 1692 * ∑ j, (p j).totalDegree := by
  apply (Finset.sum_le_sum (fun k _ => test_degree a g (p k.1) k.2)).trans
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  simp [Slot]; omega

/- Scalar evaluation data, so that every identity can be used over both ℝ and
an algebraically closed extension containing roots at a generic input. -/
section Chart
variable {L : Type*} [Field L]

def constPt (κ : ℝ →+* L) (h : Plane ℝ) : Plane L := fun i => κ (h i)

@[simp] theorem mapD (κ : ℝ →+* L) (b : Plane L) (a : Plane ℝ) :
    eval₂Hom κ b (D a) = sqD b (constPt κ a) := by simp [D,disp,sqD,constPt]

@[simp] theorem mapU (κ : ℝ →+* L) (b : Plane L) (a : Plane ℝ) :
    eval₂Hom κ b (U a) = rad b (constPt κ a) := by simp only [U, rad, map_mul, map_sub, mapD, map_ofNat]

@[simp] theorem mapDen (κ : ℝ →+* L) (b : Plane L) (a g : Plane ℝ) :
    eval₂Hom κ b (den a g) = H (constPt κ a) (constPt κ g) b := by simp only [den, H, map_mul, mapD, map_ofNat]

@[simp] theorem mapTurn (κ : ℝ →+* L) (b : Plane L) (a : Plane ℝ) (i : Fin 2) :
    eval₂Hom κ b (turn (disp a) i) = turn (b - constPt κ a) i := by
  unfold turn; split <;> simp [disp,constPt]

theorem evalCoord (κ : ℝ →+* L) (a g : Plane ℝ) (b : Plane L) (r t : L)
    (hr : r*r = rad b (constPt κ a)) (ht : t*t = rad b (constPt κ g)) (i : Fin 2) :
    evalTwin (eval₂Hom κ b) r t (by simpa using hr) (by simpa using ht) (coord a g i) /
      eval₂Hom κ b (den a g) = output (constPt κ a) (constPt κ g) b r t i := by
  simp only [evalTwin_apply, coord, output, map_mul, eval₂Hom_C, mapD, mapTurn, mapDen, map_zero,
    zero_mul, add_zero, map_add, constPt]

private theorem comp_eval_C (κ : ℝ →+* L) (b : Plane L) :
    (eval₂Hom κ b).comp (C : ℝ →+* P) = κ := by ext; simp

/-- The zero of a test on the chosen outgoing point transfers to the input. -/
theorem elim_zero (κ : ℝ →+* L) (a g : Plane ℝ) (b : Plane L) (r t : L)
    (hr : r*r = rad b (constPt κ a)) (ht : t*t = rad b (constPt κ g))
    (hd : H (constPt κ a) (constPt κ g) b ≠ 0) (p : P)
    (hp : eval₂ κ (output (constPt κ a) (constPt κ g) b r t) p = 0) :
    eval₂Hom κ b (elim a g p) = 0 := by
  apply normPull_zero (eval₂Hom κ b) r t (by simpa using hr) (by simpa using ht) _ (by simpa using hd)
  simpa only [comp_eval_C, evalCoord κ a g b r t hr ht] using hp

/-- Generic outgoing pairs being algebraically independent certifies that `elim` is
nonzero. The four signed-root evaluations use the *same* generic input. -/
theorem elim_ne_zero [Algebra ℝ L] (a g : Plane ℝ) (b : Plane L) (r t : L)
    (hr : r*r = rad b (constPt (algebraMap ℝ L) a)) (ht : t*t = rad b (constPt (algebraMap ℝ L) g))
    (hd : H (constPt (algebraMap ℝ L) a) (constPt (algebraMap ℝ L) g) b ≠ 0)
    (hind : ∀ r' t' : L, r'*r' = rad b (constPt (algebraMap ℝ L) a) →
      t'*t' = rad b (constPt (algebraMap ℝ L) g) →
      AlgebraicIndependent ℝ (output (constPt (algebraMap ℝ L) a) (constPt (algebraMap ℝ L) g) b r' t'))
    {p : P} (hp : p ≠ 0) : elim a g p ≠ 0 := by
  let κ := algebraMap ℝ L
  apply normPull_ne_zero (eval₂Hom κ b) r t (by simpa [κ] using hr) (by simpa [κ] using ht)
    _ (by simpa [κ] using hd)
  intro s t' hs ht'
  have hs' : s*s = rad b (constPt κ a) := by simpa using hs
  have ht'' : t'*t' = rad b (constPt κ g) := by simpa using ht'
  simp only [comp_eval_C, evalCoord κ a g b s t' hs' ht'']
  exact ((algebraicIndependent_iff_injective_aeval.mp (hind s t' hs' ht'')).ne hp).trans_eq (map_zero _)
end Chart

/-- The squared-distance denominator is a nonzero *polynomial*, without any
positive-definiteness assumption on the eventual target of evaluation. -/
theorem D_ne_zero (a : Plane ℝ) : D a ≠ 0 := by
  intro h
  let b : Plane ℝ := ![a 0+1,a 1]
  have hh := congrArg (eval b) h
  simp [D, disp, b] at hh

theorem generic_sqD_ne_zero {L : Type*} [Field L] [Algebra ℝ L] (a : Plane ℝ) (b : Plane L)
    (hb : AlgebraicIndependent ℝ b) : sqD b (constPt (algebraMap ℝ L) a) ≠ 0 := by
  intro h
  apply D_ne_zero a (hb.eq_zero_of_aeval_eq_zero _ _)
  rwa [aeval_eq_eval₂Hom, mapD]

/-- The common test point where every signed-root branch can be checked. -/
abbrev Generic := AlgebraicClosure (FractionRing P)

def genericInput : Plane Generic := algebraMap P Generic ∘ X

theorem generic_indep : AlgebraicIndependent ℝ genericInput := by
  apply (algebraicIndependent_X (Fin 2) ℝ).map' (f:=IsScalarTower.toAlgHom ℝ P Generic)
  change Function.Injective (algebraMap P Generic)
  rw [IsScalarTower.algebraMap_eq P (FractionRing P) Generic]
  exact (algebraMap (FractionRing P) Generic).injective.comp (IsFractionRing.injective P _)

/-- Ready-to-use nonvanishing interface: the sole remaining premise is the
geometric dominance of every branch at independent input coordinates. -/
theorem elim_ne_zero_of_dominant (a g : Plane ℝ)
    (hind : ∀ (b : Plane Generic) (r t : Generic), AlgebraicIndependent ℝ b →
      r*r = rad b (constPt (algebraMap ℝ Generic) a) → t*t = rad b (constPt (algebraMap ℝ Generic) g) →
      AlgebraicIndependent ℝ (output (constPt (algebraMap ℝ Generic) a)
        (constPt (algebraMap ℝ Generic) g) b r t)) {p : P} (hp : p ≠ 0) : elim a g p ≠ 0 := by
  let b := genericInput
  let κ := algebraMap ℝ Generic
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (rad b (constPt κ a)) (n:=2) (by decide)
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (rad b (constPt κ g)) (n:=2) (by decide)
  apply elim_ne_zero a g b r t (by simpa [pow_two] using hr) (by simpa [pow_two] using ht) _
    (fun s t' => hind b s t' generic_indep) hp
  exact mul_ne_zero (mul_ne_zero (by norm_num) (generic_sqD_ne_zero a b generic_indep))
    (generic_sqD_ne_zero g b generic_indep)

theorem output_sign (a g b : Plane ℝ) (r t : ℝ) (hr : r*r = rad b a) (ht : t*t = rad b g)
    (hd : 0 < H a g b) (p : P) : sign (eval (output a g b r t) p) =
    decode (sign r) (sign t) (fun k => sign (eval b (test a g p k))) := by
  let κ := RingHom.id ℝ
  have har : constPt κ a = a := rfl
  have hgr : constPt κ g = g := rfl
  have hr' : r*r = eval₂Hom κ b (U a) := by simpa [har] using hr
  have ht' : t*t = eval₂Hom κ b (U g) := by simpa [hgr] using ht
  have h := signPull (eval₂Hom κ b) r t hr' ht' (den a g) (by simpa [har,hgr] using hd) (coord a g) p
  simp only [comp_eval_C, evalCoord κ a g b r t hr ht, har, hgr, κ, eval₂_id] at h
  exact h

end
end Erdos104.FoldedPolys
