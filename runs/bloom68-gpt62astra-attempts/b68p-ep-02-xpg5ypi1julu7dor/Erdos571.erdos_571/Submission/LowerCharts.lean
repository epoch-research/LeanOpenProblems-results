import Submission.LowerPivot

/-! Polynomial charts for an arbitrary finite list of oriented incidences and tags.
No constraint on the orientations is built into a layout. -/
namespace E571.Lower
open MvPolynomial
noncomputable section

/-- A vertex has `q` head coordinates and `a` output coordinates. On the left,
both blocks are unrestricted. -/
abbrev Slot (q a : ℕ) := Fin q ⊕ Fin a
abbrev Input (q a : ℕ) := Slot q a ⊕ Fin q

def edgeInput {q a : ℕ} {R : Type} (x y : Slot q a → R) : Input q a → R :=
  Sum.elim x (fun k ↦ y (.inl k))

/-- The incidence choices and the tagged coordinates of all the selected strands. -/
structure Layout (N : Type) (q a e s : ℕ) where
  left : Fin e → N
  right : Fin e → N
  tag : Fin s → N
  coord : Slot q a
  deriving Fintype

variable {N R K : Type} {q a H e s : ℕ}

def Layout.inputs (J : Layout N q a e s) (pos : N → Slot q a → R) (i : Fin e) : Input q a → R :=
  edgeInput (pos (J.left i)) (pos (J.right i))

/-- Variables at the nodes, the nonpivot coefficients, and the one inverse determinant. -/
abbrev Vars (N : Type) (q a H e : ℕ) :=
  (N × Slot q a) ⊕ ((Fin a × Fin H × Fin e) ⊕ Unit)

def chart [CommRing R] (J : Layout N q a e s) (h : Fin (H+1))
    (x : Vars N q a H e → R) : Coef a H e ⊕ Fin s → R
  | .inl (j,k,l) =>
    let pos n m := x (.inl (n,m))
    recover h (J.inputs pos) (fun i ↦ pos (J.right i) (.inr j))
      (fun g m ↦ x (.inr (.inl (j,g,m)))) (x (.inr (.inr ()))) k l
  | .inr i => x (.inl (J.tag i,J.coord))

theorem map_chart [CommRing R] [CommRing K] (f : R →+* K) (J : Layout N q a e s)
    (h : Fin (H+1)) (x : Vars N q a H e → R) (o : Coef a H e ⊕ Fin s) :
    f (chart J h x o) = chart J h (f ∘ x) o := by
  rcases o with ⟨j,k,l⟩ | i
  · simp only [chart, map_recover]
    congr 3
    funext i k
    cases k <;> rfl
  · rfl

/-- The data that a list of strands in the graph must supply. -/
def Feasible [CommRing R] (N : Type) (q : ℕ) {a H e s : ℕ} (c : Coef a H e → R)
    (z : Fin s → R) : Prop :=
  ∃ (J : Layout N q a e s) (pos : N → Slot q a → R),
    Function.Injective (J.inputs pos) ∧
    (∀ i j, pos (J.right i) (.inr j) = value c (J.inputs pos i) j) ∧
    ∀ i, pos (J.tag i) J.coord = z i

theorem on_some_chart {p : ℕ} [Fact p.Prime]
    (hH : Fintype.card (Input q a) * e^2 ≤ H) (hp : H+1 ≤ p)
    (c : Coef a H e → ZMod p) (z : Fin s → ZMod p) (hf : Feasible N q c z) :
    ∃ (J : Layout N q a e s) (h : Fin (H+1)) (x : Vars N q a H e → ZMod p),
      chart J h x = Sum.elim c z := by
  obtain ⟨J, pos, hinj, hy, hz⟩ := hf
  obtain ⟨h, hh⟩ := separating_slope hH hp (J.inputs pos) hinj
  let A := blockMatrix h (J.inputs pos)
  have hd : A.det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hh
  let x : Vars N q a H e → ZMod p := Sum.elim (fun v ↦ pos v.1 v.2)
    (Sum.elim (fun v ↦ c (v.1,h.succAbove v.2.1,v.2.2)) (fun _ ↦ A.det⁻¹))
  refine ⟨J,h,x,funext ?_⟩
  rintro (⟨j,k,l⟩ | i)
  · exact congrFun (congrFun (recover_eq h (J.inputs pos) _ c j (fun i ↦ hy i j)
      A.det⁻¹ (inv_mul_cancel₀ hd)) k) l
  · exact hz i

/-- Uniform scalar width for any finite family of layouts on `N`. All coefficients
are chosen over the integers, before the prime or the candidate realizations. -/
theorem uniform_width (N : Type) [Fintype N] (q a H e s : ℕ)
    (hlt : Fintype.card (Vars N q a H e) < Fintype.card (Coef a H e) + s)
    (hH : Fintype.card (Input q a) * e^2 ≤ H) :
    ∃ (u : Coef a H e → ℤ) (D P : ℕ), ∀ (p : ℕ) [Fact p.Prime], P ≤ p →
      ∀ S : Finset (ZMod p), (∀ z : Fin s → ZMod p, Function.Injective z →
        (∀ i, z i ∈ S) → Feasible N q (fun j ↦ (u j : ZMod p)) z) → S.card ≤ D := by
  classical
  let V := Vars N q a H e
  let Cc := Coef a H e
  let ev := Fintype.equivFin V
  let ec := Fintype.equivFin Cc
  let I := Layout N q a e s × Fin (H+1)
  let Xv : V → MvPolynomial (Fin (Fintype.card V)) ℤ := fun v ↦ X (ev v)
  let f (i : I) (o : Fin (Fintype.card Cc) ⊕ Fin s) :=
    chart i.1 i.2 Xv (Sum.map ec.symm id o)
  obtain ⟨u,v,D,hv,hu⟩ := RootedPowerEliminant.specialize_charts f (fun _ ↦ hlt)
  refine ⟨u ∘ ec, D, max (H+1) (v.natAbs+1), ?_⟩
  intro p _ hp S hS
  have hpH := (le_max_left _ _).trans hp
  have hpv := (le_max_right _ _).trans hp
  have hvp : (v : ZMod p) ≠ 0 := by
    intro hvp
    have hd : p ∣ v.natAbs := Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hvp)
    have := Nat.le_of_dvd (Int.natAbs_pos.mpr hv) hd
    omega
  apply hu (ZMod p) hvp S
  intro z hz hzm
  obtain ⟨J,h,x,hx⟩ := on_some_chart hH hpH _ z (hS z hz hzm)
  let xx := x ∘ ev.symm
  let φ := (aeval xx : MvPolynomial (Fin (Fintype.card V)) ℤ →ₐ[ℤ] ZMod p).toRingHom
  have hφ : φ ∘ Xv = x := by funext i; simp [φ, Xv, xx]
  refine ⟨(J,h), xx, funext fun o ↦ ?_⟩
  change φ (chart J h Xv (Sum.map ec.symm id o)) = _
  rw [map_chart, hφ, hx]
  cases o <;> simp

end
end E571.Lower
