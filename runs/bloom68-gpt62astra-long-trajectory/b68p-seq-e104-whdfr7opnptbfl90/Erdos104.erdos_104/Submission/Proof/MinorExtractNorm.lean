import Submission.Proof.MixedMinorInputs

/-! # A single three-direction wall, independent of the sheets
Form three successive norms on the *free* plane. Private simple conics make
them faithful there. Specialization only uses the forward implication that a
zero on any actual branch kills its norm; no sheet symmetry at a mark. -/
namespace MinorExtract
open MixedMinor
noncomputable section

private theorem norm_degree {R : Type*} [CommRing R] (f : Filtration R) {a : R}
    (ha : f.B 4 a) {p : Quad a} {d : ℤ} (hp : (f.lift ha).B d p) : f.B (d+d) p.norm := by
  simp only [QuadraticAlgebra.norm_def,zero_mul,add_zero]
  exact f.sub (f.mul hp.1 hp.1) (f.mono (by omega) (f.mul (f.mul ha hp.2) hp.2))

private theorem norm_zero_at {R K : Type*} [CommRing R] [Field K] {a : R}
    (v : R →+* K) (g : K) (hg : g^2 = v a) (p : Quad a) (h : rootEval v g hg p = 0) : v p.norm = 0 := by
  change v p.re + g * v p.im = 0 at h
  simp only [QuadraticAlgebra.norm_def,zero_mul,add_zero,map_sub,map_mul,← hg]
  linear_combination (v p.re-g*v p.im)*h

set_option maxHeartbeats 1600000 in
/-- For **all** branches over a point outside `W` the individual determinant
is nonzero. The first three columns, even if collinear, suffice. -/
theorem direction_wall {K : Type*} [Field K] [CharZero K] (A : Fin 4 → Pt K)
    (sep : ∀ i j, i ≠ j → distSq (A i) (A j) ≠ 0) :
    ∃ W : Plane K, W ≠ 0 ∧ W.totalDegree ≤ 32 ∧ ∀ (P : Pt K) (g : Fin 4 → K),
      (∀ j, g j ^ 2 = atPt P (rad (A j))) → atPt P W ≠ 0 →
      triple (fun j => P.1-(A j).1) (fun j => P.2-(A j).2) g 0 1 2 ≠ 0 := by
  let q (j : Fin 4) := rad (A j)
  let b (i j : Fin 4) := bracket (fun k => dx (A k)) (fun k => dy (A k)) i j
  let f := planeFiltration K
  have bd (i j : Fin 4) : f.B 2 (b i j) := f.sub (f.mul (deg_dx _) (deg_dy _)) (f.mul (deg_dx _) (deg_dy _))
  have ind : Independent q := private_conics A fun i j eq => by
    by_contra ne; exact right_ne_zero_of_mul (sep i j ne) (sub_eq_zero.mpr eq)
  let R₁ := Quad (q 0)
  let q₁ (j : Fin 3) : R₁ := algebraMap (Plane K) R₁ (q j.succ)
  let f₁ := f.lift (deg_rad (A 0))
  have d₁ (j : Fin 3) : f₁.B 4 (q₁ j) := ⟨deg_rad _,f.zero _⟩
  have ind₁ : Independent q₁ := ind.next
  let _ : IsDomain R₁ := quad_domain ind.head
  let R₂ := Quad (q₁ 0)
  let q₂ (j : Fin 2) : R₂ := algebraMap R₁ R₂ (q₁ j.succ)
  let f₂ := f₁.lift (d₁ 0)
  have d₂ : f₂.B 4 (q₂ 0) := ⟨d₁ _,f₁.zero _⟩
  have ind₂ : Independent q₂ := ind₁.next
  let p : Quad (q₂ 0) := ⟨⟨⟨0,b 1 2⟩,⟨-b 0 2,0⟩⟩,⟨⟨b 0 1,0⟩,⟨0,0⟩⟩⟩
  have pd : (f₂.lift d₂).B 4 p :=
    ⟨⟨⟨f.zero _,bd _ _⟩,⟨f.neg (bd _ _),f.zero _⟩⟩,⟨⟨bd _ _,f.zero _⟩,⟨f.zero _,f.zero _⟩⟩⟩
  let W := p.norm.norm.norm
  have wd : f.B 32 W := norm_degree f (deg_rad (A 0)) (d := 16) (norm_degree f₁ (d₁ 0) (d := 8) (norm_degree f₂ d₂ (d := 4) pd))
  have wn : W ≠ 0 := by
    intro hz
    have z := norm_faithful ind₂.head p (norm_faithful ind₁.head _ (norm_faithful ind.head _ hz))
    have h := sep 0 1 (by decide)
    exact bracket_ne A (sub_ne_zero.mp (left_ne_zero_of_mul h)) (sub_ne_zero.mp (right_ne_zero_of_mul h))
      (congrArg (fun t : Quad (q₂ 0) => t.im.re.re) z)
  refine ⟨W,wn,by exact_mod_cast wd.resolve_left wn,?_⟩
  intro P g hg hw ht; apply hw
  let v := atPt P
  let v₁ := rootEval v (g 0) (hg 0)
  have h₁ (j : Fin 3) : g j.succ ^ 2 = v₁ (q₁ j) := by change _ = v (q j.succ) + g 0 * v 0; simpa using hg j.succ
  let v₂ := rootEval v₁ (g 1) (h₁ 0)
  have h₂ : g 2 ^ 2 = v₂ (q₂ 0) := by change _ = v₁ (q₁ 1) + g 1 * v₁ 0; simpa using h₁ 1
  apply norm_zero_at v (g 0) (hg 0)
  apply norm_zero_at v₁ (g 1) (h₁ 0)
  apply norm_zero_at v₂ (g 2) h₂
  change (v 0 + g 0*v (b 1 2) + g 1*(v (-b 0 2)+g 0*v 0)) +
    g 2*(v (b 0 1)+g 0*v 0 + g 1*(v 0 + g 0*v 0)) = 0
  simp only [v,b,bracket,map_sub,map_mul,map_neg,map_zero,atPt_dx,atPt_dy,mul_zero,add_zero,zero_add]
  unfold triple bracket at ht; linear_combination ht

end
end MinorExtract
