import Submission.ZariskiScalar2
import Submission.Zariski7

/-! Integral projective incidence profiles with one uniform residue threshold. -/
noncomputable section
namespace Erdos101.ProfileTransfer
open Function Set MvPolynomial Finset
open Erdos101.CharLift Erdos101.ZariskiScalar
universe u v
variable {σ τ : Type*} [Fintype τ]

/-- Points with precisely the vanishing tests indexed by `s`. -/
def testCell {F : Type*} [CommRing F] (p : τ → MvPolynomial σ ℤ) (s : Finset τ) : Set (σ → F) :=
  {x | ∀ i, aeval x (p i) = 0 ↔ i ∈ s}

private def testIdeal (p : τ → MvPolynomial σ ℤ) (s : Finset τ) : Ideal (MvPolynomial σ ℤ) :=
  Ideal.span (p '' (s : Set τ))
private noncomputable def testProd (p : τ → MvPolynomial σ ℤ) (s : Finset τ) : MvPolynomial σ ℤ := by
  classical exact ∏ i ∈ sᶜ, p i

private theorem testCell_iff {F : Type*} [CommRing F] [IsDomain F]
    (p : τ → MvPolynomial σ ℤ) (s : Finset τ) (x : σ → F) :
    x ∈ testCell p s ↔ (∀ q ∈ testIdeal p s, aeval x q = 0) ∧ aeval x (testProd p s) ≠ 0 := by
  classical
  have hideal : (∀ q ∈ testIdeal p s, aeval x q = 0) ↔ ∀ i ∈ s, aeval x (p i) = 0 := by
    change testIdeal p s ≤ RingHom.ker (aeval (R := ℤ) x).toRingHom ↔ _
    rw [testIdeal, Ideal.span_le]
    exact ⟨fun h i hi ↦ h ⟨i,hi,rfl⟩, by rintro h _ ⟨i,hi,rfl⟩; exact h i hi⟩
  rw [hideal, testProd, map_prod, prod_ne_zero_iff]
  exact ⟨fun h ↦ ⟨fun i hi ↦ (h i).mpr hi, fun i hi he ↦ (Finset.mem_compl.mp hi) ((h i).mp he)⟩,
    fun ⟨h,z⟩ i ↦ ⟨fun he ↦ by_contra (fun hn ↦ (z i (Finset.mem_compl.mpr hn)) he),h i⟩⟩

private theorem closure_admissible [Finite σ] (I : Ideal (MvPolynomial σ ℤ)) (f : MvPolynomial σ ℤ) :
    closure (admissible I f) = zeroLocus ℂ (vanishingIdeal ℂ (admissible I f)) := by
  classical
  let _ : Fintype σ := Fintype.ofFinite _
  let η := map (σ := σ) (algebraMap ℤ ℂ)
  have he (x : σ → ℂ) (p : MvPolynomial σ ℤ) : eval x (η p) = aeval x p :=
    MvPolynomial.aeval_map_algebraMap ℂ x p
  have h : {a : σ → ℂ | (∀ s ∈ η '' (I : Set (MvPolynomial σ ℤ)), eval a s = 0) ∧ eval a (η f) ≠ 0} = admissible I f := by
    ext a
    change (_ ∧ _) ↔ (∀ p ∈ I, aeval a p = 0) ∧ aeval a f ≠ 0
    simp only [Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, he]
    rfl
  rw [← h]
  exact Erdos101.Zariski7.closure_stratum _ _

/-- A single bound works for ALL models of a given list of tests, with no need
partitioning the applications by which tests happen to vanish. The residual output
belongs to the ordinary Euclidean closure of the exact generic vanishing profile. -/
theorem finite_tests [Finite σ] (p : τ → MvPolynomial σ ℤ) :
    ∃ N : ℕ, ∀ {R : Type u} [CommRing R] [IsDomain R] [CharZero R] {E : Type v} [Field E]
      (π : R →+* E) (y : σ → R), ringChar E = 0 ∨ N < ringChar E →
      ∃ x ∈ closure {a : σ → ℂ | ∀ i, aeval a (p i) = 0 ↔ aeval y (p i) = 0},
        ∀ i, aeval x (p i) = 0 ↔ aeval (π ∘ y) (p i) = 0 := by
  classical
  choose B hB using fun (s t : Finset τ) ↦ realize_residue.{u,v,_}
      (testIdeal p s) (testIdeal p t) (testProd p s) (testProd p t)
  let N := Finset.univ.sup fun st : Finset τ × Finset τ ↦ B st.1 st.2
  refine ⟨N, ?_⟩
  intro R _ _ _ E _ π y hc
  let s := Finset.univ.filter fun i ↦ aeval y (p i) = 0
  let t := Finset.univ.filter fun i ↦ aeval (π ∘ y) (p i) = 0
  have hs : y ∈ testCell p s := fun i ↦ by simp [s]
  have ht : π ∘ y ∈ testCell p t := fun i ↦ by simp [t]
  obtain ⟨x,hx,hI,hf⟩ := hB s t π y (hc.imp_right fun h ↦ lt_of_le_of_lt
      (Finset.le_sup (f := fun st : Finset τ × Finset τ ↦ B st.1 st.2) (Finset.mem_univ (s,t))) h)
    ((testCell_iff p s _).mp hs).1 ((testCell_iff p s _).mp hs).2
    ((testCell_iff p t _).mp ht).1 ((testCell_iff p t _).mp ht).2
  have hset : admissible (testIdeal p s) (testProd p s) =
      {a : σ → ℂ | ∀ i, aeval a (p i) = 0 ↔ aeval y (p i) = 0} := by
    ext a; change _ ∧ _ ↔ ∀ i, _
    rw [← testCell_iff]
    change (∀ i, _ ↔ _ ∈ s) ↔ _
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← closure_admissible] at hx
  exact ⟨x, hset ▸ hx, fun i ↦ ((testCell_iff p t x).mpr ⟨hI,hf⟩ i).trans (ht i).symm⟩

/-- Ordered square minors up through a chosen size. Repetitions are harmless; this
uniform list includes every square minor when `D=card columns`. -/
abbrev Minors (V d : Type*) (D : ℕ) := (r : Fin (D+1)) × (Fin r → V) × (Fin r → d)

def minor {V d A : Type*} [CommRing A] {D : ℕ} (M : V × d → A) (i : Minors V d D) : A :=
  Matrix.det (Matrix.of fun a b ↦ M (i.2.1 a, i.2.2 b))

/-- Agreements of every chosen minor, including one-by-one coordinate zero tests. -/
def Agrees {V d A B : Type*} [CommRing A] [CommRing B] (D : ℕ) (M : V × d → A) (N : V × d → B) : Prop :=
  ∀ i : Minors V d D, minor M i = 0 ↔ minor N i = 0

private def minorPoly {V d : Type*} {D : ℕ} (i : Minors V d D) : MvPolynomial (V × d) ℤ := minor X i

@[simp] private theorem eval_minorPoly {V d A : Type*} [CommRing A] {D : ℕ} (i : Minors V d D) (M : V × d → A) :
    aeval M (minorPoly i) = minor M i := by
  unfold minorPoly minor
  rw [AlgHom.map_det]
  congr 1
  ext j k
  exact MvPolynomial.aeval_X _ _

/-- The simultaneous exact-minor-profile output. A horizontal coordinate hyperplane in
any chart is also detected by the list as soon as `D≥1`. -/
theorem projective_profiles (V d : Type*) [Fintype V] [Fintype d] (D : ℕ) :
    ∃ N : ℕ, ∀ {A : Type u} [CommRing A] [IsDomain A] [CharZero A] {B : Type v} [Field B]
      (π : A →+* B) (M : V × d → A), ringChar B = 0 ∨ N < ringChar B →
      ∃ z ∈ closure {u : V × d → ℂ | Agrees D u M},
        Agrees D z (π ∘ M) := by
  classical
  simpa only [eval_minorPoly, Agrees] using finite_tests.{u,v,_,_} (minorPoly (V := V) (d := d) (D := D))

/-- Extract a prescribed minor size from the bounded list. -/
theorem Agrees.det_iff {V d A B : Type*} [CommRing A] [CommRing B] {D : ℕ}
    {M : V × d → A} {N : V × d → B} (h : Agrees D M N) {r : ℕ} (hr : r ≤ D) (a : Fin r → V) (b : Fin r → d) :
    Matrix.det (Matrix.of fun i j ↦ M (a i, b j)) = 0 ↔ Matrix.det (Matrix.of fun i j ↦ N (a i, b j)) = 0 := h ⟨⟨r, Nat.lt_succ_of_le hr⟩,a,b⟩

theorem Agrees.entry_iff {V d A B : Type*} [CommRing A] [CommRing B] {D : ℕ}
    {M : V × d → A} {N : V × d → B} (h : Agrees D M N) (hd : 1 ≤ D) (i : V) (j : d) :
    M (i,j) = 0 ↔ N (i,j) = 0 := by
  simpa [Matrix.det_fin_one] using h.det_iff hd (fun _ ↦ i) (fun _ ↦ j)

private theorem minor_scale {V d A : Type*} [CommRing A] {D : ℕ} (i : Minors V d D)
    (u : V → A) (v : d → A) (M : V × d → A) :
    minor (fun t ↦ u t.1 * M t * v t.2) i = (∏ j, u (i.2.1 j)) * minor M i * ∏ j, v (i.2.2 j) := by
  let m : Matrix (Fin i.1.val) (Fin i.1.val) A := Matrix.of fun r c ↦ M (i.2.1 r,i.2.2 c)
  have h : (Matrix.of fun r c ↦ u (i.2.1 r) * M (i.2.1 r, i.2.2 c) * v (i.2.2 c)) =
      Matrix.diagonal (u ∘ i.2.1) * m * Matrix.diagonal (v ∘ i.2.2) := by
    ext r c
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    rfl
  unfold minor
  rw [h]
  simp only [Matrix.det_mul, Matrix.det_diagonal]; rfl

private theorem agrees_scale {V d A : Type*} [Field A] (D : ℕ)
    (u : V → A) (hu : ∀ i, u i ≠ 0) (v : d → A) (hv : ∀ j, v j ≠ 0) (M : V × d → A) :
    Agrees D (fun t ↦ u t.1 * M t * v t.2) M := by
  intro i
  simp only [minor_scale, mul_eq_zero]
  have hu' : ∏ j, u (i.2.1 j) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j _ ↦ hu _)
  have hv' : ∏ j, v (i.2.2 j) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j _ ↦ hv _)
  tauto

/-- Collapse the complement of `x_h=0` to the `h`-axis, fixing each row at infinity. -/
def collapse {V d : Type*} (h : d) (z : V × d → ℂ) (a : V × d) : ℂ := by
  classical exact if z (a.1,h) = 0 then z a else if a.2 = h then 1 else 0

/-- Every ordinary-closure realization remains ordinarily approachable with its exact
*generic* matroid profile after collapse. Only diagonal column changes and scaling each
nonzero homogeneous row separately are used. -/
theorem collapse_mem {V d A : Type*} [CommRing A] {D : ℕ} {M : V × d → A} {z : V × d → ℂ}
    (hz : z ∈ closure {a | Agrees D a M}) (h : d) : collapse h z ∈ closure {a | Agrees D a M} := by
  classical
  let W : Set (V × d → ℂ) := {a | Agrees D a M}
  let g (s : ℂ) (t : V × d) := if z (t.1,h) = 0 then z t else
    if t.2 = h then 1 else (z (t.1,h))⁻¹ * z t * s
  have hg : Continuous g := continuous_pi fun i ↦ by
    dsimp [g]; split_ifs <;> fun_prop
  have hG : MapsTo g ({0}ᶜ : Set ℂ) (closure W) := by
    intro s hs
    have hn : s ≠ 0 := hs
    let u (i : V) := if z (i,h) = 0 then s⁻¹ else (z (i,h))⁻¹
    let v (c : d) := if c = h then (1 : ℂ) else s
    have hu (i) : u i ≠ 0 := by dsimp [u]; split_ifs <;> simp_all
    have hv (j) : v j ≠ 0 := by dsimp [v]; split_ifs <;> simp_all
    let f (y : V × d → ℂ) := fun t ↦ u t.1 * y t * v t.2
    have htf : MapsTo f W W := fun a ha j ↦ (agrees_scale D u hu v hv a j).trans (ha j)
    have hc : Continuous f := continuous_pi fun i ↦ by dsimp [f]; fun_prop
    have heq : g s = f z := by
      funext ⟨i,c⟩
      dsimp [f,g,u,v]
      split_ifs with hi hc hc <;> first | subst c; simp [*] | field_simp
    rw [heq]
    exact htf.closure hc hz
  have hz0 : (0:ℂ) ∈ closure ({0}ᶜ : Set ℂ) := by rw [closure_compl_singleton]; trivial
  have hgg := hG.closure hg hz0
  rw [closure_closure] at hgg
  convert hgg using 1
  funext i
  simp [collapse,g]

/-- Three-term homogeneous dependence over the four sites of a true line, in coordinates. -/
def FlatTriple {V d A : Type*} [CommRing A] (z : V × d → A) (e : Fin 4 → V) : Prop :=
  ∀ (i : Fin 3 → Fin 4) (c : Fin 3 → d), Matrix.det (Matrix.of fun a b ↦ z (e (i a),c b)) = 0

/-- Collapsing any straddling genuine line gives exactly TWO projective classes on its
sites, even in the one-outside / three-inside case. -/
theorem mixed_two_classes {V d : Type*} {z : V × d → ℂ} (h : d) (e : Fin 4 → V) (hf : FlatTriple z e)
    (hn : ∀ i, ∃ c, z (e i,c) ≠ 0) (hi : ∃ i, z (e i,h) = 0) (ho : ∃ i, z (e i,h) ≠ 0) :
    ∃ u v : d → ℂ, u h = 0 ∧ (∃ j, u j ≠ 0) ∧ v h = 1 ∧
      ∀ i, ∃ t : ℂ, t ≠ 0 ∧ (∀ j, collapse h z (e i,j) = t * (if z (e i,h) = 0 then u j else v j)) := by
  classical
  obtain ⟨i,hi⟩ := hi
  obtain ⟨o,ho⟩ := ho
  obtain ⟨c,hc⟩ := hn i
  refine ⟨fun j ↦ z (e i,j), fun j ↦ if j=h then 1 else 0, hi, ⟨c,hc⟩, by simp, ?_⟩
  intro w
  by_cases hw : z (e w,h) = 0
  · let t := z (e w,c) / z (e i,c)
    have ht (j) : z (e w,j) = t * z (e i,j) := by
      have hh := hf ![i,w,o] ![c,j,h]
      simp [Matrix.det_fin_three, hi, hw] at hh
      have hr : (z (e i,c) * z (e w,j) - z (e w,c) * z (e i,j)) * z (e o,h) = 0 := by
        linear_combination hh
      have hrel := sub_eq_zero.mp ((mul_eq_zero.mp hr).resolve_right ho)
      dsimp [t]
      field_simp
      linear_combination hrel
    have ht0 : t ≠ 0 := by
      obtain ⟨j,hj⟩ := hn w
      rintro hz
      exact hj (by rw [ht,hz,zero_mul])
    exact ⟨t,ht0, fun j ↦ by simpa [collapse,hw] using ht j⟩
  · exact ⟨1,one_ne_zero, fun j ↦ by simp [collapse,hw]⟩

open Classical in
/-- The approximation obtained by all preceding steps, in homogeneous coordinates: every
straddling true line has exactly the two specified classes in the *same* limiting matrix,
and the approaching matrices share all prescribed true minors. -/
theorem mixed_residue_sequence (V d : Type*) [Fintype V] [Fintype d] {D : ℕ} (hD : 3 ≤ D) :
    ∃ N : ℕ, ∀ {A : Type u} [CommRing A] [IsDomain A] [CharZero A] {B : Type v} [Field B]
      (π : A →+* B) (M : V × d → A) (h : d), ringChar B = 0 ∨ N < ringChar B →
      (∀ i : V, ∃ c, π (M (i,c)) ≠ 0) →
      ∃ (L : V × d → ℂ) (s : ℕ → (V × d → ℂ)),
        (∀ n, Agrees D (s n) M) ∧ Filter.Tendsto s Filter.atTop (nhds L) ∧
        ∀ e : Fin 4 → V, FlatTriple M e → (∃ i, π (M (e i,h)) = 0) → (∃ i, π (M (e i,h)) ≠ 0) →
          ∃ u v : d → ℂ, u h = 0 ∧ (∃ j, u j ≠ 0) ∧ v h = 1 ∧
            ∀ i, ∃ t : ℂ, t ≠ 0 ∧ (∀ j, L (e i,j) = t * (if π (M (e i,h)) = 0 then u j else v j)) := by
  obtain ⟨N,hN⟩ := projective_profiles.{u,v,_,_} V d D
  refine ⟨N, ?_⟩
  intro A _ _ _ B _ π M h hc hn
  obtain ⟨z,hz,hagr⟩ := hN π M hc
  obtain ⟨s, hs,ht⟩ := mem_closure_iff_seq_limit.mp (collapse_mem hz h)
  refine ⟨_,s,hs,ht,?_⟩
  intro e htr hi ho
  have he (i : Fin 4) (c : d) : z (e i,c) = 0 ↔ π (M (e i,c)) = 0 := hagr.entry_iff (by omega) _ _
  have hztr : FlatTriple z e := by
    intro j c
    apply (hagr.det_iff hD (e ∘ j) c).mpr
    have hpi := congrArg π (htr j c)
    rw [RingHom.map_det, map_zero] at hpi
    exact hpi
  have hm (i) : ∃ c, z (e i,c) ≠ 0 := by
    obtain ⟨c,hc⟩ := hn (e i)
    exact ⟨c, mt (he i c).mp hc⟩
  obtain ⟨a,ha⟩ := hi
  obtain ⟨b,hb⟩ := ho
  simpa only [he] using mixed_two_classes h e hztr hm ⟨a,(he a h).mpr ha⟩ ⟨b,mt (he b h).mp hb⟩

end Erdos101.ProfileTransfer
#print axioms Erdos101.ProfileTransfer.mixed_residue_sequence
