import Submission.Proof.RectangleIncidenceClocks
import Submission.Proof.BoundedTransfer

/-! # Finite measured real fibers give algebraic readings

The variables not read may be completely free existential witnesses. The
bound is on the degree of the reading over the coefficient and anchor field;
it does not depend on the size of the finite continuum fiber. -/
namespace Audit104.RectangleIncidence
noncomputable section
open Set IntermediateField MvPolynomial Filter
open scoped Topology
variable {k ι : Type} [Field k] [Algebra k ℝ] [Fintype ι]

/-- A finite existential sign presentation of the *continuum* scalar relation.
`Lift` need not be irreducible, a graph, smooth, or closed. -/
structure Presentation (k ι : Type) [Field k] [Algebra k ℝ] (S : ℝ → ℝ → ℝ → Prop) where
  tests : Finset (MvPolynomial ι k)
  Lift : (ι → ℝ) → Prop
  stable : ∀ t u, Lift t → (∀ p ∈ tests, SignType.sign (aeval u p) = SignType.sign (aeval t p)) → Lift u
  X : ι
  Y : ι
  Z : ι
  presents : ∀ x y z, S x y z ↔ ∃ t, Lift t ∧ t X = x ∧ t Y = y ∧ t Z = z

/-- All three pair fibers, after projection to the measured real scalars. -/
structure FinitePairs (S : ℝ → ℝ → ℝ → Prop) : Prop where
  out : ∀ x y, {z | S x y z}.Finite
  left : ∀ y z, {x | S x y z}.Finite
  right : ∀ x z, {y | S x y z}.Finite

/-- Isolate the original reading topologically; transfer the sign condition
**with both anchors fixed**. We do not transfer the finite data lists. -/
theorem finite_reading_degree (P : Finset (MvPolynomial ι k)) (R : (ι → ℝ) → Prop)
    (hP : ∀ t u, R t → (∀ p ∈ P, SignType.sign (aeval u p) = SignType.sign (aeval t p)) → R u)
    (d : ℕ) (hd : ∀ p ∈ P, p.totalDegree ≤ d) (t : ι → ℝ) (ht : R t) (a b j : ι)
    (hf : {w | ∃ u, R u ∧ u a = t a ∧ u b = t b ∧ u j = w}.Finite) :
    let F := adjoin k {t a,t b}
    ∃ (E : IntermediateField F ℝ) (_ : FiniteDimensional F E),
      Module.finrank F E ≤ (2 * max (2 * max d 1) 4 + 1) ^ (Fintype.card ι + 1) ∧ t j ∈ E := by
  classical
  let F := adjoin k {t a,t b}
  let A : F := ⟨t a,subset_adjoin k _ (by simp)⟩
  let B : F := ⟨t b,subset_adjoin k _ (by simp)⟩
  let f := algebraMap k F
  let pa : MvPolynomial ι F := X a - C A
  let pb : MvPolynomial ι F := X b - C B
  let T := insert pa (insert pb (P.image (MvPolynomial.map f)))
  have deg (p) (hp : p ∈ T) : p.totalDegree ≤ max d 1 := by
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact (totalDegree_sub_C_le ..).trans ((totalDegree_X _).le.trans (le_max_right ..))
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact (totalDegree_sub_C_le ..).trans ((totalDegree_X _).le.trans (le_max_right ..))
    obtain ⟨p,hq,rfl⟩ := Finset.mem_image.mp hp
    exact (show (map f p).totalDegree ≤ p.totalDegree from Finset.sup_mono (support_map_subset ..)).trans ((hd p hq).trans (le_max_left ..))
  let bad := {w | ∃ u, R u ∧ u a = t a ∧ u b = t b ∧ u j = w} \ {t j}
  let U := (fun u : ι → ℝ ↦ u j) ⁻¹' badᶜ
  have hU : U ∈ 𝓝 t := ((hf.sdiff (t := {t j})).isClosed.isOpen_compl.preimage (continuous_apply j)).mem_nhds
    (fun h ↦ h.2 (mem_singleton _))
  obtain ⟨E,hE,u,hdeg,hu,hv,hsg⟩ := QuantTransfer.local_sign_transfer T _ deg t U hU
  have ha := hsg pa (Finset.mem_insert_self ..)
  have hb := hsg pb (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
  have ha' : u a = t a := by simpa [pa,A,sub_eq_zero] using ha
  have hb' : u b = t b := by simpa [pb,B,sub_eq_zero] using hb
  have lift : R u := hP t u ht fun p hp ↦ by
    have hh := hsg _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hp)))
    simpa only [f,aeval_map_algebraMap] using hh
  have eq : u j = t j := by by_contra hn; exact hu ⟨⟨u,lift,ha',hb',rfl⟩,hn⟩
  exact ⟨E,hE,hdeg,eq ▸ hv j⟩

/-- Algebraicity in all three orders follows from real fiber finiteness and
the presentation, not from a generic complex fiber condition. -/
theorem Presentation.corner {S : ℝ → ℝ → ℝ → Prop} (P : Presentation k ι S) (hf : FinitePairs S)
    {x y z : ℝ} (hs : S x y z) : Corner k x y z := by
  classical
  obtain ⟨t,ht,rfl,rfl,rfl⟩ := (P.presents ..).mp hs
  have read (a b j : ι) (h : {w | ∃ u, P.Lift u ∧ u a = t a ∧ u b = t b ∧ u j = w}.Finite) :
      t j ∈ acl k {t a,t b} := by
    obtain ⟨E,hE,_,hm⟩ := finite_reading_degree P.tests P.Lift P.stable
      (P.tests.sup totalDegree) (fun _ hp ↦ Finset.le_sup hp) t ht a b j h
    exact mem_acl.mpr <| IsAlgebraic.algHom E.val (IsAlgebraic.of_finite _ (⟨_,hm⟩ : E))
  constructor
  · apply read; apply (hf.out ..).subset; rintro w ⟨u,hu,ha,hb,hz⟩
    exact (P.presents ..).mpr ⟨u,hu,ha,hb,hz⟩
  · apply read; apply (hf.left ..).subset; rintro w ⟨u,hu,ha,hb,hz⟩
    exact (P.presents ..).mpr ⟨u,hu,hz,ha,hb⟩
  · apply read; apply (hf.right ..).subset; rintro w ⟨u,hu,ha,hb,hz⟩
    exact (P.presents ..).mpr ⟨u,hu,ha,hz,hb⟩

end
end Audit104.RectangleIncidence
