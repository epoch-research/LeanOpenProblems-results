import Submission.Proof.Work.GermGeneric6
import Submission.Proof.Work.GermSpaces

/-! # Uniform real local-germ pieces for polynomial tests -/
namespace Erdos1083.GermPartition6
open MvPolynomial Finset Filter RealRank GermSpaces RQE GermGeneric6
open scoped Topology
noncomputable section
variable {ι κ ρ : Type*} [Fintype ι] [Fintype κ]

/-- Fixed polynomial features (e.g. all monomials up to a fixed degree).
A query is an arbitrary real linear combination of the features. -/
abbrev Features (κ ι : Type*) := κ → MvPolynomial ι ℤ

def test (v : Features κ ι) (x : ι → ℝ) : Module.Dual ℝ (κ → ℝ) :=
  ∑ k, eval₂ (Int.castRingHom ℝ) x (v k) • LinearMap.proj k

omit [Fintype ι] in
lemma test_apply (v : Features κ ι) (x : ι → ℝ) (c : κ → ℝ) :
    test v x c = ∑ k, eval₂ (Int.castRingHom ℝ) x (v k) * c k := by
  simp [test,LinearMap.sum_apply]

def germ (v : Features κ ι) (S : Set (ι → ℝ)) (x : ι → ℝ) := germSpace S (test v) x

def code (v : Features κ ι) (S : Set (ι → ℝ)) (x : ι → ℝ) (e : κ × κ) : ℝ :=
  projectionCode (germ v S x) e.1 e.2

def codes (v : Features κ ι) (S : Set (ι → ℝ)) : Set (κ × κ → ℝ) := code v S '' S

def piece (v : Features κ ι) (S : Set (ι → ℝ)) (A : κ × κ → ℝ) : Set (ι → ℝ) :=
  {x | x∈S ∧ code v S x = A}

theorem countable_codes (v : Features κ ι) (S : Set (ι → ℝ)) : (codes v S).Countable := by
  have h := (countable_image_germCode S (test v)).image
    (fun A : Matrix κ κ ℝ ↦ fun e : κ × κ ↦ A e.1 e.2)
  rw [Set.image_image] at h
  exact h

private lemma germ_iff (v : Features κ ι) (S : Set (ι → ℝ)) (x : ι → ℝ) (c : κ → ℝ) :
    c ∈ germ v S x ↔ ∃ r : ℝ, 0 < r ∧ ∀ y : ι → ℝ,
      (∀ i : ι, -r < y i - x i ∧ y i - x i < r) → y ∈ S →
        ∑ k, eval₂ (Int.castRingHom ℝ) y (v k) * c k = 0 := by
  change {y | test v y c = 0} ∈ 𝓝[S] x ↔ _
  rw [Metric.mem_nhdsWithin_iff]
  apply exists_congr
  intro r
  apply and_congr_right
  intro hr
  simp only [Set.subset_def,Set.mem_inter_iff,Metric.mem_ball,dist_pi_lt_iff hr,
    Real.dist_eq,abs_lt,Set.mem_ofPred_eq,and_imp,test_apply]

omit [Fintype ι] in
private lemma code_iff (v : Features κ ι) (S : Set (ι → ℝ)) (x : ι → ℝ) (a : κ × κ → ℝ) :
    code v S x = a ↔ ∀ j, (fun i ↦ a (i,j)) ∈ germ v S x ∧ ∀ c : κ → ℝ,
      c ∈ germ v S x → (∑ i, c i * a (i,j)) = c j := by
  let A : Matrix κ κ ℝ := Matrix.of (fun i j ↦ a (i,j))
  change _ ↔ IsProjectionCode (· ∈ germ v S x) A
  rw [isProjectionCode_iff]
  exact ⟨fun he ↦ Matrix.ext (fun i j ↦ (congrFun he (i,j)).symm),
    fun hh ↦ funext fun e ↦ congrFun (congrFun hh e.1) e.2 |>.symm⟩

/-- Membership of a joint neighborhood-germ is definable while the entire input
set is still parametrized. -/
theorem germ_family (v : Features κ ι) {P : (ρ ⊕ ι → ℝ) → Prop}
    (hP : Semialgebraic (Int.castRingHom ℝ) P) : Semialgebraic (Int.castRingHom ℝ)
    (fun z : ρ ⊕ (ι ⊕ κ) → ℝ ↦ (z ∘ Sum.inr ∘ Sum.inr) ∈
      germ v (fiberSet P (z ∘ Sum.inl)) (z ∘ Sum.inr ∘ Sum.inl)) := by
  simp only [germ_iff,fiberSet,Set.mem_ofPred_eq, Function.comp_apply]
  real_semialgebraic [hP.preimage (Int.castRingHom ℝ)]

/-- Kind of piece is coded by the `κ × κ` orthogonal projection matrix. -/
theorem graph_family (v : Features κ ι) {P : (ρ ⊕ ι → ℝ) → Prop}
    (hP : Semialgebraic (Int.castRingHom ℝ) P) : Semialgebraic (Int.castRingHom ℝ)
    (fun z : (ρ ⊕ (κ × κ)) ⊕ ι → ℝ ↦
      z ∘ Sum.inr ∈ piece v (fiberSet P (z ∘ Sum.inl ∘ Sum.inl)) (z ∘ Sum.inl ∘ Sum.inr)) := by
  simp only [piece,Set.mem_ofPred_eq,code_iff,germ_iff,fiberSet,Function.comp_apply]
  real_semialgebraic [hP.preimage (Int.castRingHom ℝ)]

/-- A real zero locus on which the subspace label stays fixed is semialgebraic in
both the input-set code and the polynomial-subspace code. -/
def pieceFamily (v : Features κ ι) (P : (ρ ⊕ ι → ℝ) → Prop)
    (z : (ρ ⊕ (κ × κ)) ⊕ ι → ℝ) : Prop :=
  z ∘ Sum.inr ∈ piece v (fiberSet P (z ∘ Sum.inl ∘ Sum.inl)) (z ∘ Sum.inl ∘ Sum.inr)

theorem codes_family (v : Features κ ι) {P : (ρ ⊕ ι → ℝ) → Prop}
    (hP : Semialgebraic (Int.castRingHom ℝ) P) : Semialgebraic (Int.castRingHom ℝ)
      (operatorFamily P (codes v)) := by
  apply ((graph_family v hP).exBlockRight _).congr _
  intro z
  rfl

/-- From a fixed input format, both the number of pieces AND the format of each
piece are bounded in advance, uniformly over all real polynomial coefficients of
all queries, tests and labels. The polynomial feature list is fixed. -/
theorem uniform_pieces (v : Features κ ι) (n : ℕ) : ∃ N D : ℕ, ∀ S : Set (ι → ℝ),
    HasFormat (RingHom.id ℝ) S n → ∃ Z : Finset (κ × κ → ℝ),
      (codes v S) ⊆ ↑Z ∧ Z.card ≤ N ∧ ∀ A, HasFormat (RingHom.id ℝ) (piece v S A) D := by
  let h := Int.castRingHom ℝ
  have hu := semialgebraic_universal ι n
  have hc := codes_family v hu
  obtain ⟨C,HC⟩ := hc.uniform_projectDicts h
  obtain ⟨D,HD⟩ := (graph_family v hu).uniform_real_fiberDictionary h
  refine ⟨(C*C)^(Fintype.card (κ × κ)),D,?_⟩
  intro S hS
  obtain ⟨a,rfl⟩ := (hasFormat_iff_exists_code _ _ _).mp hS
  let V := fiberSet (universal ι n) a
  have HH : BoundedProjectionDicts ℝ (codes v V) C := HC ℝ (Int.castRingHom ℝ) (by ext; rfl) a
  have HH' (i : κ × κ) : BoundedDict ℝ (project (fun _ : ({i} : Finset (κ × κ)) ↦ i) (codes v V)) C C := by
    rw [← project_singleton_eq_const]; exact HH _
  obtain ⟨Z,hZ,hZ'⟩ := finset_cover_of_inactive_singletons HH'
    (singleton_not_active_of_countable (countable_codes v V))
  exact ⟨Z,hZ,hZ',fun A ↦ HD (Sum.elim a A)⟩

/-- All queries in a real polynomial feature space either vanish on an entire
piece or have zero trace of dimension strictly below the PARENT dimension.
The query and the piece's code need not be known at decomposition time. -/
theorem proper_or_full {n : ℕ} (v : Features κ ι) {S : Set (ι → ℝ)}
    (hS : HasFormat (RingHom.id ℝ) S n) (A : κ × κ → ℝ) (c : κ → ℝ) :
    (∀ x ∈ piece v S A, test v x c = 0) ∨
      (∀ J : Finset ι, dim S ≤ J.card → ¬ OpenProjection ({x | x∈piece v S A ∧ test v x c=0}) J) := by
  classical
  by_cases he : ∀ x ∈ piece v S A, test v x c=0
  · exact Or.inl he
  right
  obtain ⟨a,ha⟩ := (hasFormat_iff_exists_code _ _ _).mp hS
  let d := Sum.elim a c
  let K := PointField ℚ d
  have : Countable K := countable_pointField d
  let a' (i) : K := ⟨a i,IntermediateField.subset_adjoin _ _ ⟨Sum.inl i,rfl⟩⟩
  let c' (i) : K := ⟨c i,IntermediateField.subset_adjoin _ _ ⟨Sum.inr i,rfl⟩⟩
  have hK : HasFormat (algebraMap K ℝ) S n := (hasFormat_iff_exists_code _ _ _).mpr ⟨a',ha⟩
  have hK' : Semialgebraic (algebraMap K ℝ) S := by obtain ⟨T,hT⟩ := hK; exact ⟨T,hT.controls⟩
  let p : MvPolynomial ι K := ∑ i, (MvPolynomial.map (Int.castRingHom K) (v i)) * C (c' i)
  have hp (y : ι → ℝ) : aeval y p = test v y c := by
    simp only [p,map_sum,map_mul,eval₂Hom_C,test_apply,MvPolynomial.aeval_eq_eval₂Hom,eval₂Hom_map_hom,
      RingHom.ext_int ((algebraMap K ℝ).comp (Int.castRingHom K)) (Int.castRingHom ℝ)]
    rfl
  intro J hJ hO
  obtain ⟨_,⟨x,⟨⟨hx,hA⟩,hz⟩,rfl⟩,hgen⟩ := exists_independent (K := K) hO
  have hg := generic_zero_germ hK' p (fun j : J ↦ (j:ι)) hx (by simpa using hJ) hgen ((hp x).trans hz)
  have hm : c ∈ germ v S x := by
    change ∀ᶠ y in 𝓝[S] x, test v y c = 0
    simpa only [hp] using hg
  apply he
  intro y hy
  have hU : germ v S x = germ v S y := projectionCode_injective (Matrix.ext (fun i j ↦
    congrFun (hA.trans hy.2.symm) (i,j)))
  rw [hU] at hm
  exact eval_eq_zero_of_mem_germSpace hy.1 hm

/-- Every query either vanishes everywhere on the support or loses a dimension.
For a zero-dimensional support the second alternative says the trace is empty,
not the false strict comparison `dim ∅ < 0`. -/
def Clean (v : Features κ ι) (S : Set (ι → ℝ)) : Prop := ∀ c : κ → ℝ,
  (∀ x ∈ S, test v x c = 0) ∨ ∀ J : Finset ι, dim S ≤ J.card →
    ¬ OpenProjection {x | x∈S ∧ test v x c=0} J

/-- A bounded exact clean cover. Budget bounds cardinality, number of sign tests,
and maximum degree of each test. No special coefficient field is imposed. -/
def Covered (v : Features κ ι) (S : Set (ι → ℝ)) (O : ℕ) : Prop :=
  ∃ T : Finset (Set (ι → ℝ)), T.card ≤ O ∧ (∀ x, x∈S ↔ ∃ U∈T, x∈U) ∧
    ∀ U∈T, HasFormat (RingHom.id ℝ) U O ∧ Clean v U

omit [Fintype ι] in
private lemma format_mono (S : Set (ι → ℝ)) {a b : ℕ} (h : a≤b) (hs : HasFormat (RingHom.id ℝ) S a) :
    HasFormat (RingHom.id ℝ) S b := by
  obtain ⟨T,hT⟩ := hs
  exact ⟨T, hT.card_le.trans h, fun p hp ↦ (hT.degree_le p hp).trans h, hT.controls⟩

private lemma dim_mono {S T : Set (ι → ℝ)} (h : S ⊆ T) : dim S ≤ dim T :=
  Finset.sup_mono (active_mono h)

private lemma combine (v : Features κ ι) {S : Set (ι → ℝ)} {Z : Finset (κ × κ → ℝ)}
    {B D N : ℕ} (hn : Z.card ≤ N) (hZ : codes v S ⊆ ↑Z) (hd : ∀ A, HasFormat (RingHom.id ℝ) (piece v S A) D)
    (hh : ∀ A∈Z, ¬Clean v (piece v S A) → Covered v (piece v S A) B) :
    Covered v S (max (N*max B 1) (max D B)) := by
  classical
  let O := max (N*max B 1) (max D B)
  have hf (A) (ha : A∈Z) : ∃ U : Finset (Set (ι → ℝ)), U.card ≤ max B 1 ∧
      (∀ x, x∈piece v S A ↔ ∃ C∈U, x∈C) ∧ ∀ C∈U, HasFormat (RingHom.id ℝ) C O ∧ Clean v C := by
    by_cases h : Clean v (piece v S A)
    · refine ⟨{piece v S A},by simp,by simp,?_⟩
      simpa only [mem_singleton,forall_eq] using And.intro (format_mono _ (le_trans (le_max_left D B) (le_max_right ..)) (hd A)) h
    · obtain ⟨U,hu,hx,hc⟩ := hh A ha h
      exact ⟨U,hu.trans (le_max_left ..),hx,fun C hC ↦ ⟨format_mono _
        ((le_max_right D B).trans (le_max_right ..)) (hc C hC).1,(hc C hC).2⟩⟩
  choose U hU hcover hclean using (fun A : Z ↦ hf A A.property)
  let T := Finset.univ.biUnion U
  have hcard : T.card ≤ N * max B 1 := calc
    T.card ≤ ∑ A : Z, (U A).card := card_biUnion_le
    _ ≤ ∑ _ : Z, max B 1 := sum_le_sum (fun A _ ↦ hU A)
    _ ≤ _ := by simpa using Nat.mul_le_mul_right (max B 1) hn
  refine ⟨T,hcard.trans (le_max_left ..),?_,?_⟩
  · intro x
    constructor
    · intro hx
      let a := code v S x
      have ha : a ∈ Z := hZ ⟨x,hx,rfl⟩
      obtain ⟨C,hC,hx'⟩ := (hcover ⟨a,ha⟩ x).1 ⟨hx,rfl⟩
      exact ⟨C,mem_biUnion.mpr ⟨_,mem_univ _,hC⟩,hx'⟩
    · rintro ⟨C,hC,hx⟩
      obtain ⟨a,_,ha⟩ := mem_biUnion.mp hC
      exact ((hcover a x).2 ⟨C,ha,hx⟩).1
  · intro C hC
    obtain ⟨a,_,ha⟩ := mem_biUnion.mp hC
    exact hclean a C ha

/-- **Uniform proper/full decomposition in all real coordinate dimensions.**
Only the input format and feature list enter `O`. In particular the number of
queries is arbitrary; there is no bound on the heights of their coefficients. -/
theorem uniform_clean_cover (v : Features κ ι) (n : ℕ) : ∃ O, ∀ S : Set (ι → ℝ),
    HasFormat (RingHom.id ℝ) S n → Covered v S O := by
  have aux (h : ℕ) : ∀ n, ∃ O, ∀ S : Set (ι → ℝ), HasFormat (RingHom.id ℝ) S n → dim S ≤ h → Covered v S O := by
    induction h with
    | zero =>
      intro n
      obtain ⟨N,D,H⟩ := uniform_pieces v n
      refine ⟨max (N*max 0 1) (max D 0),?_⟩
      intro S hS hd
      obtain ⟨Z,hZ,hn,hm⟩ := H S hS
      apply combine v hn hZ hm
      intro A _ hA
      exact False.elim (hA (fun c ↦ (proper_or_full v hS A c).imp_right fun h J _ ↦ h J (by omega)))
    | succ h ih =>
      intro n
      obtain ⟨N,D,H⟩ := uniform_pieces v n
      obtain ⟨B,hB⟩ := ih D
      refine ⟨max (N*max B 1) (max D B),?_⟩
      intro S hS hd
      obtain ⟨Z,hZ,hn,hm⟩ := H S hS
      apply combine v hn hZ hm
      intro A _ hA
      apply hB _ (hm A)
      by_contra! h'
      exact hA (fun c ↦ (proper_or_full v hS A c).imp_right fun hp J hJ ↦ hp J (by omega))
  obtain ⟨O,H⟩ := aux (Fintype.card ι) n
  exact ⟨O,fun S hS ↦ H S hS (Finset.sup_le fun I _ ↦ Finset.card_le_univ I)⟩

/-- Uniform exact list of monomials needed for tests of total degree at most `d`. -/
def monomialFeatures (ι : Type*) [Fintype ι] (d : ℕ) : Features (exponents ι d) ι :=
  fun a ↦ monomial a.val 1

theorem test_coeffs {d : ℕ} (p : MvPolynomial ι ℝ) (hp : p.totalDegree ≤ d) (x : ι → ℝ) :
    test (monomialFeatures ι d) x (fun a : exponents ι d ↦ coeff a.val p) = eval x p := by
  classical
  have he : (∑ a : exponents ι d, monomial a.val (coeff a.val p)) = p := by
    rw [sum_coe_sort (exponents ι d) (fun d ↦ monomial d (coeff d p))]
    refine (sum_subset (s₁ := p.support) ?_ ?_).symm.trans p.as_sum.symm
    · exact fun a ha ↦ mem_exponents.mpr ((le_totalDegree ha).trans hp)
    · exact fun a _ h ↦ by simp [notMem_support_iff.mp h]
  conv_rhs => rw [← he,map_sum]
  simp only [test_apply,monomialFeatures,eval_monomial,eval₂_monomial,map_one,one_mul]
  exact sum_congr rfl (fun _ _ ↦ mul_comm ..)

/-- Full-vs-proper tests for every polynomial in the prescribed degree dictionary. -/
def PolyClean (d : ℕ) (S : Set (ι → ℝ)) : Prop := ∀ p : MvPolynomial ι ℝ, p.totalDegree ≤ d →
    (∀ x∈S, eval x p=0) ∨ (∀ J : Finset ι, dim S ≤ J.card → ¬OpenProjection {x | x∈S ∧ eval x p = 0} J)

/-- **Completely real bounded-format clean-cover theorem**, ready for cutting, including
positive-dimensional and zero-dimensional strips and an unrestricted finite input list.
`O` precedes the input set and ALL query coefficients. The support is covered exactly. -/
theorem uniform_polynomial_cover (ι : Type*) [Fintype ι] (n d : ℕ) : ∃ O : ℕ, ∀ S : Set (ι → ℝ),
    HasFormat (RingHom.id ℝ) S n → ∃ T : Finset (Set (ι → ℝ)), T.card ≤ O ∧
    (∀ x, x∈S ↔ ∃ U∈T, x∈U) ∧ ∀ U∈T, HasFormat (RingHom.id ℝ) U O ∧ PolyClean d U := by
  obtain ⟨O,H⟩ := uniform_clean_cover (monomialFeatures ι d) n
  refine ⟨O,?_⟩
  intro S hS
  obtain ⟨T,hcard,hcover,hclean⟩ := H S hS
  refine ⟨T,hcard,hcover,fun U hU ↦ ⟨(hclean U hU).1,fun p hp ↦ ?_⟩⟩
  exact (by simpa only [test_coeffs p hp] using (hclean U hU).2 (fun a ↦ coeff a.val p))

theorem PolyClean.test_or_drop {d : ℕ} {S : Set (ι → ℝ)} (hs : PolyClean d S) (hS : 0 < dim S)
    {p : MvPolynomial ι ℝ} (hp : p.totalDegree ≤ d) :
    (∀ x∈S, eval x p=0) ∨ dim {x | x∈S ∧ eval x p = 0} < dim S :=
  (hs p hp).imp_right (fun h ↦ by
    have hb : dim {x | x∈S ∧ eval x p=0} ≤ dim S - 1 := by
      apply Finset.sup_le
      intro J hJ
      have := mt (h J) (not_not.mpr (mem_active.mp hJ))
      omega
    omega)

end
end Erdos1083.GermPartition6
