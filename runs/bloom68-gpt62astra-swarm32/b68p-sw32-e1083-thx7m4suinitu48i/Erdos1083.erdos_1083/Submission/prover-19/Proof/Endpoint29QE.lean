import Submission.Proof.Endpoint29QEAtlas
import Submission.Proof.Work.RQEUniversal
import Submission.Proof.Work.RQETactic

/-! .                                                        

                                                                                        
                                                                                          
                                                                                   

                                                                                       
                                                                                        
                                                                                           
                                                                 
-/

open MvPolynomial Set Finset
open scoped Topology Classical
noncomputable section
namespace Erdos1083.Strat.Block
open RQE
universe u
variable {σ K : Type*} [CommRing K]

/-- .                                                                            -/
def patchSet (c : Block σ K) (ν : K →+* ℝ) (S : Set (σ → ℝ)) : Set (σ → ℝ) :=
  {x | c.PatchAt ν S x}

/-- .                                                                                      -/
theorem mem_patchSet_iff [Fintype σ] (c : Block σ K) (ν : K →+* ℝ) (S : Set (σ → ℝ)) (x : σ → ℝ) :
    x ∈ c.patchSet ν S ↔ (∀ j, eval₂ ν x (c.eqn j) = 0) ∧ eval₂ ν x c.minor ≠ 0 ∧
      ∃ ρ : ℝ, 0 < ρ ∧ ∀ y, (∀ j, eval₂ ν y (c.eqn j) = 0) → (∀ i, |y i - x i| < ρ) → y ∈ S := by
  have eqs (y : σ → ℝ) : y ∈ (c.mapCoeff ν).eqLocus ↔ ∀ j, eval₂ ν y (c.eqn j) = 0 := by
    change (∀ j, eval y (MvPolynomial.map ν (c.eqn j)) = 0) ↔ _
    simp only [eval_map]
  have box (y : σ → ℝ) {ρ : ℝ} (hr : 0 < ρ) : y ∈ Metric.ball x ρ ↔ ∀ i, |y i - x i| < ρ := by
    simp only [Metric.mem_ball, dist_pi_lt_iff hr, Real.dist_eq]
  change (c.mapCoeff ν).ValidAt (eval x) ∧ S ∈ 𝓝[(c.mapCoeff ν).eqLocus] x ↔ _
  rw [validAt_mapCoeff_iff, ValidAt, Metric.mem_nhdsWithin_iff]
  simp only [RingHom.comp_apply, eval_map]
  constructor
  · rintro ⟨⟨he, hg⟩, ρ, hr, h⟩
    exact ⟨he, hg, ρ, hr, fun y hy hxy => h ⟨(box y hr).mpr hxy, (eqs y).mpr hy⟩⟩
  · rintro ⟨he, hg, ρ, hr, h⟩
    exact ⟨⟨he, hg⟩, ρ, hr, fun y hy => h y ((eqs y).mp hy.2) ((box y hr).mp hy.1)⟩

/-- .                                                                               
                                                                                        -/
def patchTestBudget (n D : ℕ) : ℕ := max 1 (max (2*D) (n*D))

/-- .                                                                                   -/
abbrev PatchSlots (n D : ℕ) := Slots (Fin n) (patchTestBudget n D) ⊕
  (Slots (Fin n) (patchTestBudget n D) ⊕ Slots (Fin n) D)

private def boxQuery (E G S : Set (σ → ℝ)) (x : σ → ℝ) : Prop :=
  x ∈ E ∧ x ∈ G ∧ ∃ ρ : ℝ, 0 < ρ ∧ ∀ y ∈ E, (∀ i, |y i - x i| < ρ) → y ∈ S

/-- .                                                               -/
def patchQuery (n D : ℕ) (v : PatchSlots n D ⊕ Fin n → ℝ) : Prop :=
  boxQuery
    (fiberSet (universal (Fin n) (patchTestBudget n D)) (fun s => v (.inl (.inl s))))
    (fiberSet (universal (Fin n) (patchTestBudget n D)) (fun s => v (.inl (.inr (.inl s)))))
    (fiberSet (universal (Fin n) D) (fun s => v (.inl (.inr (.inr s))))) (v ∘ Sum.inr)

theorem semialgebraic_patchQuery (n D : ℕ) : Semialgebraic (Int.castRingHom ℝ) (patchQuery n D) := by
  unfold patchQuery boxQuery fiberSet
  real_semialgebraic [(semialgebraic_universal (Fin n) (patchTestBudget n D)).preimage (Int.castRingHom ℝ),
    (semialgebraic_universal (Fin n) D).preimage (Int.castRingHom ℝ)]

private theorem degree_pderiv_le (p : MvPolynomial σ K) (i : σ) : (pderiv i p).totalDegree ≤ p.totalDegree := by
  apply Finset.sup_le
  intro m hm
  have h : m + Finsupp.single i 1 ∈ p.support := mem_support_iff.mpr fun hz =>
    (mem_support_iff.mp hm) (by simp [coeff_pderiv, hz])
  have hle : (m + Finsupp.single i 1).degree ≤ p.totalDegree := le_totalDegree h
  change m.degree ≤ _
  simp only [map_add, Finsupp.degree_single] at hle
  omega

/-- .                                                                                    -/
theorem minor_degree_le {n D : ℕ} (c : Block (Fin n) K) (hc : ∀ j, (c.eqn j).totalDegree ≤ D) :
    c.minor.totalDegree ≤ n * D := by
  by_cases hinj : Function.Injective c.col
  · have hk : c.k ≤ n := by simpa using Fintype.card_le_of_injective c.col hinj
    rw [minor, Matrix.det_apply]
    apply totalDegree_finsetSum_le
    intro π _
    rw [Units.smul_def]
    refine (totalDegree_smul_le _ _).trans ((totalDegree_finsetProd _ _).trans ?_)
    refine (Finset.sum_le_sum (g := fun _ => D) ?_).trans ?_
    · exact fun i _ => (degree_pderiv_le _ _).trans (hc (π i))
    · simpa using Nat.mul_le_mul_right D hk
  · obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp hinj
    have hz : c.minor = 0 := Matrix.det_zero_of_column_eq hne (M := c.jac) (by simp [jac, hij])
    simp [hz]

private theorem singleton_dict (ν : K →+* ℝ) (p : MvPolynomial σ K) {F : Set (σ → ℝ)} {B : ℕ}
    (h1 : 1 ≤ B) (hd : p.totalDegree ≤ B)
    (h : ∀ x y, (eval₂ ν x p = 0 ↔ eval₂ ν y p = 0) → (x ∈ F ↔ y ∈ F)) :
    IsBoundedDictionary ν F B {p} := by
  refine ⟨by simpa using h1, by simpa using hd, fun x y hm => h x y ?_⟩
  simp only [← sign_eq_zero_iff (a := eval₂ ν x p), hm p (Finset.mem_singleton_self p), sign_eq_zero_iff]

/-- .                                                                              -/
theorem exists_patch_code {n D : ℕ} (ν : K →+* ℝ) (c : Block (Fin n) K)
    {S : Set (Fin n → ℝ)} {T : Finset (MvPolynomial (Fin n) K)}
    (hc : ∀ j, (c.eqn j).totalDegree ≤ D) (hS : IsBoundedDictionary ν S D T) :
    ∃ a : PatchSlots n D → K, fiberSet (patchQuery n D) (ν ∘ a) = c.patchSet ν S := by
  let Q := Finset.univ.image c.eqn
  let E : Set (Fin n → ℝ) := {x | ∀ j, eval₂ ν x (c.eqn j) = 0}
  let G : Set (Fin n → ℝ) := {x | eval₂ ν x c.minor ≠ 0}
  have eqs (x : Fin n → ℝ) : eval₂ ν x (sqTest Q) = 0 ↔ x ∈ E := by simp [sqTest_zero_iff, Q, E]
  have hQ : (sqTest Q).totalDegree ≤ 2*D := by
    apply sqTest_degree
    intro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    exact hc i
  have h1 : 1 ≤ patchTestBudget n D := le_max_left ..
  obtain ⟨a, ha⟩ := (singleton_dict ν (sqTest Q) h1 (hQ.trans ((le_max_left ..).trans (le_max_right ..)))
    (fun x y h => (eqs x).symm.trans (h.trans (eqs y)))).exists_code
  obtain ⟨b, hb⟩ := (singleton_dict (F := G) ν c.minor h1
    ((c.minor_degree_le hc).trans ((le_max_right ..).trans (le_max_right ..))) (fun _ _ h => not_congr h)).exists_code
  obtain ⟨s, hs⟩ := hS.exists_code
  refine ⟨Sum.elim a (Sum.elim b s), ?_⟩
  ext x
  change boxQuery (fiberSet _ (ν ∘ a)) (fiberSet _ (ν ∘ b)) (fiberSet _ (ν ∘ s)) x ↔ _
  rw [ha, hb, hs]
  exact (c.mem_patchSet_iff ν S x).symm

/-- .                                                                                    
                                                            -/
theorem uniform_patchDictionary (n D : ℕ) :
    ∃ B : ℕ, ∀ (K : Type u) [CommRing K] (ν : K →+* ℝ) (c : Block (Fin n) K)
      (S : Set (Fin n → ℝ)) (T : Finset (MvPolynomial (Fin n) K)),
      (∀ j, (c.eqn j).totalDegree ≤ D) → IsBoundedDictionary ν S D T →
      ∃ U, IsBoundedDictionary ν (c.patchSet ν S) B U := by
  obtain ⟨B, hB⟩ := (semialgebraic_patchQuery n D).uniform_fiberDictionary (Int.castRingHom ℝ)
  refine ⟨B, fun K _ ν c S T hc hS => ?_⟩
  obtain ⟨a, ha⟩ := exists_patch_code ν c hc hS
  rw [← ha]
  exact hB K (Int.castRingHom K) ν (RingHom.ext_int ..) a

/-- .                                                                                  
                                                                        -/
theorem uniform_patchQF (n D : ℕ) :
    ∃ φ : Formula ℤ (PatchSlots n D ⊕ Fin n), φ.IsQF ∧
      ∀ (K : Type u) [CommRing K] (ν : K →+* ℝ) (c : Block (Fin n) K)
        (S : Set (Fin n → ℝ)), (∀ j, (c.eqn j).totalDegree ≤ D) → HasFormat ν S D →
        ∃ a : PatchSlots n D → K, ∀ x, c.PatchAt ν S x ↔ φ.Realize (Int.castRingHom ℝ) (Sum.elim (ν ∘ a) x) := by
  obtain ⟨φ, hqf, he⟩ := (semialgebraic_iff_qfFormula _).mp (semialgebraic_patchQuery n D)
  refine ⟨φ, hqf, fun K _ ν c S hc ⟨T, hT⟩ => ?_⟩
  obtain ⟨a, ha⟩ := exists_patch_code ν c hc hT
  exact ⟨a, fun x => ((Set.ext_iff.mp ha x).symm).trans (he _)⟩

/-- .                                                                                 
                                                            -/
theorem PatchAt.openProjection_compl {n : ℕ} {c : Block (Fin n) K} {ν : K →+* ℝ}
    {S : Set (Fin n → ℝ)} {x : Fin n → ℝ} (hx : c.PatchAt ν S x) :
    RealRank.OpenProjection S (Finset.univ.image c.col)ᶜ := by
  let j := c.freeEmbedding hx.1.injective
  have hj : Finset.univ.map j = (Finset.univ.image c.col)ᶜ := by
    ext i
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_compl, Finset.mem_image]
    change i ∈ Set.range j ↔ i ∈ (Set.range c.col)ᶜ
    rw [c.range_freeEmbedding hx.1.injective]
  rw [← hj]
  exact openProjection_map_univ j ⟨x ∘ j, mem_interior_iff_mem_nhds.mpr
    (hx.1.image_proj_mem_nhds j (c.range_freeEmbedding _) hx.2)⟩

/-- .                                                                                 
                                                                                  -/
theorem uniform_supportAtlas (n D : ℕ) :
    ∃ B : ℕ, ∀ (K : Type u) [CommRing K] (ν : K →+* ℝ) (b : Block (Fin n) K)
      (S : Set (Fin n → ℝ)), b.guardedComplexity ≤ D → HasFormat ν S D →
      ∃ L, SupportAtlas b ν S (supportBound (Fin n) D) L ∧
        ∀ c ∈ L, HasFormat ν (c.patchSet ν S) B := by
  let F := supportBound (Fin n) D
  have hDF : D ≤ F := le_max_left ..
  obtain ⟨B, H⟩ := uniform_patchDictionary n F
  refine ⟨B, fun K _ ν b S hb ⟨T, hT⟩ => ?_⟩
  obtain ⟨L, ha⟩ := b.exists_supportAtlas ν hT hb
  have hs : IsBoundedDictionary ν S F T := ⟨hT.card_le.trans hDF,
    fun p hp => (hT.degree_le p hp).trans hDF, hT.controls⟩
  exact ⟨L, ha, fun c hc => H K ν c S T (fun j => (c.eqnDegree_le_guard j).trans (ha.complexity_le c hc)) hs⟩

/-- .                                          -/
theorem semialgebraic_patchSet {n : ℕ} (c : Block (Fin n) K) (ν : K →+* ℝ) {S : Set (Fin n → ℝ)}
    (hS : Semialgebraic ν (· ∈ S)) : Semialgebraic ν (· ∈ c.patchSet ν S) := by
  obtain ⟨T, hT⟩ := hS
  let D := max c.guardedComplexity (max T.card (T.sup totalDegree))
  have ht : IsBoundedDictionary ν S D T := ⟨(le_max_left ..).trans (le_max_right ..),
    fun p hp => (Finset.le_sup hp).trans ((le_max_right ..).trans (le_max_right ..)), hT⟩
  obtain ⟨_, H⟩ := uniform_patchDictionary n D
  obtain ⟨_, hU⟩ := H K ν c S T (fun j => (c.eqnDegree_le_guard j).trans (le_max_left ..)) ht
  exact hU.semialgebraic

end Erdos1083.Strat.Block
end
