import Submission.Proof.StratWall
import Submission.Proof.StratRealProbe
import Submission.Proof.StratMasks

/-! .                                                     

                                                                                                
                                                                                                 
                                                                                            
                                                                                                
                                                                          -/

open Set Filter MvPolynomial Finset
open scoped Topology Classical
noncomputable section
namespace Erdos1083.Strat
namespace Block

variable {σ K : Type*} [CommRing K]

/-- .                                                                                    -/
def PatchAt (b : Block σ K) (ν : K →+* ℝ) (S : Set (σ → ℝ)) (x : σ → ℝ) :=
  (b.mapCoeff ν).ValidAt (eval x) ∧ S ∈ 𝓝[(b.mapCoeff ν).eqLocus] x

lemma PatchAt.mem {b : Block σ K} {ν : K →+* ℝ} {S : Set (σ → ℝ)} {x : σ → ℝ}
    (hx : b.PatchAt ν S x) : x ∈ S := mem_of_mem_nhdsWithin (s := (b.mapCoeff ν).eqLocus) hx.1.1 hx.2

lemma PatchAt.mono {b : Block σ K} {ν : K →+* ℝ} {S T : Set (σ → ℝ)} {x : σ → ℝ}
    (hx : b.PatchAt ν S x) (ht : S ⊆ T) : b.PatchAt ν T x := ⟨hx.1, mem_of_superset hx.2 ht⟩

/-- .                                                                                 -/
def ProjGE {σ : Type*} (S : Set (σ → ℝ)) (h : ℕ) :=
  ∃ j : Fin h ↪ σ, (interior ((fun x : σ → ℝ => x ∘ j) '' S)).Nonempty

def ProjLE {σ : Type*} (S : Set (σ → ℝ)) (h : ℕ) := ∀ k, ProjGE S k → k ≤ h

lemma PatchAt.projGE {n : ℕ} {b : Block (Fin n) K} {ν : K →+* ℝ} {S : Set (Fin n → ℝ)} {x : Fin n → ℝ}
    (hx : b.PatchAt ν S x) : ProjGE S (n-b.k) := by
  let j := b.freeEmbedding hx.1.injective
  refine ⟨j, x ∘ j, mem_interior_iff_mem_nhds.mpr ?_⟩
  exact hx.1.image_proj_mem_nhds j (b.range_freeEmbedding _) hx.2

/-- .                                                                                      
                                                                                -/
def SignControls (ν : K →+* ℝ) (T : Finset (MvPolynomial σ K)) (S : Set (σ → ℝ)) :=
  ∀ x ∈ S, ∀ y, (∀ p ∈ T, SignType.sign (eval₂ ν x p) = SignType.sign (eval₂ ν y p)) → y ∈ S

def sqTest (T : Finset (MvPolynomial σ K)) : MvPolynomial σ K := ∑ p ∈ T, p^2

lemma sqTest_degree {D : ℕ} {T : Finset (MvPolynomial σ K)} (hT : ∀ p ∈ T, p.totalDegree ≤ D) :
    (sqTest T).totalDegree ≤ 2*D := totalDegree_finsetSum_le fun p hp =>
  (totalDegree_pow p 2).trans (Nat.mul_le_mul_left 2 (hT p hp))

lemma sqTest_zero_iff (ν : K →+* ℝ) (T : Finset (MvPolynomial σ K)) (x : σ → ℝ) :
    eval₂ ν x (sqTest T) = 0 ↔ ∀ p ∈ T, eval₂ ν x p = 0 := by
  change eval₂Hom ν x (sqTest T) = 0 ↔ _
  simp only [sqTest,map_sum,map_pow,coe_eval₂Hom]
  simp [sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (eval₂ ν x i)]

/-- .                                                                                      -/
lemma zeroGerm_sqTest_iff (b : Block σ K) (ν : K →+* ℝ) (T : Finset (MvPolynomial σ K)) (x : σ → ℝ) :
    b.ZeroGerm {sqTest T} ν x ↔ b.ZeroGerm T ν x := by
  simp [ZeroGerm, eval_map, sqTest_zero_iff]

lemma eqnDegree_le_guard (b : Block σ K) (i : Fin b.k) : (b.eqn i).totalDegree ≤ b.guardedComplexity :=
  ((le_sup (f := fun j => (b.eqn j).totalDegree) (s := univ) (mem_univ i)).trans (le_max_right ..)).trans
    (le_max_left ..)

/-- .                                                                                     
                                                                                     -/
theorem cutDescription_finset [Fintype σ] (b : Block σ K) (Q : Finset (MvPolynomial σ K))
    (ν : K →+* ℝ) {D : ℕ} (hb : b.guardedComplexity ≤ D) (hQ : ∀ p ∈ Q, p.totalDegree ≤ D) :
    ∃ (Z : Finset (MvPolynomial σ K)) (L : List (Block σ K)),
      b.CutDescription {sqTest Q} ν (formatBound σ 1 (2*D)) Z L := by
  obtain ⟨Z,L,h⟩ := b.formatBound_spec (fun _ : Fin 1 => sqTest Q)
    (fun i => ((b.eqnDegree_le_guard i).trans hb).trans (by omega : D ≤ 2*D)) (fun _ => sqTest_degree hQ)
  simpa [tupleTests] using Exists.intro Z (Exists.intro L (h ν))

private lemma germ_imp_patch {b : Block σ K} {ν : K →+* ℝ} {T : Finset (MvPolynomial σ K)}
    {S : Set (σ → ℝ)} (ht : SignControls ν T S) {x : σ → ℝ} (hx : x ∈ S)
    (hr : (b.mapCoeff ν).ValidAt (eval x)) (hz : b.ZeroGerm (T.filter fun p => eval₂ ν x p = 0) ν x) :
    b.PatchAt ν S x := by
  refine ⟨hr, ?_⟩
  have hg (p) (hp : p ∈ T) : ∀ᶠ y in 𝓝[(b.mapCoeff ν).eqLocus] x,
      SignType.sign (eval₂ ν x p) = SignType.sign (eval₂ ν y p) := by
    by_cases he : eval₂ ν x p = 0
    · filter_upwards [hz] with y hy
      rw [he, ←eval_map, hy p (mem_filter.mpr ⟨hp,he⟩)]
    · have hcont : Continuous fun t : σ → ℝ => eval₂ ν t p := by simpa only [eval_map] using (MvPolynomial.map ν p).continuous_eval
      have h := (continuousAt_sign_of_ne_zero he).comp (f := fun t : σ → ℝ => eval₂ ν t p) hcont.continuousAt
      have he' := h.tendsto
      rw [nhds_discrete SignType,tendsto_pure] at he'
      exact (he'.mono (fun y hy => hy.symm)).filter_mono nhdsWithin_le_nhds
  filter_upwards [T.eventually_all.mpr hg] with y hy
  exact ht x hx y hy

/-- .                                                                                        
                                                                                      -/
def supportBound (σ : Type*) [Fintype σ] (D : ℕ) :=
  max D ((2^D) * (formatBound σ 1 (2*D)+1))

/-- .                                                                                      
                                                                                            
                                                                               -/
theorem exists_sign_patches [Fintype σ] (b : Block σ K) (ν : K →+* ℝ) (S : Set (σ → ℝ))
    (T : Finset (MvPolynomial σ K)) (ht : SignControls ν T S) {D : ℕ}
    (hb : b.guardedComplexity ≤ D) (hcard : T.card ≤ D) (hdeg : ∀ p ∈ T, p.totalDegree ≤ D) :
    ∃ L : Finset (Block σ K), L.card ≤ supportBound σ D ∧
      (∀ c ∈ L, b.k ≤ c.k ∧ Set.range b.eqn ⊆ Set.range c.eqn ∧ c.guardedComplexity ≤ supportBound σ D) ∧
      ∀ x ∈ S, (b.mapCoeff ν).ValidAt (eval x) → ∃ c ∈ L, c.PatchAt ν S x := by
  let F := formatBound σ 1 (2*D)
  choose Z l HL using fun q : T.powerset => b.cutDescription_finset q.val ν hb
    (fun p hp => hdeg _ (mem_powerset.mp q.2 hp))
  let L (q : T.powerset) := insert b (l q).toFinset
  have leF : F ≤ 2^D * (F+1) := by nlinarith [Nat.one_le_two_pow (n := D)]
  have hsize (q : T.powerset) : (L q).card ≤ F+1 :=
    (card_insert_le ..).trans (Nat.add_le_add_right ((List.toFinset_card_le _).trans (HL q).length_le) 1)
  refine ⟨univ.biUnion L,?_,?_,?_⟩
  · refine (card_biUnion_le.trans ((univ : Finset T.powerset).sum_le_card_nsmul _ _ (fun q _ => hsize q))).trans ?_
    simp only [card_univ,Fintype.card_coe,card_powerset,smul_eq_mul]
    exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hcard)).trans (le_max_right ..)
  · intro c hc
    obtain ⟨q,-,hc⟩ := mem_biUnion.mp hc
    rcases mem_insert.mp hc with rfl | hc
    · exact ⟨le_rfl,subset_rfl,hb.trans (le_max_left ..)⟩
    · have hc' := List.mem_toFinset.mp hc
      exact ⟨((HL q).rank c hc').1.le,(HL q).inherits c hc',
        ((HL q).child_complexity c hc').trans (leF.trans (le_max_right ..))⟩
  · intro x hx hr
    let q : T.powerset := ⟨T.filter (fun p => eval₂ ν x p = 0),mem_powerset.mpr (filter_subset ..)⟩
    have hzero : VanishAt {sqTest q.val} ν x := by
      simpa [VanishAt,eval_map,sqTest_zero_iff] using
        (show ∀ p ∈ q.val, eval₂ ν x p = 0 from fun p hp => (mem_filter.mp hp).2)
    have hmem (c : Block σ K) (hc : c ∈ L q) : c ∈ univ.biUnion L :=
      mem_biUnion.mpr ⟨q,mem_univ _,hc⟩
    rcases (HL q).dichotomy hr hzero with hh | ⟨c,hc,-,hv,hh⟩
    · exact ⟨b,hmem _ (mem_insert_self ..),germ_imp_patch ht hx hr ((b.zeroGerm_sqTest_iff ..).mp hh)⟩
    · exact ⟨c,hmem _ (mem_insert_of_mem (List.mem_toFinset.mpr hc)),germ_imp_patch ht hx hv
        ((c.zeroGerm_sqTest_iff ..).mp hh)⟩

end Block
end Erdos1083.Strat
end
