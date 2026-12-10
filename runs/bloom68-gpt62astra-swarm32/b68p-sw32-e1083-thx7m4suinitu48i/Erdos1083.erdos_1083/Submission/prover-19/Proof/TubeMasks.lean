import FormalConjecturesUtil

/-! .                                                    

                                                                                             
                                                                                                 
                                                                                                
                                                                                      -/

open Set Filter MvPolynomial Finset
open scoped Topology Classical
noncomputable section
namespace Erdos1083.Strat

variable {A : Type*} [TopologicalSpace A] [NormalSpace A]

omit [NormalSpace A] in
private theorem closed_inter_of_clopen {K W T : Set A} (hk : IsClosed K) (hkw : K ⊆ W)
    (hT : IsClosed ((Subtype.val : W → A) ⁻¹' T)) : IsClosed (K ∩ T) := by
  obtain ⟨V,hV,hv⟩ := isClosed_induced_iff.mp hT
  have eq : K ∩ T = K ∩ V := by
    ext a
    constructor <;> rintro ⟨ha,ht⟩ <;> refine ⟨ha,?_⟩
    · have hz : (⟨a,hkw ha⟩ : W) ∈ Subtype.val ⁻¹' T := ht
      rwa [←hv] at hz
    · have hz : (⟨a,hkw ha⟩ : W) ∈ Subtype.val ⁻¹' V := ht
      rwa [hv] at hz
  rw [eq]
  exact hk.inter hV

private theorem separate_clopen {K W T : Set A} (hk : IsClosed K) (hkw : K ⊆ W)
    (hT : IsClopen ((Subtype.val : W → A) ⁻¹' T)) :
    SeparatedNhds (K ∩ T) (K ∩ Tᶜ) := by
  have hV := closed_inter_of_clopen hk hkw hT.1
  have hC := closed_inter_of_clopen hk hkw (T := Tᶜ) hT.compl.1
  exact normal_separation hV hC (Set.disjoint_left.mpr (fun _ hx hy => hy.2 hx.2))

variable {n : ℕ} {ι : Type*}

/-- .                                                                                         
                                                                                              -/
def TubeAmbient (n : ℕ) := ∀ (p : MvPolynomial (Fin n) ℝ) (X : Finset (Fin n → ℝ)),
  (∀ x ∈ X, eval x p ≠ 0) → (Set.InjOn (connectedComponentIn {x | eval x p ≠ 0}) X) →
    X.card ≤ (4*p.totalDegree + 4*n + 1)^n

def tubeMask (T : ι → Set (Fin n → ℝ)) (I : Finset ι) (x : Fin n → ℝ) := I.filter fun i => x ∈ T i

def maskPrice (n D : ℕ) := (4*(2+4*D)+4*n+1)^n

private def sqCoords (n : ℕ) : MvPolynomial (Fin n) ℝ := ∑ i : Fin n, X i ^ 2
private def sqEqns {k : ℕ} (f : Fin k → MvPolynomial (Fin n) ℝ) := ∑ i : Fin k, f i ^ 2

private theorem sqCoords_nonneg (x : Fin n → ℝ) : 0 ≤ eval x (sqCoords n) := by
  simp only [sqCoords,map_sum,map_pow,eval_X]
  exact sum_nonneg fun i _ => sq_nonneg _

private lemma isCompact_sqCoords (B : ℝ) : IsCompact {x : Fin n → ℝ | eval x (sqCoords n) ≤ B} := by
  let N : ℝ := |B|+1
  apply (isCompact_Icc (a := fun _ : Fin n => -N) (b := fun _ => N)).of_isClosed_subset
    (isClosed_le (sqCoords n).continuous_eval continuous_const)
  intro x (hx : eval x (sqCoords n) ≤ B)
  simp only [sqCoords,map_sum,map_pow,eval_X] at hx
  have h i : x i ^ 2 ≤ B := (single_le_sum (f := fun j : Fin n => x j ^ 2)
    (fun j _ => sq_nonneg _) (mem_univ i)).trans hx
  have h1 : B < N := (le_abs_self _).trans_lt (by simp [N])
  have h2 : 1 ≤ N := by simp [N]
  have hh (i : Fin n) : -N ≤ x i ∧ x i ≤ N := by
    have hi := h i
    constructor <;> nlinarith [sq_nonneg (x i + 1), sq_nonneg (x i - 1)]
  exact ⟨fun i => (hh i).1,fun i => (hh i).2⟩

/-- .                                                                                        
                                                                                             
                                                                                       -/
theorem card_clopen_masks {D k : ℕ} (H : TubeAmbient n) (f : Fin k → MvPolynomial (Fin n) ℝ)
    (g : MvPolynomial (Fin n) ℝ) (hf : ∀ i, (f i).totalDegree ≤ D) (hg : g.totalDegree ≤ D)
    (S : Finset (Fin n → ℝ)) (hS : ∀ x ∈ S, (∀ i, eval x (f i) = 0) ∧ eval x g ≠ 0)
    (I : Finset ι) (T : ι → Set (Fin n → ℝ))
    (hT : ∀ i ∈ I, IsClopen ((Subtype.val : {x : Fin n → ℝ | (∀ i, eval x (f i) = 0) ∧
        eval x g ≠ 0} → (Fin n → ℝ)) ⁻¹' T i)) :
    (S.image (tubeMask T I)).card ≤ maskPrice n D := by
  let mask := tubeMask T I
  obtain ⟨S',hS',hinj,himg⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn (f := mask) (S : Set (Fin n → ℝ))
    (S.image mask) (by rw [Finset.coe_image]; exact subset_rfl)
  suffices hcard : S'.card ≤ maskPrice n D by
    change (S.image mask).card ≤ _
    rwa [←himg,card_image_of_injOn hinj]
  let W := {x : Fin n → ℝ | (∀ i, eval x (f i) = 0) ∧ eval x g ≠ 0}
  let F := sqEqns f
  let B := 1 + ∑ x ∈ S', eval x (sqCoords n)
  have hB (x) (hx : x ∈ S') : eval x (sqCoords n) < B := by
    have := single_le_sum (f := fun x : Fin n → ℝ => eval x (sqCoords n))
      (fun x _ => sqCoords_nonneg x) hx
    dsimp only [B]; linarith
  have hh := S'.finite_toSet.isCompact.exists_forall_le' (f := fun x => (eval x g)^2)
    (g.continuous_eval.pow 2).continuousOn (fun x hx => sq_pos_of_ne_zero (hS x (hS' hx)).2)
  obtain ⟨v,hv,hvb⟩ := hh
  let η := v/2
  have hη : 0 < η := half_pos hv
  have hG (x) (hx : x ∈ S') : η < eval x g ^ 2 := (half_lt_self hv).trans_le (hvb x hx)
  let Cb := {x : Fin n → ℝ | eval x (sqCoords n) ≤ B} ∩ {x | η ≤ (eval x g)^2}
  have hC : IsCompact Cb := (isCompact_sqCoords B).inter_right
    (isClosed_le continuous_const (g.continuous_eval.pow 2))
  let K := Cb ∩ {x | eval x F = 0}
  have hK : IsClosed K := hC.isClosed.inter (isClosed_eq F.continuous_eval continuous_const)
  have heqF (x : Fin n → ℝ) : eval x F = 0 ↔ ∀ i, eval x (f i) = 0 := by
    simp [F,sqEqns,sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (eval x (f i))]
  have hF (x : Fin n → ℝ) : 0 ≤ eval x F := by
    simp only [F,sqEqns,map_sum,map_pow]; exact sum_nonneg fun i _ => sq_nonneg _
  have hkw : K ⊆ W := fun x hx => ⟨(heqF _).mp hx.2,fun hz => by
    have h : η ≤ (eval x g)^2 := hx.1.2
    simp only [hz,zero_pow (by decide : 2 ≠ 0)] at h
    exact hη.not_ge h⟩
  have hKS (x) (hx : x ∈ S') : x ∈ K :=
    ⟨⟨(hB x hx).le,(hG x hx).le⟩,(heqF x).mpr (hS x (hS' hx)).1⟩
  choose U V hu hv hKU hKV hd using fun i : I => separate_clopen hK hkw (hT i i.2)
  let O := ⋂ i : I, (U i ∪ V i)
  have hO : IsOpen O := isOpen_iInter_of_finite fun i => (hu i).union (hv i)
  have hKO : K ⊆ O := fun x hx => Set.mem_iInter.mpr (fun i => by
    by_cases h : x ∈ T i
    · exact Or.inl (hKU i ⟨hx,h⟩)
    · exact Or.inr (hKV i ⟨hx,h⟩))
  obtain ⟨δ,hδ,hδS⟩ := (hC.inter_right hO.isClosed_compl).exists_forall_le' F.continuous_eval.continuousOn
    (a := (0:ℝ)) (by intro x hx; exact lt_of_le_of_ne (hF x) fun h => hx.2 (hKO ⟨hx.1,h.symm⟩))
  let P : MvPolynomial (Fin n) ℝ := (C B - sqCoords n) * (g^2-C η) * (C δ-F)
  let L := {x | eval x P ≠ 0}
  have nz (x : Fin n → ℝ) : x ∈ L ↔ B - eval x (sqCoords n) ≠ 0 ∧
      (eval x g)^2-η ≠ 0 ∧ δ - eval x F ≠ 0 := by simp [L,P,and_assoc]
  have hSP (x) (hx : x ∈ S') : x ∈ L := (nz _).mpr
    ⟨(sub_pos.mpr (hB x hx)).ne',(sub_pos.mpr (hG x hx)).ne',
      (sub_pos.mpr (by rw [(hKS _ hx).2]; exact hδ)).ne'⟩
  have subO (x) (hx : x ∈ S') : connectedComponentIn L x ⊆ O := by
    let A := connectedComponentIn L x
    have hA : IsPreconnected A := isPreconnected_connectedComponentIn
    have xA : x ∈ A := mem_connectedComponentIn (hSP _ hx)
    have hz (z) (h : z ∈ A) := (nz _).mp (connectedComponentIn_subset L x h)
    intro y hy
    have h1 := hA.lt_of_ne (b := (0:ℝ)) (continuous_const.sub (sqCoords n).continuous_eval).continuousOn
      (fun z h => (hz z h).1) ⟨x,xA,sub_pos.mpr (hB _ hx)⟩ hy
    have h2 := hA.lt_of_ne (b := (0:ℝ)) ((g.continuous_eval.pow 2).sub continuous_const).continuousOn
      (fun z h => (hz z h).2.1) ⟨x,xA,sub_pos.mpr (hG _ hx)⟩ hy
    have h3 := hA.lt_of_ne (b := (0:ℝ)) (continuous_const.sub F.continuous_eval).continuousOn
      (fun z h => (hz z h).2.2) ⟨x,xA,sub_pos.mpr (show eval x F < δ by rw [(hKS _ hx).2]; exact hδ)⟩ hy
    by_contra hn
    exact (sub_pos.mp h3).not_ge (hδS y ⟨⟨(sub_pos.mp h1).le,(sub_pos.mp h2).le⟩,hn⟩)
  have coinc {x y} (hx : x ∈ S') (hy : y ∈ S') (he : connectedComponentIn L x = connectedComponentIn L y) :
      mask x = mask y := by
    have xA := mem_connectedComponentIn (hSP _ hx)
    have yA := he ▸ mem_connectedComponentIn (hSP _ hy)
    apply Finset.ext
    intro i
    simp only [mask,tubeMask,mem_filter]
    refine and_congr_right fun hi => ?_
    let j : I := ⟨i,hi⟩
    have H := (isPreconnected_connectedComponentIn (F := L) (x := x)).subset_or_subset (hu j) (hv j) (hd j)
      ((subO x hx).trans (Set.iInter_subset _ j))
    rcases H with h | h
    · have ht (z) (hz : z ∈ S') (hz' : z ∈ connectedComponentIn L x) : z ∈ T i := by
        by_contra hn; exact Set.disjoint_left.mp (hd j) (h hz') (hKV j ⟨hKS z hz,hn⟩)
      exact iff_of_true (ht x hx xA) (ht y hy yA)
    · have ht (z) (hz : z ∈ S') (hz' : z ∈ connectedComponentIn L x) : z ∉ T i := fun ht =>
        Set.disjoint_left.mp (hd j) (hKU j ⟨hKS z hz,ht⟩) (h hz')
      exact iff_of_false (ht x hx xA) (ht y hy yA)
  have hdeg1 : (sqCoords n).totalDegree ≤ 2 := totalDegree_finsetSum_le (fun i _ => by simp)
  have hdeg2 := (totalDegree_pow g 2).trans (Nat.mul_le_mul_left 2 hg)
  have hdeg3 : F.totalDegree ≤ 2*D := totalDegree_finsetSum_le fun i _ =>
    (totalDegree_pow (f i) 2).trans (Nat.mul_le_mul_left 2 (hf i))
  have hdeg : P.totalDegree ≤ 2+4*D := by
    have h1 := totalDegree_sub (C (σ := Fin n) B) (sqCoords n)
    have h2 := totalDegree_sub (g^2) (C η)
    have h3 := totalDegree_sub (C δ) F
    have h4 := totalDegree_mul (C B - sqCoords n) (g^2-C η)
    have h5 := totalDegree_mul ((C B - sqCoords n) * (g^2-C η)) (C δ-F)
    simp only [totalDegree_C,zero_le,max_eq_right,max_eq_left] at h1 h2 h3
    dsimp only [P]; omega
  apply (H P S' hSP (fun _ hx _ hy h => hinj hx hy (coinc hx hy h))).trans
  unfold maskPrice
  apply Nat.pow_le_pow_left
  omega

end Erdos1083.Strat
end
