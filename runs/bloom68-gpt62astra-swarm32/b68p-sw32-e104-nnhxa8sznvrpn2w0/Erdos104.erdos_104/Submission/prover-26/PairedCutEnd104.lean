import Submission.PairedCut104
import Submission.PairedThree104

/-! Endpoint transfers for the field fork on actual paired twinned centers.
The same mark sample is used for all three roles. No hypothesis of a single
polynomial valid on the entire ambient plane or for all stages is made. -/
namespace Erdos104.PairedCut
open Filter Set DenseSampling PacketGerm SupportBootstrap
open scoped ComplexConjugate EuclideanGeometry
noncomputable section

variable {I : Type*} {n : I → ℕ} {U : Ultrafilter I} {V : Ultrafilter (I × ℝ²)}
  {w : I → Finset ℝ²} {hN : ∀ᶠ i in U, 0 < (n i)^2}

/-- Ordinary two coordinates into the genuine Euclidean real plane. -/
def cd (p : ℝ²) : ℂ := ⟨p 0,p 1⟩

def zs (p : I → ℝ² → ℝ²) (x : I × ℝ²) : ℂ := cd (p x.1 x.2)

/-- All roles simultaneously concentrate above the *original quadratic scale*
when all three split pairs are dependent in one co-dense sample. -/
theorem joint_support (hV : ↑V ≤ coDense U (fun i => (n i)^2) w hN)
    (p : I → Fin 3 → ℝ² → ℝ²) (H : Set (I × ℝ²)) (hh : H ∈ V) :
    letI := pullAlgebra (C := ℂ) Prod.fst (tendsto_fst hV)
    (∀j, ¬ AlgebraicIndependent (K U ℂ) (split V (zs (fun i => p i j)))) →
      ∃ D k : ℕ, ∀ᶠ i in U, ∃ S ⊆ w i, n i^2 ≤ k*S.card ∧ (∀e∈S,(i,e) ∈ H) ∧
        ThreeSupportedOn D S (p i) := joint_cut hV (fun j => zs (fun i => p i j)) H hh

/-- The mark measure contradicts any genuine three-supported estimate at either
picture; all side conditions may be imposed only eventually in the stage. -/
theorem exclude_joint_of_bound (hV : ↑V ≤ coDense U (fun i => (n i)^2) w hN)
    (p : I → Fin 3 → ℝ² → ℝ²) (H : Set (I × ℝ²)) (hh : H ∈ V)
    (sparse : ∀ D k : ℕ, ∀ᶠ i in U, ∀ S ⊆ w i, (∀e∈S,(i,e) ∈ H) →
      ThreeSupportedOn D S (p i) → k*S.card ≤ n i^2) :
    letI := pullAlgebra (C := ℂ) Prod.fst (tendsto_fst hV)
    ¬ ∀j, ¬ AlgebraicIndependent (K U ℂ) (split V (zs (fun i => p i j))) := by
  let := pullAlgebra (C := ℂ) Prod.fst (tendsto_fst hV)
  intro ha
  obtain ⟨D,k,hcut⟩ := joint_support hV p H hh ha
  have comb := (hN.and (hcut.and (sparse D (k+1)))).exists
  obtain ⟨i,hn,⟨S,hS,hc,hH,hF⟩,hs⟩ := comb
  have le := hs S hS hH hF
  have pos : 0 < S.card := by by_contra! z; rw [Nat.eq_zero_of_le_zero z,mul_zero] at hc; omega
  rw [Nat.add_mul,one_mul] at le
  omega

/-- Output in exactly the two remaining ranks of the f579 sampler. The sample only
has to put full mass on `a≠twin c` and `b≠twin c`, NOT force these at every site. -/
theorem guests_dominant (three : ThreeEstimate) (grow : Tendsto n U atTop)
    (m : I → CleanTwin.Marks) (hV : ↑V ≤ coDense U (fun i => (n i)^2) w hN)
    (hs : ∀ᶠ i in U, w i ⊆ (m i).sites) (budget : ∀ᶠ i in U, (m i).Budget (n i))
    (proper : ∀ᶠ i in U, (m i).Proper)
    (opp : ∀ᶠ i in U, Set.InjOn (fun q => (m i).a q + (m i).b q - q) (↑(w i)))
    (distinct : ∀ᶠ j : I × ℝ² in V, let M := m j.1; let d := M.twin (M.c j.2)
      M.a j.2 ≠ d ∧ M.b j.2 ≠ d) :
    letI := pullAlgebra (C := ℂ) Prod.fst (tendsto_fst hV)
    let dom (p : I → ℝ² → ℝ²) := AlgebraicIndependent (K U ℂ) (split V (zs p))
    ¬ dom (fun i => (m i).a) → ¬ dom (fun i => (m i).b) →
      dom (fun i => (m i).c) ∧ dom (fun i => (m i).twin ∘ (m i).c) := by
  let := pullAlgebra (C := ℂ) Prod.fst (tendsto_fst hV)
  dsimp only
  intro ha hb
  let H : Set (I × ℝ²) := {j | let M := m j.1; let d := M.twin (M.c j.2); M.a j.2 ≠ d ∧ M.b j.2 ≠ d}
  have hH : H ∈ V := distinct
  constructor
  · by_contra hc
    apply exclude_joint_of_bound hV (fun i => ![(m i).a,(m i).b,(m i).c]) H hH ?_ ?_
    · intro D k
      filter_upwards [grow (three D k),hs,budget,proper] with i ht hsub hn hp
      intro S hS _ hF
      exact bound_three_abc ht (m i) hn hp (hS.trans hsub) hF
    · intro t; fin_cases t
      · exact ha
      · exact hb
      · exact hc
  · by_contra hc
    apply exclude_joint_of_bound hV (fun i => ![(m i).a,(m i).b,(m i).twin ∘ (m i).c]) H hH ?_ ?_
    · intro D k
      filter_upwards [grow (three D k),hs,budget,opp] with i ht hsub hn hi
      intro S hS hhd hF
      exact bound_three_ab_twin ht (m i) hn (hS.trans hsub) (hi.mono hS) hhd hF
    · intro t; fin_cases t
      · exact ha
      · exact hb
      · exact hc

/-- A common complex split-line equation yields one honest *real* affine line.
If the real-part equation is trivial we use the imaginary part instead. No fixed
nonvertical chart or assumption on `u.re` is needed. -/
theorem splitline_span (u v : ℂ) : ∃ x y : ℝ², x ≠ y ∧ ∀ p : ℝ²,
    conj (cd p) = u * cd p + v → p ∈ line[ℝ,x,y] := by
  let pt (a b : ℝ) := (WithLp.toLp 2 ![a,b] : ℝ²)
  by_cases h : u.re=1
  · let x := pt 0 (-v.im/2)
    let y := pt 1 (-(u.im+v.im)/2)
    have ne : x ≠ y := fun he => zero_ne_one (congrArg (fun a : ℝ² => a 0) he)
    refine ⟨x,y,ne,?_⟩; intro p hp
    have e := congrArg Complex.im hp
    change -p 1=u.re*p 1+u.im*p 0+v.im at e
    rw [h] at e
    convert AffineMap.lineMap_mem_affineSpan_pair (p 0) x y using 1
    rw [AffineMap.lineMap_apply_module]
    apply PiLp.ext; intro j; fin_cases j
    · change p 0 = (1-p 0)*0+(p 0)*1; ring
    · change p 1 = (1-p 0)*(-v.im/2)+(p 0)*(-(u.im+v.im)/2); nlinarith only [e]
  · have hn : 1-u.re≠0 := sub_ne_zero.mpr (Ne.symm h)
    let x := pt (v.re/(1-u.re)) 0
    let y := pt ((v.re-u.im)/(1-u.re)) 1
    have ne : x ≠ y := fun he => zero_ne_one (congrArg (fun a : ℝ² => a 1) he)
    refine ⟨x,y,ne,?_⟩; intro p hp
    have e := congrArg Complex.re hp
    change p 0=u.re*p 0-u.im*p 1+v.re at e
    convert AffineMap.lineMap_mem_affineSpan_pair (p 1) x y using 1
    rw [AffineMap.lineMap_apply_module]
    apply PiLp.ext; intro j; fin_cases j
    · change p 0 = (1-p 1)*(v.re/(1-u.re))+(p 1)*((v.re-u.im)/(1-u.re))
      field_simp [hn]; nlinarith only [e]
    · change p 1 = (1-p 1)*0+(p 1)*1; ring

/-- Two genuine endpoint roles on the *same* moving split line give actual
positive quadratic mass on one real affine line, ready for the finite same-line
bound. There is no real specialization of an abstract field embedding here. -/
theorem same_line_mass (a b : I → ℝ² → ℝ²) (hV : ↑V ≤ coDense U (fun i => (n i)^2) w hN)
    (H : Set (I × ℝ²)) (hm : H ∈ V) :
    letI := pullAlgebra (C := ℂ) Prod.fst (tendsto_fst hV)
    (∃ u v : K U ℂ,
      split V (zs a) 1 = algebraMap _ _ u * split V (zs a) 0 + algebraMap _ _ v ∧
      split V (zs b) 1 = algebraMap _ _ u * split V (zs b) 0 + algebraMap _ _ v) →
      ∃ k : ℕ, ∀ᶠ i in U, ∃ S ⊆ w i, n i^2 ≤ k*S.card ∧ (∀q∈S,(i,q)∈H) ∧
        ∃ x y : ℝ², x≠y ∧ ∀q∈S, a i q ∈ line[ℝ,x,y] ∧ b i q ∈ line[ℝ,x,y] := by
  let := pullAlgebra (C := ℂ) Prod.fst (tendsto_fst hV)
  rintro ⟨u,v,ha,hb⟩
  have ha' := line_cut hV ![zs a,zs b] H hm ⟨u,v, fun j => by
    fin_cases j
    · exact ha
    · exact hb⟩
  obtain ⟨k,hk⟩ := ha'
  refine ⟨k,hk.mono fun i hi => ?_⟩
  obtain ⟨S,hS,hk,hH,f,g,hl⟩ := hi
  obtain ⟨x,y,hxy,hh⟩ := splitline_span f g
  exact ⟨S,hS,hk,hH,x,y,hxy,fun q hq => ⟨hh _ (hl 0 q hq),hh _ (hl 1 q hq)⟩⟩

end
end Erdos104.PairedCut
