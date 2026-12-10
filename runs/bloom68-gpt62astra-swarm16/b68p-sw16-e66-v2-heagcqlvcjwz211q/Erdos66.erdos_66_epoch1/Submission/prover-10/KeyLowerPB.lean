import Submission.KeyLower
import Submission.ProductBernoulli

/-! Interface between the lower-tail bound and the independent Bernoulli law on a finite ground set. -/
namespace Erdos66.ProductBernoulli
open Finset KeyLower
noncomputable section
variable {V : Type*} [DecidableEq V]
private def restrictedProb (U : Finset V) (p : V → ℝ) (v : V) := if v ∈ U then p v else 0
private def keyExpectation (U : Finset V) (p : V → ℝ) : ExpFun V where
  toFun := Expect U p
  map_add' := expect_add U p
  map_smul' _ f := expect_const_mul U p _ f
private lemma keyExpectation_law (U : Finset V) (p : V → ℝ) : KeyLaw (keyExpectation U p) (restrictedProb U p) := by
  intro s
  change Expect U p (KeyLower.hit s) = _
  by_cases hs : s ⊆ U
  · have h := expect_hit_mul hs p (fun _ => (1:ℝ))
    simp only [mul_one, expect_one] at h
    change Expect U p (ProductBernoulli.hit s) = _
    rw [h]
    exact Finset.prod_congr rfl (fun v hv => by simp [restrictedProb, hs hv])
  · obtain ⟨v,hv,hvU⟩ := not_subset.mp hs
    have hsum : Expect U p (KeyLower.hit s) = 0 := by
      rw [← expect_const U p 0]
      apply expect_congr
      intro t ht
      simp [KeyLower.hit, show ¬s ⊆ t from fun h => hs (h.trans ht)]
    erw [hsum]
    exact (Finset.prod_eq_zero hv (by simp [restrictedProb, hvU])).symm

/-- Near lower tail for a finite edge family with small conditional neighbor mass. -/
theorem prob_low_keycount (U : Finset V) (p : V → ℝ) (hp : Legal p)
    (A : Finset (Finset V)) (hA : ∀ e ∈ A, e ⊆ U)
    (hdep : ∀ e ∈ A, ∑ a ∈ (A.erase e).filter (fun f => ¬Disjoint f e), coeff p (a \ e) ≤ 1)
    {ε : ℝ} (hε : ε ∈ Set.Icc 0 1) :
    let μ := ∑ e ∈ A, coeff p e
    prob U p {x | ∑ e ∈ A, ProductBernoulli.hit e x ≤ (1-ε)*μ} ≤ Real.exp (-(ε^2*μ)/8) := by
  classical
  have hE : Monotone (keyExpectation U p) := fun _ _ hfg => expect_mono hp (fun s _ => hfg s)
  have hcoef {e : Finset V} (h : e ⊆ U) : (∏ v ∈ e, restrictedProb U p v) = coeff p e :=
    Finset.prod_congr rfl (fun v hv => by simp [restrictedProb, h hv])
  have hx := lower_keys hε A (keyExpectation U p) hE _ (keyExpectation_law U p)
    (fun v => by unfold restrictedProb; split_ifs <;> first | exact (hp v).1 | exact le_rfl)
    (fun e he => by
      apply le_trans _ (hdep e he)
      apply Finset.sum_le_sum
      intro a ha
      exact (hcoef (Finset.sdiff_subset.trans (hA _ (mem_erase.mp (mem_filter.mp ha).1).2))).le)
  have hμ : (∑ e ∈ A, ∏ v ∈ e, restrictedProb U p v) = ∑ e ∈ A, coeff p e :=
    Finset.sum_congr rfl (fun e he => hcoef (hA e he))
  dsimp only at hx ⊢
  rw [hμ] at hx
  exact hx
/-- Sum of the marginal neighbor probabilities at a vertex of a simple graph
encoded as a family of two-element supports. -/
def neighborMass (A : Finset (Finset V)) (p : V → ℝ) (v : V) :=
  ∑ e ∈ A.filter (fun s => v ∈ s), coeff p (e.erase v)

private lemma sdiff_eq_erase {v : V} {a b : Finset V} (ha : a.card = 2) (hb : b.card = 2)
    (hab : a ≠ b) (hva : v ∈ a) (hvb : v ∈ b) : a \ b = a.erase v := by
  ext i
  simp only [Finset.mem_sdiff, Finset.mem_erase]
  constructor
  · rintro ⟨h1,h2⟩
    exact ⟨fun hv => h2 (hv ▸ hvb),h1⟩
  · rintro ⟨hn,h1⟩
    refine ⟨h1, fun h2 => hab ?_⟩
    have hcard : ({i,v}:Finset V).card = 2 := by simp [hn]
    have hAa : {i,v} ⊆ a := by simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using And.intro h1 hva
    have hBb : {i,v} ⊆ b := by simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using And.intro h2 hvb
    exact (Finset.eq_of_subset_of_card_le hAa (by omega)).symm.trans
      (Finset.eq_of_subset_of_card_le hBb (by omega))

theorem conditional_neighbor_le (A : Finset (Finset V)) (p : V → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hpair : ∀ e ∈ A, e.card=2) {e : Finset V} (he : e ∈ A) :
    ∑ a ∈ (A.erase e).filter (fun f => ¬Disjoint f e), coeff p (a \ e) ≤
       ∑ i ∈ e, neighborMass A p i := by
  classical
  let F := (A.erase e).filter (fun f => ¬Disjoint f e)
  have hsub : F ⊆ A := (Finset.filter_subset ..).trans (Finset.erase_subset ..)
  calc
    _ ≤ ∑ a ∈ F, ∑ i ∈ e, (if i ∈ a then coeff p (a.erase i) else 0) := by
      apply Finset.sum_le_sum
      intro a ha
      have hA := hsub ha
      have hd := (Finset.mem_filter.mp ha).2
      have hn := (Finset.mem_erase.mp (Finset.mem_filter.mp ha).1).1
      obtain ⟨i,hi,hi'⟩ := Finset.not_disjoint_iff.mp hd
      rw [sdiff_eq_erase (hpair a hA) (hpair e he) hn hi hi']
      apply le_trans _ (Finset.single_le_sum (f:=fun x => if x ∈ a then coeff p (a.erase x) else 0)
                           (fun i _ => by split_ifs <;> first | exact coeff_nonneg hp _ | exact le_rfl) hi')
      simp [hi]
    _ ≤ ∑ a ∈ A, ∑ i ∈ e, (if i ∈ a then coeff p (a.erase i) else 0) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => Finset.sum_nonneg (fun v _ => by
        split_ifs <;> first | exact coeff_nonneg hp _ | exact le_rfl))
    _ = _ := by rw [Finset.sum_comm]; simp [neighborMass, Finset.sum_filter]

/-- Clean form of the finite key lower tail, assuming a bound on expected
neighbor count at each vertex. -/
theorem prob_low_simple_graph (U : Finset V) (p : V → ℝ) (hp : Legal p)
    (A : Finset (Finset V)) (hA : ∀ e ∈ A, e ⊆ U) (hpair : ∀ e ∈ A, e.card=2)
    (hdeg : ∀ v ∈ U, neighborMass A p v ≤ 1/2) {ε : ℝ} (hε : ε ∈ Set.Icc 0 1) :
    let μ := ∑ e ∈ A, coeff p e
    prob U p {x | ∑ e ∈ A, ProductBernoulli.hit e x ≤ (1-ε)*μ} ≤ Real.exp (-(ε^2*μ)/8) := by
  apply prob_low_keycount U p hp A hA _ hε
  intro e he
  calc
    _ ≤ ∑ i ∈ e, neighborMass A p i := conditional_neighbor_le _ _ (fun i => (hp i).1) hpair he
    _ ≤ ∑ _i ∈ e, (1/2:ℝ) := Finset.sum_le_sum fun i hi => hdeg i (hA e he hi)
    _ = _ := by rw [Finset.sum_const, hpair e he]; norm_num
end
end Erdos66.ProductBernoulli
