import Submission.Research12.BuildQuotient

/-! Conversions for the marked-graph lifting and offscale chart bounds. -/

namespace Erdos713.Cluster
open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {V Q : Type*} [Fintype V] [DecidableEq V]

namespace Clusters
variable (P : Clusters V Q) (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Fintype V] [DecidableEq V] in
lemma hole_eq (i j : Q) :
    P.hole G i j = ↑(∑ v ∈ P.part i, ((P.part j).filter (fun w ↦ ¬G.Adj v w)).card) := by
  unfold hole
  rw [Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  calc
    _ = ∑ y ∈ P.part j, if ¬ G.Adj x y then (1:ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro y _
      by_cases h : G.Adj x y <;> simp [val,h]
    _ = _ := sum_boole ..

omit [Fintype V] [DecidableEq V] in
lemma missing_eq (S T : Finset V) :
    (Rel.interedges (fun x y ↦ ¬G.Adj x y) S T).card = ∑ u ∈ S, (T.filter (fun v ↦ ¬G.Adj u v)).card := by
  unfold Rel.interedges
  simp only [card_eq_sum_ones, sum_filter, sum_product]

end Clusters

/-- Materialized properties of the rounded graph. `κ` is the maximum allowed
multiplicative factor on the pair-hole count; `J` the required codegree. -/
structure Rounded (G : SimpleGraph V) [DecidableRel G.Adj] (d m K J κ : ℕ) (γ : ℝ)
    (C : Finset V) (S : C → Finset V) (H : SimpleGraph C) : Prop where
  pw : Pairwise fun i j ↦ Disjoint (S i) (S j)
  sizeLo : ∀ i, 99*d ≤ 100*(S i).card
  sizeHi : ∀ i, 100*(S i).card ≤ 101*d
  missing : ∀ i j, H.Adj i j → κ*(∑ v ∈ S i, ((S j).filter (fun w ↦ ¬G.Adj v w)).card) ≤ d^2
  co : ∀ i, ∀ x ∈ S i, ∀ z ∈ S i, J ≤ Fintype.card (G.commonNeighbors x z)
  deg : ∀ i, H.degree i = 0 ∨ K ≤ H.degree i
  ordLo : 9*m^2 ≤ 10*C.card
  ordHi : 10*C.card ≤ 11*m^2
  edges : (1-γ) * Real.sqrt C.card ^ 3 ≤ 2*(H.edgeFinset.card : ℝ)

/-- Finite, natural-parameter wrapper emitting the precise block, degree, and
mass inequalities needed to lift a rounded non-Fano/4-cycle. -/
theorem round_for_lift (G : SimpleGraph V) [DecidableRel G.Adj] (d m K J κ : ℕ)
    {γ τ : ℝ} (hd : 0 < d) (hm : 0 < m) (hk : 0 < κ)
    (hcard : Fintype.card V = d*m^2) (hγ : 0 < γ) (hγ' : γ ≤ 1)
    (ht : 0 < τ) (htt : 1600 * (κ:ℝ) * τ ≤ γ)
    (hm' : 1+8*(K:ℝ) ≤ τ*m) (hJ : 2*J ≤ d*m)
    {s t : Finset V} (hst : s ⊆ t) (hs : (1-τ)*(Fintype.card V:ℝ) ≤ s.card)
    (hloss : ∑ x ∈ sᶜ, (G.degree x:ℝ) ≤ τ*(Fintype.card V : ℝ)*(d*m))
    (hdeg : ∀ x ∈ t, (1-τ)*(d:ℝ)*m ≤ G.degree x)
    (hmass : (1-τ)*(Fintype.card V : ℝ)*(d*m) ≤ 2*(G.edgeFinset.card : ℝ))
    (hinner : ∀ x ∈ s, (1-τ)*(d:ℝ) ≤ (ball G t x (τ*(d*m))).card)
    (houter : ∀ x ∈ s, ((ball G t x (2*(τ*(d*m)))).card : ℝ) ≤ (1+τ)*d) :
    ∃ C S H, Rounded G d m K J κ γ C S H := by
  classical
  have hk' : 1 ≤ (κ:ℝ) := by exact_mod_cast hk
  have htγ : 1600*τ ≤ γ := by nlinarith only [htt, mul_le_mul_of_nonneg_right hk' ht.le]
  have ht' : τ ≤ 1/100 := by linarith
  have hd' : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  have hm₀ : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  let η : ℝ := 1 / (2*κ)
  have hη : 0 < η := by dsimp [η]; positivity
  have hη' : η ≤ 1 := by dsimp [η]; rw [div_le_iff₀ (by positivity)]; linarith
  have htol : 200*τ ≤ γ/4*η := by dsimp [η]; rw [mul_one_div, le_div_iff₀ (by positivity)]; linarith
  obtain ⟨C,P,H,hcl,hcu,hsize,hco,hh,hD,hM⟩ := round G hd' hm₀ (by exact_mod_cast hcard)
    ht ht' hη hη' htol (by linarith) K hm' hst hs (by simpa only [Clusters.deg_eq_degree] using hloss)
    (fun x hx ↦ by rw [Clusters.deg_eq_degree]; simpa only [mul_assoc] using hdeg x hx)
    (by simpa only [Clusters.mass_eq] using hmass) hinner houter
  refine ⟨C,P.part,H,P.pw,?_,?_,?_,?_,hD,?_,?_,?_⟩
  · intro i
    obtain hh := (hsize i).1
    unfold Clusters.size at hh
    exact_mod_cast (show (99:ℝ)*d ≤ 100*(P.part i).card by nlinarith only [hh, mul_le_mul_of_nonneg_right ht' hd'.le])
  · intro i
    obtain hh := (hsize i).2
    unfold Clusters.size at hh
    exact_mod_cast (show (100:ℝ)*(P.part i).card ≤ 101*d by nlinarith only [hh, mul_le_mul_of_nonneg_right ht' hd'.le])
  · intro i j h
    have heq := P.hole_eq G i j
    have hbound := hh i j h
    have hnum : (1+τ)^2 ≤ 2 := by nlinarith [mul_nonneg ht.le (show 0 ≤ 1/100-τ by linarith)]
    have hηκ : (κ:ℝ)*η=1/2 := by dsimp [η]; field_simp
    have hu : (κ:ℝ) * (P.hole G i j) ≤ (d:ℝ)^2 := by
      calc
        _ ≤ (κ:ℝ) * (η*((1+τ)*d)^2) := mul_le_mul_of_nonneg_left hbound (by positivity)
        _ = (κ*η)*(1+τ)^2*(d:ℝ)^2 := by ring
        _ ≤ _ := by rw [hηκ]; nlinarith only [mul_le_mul_of_nonneg_right hnum (sq_nonneg (d:ℝ))]
    rw [heq] at hu
    exact_mod_cast hu
  · intro i x hx z hz
    have hh := hco i x hx z hz
    rw [Clusters.co_eq_fintypeCard] at hh
    have hj : (2:ℝ)*J ≤ (d:ℝ)*m := by exact_mod_cast hJ
    have hmul : 1/2 ≤ 1-5*τ := by linarith
    exact_mod_cast (show (J:ℝ) ≤ (Fintype.card (G.commonNeighbors x z):ℝ) by
      nlinarith only [hh, hj, mul_le_mul_of_nonneg_right hmul (mul_nonneg hd'.le hm₀.le)])
  · exact_mod_cast (show (9:ℝ)*(m:ℝ)^2 ≤ 10*C.card by nlinarith only [hcl, mul_le_mul_of_nonneg_right ht' (sq_nonneg (m:ℝ))])
  · exact_mod_cast (show (10:ℝ)*C.card ≤ 11*(m:ℝ)^2 by nlinarith only [hcu, mul_le_mul_of_nonneg_right ht' (sq_nonneg (m:ℝ))])
  · rw [Clusters.mass_eq] at hM
    have hSQ : Real.sqrt C.card ≤ (1+3*τ)*(m:ℝ) := by
      apply (Real.sqrt_le_iff).2
      refine ⟨by positivity, hcu.trans ?_⟩
      have hmk : 1+3*τ ≤ (1+3*τ)^2 := by nlinarith [sq_nonneg τ]
      linear_combination (m:ℝ)^2 * hmk
    have hp3 : (1+3*τ)^3 ≤ 1+12*τ := by
      nlinarith only [ht, mul_nonneg ht.le (show 0≤1/100-τ by linarith),
        mul_nonneg (sq_nonneg τ) (show 0≤1/100-τ by linarith)]
    have hcoef : (1-γ)*(1+3*τ)^3 ≤ 1-γ/4 := by
      nlinarith only [mul_le_mul_of_nonneg_left hp3 (show 0≤1-γ by linarith), mul_nonneg hγ.le ht.le,htγ,ht.le]
    calc
      _ ≤ (1-γ)*((1+3*τ)*(m:ℝ))^3 := by gcongr
      _ = ((1-γ)*(1+3*τ)^3)*(m:ℝ)^3 := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hcoef (by positivity : 0≤(m:ℝ)^3)).trans hM

end
end Erdos713.Cluster
