import Submission.Research12.Conversions

/-! Variant of finite quotient rounding in which the metric radius and the
size-error tolerance are independent. This permits radii much smaller than the
degree and cardinality slack. -/

namespace Erdos713.Cluster
open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Numerical comparison for the normalized quotient edge count. -/
private lemma scalar_radius {N D m d τ η ε K qN qMass BS : ℝ}
    (hd : 0 < d) (hm : 0 < m) (hD : D = d*m) (hN : N = d*m^2)
    (ht : 0 < τ) (_ht' : τ ≤ 1/100) (hg : 0 < η) (hg' : η ≤ 1)
    (he : 200*τ ≤ ε*η) (hε : ε ≤ 1) (hK : 0 ≤ K) (hm' : 1+8*K ≤ τ*m)
    (hc : qN ≤ (1+3*τ)*m^2) (hM : (1-τ)*N*D ≤ BS + 2*τ*N*D)
    (hQ : BS ≤ ((1+τ)*d)^2*(qMass + 2*K*qN) + (1+τ)*d*N +
      (2*((1+τ)*d)^2*N*(4*τ*D))/(η*((1-τ)*d)^2)) : (1-ε)*m^3 ≤ qMass := by
  have hex : 0 ≤ ε := by by_contra! h; nlinarith [mul_neg_of_neg_of_pos h hg]
  have he' : 200*τ ≤ ε := he.trans (by nlinarith [mul_nonneg hex (sub_nonneg.mpr hg')])
  have hrat : 8*(1+τ)^2 ≤ 10*(1-τ)^2 := by nlinarith [sq_nonneg τ]
  have hc' : qN ≤ 2*m^2 := hc.trans <| mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have hk' : 2*K*qN ≤ τ*m^3/2 := by
    calc
      _ ≤ (4*K)*m^2 := by nlinarith [mul_le_mul_of_nonneg_left hc' (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hK)]
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hm' (sq_nonneg m)]
  have h1 : (1+τ)*d*N ≤ 2*τ*N*D := by
    have hh : 1+τ ≤ 2*(τ*m) := by linarith
    subst D
    calc
      _ ≤ (2*(τ*m))*d*N := by
        have hN0 : 0 ≤ N := by rw [hN]; positivity
        gcongr
      _ = _ := by ring
  have h2 : 2*((1+τ)*d)^2*N*(4*τ*D)/(η*((1-τ)*d)^2) ≤ ε/20*N*D := by
    have h3 := mul_le_mul_of_nonneg_right hrat ht.le
    have h4 := mul_le_mul_of_nonneg_right he (sq_nonneg (1-τ))
    have h5 : 8*(1+τ)^2*τ ≤ ε/20*η*(1-τ)^2 := by nlinarith only [h3,h4]
    have hpos : 0 < η*((1-τ)*d)^2 := mul_pos hg (sq_pos_of_pos (mul_pos (by linarith) hd))
    apply (div_le_iff₀ hpos).mpr
    have h6 := mul_le_mul_of_nonneg_right h5 (show 0 ≤ d^2*N*D by rw [hN,hD]; positivity)
    linear_combination h6
  have htden : 0 < (1+τ)*d := by positivity
  by_contra! hsmall
  have h3 := add_lt_add_of_lt_of_le hsmall hk'
  have h4 := mul_lt_mul_of_pos_left h3 (sq_pos_of_pos htden)
  have h5 : (1-τ)*N*D < ((1+τ)*d)^2*((1-ε)*m^3+τ*m^3/2) + (4*τ+ε/20)*N*D := by
    linarith only [hM,hQ,h1,h2,h4]
  rw [hN,hD] at h5
  have hh : (1-τ) < (1+τ)^2*(1-ε+τ/2) + (4*τ+ε/20) := by
    apply lt_of_mul_lt_mul_right (a := d^2*m^3)
    · linear_combination h5
    · positivity
  have h6 : (1+τ)^2 ≤ 1+3*τ := by nlinarith [mul_nonneg ht.le (show 0 ≤ 1-τ by linarith)]
  have h7 : (1+τ)^2*(1-ε+τ/2) ≤ (1+3*τ)*(1-ε+τ/2) := mul_le_mul_of_nonneg_right h6 (by linarith)
  nlinarith [mul_nonneg ht.le (show 0 ≤ ε-τ/2 by linarith)]

/-- Finite rounding with tolerance `ε`. Write `#V = d * m²` and `D=d*m`.
We assume `1-τ` of the desired density and the twin-ball estimates on `s` for
usable vertices `t`. This gives a quotient of order `(1±3τ)m²` and ordered
edge count at least `(1-ε)m³`, with all nonisolated degrees at least `K`.
Its blocks miss at most `η(1+τ)²d²` darts on any surviving quotient edge. -/
private theorem round_radius_core (G : SimpleGraph V) {d m τ η ε : ℝ} (hd : 0 < d) (hm : 0 < m)
    (hcard : (Fintype.card V : ℝ) = d*m^2) (ht : 0 < τ) (ht' : τ ≤ 1/100)
    (hg : 0 < η) (hg' : η ≤ 1) (he : 200*τ ≤ ε*η) (hε : ε ≤ 1)
    (K : ℕ) (hm' : 1+8*(K:ℝ) ≤ τ*m)
    {s t : Finset V} (hst : s ⊆ t) (hs : (1-τ) * (Fintype.card V : ℝ) ≤ s.card)
    (hloss : ∑ x ∈ sᶜ, Clusters.deg G x ≤ τ*(Fintype.card V : ℝ)*(d*m))
    (hdeg : ∀ i ∈ t, (1-τ)*(d*m) ≤ Clusters.deg G i)
    (hmass : (1-τ)*(Fintype.card V : ℝ)*(d*m) ≤ Clusters.mass G)
    (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ τ)
    (hinner : ∀ x ∈ s, (1-τ)*d ≤ (ball G t x (r*(d*m))).card)
    (houter : ∀ x ∈ s, ((ball G t x (2*(r*(d*m)))).card : ℝ) ≤ (1+τ)*d) :
    ∃ (C : Finset V) (P : Clusters V C) (H : SimpleGraph C),
      (1-3*τ)*m^2 ≤ C.card ∧ (C.card:ℝ) ≤ (1+3*τ)*m^2 ∧
      (∀ i, (1-τ)*d ≤ P.size i ∧ P.size i ≤ (1+τ)*d) ∧
      (∀ i, ∀ x ∈ P.part i, ∀ z ∈ P.part i, (1-5*τ)*(d*m) ≤ Clusters.co G x z) ∧
      (∀ i j, H.Adj i j → P.hole G i j ≤ η * (((1+τ)*d)^2)) ∧
      (∀ v, H.degree v = 0 ∨ K ≤ H.degree v) ∧
      (1-ε)*m^3 ≤ Clusters.mass H := by
  classical
  have ht0 : 0 < 1-τ := by linarith
  obtain ⟨C,P,hsize,hcover,hdr⟩ := build G hst (by positivity : 0 ≤ r*(d*m)) hinner houter
  have hdiam (i : C) (x) (hx : x ∈ P.part i) (y) (hy : y ∈ P.part i) : Clusters.dist G x y ≤ 4*(τ*(d*m)) :=
    (hdr i x hx y hy).trans (by gcongr)
  have hhigh (i : C) := (hsize i).2.1
  have hlow (i : C) := (hsize i).1
  have hsumh : (∑ i, P.size i) ≤ C.card*((1+τ)*d) := by
    simpa using sum_le_sum (s := univ) (fun i _ ↦ hhigh i)
  have hsuml : C.card*((1-τ)*d) ≤ ∑ i, P.size i := by
    simpa using sum_le_sum (s := univ) (fun i _ ↦ hlow i)
  have hcc : (s.card:ℝ) ≤ ∑ i, P.size i := by rw [← P.card_support]; exact_mod_cast card_le_card hcover
  have hcc' := hsuml.trans P.sum_sizes_le
  have hcc'' := (hs.trans hcc).trans hsumh
  rw [hcard] at hcc' hcc''
  have hci : (C.card:ℝ) ≤ (1+3*τ)*m^2 := by
    apply le_of_mul_le_mul_right (a := (1-τ)*d) _ (mul_pos ht0 hd)
    refine hcc'.trans ?_
    have hin : 1 ≤ (1+3*τ)*(1-τ) := by nlinarith [mul_nonneg ht.le (show 0 ≤ 2-3*τ by linarith)]
    linear_combination (m^2*d)*hin
  have hcj : (1-3*τ)*m^2 ≤ C.card := by
    apply le_of_mul_le_mul_right (a := (1+τ)*d) _ (by positivity)
    refine le_trans ?_ hcc''
    have hin : (1-3*τ)*(1+τ) ≤ 1-τ := by nlinarith [sq_nonneg τ]
    linear_combination (m^2*d)*hin
  let Q0 := P.coarse G η
  obtain ⟨H,hH,hdegH,hmH⟩ := peel Q0 K
  refine ⟨C,P,H,hcj,hci,fun i ↦ ⟨hlow i,hhigh i⟩,?_,?_,hdegH,?_⟩
  · intro i x hx z hz
    have hd' := (hdeg x ((hsize i).2.2 hx)).trans (Clusters.deg_le_co_add_dist G x z)
    nlinarith only [hdiam i x hx z hz,hd']
  · intro i j hij
    have hh := (hH hij).2
    have ha := mul_le_mul (hhigh i) (hhigh j) (le_trans (mul_nonneg ht0.le hd.le) (hlow j)) (by positivity)
    have hb := mul_le_mul_of_nonneg_left ha hg.le
    nlinarith [P.block_add_hole G i j]
  · apply scalar_radius (BS := ∑ i, ∑ j, P.block G i j) hd hm rfl hcard ht ht' hg hg' he hε (Nat.cast_nonneg K) hm' hci
    · have h := hmass.trans (P.loss_of_cover G hcover)
      linarith only [h,hloss]
    · have h := P.mass_transfer G (mul_pos ht0 hd) hg (by positivity : 0 ≤ 4*(τ*(d*m)))
        hhigh (by positivity) hlow hdiam
      have hh := mul_le_mul_of_nonneg_left hmH (sq_nonneg ((1+τ)*d))
      simp only [Fintype.card_coe] at hh
      refine h.trans ?_
      rw [mul_assoc 4 τ (d*m)]
      exact add_le_add (add_le_add hh le_rfl) le_rfl


/-- Finite, natural-parameter wrapper emitting the precise block, degree, and
mass inequalities needed to lift a rounded non-Fano/4-cycle. -/
theorem round_for_lift_radius (G : SimpleGraph V) [DecidableRel G.Adj] (d m K J κ : ℕ)
    {γ τ : ℝ} (hd : 0 < d) (hm : 0 < m) (hk : 0 < κ)
    (hcard : Fintype.card V = d*m^2) (hγ : 0 < γ) (hγ' : γ ≤ 1)
    (ht : 0 < τ) (htt : 1600 * (κ:ℝ) * τ ≤ γ)
    (hm' : 1+8*(K:ℝ) ≤ τ*m) (hJ : 2*J ≤ d*m)
    {s t : Finset V} (hst : s ⊆ t) (hs : (1-τ)*(Fintype.card V:ℝ) ≤ s.card)
    (hloss : ∑ x ∈ sᶜ, (G.degree x:ℝ) ≤ τ*(Fintype.card V : ℝ)*(d*m))
    (hdeg : ∀ x ∈ t, (1-τ)*(d:ℝ)*m ≤ G.degree x)
    (hmass : (1-τ)*(Fintype.card V : ℝ)*(d*m) ≤ 2*(G.edgeFinset.card : ℝ))
    (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ τ)
    (hinner : ∀ x ∈ s, (1-τ)*(d:ℝ) ≤ (ball G t x (r*(d*m))).card)
    (houter : ∀ x ∈ s, ((ball G t x (2*(r*(d*m)))).card : ℝ) ≤ (1+τ)*d) :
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
  obtain ⟨C,P,H,hcl,hcu,hsize,hco,hh,hD,hM⟩ := round_radius_core G hd' hm₀ (by exact_mod_cast hcard)
    ht ht' hη hη' htol (by linarith) K hm' hst hs (by simpa only [Clusters.deg_eq_degree] using hloss)
    (fun x hx ↦ by rw [Clusters.deg_eq_degree]; simpa only [mul_assoc] using hdeg x hx)
    (by simpa only [Clusters.mass_eq] using hmass) r hr hr' hinner houter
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
