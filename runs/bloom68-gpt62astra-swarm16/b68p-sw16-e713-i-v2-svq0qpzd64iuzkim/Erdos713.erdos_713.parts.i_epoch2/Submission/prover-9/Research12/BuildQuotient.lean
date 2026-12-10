import Submission.Research12.Quotient
import Submission.Research12.ClusterPacking

/-! From strong-twin metric balls to usable finite clusters. -/

namespace Erdos713.Cluster
open Finset SimpleGraph
noncomputable section

variable {V Q : Type*} [Fintype V] [DecidableEq V]
open Clusters

open scoped Classical in
def ball (G : SimpleGraph V) (T : Finset V) (x : V) (r : ℝ) : Finset V := T.filter fun z ↦ Clusters.dist G x z ≤ r

/-- Convert inner/outer ball estimates into a partition with explicit cluster
diameter and coverage. `s` are good centers, `t` are all usable vertices. -/
theorem build (G : SimpleGraph V) {s t : Finset V} (hst : s ⊆ t) {r l u : ℝ} (hr : 0 ≤ r)
    (hinner : ∀ x ∈ s, l ≤ (ball G t x r).card)
    (houter : ∀ x ∈ s, ((ball G t x (2*r)).card : ℝ) ≤ u) :
    ∃ C : Finset V, ∃ P : Clusters V C,
      (∀ i, l ≤ P.size i ∧ P.size i ≤ u ∧ P.part i ⊆ t) ∧
      s ⊆ P.support ∧ (∀ i, ∀ x ∈ P.part i, ∀ y ∈ P.part i, Clusters.dist G x y ≤ 4*r) := by
  classical
  have hm (R : ℝ) (x y : V) : y ∈ ball G t x R ↔ y ∈ t ∧ Clusters.dist G x y ≤ R := mem_filter
  let I (x : V) := ball G t x r
  let O (x : V) := ball G t x (2*r)
  have hi (x : V) (_hx : x ∈ s) : I x ⊆ O x := by
    intro y hy
    obtain ⟨hty,hxy⟩ := (hm ..).1 hy
    exact (hm ..).2 ⟨hty, by linarith⟩
  have ho (x : V) (hx : x ∈ s) : x ∈ O x := by
    apply (hm ..).2
    exact ⟨hst hx, by simp [Clusters.dist]; linarith⟩
  have hcov (x : V) (_hx : x ∈ s) (y : V) (hy : y ∈ s) (h : ¬ Disjoint (I x) (I y)) : y ∈ O x := by
    obtain ⟨z,hxz,hyz⟩ := not_disjoint_iff.mp h
    have h₁ := ((hm ..).1 hxz).2
    have h₂ := ((hm ..).1 hyz).2
    have h₃ := Clusters.dist_triangle G x z y
    rw [Clusters.dist_symm G z y] at h₃
    exact (hm ..).2 ⟨hst hy, by linarith⟩
  obtain ⟨C,hC,p,hp,hpw,hcover⟩ := pack s I O hi ho hcov
  let P : Clusters V C := ⟨fun i ↦ p i.1, fun i j hij ↦ hpw i.2 j.2 (hij ∘ Subtype.ext)⟩
  refine ⟨C, P, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨h₁,h₂⟩ := hp i i.2
    have hic := hC i.property
    exact ⟨(hinner i hic).trans (by change ((I i).card:ℝ) ≤ (p i).card; exact_mod_cast card_le_card h₁),
      le_trans (by change ((p i).card:ℝ) ≤ (O i).card; exact_mod_cast card_le_card h₂) (houter i hic), fun _ hv ↦ ((hm ..).1 (h₂ hv)).1⟩
  · intro v hv
    obtain ⟨i,hi,him⟩ := mem_biUnion.mp (hcover hv)
    exact mem_biUnion.mpr ⟨⟨i,hi⟩, mem_univ _, him⟩
  · intro i x hx y hy
    have hx' := ((hm ..).1 ((hp i i.2).2 hx)).2
    have hy' := ((hm ..).1 ((hp i i.2).2 hy)).2
    have h := Clusters.dist_triangle G x i.val y
    rw [Clusters.dist_symm G x i.val] at h
    linarith

variable [Fintype Q]
open scoped Classical

set_option maxHeartbeats 800000 in
/-- Finite reduction removing low but positive degrees, with an edge loss bounded
by `K * #vertices`. Deleted vertices are retained as isolates. -/
private theorem peel_aux (G : SimpleGraph Q) (K : ℕ) :
    ∃ H : SimpleGraph Q, H ≤ G ∧ (∀ v, H.degree v = 0 ∨ K ≤ H.degree v) ∧
      G.edgeFinset.card ≤ H.edgeFinset.card + K * G.support.toFinset.card := by
  classical
  by_cases h : ∀ v, G.degree v = 0 ∨ K ≤ G.degree v
  · exact ⟨G,le_rfl,h,Nat.le_add_right _ _⟩
  push Not at h
  obtain ⟨v,hv,hK⟩ := h
  have hv' := (G.degree_pos_iff_exists_adj v).mp (Nat.pos_of_ne_zero hv)
  have hdec : ((G.deleteIncidenceSet v).support.toFinset).card < G.support.toFinset.card := by
    have hh : (G.deleteIncidenceSet v).support.toFinset ⊂ G.support.toFinset := by
      refine (ssubset_iff_of_subset ?_).mpr ⟨v, Set.mem_toFinset.mpr hv', ?_⟩
      · intro u hu
        exact Set.mem_toFinset.mpr ((G.support_deleteIncidenceSet_subset v (Set.mem_toFinset.mp hu)).1)
      · intro h
        exact (G.support_deleteIncidenceSet_subset v (Set.mem_toFinset.mp h)).2 rfl
    exact card_lt_card hh
  obtain ⟨H,hH,hdeg,hcount⟩ := peel_aux (G.deleteIncidenceSet v) K
  refine ⟨H,hH.trans (G.deleteIncidenceSet_le v),hdeg,?_⟩
  have hcard := G.card_edgeFinset_deleteIncidenceSet v
  have hsum : K * ((G.deleteIncidenceSet v).support.toFinset.card+1) ≤ K*G.support.toFinset.card :=
    Nat.mul_le_mul_left K hdec
  rw [Nat.mul_add, Nat.mul_one] at hsum
  simp only [SimpleGraph.edgeFinset, Set.toFinset_card, ← Nat.card_eq_fintype_card] at hcount hcard hsum ⊢
  omega
termination_by Nat.card G.support
decreasing_by simpa only [Set.toFinset_card, ← Nat.card_eq_fintype_card] using hdec

/-- Peel a quotient (keeping removed vertices as isolates), in real-valued
ordered-edge mass form. -/
theorem peel (G : SimpleGraph Q) (K : ℕ) :
    ∃ H : SimpleGraph Q, H ≤ G ∧ (∀ v, H.degree v = 0 ∨ K ≤ H.degree v) ∧
      Clusters.mass G ≤ Clusters.mass H + 2 * K * (Fintype.card Q : ℝ) := by
  classical
  obtain ⟨H,h,hD,hN⟩ := peel_aux G K
  refine ⟨H,h,hD,?_⟩
  have hb : G.edgeFinset.card ≤ H.edgeFinset.card + K * Fintype.card Q :=
    hN.trans (by gcongr; exact card_le_univ _)
  rw [Clusters.mass_eq, Clusters.mass_eq]
  exact_mod_cast (show 2*G.edgeFinset.card ≤ 2*H.edgeFinset.card + 2*K*Fintype.card Q by nlinarith)

/-- Numerical comparison for the normalized quotient edge count. -/
private lemma scalar_round {N D m d τ η ε K qN qMass BS : ℝ}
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
theorem round (G : SimpleGraph V) {d m τ η ε : ℝ} (hd : 0 < d) (hm : 0 < m)
    (hcard : (Fintype.card V : ℝ) = d*m^2) (ht : 0 < τ) (ht' : τ ≤ 1/100)
    (hg : 0 < η) (hg' : η ≤ 1) (he : 200*τ ≤ ε*η) (hε : ε ≤ 1)
    (K : ℕ) (hm' : 1+8*(K:ℝ) ≤ τ*m)
    {s t : Finset V} (hst : s ⊆ t) (hs : (1-τ) * (Fintype.card V : ℝ) ≤ s.card)
    (hloss : ∑ x ∈ sᶜ, Clusters.deg G x ≤ τ*(Fintype.card V : ℝ)*(d*m))
    (hdeg : ∀ i ∈ t, (1-τ)*(d*m) ≤ Clusters.deg G i)
    (hmass : (1-τ)*(Fintype.card V : ℝ)*(d*m) ≤ Clusters.mass G)
    (hinner : ∀ x ∈ s, (1-τ)*d ≤ (ball G t x (τ*(d*m))).card)
    (houter : ∀ x ∈ s, ((ball G t x (2*(τ*(d*m)))).card : ℝ) ≤ (1+τ)*d) :
    ∃ (C : Finset V) (P : Clusters V C) (H : SimpleGraph C),
      (1-3*τ)*m^2 ≤ C.card ∧ (C.card:ℝ) ≤ (1+3*τ)*m^2 ∧
      (∀ i, (1-τ)*d ≤ P.size i ∧ P.size i ≤ (1+τ)*d) ∧
      (∀ i, ∀ x ∈ P.part i, ∀ z ∈ P.part i, (1-5*τ)*(d*m) ≤ Clusters.co G x z) ∧
      (∀ i j, H.Adj i j → P.hole G i j ≤ η * (((1+τ)*d)^2)) ∧
      (∀ v, H.degree v = 0 ∨ K ≤ H.degree v) ∧
      (1-ε)*m^3 ≤ Clusters.mass H := by
  classical
  have ht0 : 0 < 1-τ := by linarith
  obtain ⟨C,P,hsize,hcover,hdiam⟩ := build G hst (by positivity : 0 ≤ τ*(d*m)) hinner houter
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
  · apply scalar_round (BS := ∑ i, ∑ j, P.block G i j) hd hm rfl hcard ht ht' hg hg' he hε (Nat.cast_nonneg K) hm' hci
    · have h := hmass.trans (P.loss_of_cover G hcover)
      linarith only [h,hloss]
    · have h := P.mass_transfer G (mul_pos ht0 hd) hg (by positivity : 0 ≤ 4*(τ*(d*m)))
        hhigh (by positivity) hlow hdiam
      have hh := mul_le_mul_of_nonneg_left hmH (sq_nonneg ((1+τ)*d))
      simp only [Fintype.card_coe] at hh
      refine h.trans ?_
      rw [mul_assoc 4 τ (d*m)]
      exact add_le_add (add_le_add hh le_rfl) le_rfl

end
end Erdos713.Cluster
