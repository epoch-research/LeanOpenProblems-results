import Submission.SparseInterface
import Submission.FitsOps
import Submission.WeightedPosa
import Submission.LocalCore
import Submission.WeightPotential

/-! # Saturating a light set from a marked core and a bipartite bound -/

open SimpleGraph

universe u

namespace EG
namespace Saturate

variable {V : Type u}

private abbrev incl (U : Finset V) : U ↪ V := Function.Embedding.subtype _

/-- Extend a graph on a finset by isolated vertices outside it. -/
private abbrev liftOn (U : Finset V) (J : SimpleGraph U) : SimpleGraph V := J.map (incl U)

private theorem liftOn_adj {U : Finset V} {J : SimpleGraph U} {x y : V} :
    (liftOn U J).Adj x y ↔ ∃ (hx : x ∈ U) (hy : y ∈ U), J.Adj ⟨x, hx⟩ ⟨y, hy⟩ := by
  rw [liftOn, map_adj]
  constructor
  · rintro ⟨v, w, hvw, rfl, rfl⟩
    exact ⟨v.2, w.2, hvw⟩
  · rintro ⟨hx, hy, hxy⟩
    exact ⟨⟨x, hx⟩, ⟨y, hy⟩, hxy, rfl, rfl⟩

private theorem liftOn_le {U : Finset V} {J : SimpleGraph U} {G : SimpleGraph V}
    (hle : J ≤ G.induce (U : Set V)) : liftOn U J ≤ G :=
  (map_le_iff_le_comap (incl U) J G).mpr hle

variable [Fintype V]

open scoped Classical in
private theorem degree_induce_finset (G : SimpleGraph V) (U : Finset V) (v : U) :
    (G.induce (U : Set V)).degree v = (G.neighborFinset v ∩ U).card := by
  have h := congrArg Finset.card (map_neighborFinset_induce (G := G) (s := (U : Set V)) v)
  simp only [Finset.card_map, Finset.toFinset_coe, card_neighborFinset_eq_degree] at h
  -- The set subtype and finset subtype may supply different neighbor-set enumerations.
  convert! h using 1
  exact congrArg (@SimpleGraph.degree _ (G.induce (U : Set V)) v) (Subsingleton.elim _ _)

open scoped Classical in
/-- In a small hull, all its induced edges can be bought individually. -/
private theorem small_hull (G : SimpleGraph V) (S H : Finset V) (hSH : S ⊆ H)
    (hH : H.card ≤ 28) (hN : ∀ x ∈ S, G.neighborFinset x ⊆ H) :
    ∃ P : SimpleGraph V, P ≤ G ∧ (∀ x ∈ S, ∀ y, G.Adj x y → P.Adj x y) ∧
      Fits P ((28 : ℕ).choose 2) := by
  let J := G.induce (H : Set V)
  refine ⟨liftOn H J, liftOn_le (J := J) le_rfl, ?_, ?_⟩
  · intro x hx y hxy
    exact liftOn_adj.mpr ⟨hSH hx, hN x hx ((G.mem_neighborFinset x y).mpr hxy), hxy⟩
  · have hc : Fintype.card H ≤ 28 := by simpa only [Fintype.card_coe] using hH
    exact ((Fits.singles J).map (incl H)).mono
      (card_edgeFinset_le_card_choose_two.trans (Nat.choose_le_choose 2 hc))

open scoped Classical in
/-- Extend the saturation inside `Q` by buying the cut between `Q` and `H \ Q`.
Its edges cannot overlap the lifted graph on `Q`. -/
private theorem extend_core {B k : ℕ} (hb : BipBound.{u} B) (G : SimpleGraph V)
    (S H Q : Finset V) (hQ : Q ⊆ H) (hN : ∀ x ∈ S, G.neighborFinset x ⊆ H)
    (P : SimpleGraph Q) (Y : Finset Q) (hP : P ≤ G.induce (Q : Set V))
    (hY : ∀ x ∈ Y, (x : V) ∈ S) (hsat : ∀ x ∈ Y, ∀ y : Q, G.Adj x y → P.Adj x y)
    (hfit : Fits P k) :
    ∃ J : SimpleGraph V, J ≤ G ∧ (∀ x ∈ Y.map (incl Q), ∀ y, G.Adj x y → J.Adj x y) ∧
      Fits J (k + B * H.card) := by
  let c : H → Bool := fun x => decide ((x : V) ∈ Q)
  let D : SimpleGraph H := G.induce (H : Set V) ⊓ (⊤ : SimpleGraph Bool).comap c
  have hD : Fits D (B * H.card) := by
    simpa only [Fintype.card_coe] using hb D c (fun _ _ h => h.2)
  have hd : Disjoint (liftOn Q P) (liftOn H D) := by
    apply disjoint_iff_inf_le.mpr
    intro x y h
    obtain ⟨hx, hy, _⟩ := liftOn_adj.mp h.1
    obtain ⟨hxH, hyH, he⟩ := liftOn_adj.mp h.2
    exact he.2 (by simp [c, hx, hy])
  refine ⟨liftOn Q P ⊔ liftOn H D, sup_le (liftOn_le hP) (liftOn_le (J := D) inf_le_left), ?_,
    (hfit.map (incl Q)).sup (hD.map (incl H)) hd⟩
  intro x hx y hxy
  obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hx
  by_cases hy : y ∈ Q
  · exact Or.inl (liftOn_adj.mpr ⟨v.2, hy, hsat v hv ⟨y, hy⟩ hxy⟩)
  · have hyH : y ∈ H := hN v (hY v hv) ((G.mem_neighborFinset _ y).mpr hxy)
    exact Or.inr (liftOn_adj.mpr ⟨hQ v.2, hyH, hxy, by simp [c, v.2, hy]⟩)

end Saturate

open Saturate in
/-- A marked-core bound and a linear bipartite bound give a light peel at the same exponent. -/
theorem lightPeel_of_marked {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {A B K : ℕ}
    (hb : BipBound.{u} B) (hd : MarkedBound.{u} a A K) : ∃ C : ℕ, LightPeel.{u} a C := by
  classical
  refine ⟨max ((28 : ℕ).choose 2) ((A + B) * 8 * K), ?_⟩
  intro V _ _ G hlight
  obtain ⟨S, H, hne, hSH, hH, hN, hw⟩ := weighted_posa G (fun x => wt a (G.degree x))
    (fun x => wt_bounds a (G.degree x)) hlight
  by_cases hs : 8 ≤ S.card
  · obtain ⟨Q, hQ, hdeg, hret⟩ := local_core G a ha0 ha1 S H hSH hH hN hw hs
    let T : Finset Q := S.subtype (· ∈ Q)
    have hT : T.card = (S ∩ Q).card := by simp [T, Finset.filter_mem_eq_inter]
    rw [← hT] at hret
    have hQH : Q.card ≤ H.card := Finset.card_le_card hQ
    have hdense : Fintype.card Q ≤ 8 * T.card := by rw [Fintype.card_coe]; omega
    have hmin (v : Q) : (Fintype.card Q : ℝ) ^ a ≤ (G.induce (Q : Set V)).degree v := by
      rw [Fintype.card_coe, degree_induce_finset]
      exact hdeg v v.2
    obtain ⟨P, Y, hP, hYT, hfrac, hsat, hfit⟩ := hd (V := ↥Q) (G.induce (Q : Set V)) T hmin hdense
    have hYS (x : Q) (hx : x ∈ Y) : (x : V) ∈ S := Finset.mem_subtype.mp (hYT hx)
    have hfitQ : Fits P (A * Q.card) := by simpa only [Fintype.card_coe] using hfit
    obtain ⟨J, hJ, hsatJ, hfitJ⟩ := extend_core hb G S H Q hQ hN P Y hP hYS hsat hfitQ
    let X := Y.map (incl Q)
    have hpay : S.card ≤ 2 * (K * X.card) := by
      rw [show X.card = Y.card from Finset.card_map _]
      exact hret.trans (Nat.mul_le_mul_left 2 hfrac)
    have hX : X.Nonempty := Finset.card_pos.mp (by
      by_contra hn
      rw [Nat.eq_zero_of_not_pos hn, Nat.mul_zero, Nat.mul_zero] at hpay
      omega)
    have hcost : A * Q.card + B * H.card ≤ (A + B) * 8 * K * X.card := calc
      _ ≤ A * H.card + B * H.card := Nat.add_le_add_right (Nat.mul_le_mul_left A hQH) _
      _ = (A + B) * H.card := (Nat.add_mul _ _ _).symm
      _ ≤ (A + B) * (4 * S.card) := Nat.mul_le_mul_left _ hH
      _ ≤ (A + B) * (4 * (2 * (K * X.card))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 4 hpay)
      _ = _ := by ring
    exact ⟨J, X, hJ, hX, hsatJ, hfitJ.mono (hcost.trans (Nat.mul_le_mul_right _ (le_max_right _ _)))⟩
  · obtain ⟨P, hP, hsat, hfit⟩ := small_hull G S H hSH (by omega) hN
    exact ⟨P, S, hP, hne, hsat, hfit.mono ((Nat.le_mul_of_pos_right _ hne.card_pos).trans
      (Nat.mul_le_mul_right _ (le_max_left _ _)))⟩

end EG
