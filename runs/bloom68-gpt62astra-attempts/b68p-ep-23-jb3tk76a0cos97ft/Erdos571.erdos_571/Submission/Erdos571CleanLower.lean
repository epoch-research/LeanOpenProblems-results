import Submission.Erdos571CleanHost
import Submission.Erdos571CleanReindex
import Submission.Erdos571Projection
import Submission.Erdos571Audit

/-!
# End-to-end clean-power extremal lower bound

`cleanPower_lower` takes an ordinary finite graph and root set and gives a
single pair of thresholds for the power and the host order.
`cleanPower_omega` is the asymptotic form; the `Template` namespace has
variants for already indexed data. Both use Mathlib's ordinary non-induced,
unlabelled `extremalNumber`.
No upper bound or Engel construction is assumed.
-/

namespace Erdos571Clean

open Finset MvPolynomial SimpleGraph Filter Asymptotics
open Erdos571Projection Erdos571Incidence
noncomputable section

private theorem deg_map_le {R S I : Type} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (p : MvPolynomial I R) : (MvPolynomial.map f p).totalDegree ≤ p.totalDegree :=
  Finset.sup_mono (support_map_subset f p)

/-- A bounded, nonzero coefficient polynomial over the base field has a
nonzero value on a sufficiently large finite extension. -/
private theorem hit_coeff {F E I : Type} [Field F] [Field E] [Fintype I] [Fintype E]
    (emb : F →+* E) (H : MvPolynomial I F) (hn : H ≠ 0) (hh : H.totalDegree < Fintype.card E) :
    ∃ c : I → E, eval₂Hom emb c H ≠ 0 := by
  classical
  let e := Fintype.equivFin I
  let g := rename e (MvPolynomial.map emb H)
  have hn' : g ≠ 0 := (map_ne_zero_iff _ (rename_injective _ e.injective)).mpr
    ((map_ne_zero_iff _ (MvPolynomial.map_injective _ emb.injective)).mpr hn)
  by_contra! hz
  have hc := grid_bound (univ : Finset E) g hn' (fun x _ => by
    rw [show g = _ from rfl, eval_rename, eval_map]; exact hz _)
  rw [card_univ] at hc
  exact hh.not_ge (hc.trans ((totalDegree_rename_le ..).trans (deg_map_le emb H)))

/-- Split off the probe variables, preserve a nonzero coefficient and
specialize the *same* tuple in the whole product of chart relations. -/
theorem specialize_master {F I : Type} [Field F] [Fintype I] {s : ℕ}
    (Q : MvPolynomial (Fin s ⊕ I) F) (hn : Q ≠ 0) :
    ∃ q₀ D : ℕ, ∀ (E : Type) [Field E] [Fintype E] (emb : F →+* E), q₀ < Fintype.card E →
    ∃ (c : I → E) (p : MvPolynomial (Fin s) E), p ≠ 0 ∧ p.totalDegree ≤ D ∧
      ∀ z, eval z p = eval₂Hom emb (Sum.elim z c) Q := by
  classical
  let split := sumRingEquiv F (Fin s) I
  let S := split Q
  have hS : S ≠ 0 := (map_ne_zero_iff _ split.injective).mpr hn
  obtain ⟨d,hd⟩ := support_nonempty.mpr hS
  refine ⟨(coeff d S).totalDegree,S.totalDegree,?_⟩
  intro E _ _ emb hq
  obtain ⟨c,hc⟩ := hit_coeff emb (coeff d S) (mem_support_iff.mp hd) hq
  let φ := eval₂Hom emb c
  refine ⟨c,MvPolynomial.map φ S,?_,deg_map_le φ S,?_⟩
  · intro he
    exact hc (by simpa only [coeff_map,coeff_zero] using congrArg (coeff d) he)
  intro z
  have he : ((eval z).comp ((MvPolynomial.map φ).comp split.toRingHom)) =
      eval₂Hom emb (Sum.elim z c) := by
    apply ringHom_ext
    · intro a; simp [split,φ]
    · intro k; cases k <;> simp [split,φ]
  exact DFunLike.congr_fun he Q

private theorem omega_of_lower {W : Type*} {H : SimpleGraph W} {B P N : ℕ}
    (h : ∀ n ≥ N, ((n : ℝ)/(2:ℝ)^(B+1))^(1+(P:ℝ)/B) ≤ (extremalNumber n H : ℝ)) :
    (fun n : ℕ => (n : ℝ)^(1+(P:ℝ)/B)) =O[atTop] (fun n => (extremalNumber n H : ℝ)) := by
  let C := ((2:ℝ)^(B+1))^(1+(P:ℝ)/B)
  refine isBigO_iff''.mpr ⟨C⁻¹,by dsimp [C]; positivity,eventually_atTop.mpr ⟨N,?_⟩⟩
  intro n hn
  have hh := h n hn
  rw [Real.div_rpow (by positivity) (by positivity), div_eq_inv_mul] at hh
  simpa only [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _), Real.norm_natCast] using hh

namespace Template
variable {r a b B P : ℕ} (T : Template r a b)

/-- The finite-field avoidance theorem. Once the field is chosen we can
use **one** coefficient tuple for all powers above the threshold. -/
theorem large_field_free (hc : T.graph.Preconnected) (hr : 0 < r) (ha : 0 < a)
    (hP : 0 < P) (hPB : P < B) (balance : B*a = (B-P)*b) :
    ∃ t₀ q₀ : ℕ, 0 < t₀ ∧ ∀ (E : Type) [Field E] [Fintype E] (_emb : ZMod 2 →+* E),
      q₀ < Fintype.card E → ∃ c : Scalars B P ((B*r+1)*b) → E,
        ∀ t ≥ t₀, (T.power t).Free (fieldGraph c) := by
  classical
  let s := B*r+1
  let star : Fin a := ⟨0,ha⟩
  have hb : 0 < b := by
    by_contra! h
    rw [show b = 0 by omega, Nat.mul_zero] at balance
    exact (Nat.mul_pos (hP.trans hPB) ha).ne' balance
  obtain ⟨Q,hQ,hrel⟩ := T.master_relation (ZMod 2) hc hr star hb hPB.le balance
  obtain ⟨q₀,D,hspec⟩ := specialize_master Q hQ
  let d := D + s*(s-1)
  refine ⟨d^B+1,q₀,Nat.succ_pos _,?_⟩
  intro E _ _ emb hsize
  obtain ⟨c,p,hp,hdeg,hev⟩ := hspec E emb hsize
  refine ⟨c,?_⟩
  rintro t ht ⟨g⟩
  obtain ⟨rev,ho⟩ := colors_rigid (T.power_preconnected hc hr (Nat.zero_lt_of_lt ht)) (.inl ⟨0,hr⟩)
    (T.side ∘ forget) (hostSide ∘ g) (fun a => T.side_adj a)
    (fun a => hostSide_adj (g.toHom.map_adj a))
  let x (i : Fin t) := coords hPB.le (g (.inr (i,star)))
  have side (i : Fin t) : hostSide (g (.inr (i,star))) =
      (if rev then !(T.side (.inr star)) else T.side (.inr star)) := ho _
  have xi : Function.Injective x := by
    intro i j he
    have hv := vertex_ext hPB.le ((side i).trans (side j).symm) he
    exact congrArg Prod.fst (Sum.inr.inj (g.injective hv))
  have bound : t ≤ d^B := packing_bound x xi (fun _ => p) (fun _ => hp)
    (fun _ => Nat.add_le_add_right hdeg _) (fun j f => (hev _).trans
      (hrel E emb c (g.comp (T.selectCopy f)) j))
  omega

/-- All orders, not just field orders. The implicit lower constant is
`((2:ℝ)^(B+1))^(-(1+P/B))`; even `N` is uniform in `t`. -/
theorem cleanPower_lower (hc : T.graph.Preconnected) (hr : 0 < r) (ha : 0 < a)
    (hP : 0 < P) (hPB : P < B) (balance : B*a = (B-P)*b) :
    ∃ t₀ N : ℕ, ∀ t ≥ t₀, ∀ n ≥ N,
      ((n : ℝ)/(2:ℝ)^(B+1))^(1+(P:ℝ)/B) ≤ (extremalNumber n (T.power t) : ℝ) := by
  classical
  obtain ⟨t₀,q₀,ht₀,hfield⟩ := T.large_field_free hc hr ha hP hPB balance
  let k₀ := q₀ + 1
  refine ⟨t₀,2*(2^k₀)^B,?_⟩
  intro t ht n hn
  refine tail_scale (hP.trans hPB) (fun n => extremalNumber n (T.power t)) (k₀ := k₀) ?_ hn
  intro k hk N hN
  let E := GaloisField 2 k
  let _ : Fintype E := Fintype.ofFinite E
  have hcard : Fintype.card E = 2^k := Nat.card_eq_fintype_card.symm.trans
    (GaloisField.card 2 k (by dsimp [k₀] at hk; omega))
  obtain ⟨c,hc'⟩ := hfield E (algebraMap (ZMod 2) E) (by
    rw [hcard]; exact (Nat.le_of_succ_le hk).trans_lt Nat.lt_two_pow_self)
  have horder := host_order E hPB.le
  rw [hcard] at horder
  have he := Erdos571Audit.edges_le_extremalNumber_of_card_le (horder.trans_le hN)
    (T.power_no_isolates hc hr ha (ht₀.trans_le ht)) (hc' t ht)
  simpa only [fieldGraph, rule, polynomialRule_edges, hcard] using he

/-- Big-O in the reverse direction is the usual big-Ω lower bound. -/
theorem cleanPower_omega (hc : T.graph.Preconnected) (hr : 0 < r) (ha : 0 < a)
    (hP : 0 < P) (hPB : P < B) (balance : B*a = (B-P)*b) :
    ∃ t₀, ∀ t ≥ t₀, (fun n : ℕ => (n : ℝ)^(1+(P:ℝ)/B)) =O[atTop]
      (fun n => (extremalNumber n (T.power t) : ℝ)) := by
  obtain ⟨t₀,N,h⟩ := T.cleanPower_lower hc hr ha hP hPB balance
  exact ⟨t₀,fun t ht => omega_of_lower (h t ht)⟩

end Template

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet] (R : Finset V)
variable {B P : ℕ}

/-- Ordinary-graph interface: the clean power of **any** finite connected
bipartite graph with a nonempty proper independent root set. -/
theorem cleanPower_lower (hc : G.Connected) (hb : G.IsBipartite) (hi : G.IsIndepSet R)
    (hr : R.Nonempty) (ha : R ≠ univ) (hP : 0 < P) (hPB : P < B)
    (balance : B * (Fintype.card V - R.card) = (B-P) * G.edgeFinset.card) :
    ∃ t₀ N : ℕ, ∀ t ≥ t₀, ∀ n ≥ N,
      ((n : ℝ)/(2:ℝ)^(B+1))^(1+(P:ℝ)/B) ≤ (extremalNumber n (cleanPower G R t) : ℝ) := by
  obtain ⟨T,⟨e⟩,powers⟩ := enumerate_template G R hb hi
  obtain ⟨t₀,N,h⟩ := T.cleanPower_lower (e.preconnected_iff.mpr hc.preconnected) (card_pos.mpr hr)
    (Nat.sub_pos_of_lt ((card_lt_iff_ne_univ R).mpr ha)) hP hPB balance
  refine ⟨t₀,N,fun t ht n hn => ?_⟩
  rw [← extremalNumber_congr_right (powers t).some]
  exact h t ht n hn

/-- `ex(n, cleanPower G R t) = Ω(n^(1+P/B))` on the whole tail, for each
sufficiently large **fixed** `t`. No distinguished vertices or colours are
part of the extremal-number notion. -/
theorem cleanPower_omega (hc : G.Connected) (hb : G.IsBipartite) (hi : G.IsIndepSet R)
    (hr : R.Nonempty) (ha : R ≠ univ) (hP : 0 < P) (hPB : P < B)
    (balance : B * (Fintype.card V - R.card) = (B-P) * G.edgeFinset.card) :
    ∃ t₀, ∀ t ≥ t₀, (fun n : ℕ => (n : ℝ)^(1+(P:ℝ)/B)) =O[atTop]
      (fun n => (extremalNumber n (cleanPower G R t) : ℝ)) := by
  obtain ⟨t₀,N,h⟩ := cleanPower_lower G R hc hb hi hr ha hP hPB balance
  exact ⟨t₀,fun t ht => omega_of_lower (h t ht)⟩

end
end Erdos571Clean
