import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Set.Card
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Order.Filter.FilterProduct
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.SetTheory.Cardinal.NatCard
namespace Erdos104.FreshFiber
open Filter Set
variable {I J α Y : Type*} {X : I → Type*}
def Grows (u : Ultrafilter I) (n : I → ℕ) : Prop :=
  ∀ m : ℕ, ∀ᶠ i in (u : Filter I), m ≤ n i
def HasBoundedFibers (u : Ultrafilter I) (f : (i : I) → X i → Y) : Prop :=
  ∃ M : ℕ, ∀ᶠ i in (u : Filter I), ∀ y : Y, Nat.card {x : X i // f i x = y} ≤ M
theorem tendsto_of_map_eq {v : Ultrafilter J} {u : Ultrafilter I} {p : J → I}
    (hp : v.map p = u) : Tendsto p v.toFilter u.toFilter :=
  le_of_eq (congrArg Ultrafilter.toFilter hp)
theorem Grows.comp {v : Ultrafilter J} {u : Ultrafilter I} {p : J → I} {n : I → ℕ}
    (h : Grows u n) (hp : Tendsto p v.toFilter u.toFilter) : Grows v (n ∘ p) :=
  fun m => hp.eventually (h m)
theorem HasBoundedFibers.comp {v : Ultrafilter J} {u : Ultrafilter I} {p : J → I}
    {f : (i : I) → X i → Y} (h : HasBoundedFibers u f) (hp : Tendsto p v.toFilter u.toFilter) :
    HasBoundedFibers v (fun j => f (p j)) :=
  h.imp fun _ hM => hp.eventually hM
theorem HasBoundedFibers.of_eventually_injective {u : Ultrafilter I} [∀ i, Finite (X i)]
    {f : (i : I) → X i → Y} (h : ∀ᶠ i in u.toFilter, Function.Injective (f i)) :
    HasBoundedFibers u f :=
  ⟨1, h.mono fun _ hi _ => Finite.card_le_one_iff_subsingleton.mpr
    ⟨fun x z => Subtype.ext (hi (x.property.trans z.property.symm))⟩⟩
private def Thin (u : Ultrafilter I) (s : Set (Σ i, X i)) : Prop :=
  ∃ M : ℕ, ∀ᶠ i in (u : Filter I), (Sigma.mk i ⁻¹' s).ncard ≤ M
private def fiberFilter (u : Ultrafilter I) (X : I → Type*) [∀ i, Finite (X i)] :
    Filter (Σ i, X i) :=
  Filter.comk (Thin u)
    ⟨0, Eventually.of_forall fun i => by simp⟩
    (fun _ ⟨M, hM⟩ _ hsub => ⟨M, hM.mono fun _ hi =>
      (ncard_le_ncard (preimage_mono hsub)).trans hi⟩)
    (fun _ ⟨M, hM⟩ _ ⟨N, hN⟩ => ⟨M + N, (hM.and hN).mono fun _ ⟨hi, hj⟩ =>
      (ncard_union_le _ _).trans (Nat.add_le_add hi hj)⟩)
private theorem fiberFilter_neBot (u : Ultrafilter I) (X : I → Type*) [∀ i, Finite (X i)]
    (hg : Grows u fun i => Nat.card (X i)) : (fiberFilter u X).NeBot := by
  rw [Filter.neBot_iff]
  intro hbot
  have he : (∅ : Set (Σ i, X i)) ∈ fiberFilter u X := hbot ▸ Filter.mem_bot
  obtain ⟨M, hM⟩ := he
  obtain ⟨i, hsmall, hlarge⟩ := (hM.and (hg (M + 1))).exists
  simp at hsmall
  exact (Nat.not_succ_le_self M) (hlarge.trans hsmall)
noncomputable def lift (u : Ultrafilter I) (X : I → Type*) [∀ i, Finite (X i)]
    (hg : Grows u fun i => Nat.card (X i)) : Ultrafilter (Σ i, X i) :=
  haveI := fiberFilter_neBot u X hg
  Ultrafilter.of (fiberFilter u X)
private theorem lift_le (u : Ultrafilter I) (X : I → Type*) [∀ i, Finite (X i)]
    (hg : Grows u fun i => Nat.card (X i)) : (lift u X hg : Filter _) ≤ fiberFilter u X :=
  haveI := fiberFilter_neBot u X hg
  Ultrafilter.of_le _
@[simp] theorem lift_map (u : Ultrafilter I) (X : I → Type*) [∀ i, Finite (X i)]
    (hg : Grows u fun i => Nat.card (X i)) : (lift u X hg).map Sigma.fst = u := by
  apply Ultrafilter.eq_of_le
  intro s hs
  apply lift_le u X hg
  refine ⟨0, ?_⟩
  filter_upwards [hs] with i hi
  have he : Sigma.mk (β := X) i ⁻¹' (Sigma.fst ⁻¹' s)ᶜ = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun _ hx => hx hi
  simp [he]
theorem lift_avoids (u : Ultrafilter I) (X : I → Type*) [∀ i, Finite (X i)]
    (hg : Grows u fun i => Nat.card (X i)) (f : (i : I) → X i → Y)
    (hb : HasBoundedFibers u f) (g : I → Y) :
    ∀ᶠ t in (lift u X hg).toFilter, f t.1 t.2 ≠ g t.1 := by
  apply lift_le u X hg
  obtain ⟨M, hM⟩ := hb
  refine ⟨M, hM.mono fun i hi => ?_⟩
  simp only [preimage_ofPred_eq, compl_ofPred, not_not, ← Nat.card_coe_set_eq]
  exact hi (g i)
theorem exists_fresh_of_finite (u : Ultrafilter I) (X : I → Type*) [∀ i, Finite (X i)]
    (f : α → (i : I) → X i → Y) (hg : Grows u fun i => Nat.card (X i))
    (hb : ∀ r, HasBoundedFibers u (f r)) :
    ∃ v : Ultrafilter (Σ i, X i), v.map Sigma.fst = u ∧
      ∀ r (g : I → Y), ∀ᶠ t in v.toFilter, f r t.1 t.2 ≠ g t.1 :=
  ⟨lift u X hg, lift_map u X hg, fun r => lift_avoids u X hg (f r) (hb r)⟩
theorem exists_fresh (u : Ultrafilter I) (X : I → Type*) [∀ i, Fintype (X i)]
    (f : α → (i : I) → X i → Y) (hg : Grows u fun i => Fintype.card (X i))
    (hb : ∀ r, HasBoundedFibers u (f r)) :
    ∃ v : Ultrafilter (Σ i, X i), v.map Sigma.fst = u ∧
      ∀ r (g : I → Y), ∀ᶠ t in v.toFilter, f r t.1 t.2 ≠ g t.1 :=
  exists_fresh_of_finite u X f (by simpa only [Nat.card_eq_fintype_card] using hg) hb
theorem exists_fin_fresh (u : Ultrafilter I) (n : I → ℕ)
    (f : α → (i : I) → Fin (n i) → Y) (hg : Grows u n)
    (hb : ∀ r, HasBoundedFibers u (f r)) :
    ∃ v : Ultrafilter (Σ i, Fin (n i)), v.map Sigma.fst = u ∧
      ∀ r (g : I → Y), ∀ᶠ t in v.toFilter, f r t.1 t.2 ≠ g t.1 :=
  exists_fresh u _ f (by simpa only [Fintype.card_fin] using hg) hb
open Polynomial
def pullback (K : Type*) [Semiring K] {l : Filter I} {l' : Filter J} (p : J → I)
    (hp : Tendsto p l' l) : Germ l K →+* Germ l' K where
  toFun a := a.compTendsto p hp
  map_one' := rfl
  map_zero' := rfl
  map_add' a b := Germ.inductionOn₂ a b fun _ _ => rfl
  map_mul' a b := Germ.inductionOn₂ a b fun _ _ => rfl
theorem isAlgClosed_germ (u : Ultrafilter I) (K : Type*) [Field K] [IsAlgClosed K] :
    IsAlgClosed (Germ u.toFilter K) := by
  classical
  apply IsAlgClosed.of_exists_root
  intro P hmon hirr
  let q : (I → K) →+* Germ u.toFilter K := Germ.coeRingHom _
  obtain ⟨Q, hQ⟩ := Polynomial.map_surjective q (fun a => Germ.inductionOn a fun f => ⟨f, rfl⟩) P
  let d := P.natDegree
  have hd : 0 < d := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hirr)
  have hcoeff : q (Q.coeff d) = 1 := by rw [← coeff_map, hQ]; exact hmon.coeff_natDegree
  have hlarge : ∀ᶠ i in u.toFilter, Q.coeff d i = 1 := Germ.coe_eq.mp hcoeff
  let e (i : I) := Pi.evalRingHom (fun _ : I => K) i
  have hr : ∀ᶠ i in u.toFilter, ∃ z : K, (Q.map (e i)).eval z = 0 := by
    filter_upwards [hlarge] with i hi
    apply IsAlgClosed.exists_root
    apply ne_of_gt <| natDegree_pos_iff_degree_pos.mp (hd.trans_le (le_natDegree_of_ne_zero ?_))
    rw [coeff_map]
    exact hi.trans_ne one_ne_zero
  obtain ⟨z, hz⟩ := hr.choice
  refine ⟨q z, ?_⟩
  rw [← hQ, eval_map_apply]
  apply Germ.coe_eq.mpr
  filter_upwards [hz] with i hi
  exact (eval_map_apply (p := Q) (e i) z).symm.trans hi
theorem readout_transcendental {K : Type*} [Field K] {u : Ultrafilter I} {v : Ultrafilter J}
    [IsAlgClosed (Germ u.toFilter K)] (p : J → I) (hp : Tendsto p v.toFilter u.toFilter)
    [Algebra (Germ u.toFilter K) (Germ v.toFilter K)]
    (halg : algebraMap (Germ u.toFilter K) (Germ v.toFilter K) = pullback K p hp)
    (f : J → K) (hf : ∀ g : I → K, ∀ᶠ t in v.toFilter, f t ≠ g (p t)) :
    Transcendental (Germ u.toFilter K) (Germ.ofFun (l := v.toFilter) f) := by
  intro h
  have hmem := h.isIntegral.mem_range_algebraMap_of_minpoly_splits (K := Germ u.toFilter K)
    (IsAlgClosed.splits _)
  obtain ⟨a, ha⟩ := hmem
  rw [halg] at ha
  induction a using Germ.inductionOn with | h g =>
    have he : ∀ᶠ j in v.toFilter, g (p j) = f j := Germ.coe_eq.mp ha
    obtain ⟨j, hj, hj'⟩ := (he.and (hf g)).exists
    exact hj' hj.symm
theorem independent_pair_of_tower {k L E : Type*} [Field k] [Field L] [Field E]
    [Algebra k L] [Algebra L E] [Algebra k E] [IsScalarTower k L E]
    {b : L} {c : E} (hb : Transcendental k b) (hc : Transcendental L c) :
    AlgebraicIndependent k ![algebraMap L E b, c] := by
  have h₁ : AlgebraicIndependent k (fun _ : Unit => b) := algebraicIndependent_unique_type_iff.mpr hb
  have h₂ : AlgebraicIndependent L (fun _ : Unit => c) := algebraicIndependent_unique_type_iff.mpr hc
  let t : Fin 2 → Unit ⊕ Unit := ![Sum.inr (), Sum.inl ()]
  have ht : Function.Injective t := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | contradiction
  have h := (h₁.sumElim_comp h₂).comp t ht
  convert h using 1
  ext i
  fin_cases i <;> rfl
abbrev project (K : Type*) [Semiring K] {u : Ultrafilter I} {v : Ultrafilter J}
    {p : J → I} (hp : v.map p = u) : Germ u.toFilter K →+* Germ v.toFilter K :=
  pullback K p (tendsto_of_map_eq hp)
abbrev readoutGerm {K : Type*} (v : Ultrafilter (Σ i, X i)) (f : (i : I) → X i → K) :
    Germ v.toFilter K := Germ.ofFun (fun t : Sigma X => f t.1 t.2)
abbrev Row {I : Type*} (m : I → ℕ) := (i : I) × Fin (m i)
abbrev Cell {I : Type*} (m n : I → ℕ) := (r : Row m) × Fin (n r.1)
variable {β : Type*}
theorem exists_fin_rectangle_avoiding (u : Ultrafilter I) (m n : I → ℕ)
    (b : α → (i : I) → Fin (m i) → Y) (c : β → (i : I) → Fin (n i) → Y)
    (hm : Grows u m) (hn : Grows u n)
    (hb : ∀ a, HasBoundedFibers u (b a)) (hc : ∀ a, HasBoundedFibers u (c a)) :
    ∃ w : Ultrafilter (Row m), ∃ v : Ultrafilter (Cell m n),
      w.map Sigma.fst = u ∧ v.map Sigma.fst = w ∧
      (∀ a (g : I → Y), ∀ᶠ r in w.toFilter, b a r.1 r.2 ≠ g r.1) ∧
      (∀ a (g : Row m → Y), ∀ᶠ t in v.toFilter, c a t.1.1 t.2 ≠ g t.1) := by
  obtain ⟨w, hw, hb'⟩ := exists_fin_fresh u m b hm hb
  have hp := tendsto_of_map_eq hw
  obtain ⟨v, hv, hc'⟩ := exists_fin_fresh w (n ∘ Sigma.fst) (fun a r => c a r.1)
    (hn.comp hp) (fun a => (hc a).comp hp)
  exact ⟨w, v, hw, hv, hb', hc'⟩
theorem exists_fin_rectangle (u : Ultrafilter I) (m n : I → ℕ) {K : Type*} [Field K]
    [IsAlgClosed K] (b : α → (i : I) → Fin (m i) → K) (c : β → (i : I) → Fin (n i) → K)
    (hm : Grows u m) (hn : Grows u n)
    (hb : ∀ a, HasBoundedFibers u (b a)) (hc : ∀ a, HasBoundedFibers u (c a)) :
    ∃ w : Ultrafilter (Row m), ∃ v : Ultrafilter (Cell m n),
      ∃ hw : w.map Sigma.fst = u, ∃ hv : v.map Sigma.fst = w,
      letI := (project K hw).toAlgebra
      letI := (project K hv).toAlgebra
      letI := ((project K hv).comp (project K hw)).toAlgebra
      (∀ a, Transcendental (Germ u.toFilter K) (readoutGerm w (b a))) ∧
      (∀ a, Transcendental (Germ w.toFilter K) (readoutGerm v (fun r => c a r.1))) ∧
      (∀ a d, AlgebraicIndependent (Germ u.toFilter K)
        ![project K hv (readoutGerm w (b a)), readoutGerm v (fun r => c d r.1)]) := by
  obtain ⟨w, v, hw, hv, hb', hc'⟩ := exists_fin_rectangle_avoiding u m n b c hm hn hb hc
  refine ⟨w, v, hw, hv, ?_⟩
  let := (project K hw).toAlgebra
  let := (project K hv).toAlgebra
  let := ((project K hv).comp (project K hw)).toAlgebra
  let : IsScalarTower (Germ u.toFilter K) (Germ w.toFilter K) (Germ v.toFilter K) :=
    IsScalarTower.of_algebraMap_eq' rfl
  let := isAlgClosed_germ u K
  let := isAlgClosed_germ w K
  have hB (a : α) : Transcendental (Germ u.toFilter K) (readoutGerm w (b a)) :=
    readout_transcendental _ (tendsto_of_map_eq hw) rfl _ (hb' a)
  have hC (d : β) : Transcendental (Germ w.toFilter K) (readoutGerm v (fun r => c d r.1)) :=
    readout_transcendental _ (tendsto_of_map_eq hv) rfl _ (hc' d)
  exact ⟨hB, hC, fun a d => independent_pair_of_tower (hB a) (hC d)⟩
end Erdos104.FreshFiber
