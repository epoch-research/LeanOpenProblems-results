import FormalConjecturesUtil

/-! Ultrapowers of increasing finite fields and a polynomial graph construction. -/

open Filter Function Set

namespace Erdos571
namespace Lower

noncomputable section

abbrev uf : Ultrafilter ℕ := Ultrafilter.of atTop
abbrev lf : Filter ℕ := (uf : Filter ℕ)
abbrev F2 := ZMod 2
abbrev Fbar := AlgebraicClosure F2
abbrev UK := Filter.Germ lf Fbar
abbrev FF (m : ℕ) := GaloisField 2 m
abbrev Branch := ℕ → Bool
abbrev Prefix (n : ℕ) := Fin n → Bool

def projBranch (j : Branch) (n : ℕ) : Prefix n := fun t => j t

lemma uncountable_branch : Uncountable Branch := by
  apply Cardinal.aleph0_lt_mk_iff.mp
  simpa [Branch, Cardinal.mk_arrow] using Cardinal.cantor.{0} Cardinal.aleph0

lemma eq_branch_of_eventually {i j : Branch}
    (h : ∀ᶠ n in lf, projBranch i n = projBranch j n) : i = j := by
  funext d
  obtain ⟨n, h1, h2⟩ := (h.and (Ultrafilter.of_le atTop (eventually_gt_atTop d))).exists
  exact congrFun h1 ⟨d, h2⟩

def embFF (m : ℕ) : FF m →ₐ[F2] Fbar := IsAlgClosed.lift

def liftHom (m : ℕ → ℕ) : ((i : ℕ) → FF (m i)) →+* UK :=
  (Filter.Germ.coeRingHom lf).comp <|
    RingHom.pi fun i => (embFF (m i)).toRingHom.comp (Pi.evalRingHom _ i)

lemma liftHom_eq_iff (m : ℕ → ℕ) {a b : (i : ℕ) → FF (m i)} :
    liftHom m a = liftHom m b ↔ ∀ᶠ i in lf, a i = b i := by
  change Filter.Germ.ofFun (fun i => embFF (m i) (a i)) =
    Filter.Germ.ofFun (fun i => embFF (m i) (b i)) ↔ _
  rw [Filter.Germ.coe_eq]
  exact ⟨fun h => h.mono fun i hi => (embFF _).injective hi, fun h => h.mono fun i hi => congrArg _ hi⟩

instance baseAlgebra : Algebra F2 UK :=
  ((Filter.Germ.coeRingHom lf).comp (RingHom.pi fun _ => algebraMap F2 Fbar)).toAlgebra

lemma exists_indep_range {k K X J : Type} [Field k] [Field K] [Algebra k K]
    [Countable k] [Uncountable J] (x : X → K) (u : J → X) (hu : Injective (x ∘ u))
    (C : Type) [Fintype C] : ∃ v : C → X, AlgebraicIndependent k (x ∘ v) := by
  classical
  suffices H : ∀ n, ∃ v : Fin n → X, AlgebraicIndependent k (x ∘ v) by
    obtain ⟨v, hv⟩ := H (Fintype.card C)
    exact ⟨v ∘ Fintype.equivFin C, hv.comp (Fintype.equivFin C) (Fintype.equivFin C).injective⟩
  intro n
  induction n with
  | zero => exact ⟨Fin.elim0, algebraicIndependent_empty_type⟩
  | succ n ih =>
    obtain ⟨v, hv⟩ := ih
    let A := Algebra.adjoin k (range (x ∘ v))
    haveI : Countable A := Cardinal.mk_le_aleph0_iff.mp <| (Algebra.cardinalMk_adjoin_le k _).trans <| by simp
    obtain ⟨j, hj⟩ : ∃ j, Transcendental A (x (u j)) := by
      by_contra! H
      haveI : Countable {z : K | IsAlgebraic A z} := (Algebraic.countable A K).to_subtype
      apply not_injective_uncountable_countable (fun j : J => (⟨x (u j), not_not.mp (H j)⟩ : {z : K | IsAlgebraic A z}))
      exact fun i j h => hu (congrArg Subtype.val h)
    let w : Option (Fin n) → X := fun o => o.elim (u j) v
    have hw : AlgebraicIndependent k (x ∘ w) := by
      convert (hv.option_iff_transcendental (x (u j))).mpr hj using 1
      funext o
      cases o <;> rfl
    exact ⟨w ∘ finSuccEquiv n, hw.comp _ (finSuccEquiv n).injective⟩

lemma generic_coeffs (m : ℕ → ℕ) (hm : ∀ i, i + 1 ≤ m i) (C : Type) [Fintype C] :
    ∃ c : C → (i : ℕ) → FF (m i), AlgebraicIndependent F2 ((liftHom m) ∘ c) := by
  classical
  letI : ∀ i, Fintype (FF (m i)) := fun _ => Fintype.ofFinite _
  have em : ∀ i, Nonempty (Prefix i ↪ FF (m i)) := by
    intro i
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_eq_nat_card (α := FF _), GaloisField.card 2 _ (by have := hm i; omega)]
    simp only [Prefix, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact Nat.pow_le_pow_right (by decide) (by have := hm i; omega)
  let u : Branch → (i : ℕ) → FF (m i) := fun j i => (em i).some (projBranch j i)
  have hu : Injective ((liftHom m) ∘ u) := by
    intro i j hij
    apply eq_branch_of_eventually
    exact ((liftHom_eq_iff m).mp hij).mono fun n hn => (em n).some.injective hn
  letI : Uncountable Branch := uncountable_branch
  exact exists_indep_range (liftHom m) u hu C

end
end Lower
end Erdos571
