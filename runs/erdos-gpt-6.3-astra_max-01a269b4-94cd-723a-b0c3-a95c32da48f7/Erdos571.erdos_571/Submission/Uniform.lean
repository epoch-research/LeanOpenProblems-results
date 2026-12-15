import Submission.Limit

/-!
# Uniform avoidance of a power

If no fixed power worked, we could choose finite fields of increasing size on
which *every* choice of coefficients has some level containing the power with
`2^i` copies. In the limit field choose generic coefficients. Using binary
prefixes to index the copies gives uncountably many possible values for a
free vertex, and hence enough new independent scalars to contradict the
interpolation bound.
-/
namespace Erdos571
open Filter Finset Function Generic AlgebraicIndependent
open scoped Classical
noncomputable section

namespace Tile

variable (P : Tile) {s : ℕ}

/-- Realize a fixed number of labels by their finite prefixes. -/
def relabel (e : Fin s → Labels) (i : ℕ) : P.Vert s → P.Vert (2^i)
  | .inl r => .inl r
  | .inr (z,j) => .inr (z,slot (e j) i)

lemma relabel_inc (e : Fin s → Labels) (i : ℕ) (j : Fin s) (x) :
    P.relabel e i (P.inc j x) = P.inc (slot (e j) i) x := by cases x <;> rfl

lemma relabel_separates {e : Fin s → Labels} (he : Injective e)
    {x y : P.Vert s} (h : x ≠ y) : ∀ᶠ i in limF, P.relabel e i x ≠ P.relabel e i y := by
  rcases x with r|⟨z,j⟩ <;> rcases y with r'|⟨z',j'⟩
  · exact Eventually.of_forall fun _ => fun eq => h (congrArg Sum.inl (Sum.inl.inj eq))
  · exact Eventually.of_forall fun _ => by simp [relabel]
  · exact Eventually.of_forall fun _ => by simp [relabel]
  · by_cases hj : j = j'
    · subst j'
      exact Eventually.of_forall fun i eq => h (by
        have : z = z' := (Prod.mk.inj (Sum.inr.inj eq)).1
        rw [this])
    filter_upwards [slot_separates (he.ne hj)] with i hi
    exact fun eq => hi (Prod.mk.inj (Sum.inr.inj eq)).2

section
variable {F : ℕ → Type} [∀ i, Field (F i)] {K : Type} [Field K]
    {φ : (∀ i, F i) →+* K}

/-- Pass to the limit on just the labels we want. -/
lemma limit_copy (hφ : Stable φ) (c : ∀ i, P.Params → F i) (d : ∀ i, P.F → F i)
    (f : ∀ i : ℕ, P.Vert (2^i) → P.Point (F i)) (hf : ∀ i, Injective (f i))
    (h : ∀ i j, (P.level (c i) (d i)).Adj (f i (P.src j)) (f i (P.dst j)))
    {e : Fin s → Labels} (he : Injective e) :
    ∃ g : P.Vert s → P.Point K, Injective g ∧
      (∀ j, (P.level (liftVec φ c) (liftVec φ d)).Adj (g (P.src j)) (g (P.dst j))) ∧
      ∀ z j, g (.inr (z,j)) = liftVec φ (fun i => f i (.inr (z,slot (e j) i))) := by
  let g (x : P.Vert s) := liftVec φ (fun i => f i (P.relabel e i x))
  refine ⟨g,?_,?_,fun z j => rfl⟩
  · intro x y eq
    by_contra hne
    apply hφ.different (fun i => f i (P.relabel e i x)) (fun i => f i (P.relabel e i y)) _ eq
    exact (P.relabel_separates he hne).mono fun i hi => (hf i).ne hi
  · intro j
    apply hφ.level
    intro i
    dsimp only [src,dst]
    rw [relabel_inc,relabel_inc]
    exact h i (j.1,slot (e j.2) i)

/-- Compactness step, independent of how the finite fields were constructed. -/
theorem impossible [Algebra base K] [∀ i, Finite (F i)]
    (z : P.F) (hφ : Stable φ) (hF : ∀ i : ℕ, 2^i ≤ Nat.card (F i))
    (bad : ∀ i : ℕ, ∀ c : P.Params → F i, ∃ d : P.F → F i, P.Occurs (2^i) (P.level c d)) :
    False := by
  obtain ⟨t,ht⟩ := hφ.sequences hF
  obtain ⟨r,S,hsize,hS,gen⟩ := generic_params base P.Params ht
  let c (i : ℕ) (a : P.Params) := t (r a) i
  have copies (i : ℕ) : ∃ d : P.F → F i, ∃ f : P.Vert (2^i) → P.Point (F i),
      Injective f ∧ ∀ j, (P.level (c i) d).Adj (f (P.src j)) (f (P.dst j)) := bad i (c i)
  choose d f hf h using copies
  let X (l : Labels) : P.Point K := liftVec φ (fun i => f i (.inr (z,slot l i)))
  have hX : Injective X := by
    intro l m eq
    by_contra hne
    refine hφ.different (fun i => f i (.inr (z,slot l i))) (fun i => f i (.inr (z,slot m i))) ?_ eq
    filter_upwards [slot_separates hne] with i hi
    intro h'
    exact hi (Prod.mk.inj (Sum.inr.inj (hf i h'))).2
  obtain ⟨u,U,hu,hU,hi,hmem⟩ := gain hS hX P.samples
  let e : Fin P.samples ≃ u := (equivFinOfCardEq hu).symm
  have he : Injective (fun j => (e j).val) := Subtype.val_injective.comp e.injective
  obtain ⟨g,hg,had,hz⟩ := P.limit_copy hφ c d f hf h he
  apply P.incompressible _ _ _ hg had hi (hU.trans (congrArg (· + P.samples) hsize))
  intro x hx
  rcases hmem x hx with h'|⟨l,hl,a,rfl⟩
  · exact .inl (gen _ h')
  · obtain ⟨j,hj⟩ := e.surjective ⟨l,hl⟩
    refine .inr ⟨.inr (z,j),a,?_⟩
    rw [hz]
    rw [hj]

end

/-- For large finite fields we can make *every* level of the polynomial map
avoid a fixed power. -/
theorem uniform_power (ha : 0 < P.a) :
    ∃ p : ℕ, 0 < p ∧ ∀ᶠ n in atTop, ∃ c : P.Params → FF n,
      ∀ d, ¬P.Occurs p (P.level c d) := by
  obtain ⟨z⟩ := Fintype.card_pos_iff.mp ha
  by_contra h
  have large (i : ℕ) : ∃ n : ℕ, i+1 ≤ n ∧
      ∀ c : P.Params → FF n, ∃ d, P.Occurs (2^i) (P.level c d) := by
    have ne : ¬∀ᶠ n in atTop, ∃ c : P.Params → FF n,
        ∀ d, ¬P.Occurs (2^i) (P.level c d) := fun hn => h ⟨2^i,by positivity,hn⟩
    obtain ⟨n,hn,h'⟩ := frequently_atTop.mp (not_eventually.mp ne) (i+1)
    push Not at h'
    exact ⟨n,hn,h'⟩
  choose n hn bad using large
  have hF (i : ℕ) : 2^i ≤ Nat.card (FF (n i)) := by
    rw [GaloisField.card _ _ (by have := hn i; omega)]
    exact Nat.pow_le_pow_right (by decide) (Nat.le_of_succ_le (hn i))
  let : Algebra base Big := baseMap.toAlgebra
  have stable : Stable (takeLim n) := takeLim_eq n
  exact P.impossible z stable hF bad

end Tile
end
end Erdos571
