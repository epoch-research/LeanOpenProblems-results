import Submission.RootedPower
import Submission.DensificationBoundary

/-!
# Independent structural checks for Erdős 571

These results concern genuine non-induced graph copies.  They do not claim the
missing single-graph upper bound or import `Submission.Spec`.

* A homomorphism of a rooted power which is injective inside each petal, but
  need not distinguish different petals, exists exactly when the original
  pattern has a copy.  Petals are not required to be distinct.
* The categorical product of two simple graphs contains an actual complete
  bipartite graph on the two specified neighbor sets.
* A four-cycle inside a rooted pattern gives a concrete obstruction to every
  power having an upper exponent strictly below 3/2.
* The exact numerical gap used by the two-root random-deletion certificate is
  kernel checked separately from the unformalized graph construction.
-/

open Finset Filter Asymptotics SimpleGraph

namespace E571FreshUniversal

variable {W V X Y : Type*} [Fintype W] [DecidableEq W]

/-- The forbidden homomorphism is injective on each petal, with *no*
requirement that different petals have different images. -/
def PetalwiseHom (T : SimpleGraph W) (U : Finset W) (p : ℕ) (G : SimpleGraph V) : Prop :=
  ∃ f : E571RootedPower.graph T U p →g G,
    ∀ i : Fin p, Function.Injective (fun w => f (E571RootedPower.vertexCopy U p i w))

/-- Repeating one honest copy of `T` gives a petalwise-injective homomorphism;
conversely any positive-petal homomorphism contains a copy of `T`. -/
theorem petalwiseHom_iff_copy (T : SimpleGraph W) (U : Finset W) (p : ℕ)
    (hp : 0 < p) (G : SimpleGraph V) : PetalwiseHom T U p G ↔ T.IsContained G := by
  constructor
  · rintro ⟨f, hf⟩
    let i : Fin p := ⟨0, hp⟩
    refine ⟨⟨f.comp (E571RootedPower.canonicalCopy T U p i).toHom, ?_⟩⟩
    intro x y hxy
    apply hf i
    exact hxy
  · rintro ⟨f⟩
    refine ⟨f.toHom.comp (E571RootedPower.foldHom T U p), ?_⟩
    intro i x y h
    change f (E571RootedPower.fold U p (E571RootedPower.vertexCopy U p i x)) =
      f (E571RootedPower.fold U p (E571RootedPower.vertexCopy U p i y)) at h
    have hxy : f x = f y := by simpa only [E571RootedPower.fold_vertexCopy] using h
    exact f.injective hxy

/-- Categorical graph product, without loops. -/
def tensor (G : SimpleGraph X) (H : SimpleGraph Y) : SimpleGraph (X × Y) where
  Adj a b := G.Adj a.1 b.1 ∧ H.Adj a.2 b.2
  symm.symm := by
    intro a b h
    exact ⟨h.1.symm, h.2.symm⟩
  loopless := ⟨fun _ h => G.irrefl h.1⟩

/-- The two sides of the product rectangle are actual neighbor sets, not
homomorphic quotients. -/
def tensorRectangleMap (G : SimpleGraph X) (H : SimpleGraph Y) (x : X) (y : Y) :
    {u : X // G.Adj x u} ⊕ {v : Y // H.Adj y v} → X × Y
  | .inl u => (u.val, y)
  | .inr v => (x, v.val)

/-- Every product contains a non-induced `K_{deg(x),deg(y)}`: the left
side is `N_G(x) × {y}` and the right side is `{x} × N_H(y)`. -/
def tensorRectangleCopy (G : SimpleGraph X) (H : SimpleGraph Y) (x : X) (y : Y) :
    (completeBipartiteGraph {u : X // G.Adj x u} {v : Y // H.Adj y v}).Copy
      (tensor G H) := by
  refine ⟨⟨tensorRectangleMap G H x y, ?_⟩, ?_⟩
  · intro a b hab
    cases a with
    | inl u =>
      cases b with
      | inl v => simp [completeBipartiteGraph] at hab
      | inr v => exact ⟨u.property.symm, v.property⟩
    | inr u =>
      cases b with
      | inl v => exact ⟨v.property, u.property.symm⟩
      | inr v => simp [completeBipartiteGraph] at hab
  · intro a b hab
    cases a with
    | inl u =>
      cases b with
      | inl v =>
        congr 1
        apply Subtype.ext
        exact congrArg Prod.fst hab
      | inr v =>
        have hux : u.val = x := congrArg Prod.fst hab
        exact (u.property.ne' hux).elim
    | inr u =>
      cases b with
      | inl v =>
        have hux : v.val = x := (congrArg Prod.fst hab).symm
        exact (v.property.ne' hux).elim
      | inr v =>
        congr 1
        apply Subtype.ext
        exact congrArg Prod.snd hab

/-- If a rooted pattern contains C4, every positive disjoint power has at
least the C4 extremal number. -/
theorem square_extremal_le_power (T : SimpleGraph W) (U : Finset W) (p : ℕ)
    (hp : 0 < p) (h : (cycleGraph 4).IsContained T) (n : ℕ) :
    extremalNumber n (cycleGraph 4) ≤ extremalNumber n (E571RootedPower.graph T U p) := by
  exact (h.trans ⟨E571RootedPower.canonicalCopy T U p ⟨0, hp⟩⟩).extremalNumber_le

/-- This obstruction is already strong enough to rule out any fixed-power
upper exponent below 3/2. -/
theorem square_power_not_bigO (T : SimpleGraph W) (U : Finset W) (p : ℕ)
    (hp : 0 < p) (h : (cycleGraph 4).IsContained T) (s : ℝ) (hs : s < (3 : ℝ)/2) :
    ¬ ((fun n : ℕ => (extremalNumber n (E571RootedPower.graph T U p) : ℝ))
       =O[atTop] (fun n : ℕ => (n : ℝ)^s)) := by
  intro hwrong
  have hmono : (fun n : ℕ => (extremalNumber n (cycleGraph 4) : ℝ)) =O[atTop]
      (fun n : ℕ => (extremalNumber n (E571RootedPower.graph T U p) : ℝ)) := by
    apply Asymptotics.IsBigO.of_bound 1
    filter_upwards [] with n
    have hle : (extremalNumber n (cycleGraph 4) : ℝ) ≤
        (extremalNumber n (E571RootedPower.graph T U p) : ℝ) := by
      exact_mod_cast square_extremal_le_power T U p hp h n
    have h₁ : (0 : ℝ) ≤ extremalNumber n (cycleGraph 4) := Nat.cast_nonneg _
    have h₂ : (0 : ℝ) ≤ extremalNumber n (E571RootedPower.graph T U p) := Nat.cast_nonneg _
    simpa only [Real.norm_eq_abs, abs_of_nonneg h₁, abs_of_nonneg h₂, one_mul] using hle
  have hlarge : (fun n : ℕ => (n : ℝ)^((3 : ℝ)/2)) =O[atTop]
      (fun n : ℕ => (n : ℝ)^s) :=
    (E571SquareLower.rpow_three_halves_isBigO.trans hmono).trans hwrong
  have hsmall := E571DensificationBoundary.nat_rpow_isLittleO hs
  have hnonzero : ∃ᶠ n : ℕ in atTop, (n : ℝ)^s ≠ 0 := by
    apply Filter.Eventually.frequently
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    exact (Real.rpow_pos_of_pos hnpos _).ne'
  exact (hsmall.not_isBigO hnonzero) hlarge

/-- The numerical gap between the two-root core's elementary random lower
exponent and its nominal rooted exponent. -/
theorem two_root_random_gap {a b N : ℝ} (hb : 0 < b) (hden : 0 < N*b-3)
    (hgap : 3*a < 2*b) :
    2-a/b < 2-(N*a-2)/(N*b-3) := by
  have hpos : 0 < (2*b-3*a)/(b*(N*b-3)) :=
    div_pos (by linarith) (mul_pos hb hden)
  have hidentity : (2-(N*a-2)/(N*b-3))-(2-a/b) =
      (2*b-3*a)/(b*(N*b-3)) := by
    field_simp
    <;> ring
  linarith

#print axioms petalwiseHom_iff_copy
#print axioms tensorRectangleCopy
#print axioms square_power_not_bigO
#print axioms two_root_random_gap

end E571FreshUniversal
