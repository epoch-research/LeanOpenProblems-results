import Submission.MiddleInput773

/-! # Exact half-chart change of variables for a finite physical law

Original natural pairs are ordered. The *signed* half difference separates the two orders;
`a` is never changed, summed out, or replaced by an independent draw. -/
namespace Erdos773.HalfLaw
open Finset MiddleInput
noncomputable section

abbrev Pair := ℕ × ℕ
abbrev Row := FrameLag.Row
abbrev label (b : Pair) (z : ℤ) : Triple := natLabel (b.1,b.2,z)
abbrev natRow (x : Triple) : Pair := ((m x).toNat,(n x).toNat)
abbrev Parity (x : Triple) := m x % 2 = n x % 2
abbrev PairParity (U : Finset Pair) := ∀ b ∈ U, Parity (label b 0)
abbrev PairGood (U : Finset Pair) := ∀ b ∈ U, Good (label b 0)

def halfRow (b : Pair) : Row := (u (label b 0),v (label b 0))
def backRow (y : Row) : Pair := ((y.1+y.2).toNat,(y.1-y.2).toNat)

/-- `backRow` is only used at a supported half row. It restores the *ordered* natural pair. -/
theorem back_half {b : Pair} (hp : Parity (label b 0)) : backRow (halfRow b) = b := by
  obtain ⟨h₁,h₂⟩ := chart_coords hp
  change ((u (label b 0)+v (label b 0)).toNat,(u (label b 0)-v (label b 0)).toNat) = b
  rw [h₁,h₂]; rfl

theorem halfRow_injOn {U : Finset Pair} (hp : PairParity U) : Set.InjOn halfRow U := by
  intro b hb c hc e
  simpa only [back_half (hp b hb),back_half (hp c hc)] using congrArg backRow e

theorem sum_halfRow {V : Type*} [AddCommMonoid V] {U : Finset Pair} (hp : PairParity U)
    (f : Row → V) : ∑ y ∈ U.image halfRow, f y = ∑ b ∈ U, f (halfRow b) :=
  sum_image (halfRow_injOn hp)

/-- Transfer every pointwise row/conditional hypothesis by the same inverse. -/
theorem forall_backRow {U : Finset Pair} (hp : PairParity U) (P : Pair → Prop) :
    (∀ y ∈ U.image halfRow, P (backRow y)) ↔ ∀ b ∈ U, P b := by
  rw [forall_mem_image]
  exact forall₂_congr fun b hb => by rw [back_half (hp b hb)]

theorem sum_backRow {V : Type*} [AddCommMonoid V] {U : Finset Pair} (hp : PairParity U)
    (f : Pair → V) : ∑ y ∈ U.image halfRow, f (backRow y) = ∑ b ∈ U, f b := by
  rw [sum_halfRow hp]
  exact sum_congr rfl fun b hb => congrArg f (back_half (hp b hb))

/-- Literal primitive triple support for a physical outer mask and conditional shift mask. -/
abbrev halfRows (U : Finset Pair) (A : Pair → Finset ℤ) :=
  FrameLag.triplesOf (U.image halfRow) (A ∘ backRow)

abbrev weight (p : Pair → ℝ) (q : Pair → ℤ → ℝ) (x : Triple) : ℝ :=
  p (natRow x) * q (natRow x) (a x)
abbrev halfWeight (p : Pair → ℝ) (q : Pair → ℤ → ℝ) (y : Triple) : ℝ :=
  p (backRow (FrameLag.row y)) * q (backRow (FrameLag.row y)) (a y)

theorem pairGood_of_offDiag {P : Finset ℕ} {U : Finset Pair} (hU : U ⊆ P.offDiag)
    (hP : ∀ i ∈ P, i.Prime ∧ i ≠ 2) : PairGood U := by
  intro b hb
  obtain ⟨hi,hj,hne⟩ := mem_offDiag.mp (hU hb)
  exact good_of_oddPrimes 0 (hP _ hi).1 (hP _ hj).1 (hP _ hi).2 (hP _ hj).2 hne

theorem good_ofPairs {U : Finset Pair} {A : Pair → Finset ℤ} (hg : PairGood U) :
    ∀ x ∈ ofPairs U A, Good x := by
  intro x hx
  obtain ⟨b,hb,z,_,rfl⟩ := mem_ofPairs.mp hx
  have h := hg b hb
  exact ⟨h.mpos,h.npos,h.mOdd,h.nOdd,h.cop,h.offDiag⟩

theorem parity_ofPairs {U : Finset Pair} {A : Pair → Finset ℤ} (hp : PairParity U) :
    ∀ x ∈ ofPairs U A, Parity x := by
  intro x hx
  obtain ⟨b,hb,z,_,rfl⟩ := mem_ofPairs.mp hx
  exact hp b hb

theorem chartRows_eq (U : Finset Pair) (A : Pair → Finset ℤ) (hp : PairParity U) :
    (ofPairs U A).image chart = halfRows U A := by
  ext y
  constructor
  · rintro h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    obtain ⟨b,hb,z,hz,rfl⟩ := mem_ofPairs.mp hx
    apply FrameLag.mem_triplesOf.mpr
    change halfRow b ∈ U.image halfRow ∧ z ∈ A (backRow (halfRow b))
    exact ⟨mem_image_of_mem _ hb,by rwa [back_half (hp b hb)]⟩
  · intro h
    obtain ⟨hr,hz⟩ := FrameLag.mem_triplesOf.mp h
    obtain ⟨b,hb,he⟩ := mem_image.mp hr
    change a y ∈ A (backRow (FrameLag.row y)) at hz
    rw [← he,back_half (hp b hb)] at hz
    have he₁ : (halfRow b).1 = m y := congrArg Prod.fst he
    have he₂ : (halfRow b).2 = n y := congrArg Prod.snd he
    exact mem_image.mpr ⟨label b (a y),mem_ofPairs.mpr ⟨b,hb,_,hz,rfl⟩,
      Prod.ext he₁ (Prod.ext he₂ rfl)⟩

/-- Inverse on all integer half triples, not just a quadrant. -/
@[simp] theorem chart_unchart (y : Triple) : chart (unchart y) = y := by
  rcases y with ⟨u,v,z⟩
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · change (u + v + (u - v)) / 2 = u; omega
  · change (u + v - (u - v)) / 2 = v; omega

/-- Works also with any previously retained/masked set of original triples. -/
def chartEquiv (S : Finset Triple) (hp : ∀ x ∈ S, Parity x) : ↥S ≃ ↥(S.image chart) where
  toFun x := ⟨chart x,mem_image_of_mem _ x.2⟩
  invFun y := ⟨unchart y,by
    obtain ⟨x,hx,he⟩ := mem_image.mp y.2
    rwa [← he,unchart_chart (hp x hx)]⟩
  left_inv x := Subtype.ext (unchart_chart (hp x x.2))
  right_inv y := Subtype.ext (chart_unchart y)

theorem sum_chart {V : Type*} [AddCommMonoid V] (S : Finset Triple) (hp : ∀ x ∈ S, Parity x)
    (f : Triple → V) : ∑ y ∈ S.image chart, f y = ∑ x ∈ S, f (chart x) := sum_image (chart_injOn S hp)

theorem sum_unchart {V : Type*} [AddCommMonoid V] (S : Finset Triple) (hp : ∀ x ∈ S, Parity x)
    (f : Triple → V) : ∑ y ∈ S.image chart, f (unchart y) = ∑ x ∈ S, f x := by
  rw [sum_chart S hp]
  exact sum_congr rfl fun x hx => congrArg f (unchart_chart (hp x hx))

/-- Pull any retained subset back *as a set of original triples*, with its exact joint mass.
The third coordinate, the row order, and even the choices made by a native witness survive. -/
theorem retained_back {V : Type*} [AddCommMonoid V] {S T : Finset Triple}
    (hp : ∀ x ∈ S, Parity x) (hT : T ⊆ S.image chart) (f : Triple → V) :
    T.image unchart ⊆ S ∧ (T.image unchart).image chart = T ∧
      ∑ x ∈ T.image unchart, f x = ∑ y ∈ T, f (unchart y) := by
  refine ⟨?_,?_,sum_image (fun _ _ _ _ e => by simpa only [chart_unchart] using congrArg chart e)⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp (hT hy)
    rwa [unchart_chart (hp z hz)]
  · simp [image_image,Function.comp_def]

/-- Signed lag identities, in native `FrameLag.lag` order 0,1,2. -/
theorem chart_lags {x : Triple} (hp : Parity x) :
    FrameLag.lag 0 (chart x) = m x*n x*a x ∧
    FrameLag.lag 1 (chart x) = lagMinus x ∧ FrameLag.lag 2 (chart x) = lagPlus x := by
  obtain ⟨h₁,h₂,h₃,_,_⟩ := chart_minors hp
  exact ⟨congrArg (· * a x) h₁,congrArg (· * a x) h₂,congrArg (· * a x) h₃⟩

/-- Arbitrary row test, including nonconstant masks inside the test. -/
theorem sum_chartRows {V : Type*} [AddCommMonoid V] (U : Finset Pair) (A : Pair → Finset ℤ)
    (hp : PairParity U) (f : Triple → V) :
    ∑ y ∈ halfRows U A, f y = ∑ b ∈ U, ∑ z ∈ A b, f (chart (label b z)) := by
  rw [← chartRows_eq U A hp,sum_chart _ (parity_ofPairs hp),ofPairs,sum_map,sum_sigma]
  rfl

/-- A proof-free interface for both real and complex weighted integrals (`(w : ℂ)*f y` etc.). -/
theorem sum_weighted_chartRows {V : Type*} [AddCommMonoid V] (U : Finset Pair) (A : Pair → Finset ℤ)
    (hp : PairParity U) (p : Pair → ℝ) (q : Pair → ℤ → ℝ) (f : ℝ → Triple → V) :
    ∑ y ∈ halfRows U A, f (halfWeight p q y) y =
      ∑ b ∈ U, ∑ z ∈ A b, f (p b*q b z) (chart (label b z)) := by
  rw [sum_chartRows U A hp]
  apply sum_congr rfl
  intro b hb
  apply sum_congr rfl
  intro z _
  change f (p (backRow (halfRow b))*q (backRow (halfRow b)) z) _ = _
  rw [back_half (hp b hb)]

end
end Erdos773.HalfLaw
