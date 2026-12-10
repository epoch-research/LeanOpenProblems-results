import Submission.BlockEntropyProfile

/-!
# The same bounded profile on a chain of reflected bridges

This file constructs the joint reference and tilted laws by conditional gluing.
Half-bridge spaces and midpoint spaces may vary at every step. The reference
bridge is two identical half laws glued at their midpoint, exactly the finite
probability interface for an even reversible bridge. The block is required to
have a reversal, not to have a positive semidefinite endpoint kernel.

The source-graph identification is a separate obligation: `ChainSpace` retains
both copies of every overlap, and the glued law is supported on their equality.
-/

noncomputable section
open scoped Classical

namespace Erdos571.BlockEntropy
open Law

universe u v w
variable {A B H X Y : Type*} [Fintype A] [Fintype B] [Fintype H] [Fintype X] [Fintype Y]

/-- A profile with matching left and right reference marginals and matching
left and right tilted marginals. Both equalities are exact laws. -/
structure Segment (A : Type*) [Fintype A] {X : Type*} [Fintype X] (π μ : Law X) where
  profile : Profile A
  left : A → X
  right : A → X
  ref_left : profile.ref.map left = π
  ref_right : profile.ref.map right = π
  wit_left : profile.wit.map left = μ
  wit_right : profile.wit.map right = μ

namespace Segment
variable {π μ : Law X}

/-- Any segment already supplies the support condition needed for rebasing. -/
theorem marginal_ac (s : Segment A π μ) : AC μ π := by
  have h := s.profile.ac.map s.left
  rwa [s.ref_left, s.wit_left] at h

/-- One ordinary overlap, with no implicit independence premise. -/
def join (s : Segment A π μ) (t : Segment B π μ) : Segment (A × B) π μ where
  profile := s.profile.glue t.profile s.right t.left
    (s.ref_right.trans t.ref_left.symm) (s.wit_right.trans t.wit_left.symm)
  left := s.left ∘ Prod.fst
  right := t.right ∘ Prod.snd
  ref_left := by rw [← map_map, Profile.glue, map_glue_fst]; exact s.ref_left
  ref_right := by rw [← map_map, Profile.glue, map_glue_snd]; exact t.ref_right
  wit_left := by rw [← map_map, Profile.glue, map_glue_fst]; exact s.wit_left
  wit_right := by rw [← map_map, Profile.glue, map_glue_snd]; exact t.wit_right

theorem cost_join (s : Segment A π μ) (t : Segment B π μ) :
    (s.join t).profile.cost = s.profile.cost + t.profile.cost - kl μ π := by
  change (s.profile.glue t.profile s.right t.left _ _).cost = _
  rw [Profile.cost_glue, s.wit_right, s.ref_right]

/-- The explicitly reflected bridge. The same half law is used on both sides;
for walk applications the second copy is read in reverse order. -/
def bridge (p : Law H) (endpt : H → X) (mid : H → Y)
    (hπ : p.map endpt = π) (hμ : AC μ π) : Segment (H × H) π μ where
  profile := Profile.unmarked (p.reflection mid)
    ((p.rebase endpt μ (hπ ▸ hμ)).reflection mid)
    (p.reflection_ac endpt mid μ (hπ ▸ hμ))
  left := endpt ∘ Prod.fst
  right := endpt ∘ Prod.snd
  ref_left := by dsimp only [Profile.unmarked]; rw [map_reflection_left, hπ]
  ref_right := by dsimp only [Profile.unmarked]; rw [map_reflection_right, hπ]
  wit_left := by dsimp only [Profile.unmarked]; rw [map_reflection_left, map_rebase]
  wit_right := by dsimp only [Profile.unmarked]; rw [map_reflection_right, map_rebase]

theorem cost_bridge (p : Law H) (endpt : H → X) (mid : H → Y)
    (hπ : p.map endpt = π) (hμ : AC μ π) :
    (bridge p endpt mid hπ hμ).profile.cost = 2 * kl μ π -
      kl ((p.rebase endpt μ (hπ ▸ hμ)).map mid) (p.map mid) := by
  rw [bridge, Profile.cost_unmarked, kl_reflection]
  congr 1
  rw [hπ]

/-- Append a reflected bridge and another copy of the block. -/
def step (s : Segment A π μ) (b : Segment B π μ)
    (p : Law H) (endpt : H → X) (mid : H → Y) (hπ : p.map endpt = π) :
    Segment ((A × (H × H)) × B) π μ :=
  (s.join (bridge p endpt mid hπ s.marginal_ac)).join b

/-- The two endpoint-overlap costs exactly cancel the `2D` of reflection. -/
theorem cost_step (s : Segment A π μ) (b : Segment B π μ)
    (p : Law H) (endpt : H → X) (mid : H → Y) (hπ : p.map endpt = π) :
    (s.step b p endpt mid hπ).profile.cost = s.profile.cost + b.profile.cost -
      kl ((p.rebase endpt μ (hπ ▸ s.marginal_ac)).map mid) (p.map mid) := by
  rw [step, cost_join, cost_join, cost_bridge]
  ring

theorem cost_step_le (s : Segment A π μ) (b : Segment B π μ)
    (p : Law H) (endpt : H → X) (mid : H → Y) (hπ : p.map endpt = π) :
    (s.step b p endpt mid hπ).profile.cost ≤ s.profile.cost + b.profile.cost := by
  rw [cost_step]
  exact sub_le_self _ (kl_nonneg ((p.rebase_ac endpt μ (hπ ▸ s.marginal_ac)).map mid))

/-- A reversed ordinary block, tilted by its *same* bounded profile. -/
def ofReversal (p : Law A) (left right : A → X) (rev : A ≃ A)
    (hp : ∀ x, p (rev x) = p x) (he : ∀ x, right (rev x) = left x)
    (f : A → ℝ) (hf : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    (hr : ∀ x, f (rev x) = f x) (hδ : 0 < p.expect f) :
    Segment A (p.map left) ((p.tilt f hf hδ).map left) where
  profile := Profile.tilted p f hf hf1 hδ
  left := left
  right := right
  ref_left := rfl
  ref_right := (p.map_eq_of_reversal left right rev hp he).symm
  wit_left := rfl
  wit_right := (p.tilt_endpoints left right rev hp he f hf hδ hr).symm

end Segment

/-- `n` bridges and `n+1` blocks. All overlap coordinates are retained. -/
def ChainSpace (B : Type u) (H : ℕ → Type u) (n : ℕ) : Type u :=
  Nat.rec B (fun k A => (A × (H k × H k)) × B) n

instance chainSpaceFintype {B : Type u} {H : ℕ → Type u} [Fintype B]
    [∀ n, Fintype (H n)] (n : ℕ) : Fintype (ChainSpace B H n) :=
  Nat.rec (motive := fun k => Fintype (ChainSpace B H k)) (inferInstanceAs (Fintype B))
    (fun k ih => @instFintypeProd (ChainSpace B H k × (H k × H k)) B
      (@instFintypeProd (ChainSpace B H k) (H k × H k) ih inferInstance) inferInstance) n

/-- Product of the block values, ignoring bridge and unused-branch coordinates. -/
def chainValue {B : Type u} {H : ℕ → Type u} (f : B → ℝ) (n : ℕ) : ChainSpace B H n → ℝ :=
  Nat.rec (motive := fun k => ChainSpace B H k → ℝ) f (fun _ prev z => prev z.1.1 * f z.2) n

section Chain
variable {B : Type u} {H : ℕ → Type u} {Y : ℕ → Type v}
  [Fintype B] [∀ n, Fintype (H n)] [∀ n, Fintype (Y n)]
  {π μ : Law X}

/-- The normalized finite reference and witness are built, rather than assumed. -/
def chain (b : Segment B π μ) (half : ∀ n, Law (H n))
    (endpt : ∀ n, H n → X) (mid : ∀ n, H n → Y n)
    (hπ : ∀ n, (half n).map (endpt n) = π) (n : ℕ) : Segment (ChainSpace B H n) π μ :=
  Nat.rec (motive := fun k => Segment (ChainSpace B H k) π μ) b
    (fun k prev => prev.step b (half k) (endpt k) (mid k) (hπ k)) n

theorem chain_value (b : Segment B π μ) (half : ∀ n, Law (H n))
    (endpt : ∀ n, H n → X) (mid : ∀ n, H n → Y n)
    (hπ : ∀ n, (half n).map (endpt n) = π) (n : ℕ) :
    (chain b half endpt mid hπ n).profile.value = chainValue b.profile.value n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext z
    change ((chain b half endpt mid hπ n).profile.value z.1.1 * 1) * b.profile.value z.2 = _
    rw [mul_one, ih]
    rfl

/-- No entropy bound is a hypothesis: the linear cost is derived by induction. -/
theorem chain_cost_le (b : Segment B π μ) (half : ∀ n, Law (H n))
    (endpt : ∀ n, H n → X) (mid : ∀ n, H n → Y n)
    (hπ : ∀ n, (half n).map (endpt n) = π) (n : ℕ) :
    (chain b half endpt mid hπ n).profile.cost ≤ (n+1 : ℕ) * b.profile.cost := by
  induction n with
  | zero => simp only [chain, Nat.zero_add, Nat.cast_one, one_mul]; rfl
  | succ n ih =>
    have hs := (chain b half endpt mid hπ n).cost_step_le b (half n) (endpt n) (mid n) (hπ n)
    change (chain b half endpt mid hπ (n+1)).profile.cost ≤ _ at hs
    push_cast
    push_cast at ih
    linarith

/-- The exact finite-probability even-reflection correlation theorem. Only
reversal, boundedness, and the common half-bridge endpoint law are premises.
`n+1` is the number of ordinary blocks, and `n` the number of bridges. -/
theorem same_profile_chain (p : Law B) (left right : B → X) (rev : B ≃ B)
    (hp : ∀ x, p (rev x) = p x) (he : ∀ x, right (rev x) = left x)
    (f : B → ℝ) (hf : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    (hr : ∀ x, f (rev x) = f x) (hδ : 0 < p.expect f)
    (half : ∀ n, Law (H n)) (endpt : ∀ n, H n → X) (mid : ∀ n, H n → Y n)
    (hπ : ∀ n, (half n).map (endpt n) = p.map left) (n : ℕ) :
    (p.expect f)^(n+1) ≤
      (chain (Segment.ofReversal p left right rev hp he f hf hf1 hr hδ)
        half endpt mid hπ n).profile.ref.expect (chainValue f n) := by
  let b := Segment.ofReversal p left right rev hp he f hf hf1 hr hδ
  have hc := chain_cost_le b half endpt mid hπ n
  have hb : b.profile.cost = -Real.log (p.expect f) := Profile.cost_tilted p f hf hf1 hδ
  rw [hb] at hc
  have h := (chain b half endpt mid hπ n).profile.power_le_mean hδ (n+1) (by nlinarith [hc])
  change (p.expect f)^(n+1) ≤ (chain b half endpt mid hπ n).profile.ref.expect (chainValue f n)
  simpa only [Profile.mean, chain_value, show b.profile.value = f from rfl] using h

/-- The right boundary of a chain is the right boundary of its last block. -/
theorem chain_right_congr {μ' : Law X} (b : Segment B π μ) (b' : Segment B π μ')
    (hr : b.right = b'.right) (half : ∀ n, Law (H n))
    (endpt : ∀ n, H n → X) (mid : ∀ n, H n → Y n)
    (hπ : ∀ n, (half n).map (endpt n) = π) (n : ℕ) :
    (chain b half endpt mid hπ n).right = (chain b' half endpt mid hπ n).right := by
  cases n with
  | zero => exact hr
  | succ n => change b.right ∘ Prod.snd = b'.right ∘ Prod.snd; rw [hr]

/-- The ordinary reference does not depend on the witness, its marginal, or the
profile used to construct it. This separates it from the positive-mean tilt. -/
theorem chain_reference_congr {μ' : Law X} (b : Segment B π μ) (b' : Segment B π μ')
    (hp : b.profile.ref = b'.profile.ref) (hl : b.left = b'.left) (hr : b.right = b'.right)
    (half : ∀ n, Law (H n)) (endpt : ∀ n, H n → X) (mid : ∀ n, H n → Y n)
    (hπ : ∀ n, (half n).map (endpt n) = π) (n : ℕ) :
    (chain b half endpt mid hπ n).profile.ref = (chain b' half endpt mid hπ n).profile.ref := by
  induction n with
  | zero => exact hp
  | succ n ih =>
    have hright := chain_right_congr b b' hr half endpt mid hπ n
    change ((chain b half endpt mid hπ n).step b (half n) (endpt n) (mid n) (hπ n)).profile.ref =
      ((chain b' half endpt mid hπ n).step b' (half n) (endpt n) (mid n) (hπ n)).profile.ref
    dsimp only [Segment.step, Segment.join, Profile.glue, Segment.bridge, Profile.unmarked]
    simp only [ih, hp, hl, hright]

/-- Reference block data with no success profile and no positive-mean premise. -/
def plainBlock (p : Law B) (left right : B → X) (he : p.map left = p.map right) :
    Segment B (p.map left) (p.map left) where
  profile := Profile.unmarked p p (AC.refl p)
  left := left
  right := right
  ref_left := rfl
  ref_right := he.symm
  wit_left := rfl
  wit_right := he.symm

/-- The unconditional joint reference law. Its definition contains no tilt or
profile, and is also meaningful when the success expectation is zero. -/
def referenceChain (p : Law B) (left right : B → X) (he : p.map left = p.map right)
    (half : ∀ n, Law (H n)) (endpt : ∀ n, H n → X) (mid : ∀ n, H n → Y n)
    (hπ : ∀ n, (half n).map (endpt n) = p.map left) (n : ℕ) : Law (ChainSpace B H n) :=
  (chain (plainBlock p left right he) half endpt mid hπ n).profile.ref

theorem chainValue_nonneg (f : B → ℝ) (hf : ∀ x, 0 ≤ f x) (n : ℕ)
    (z : ChainSpace B H n) : 0 ≤ chainValue f n z := by
  induction n with
  | zero => exact hf z
  | succ n ih => exact mul_nonneg (ih _) (hf _)

/-- The bounded-profile theorem for the unconditional joint reference, including
zero mean. Every overlap and both half-bridges are integrated by their actual
finite laws. Only identical, reversal-invariant block profiles are asserted. -/
theorem same_profile_referenceChain (p : Law B) (left right : B → X) (rev : B ≃ B)
    (hp : ∀ x, p (rev x) = p x) (he : ∀ x, right (rev x) = left x)
    (f : B → ℝ) (hf : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    (hr : ∀ x, f (rev x) = f x)
    (half : ∀ n, Law (H n)) (endpt : ∀ n, H n → X) (mid : ∀ n, H n → Y n)
    (hπ : ∀ n, (half n).map (endpt n) = p.map left) (n : ℕ) :
    (p.expect f)^(n+1) ≤
      (referenceChain p left right (p.map_eq_of_reversal left right rev hp he)
        half endpt mid hπ n).expect (chainValue f n) := by
  by_cases hδ : p.expect f = 0
  · rw [hδ, zero_pow (Nat.succ_ne_zero n)]
    exact Law.expect_nonneg _ (chainValue_nonneg f hf n)
  · have hδpos : 0 < p.expect f := lt_of_le_of_ne (p.expect_nonneg hf) (Ne.symm hδ)
    have h := same_profile_chain p left right rev hp he f hf hf1 hr hδpos half endpt mid hπ n
    have hid := chain_reference_congr
      (Segment.ofReversal p left right rev hp he f hf hf1 hr hδpos)
      (plainBlock p left right (p.map_eq_of_reversal left right rev hp he))
      rfl rfl rfl half endpt mid hπ n
    rw [hid] at h
    exact h

end Chain
end Erdos571.BlockEntropy
