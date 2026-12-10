import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Euclidean.Basic
import Mathlib.Analysis.Complex.Basic

/-! # Finite inputs to pairwise sampling at actual circle centers

The three labels are single-valued on actual centers, and are distinct at each occupied
center, not necessarily across the three role pools.  The dictionary for the third label can
encode an arbitrary companion. Only the *original* third point must be recoverable from the
joint dictionary; no injectivity of the map to the companion is needed.
-/

namespace Erdos104.PairCapsAssist25
open Finset Function

abbrev P := EuclideanSpace ℝ (Fin 2)

open scoped Classical in
/-- Fibers of a pair of injectively encoded, distinct proper unit witnesses have size ≤ 2.
The optional labeling of the centers allows using any injective-on-sites representation. -/
theorem encoded_cap {E X Y : Type*} (W : Finset E) (q a b : E → P)
    (hq : Set.InjOn q W) (hab : ∀ e ∈ W, a e ≠ b e)
    (ha : ∀ e ∈ W, dist (q e) (a e) = 1) (hb : ∀ e ∈ W, dist (q e) (b e) = 1)
    (A : P → X) (B : P → Y) (hA : Injective A) (hB : Injective B) (x : X) (y : Y) :
    (W.filter fun e => A (a e) = x ∧ B (b e) = y).card ≤ 2 := by
  classical
  by_contra! h
  obtain ⟨r,s,t,hr,hs,ht,hrs,hrt,hst⟩ := Finset.two_lt_card_iff.mp h
  obtain ⟨hr,hrx,hry⟩ := Finset.mem_filter.mp hr
  obtain ⟨hs,hsx,hsy⟩ := Finset.mem_filter.mp hs
  obtain ⟨ht,htx,hty⟩ := Finset.mem_filter.mp ht
  have hsa : a s = a r := hA (hsx.trans hrx.symm)
  have hta : a t = a r := hA (htx.trans hrx.symm)
  have hsb : b s = b r := hB (hsy.trans hry.symm)
  have htb : b t = b r := hB (hty.trans hry.symm)
  have h := EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two
    (V := P) (P := P) (by simp) (hab r hr) (fun e => hrs (hq hr hs e))
    (ha r hr) (hsa ▸ ha s hs) (hta ▸ ha t ht) (hb r hr) (hsb ▸ hb s hs) (htb ▸ hb t ht)
  exact h.elim (fun e => hrt (hq hr ht e.symm)) (fun e => hst (hq hs ht e.symm))

open scoped Classical in
/-- Range bounds continue to hold for every deterministic dictionary, including the joint
`c ↦ (c,d c)` feature, without a separate fourth image budget. -/
theorem encoded_size {E X : Type*} (W T : Finset E) (hWT : W ⊆ T) (a : E → P)
    (A : P → X) {n : ℕ} (ha : (T.image a).card ≤ n) :
    (W.image fun e => A (a e)).card ≤ n := by
  classical
  change ((W.image (A ∘ a)).card ≤ n)
  rw [← Finset.image_image]
  exact Finset.card_image_le.trans ((Finset.card_le_card (Finset.image_subset_image hWT)).trans ha)

/-- Ordinary and joint feature dictionaries in split coordinates. The leading coordinate
alone separates the original real points, including when the companion map is constant. -/
def cd (p : P) : ℂ := ⟨p 0,p 1⟩

theorem cd_injective : Injective cd := by
  intro p s h
  ext j
  fin_cases j
  · exact congrArg Complex.re h
  · exact congrArg Complex.im h

noncomputable def split (p : P) : Fin 2 → ℂ := ![cd p, star (cd p)]

noncomputable def hub (d : P → P) (c : P) : Fin 4 → ℂ :=
  ![cd c, star (cd c), cd (d c), star (cd (d c))]

theorem split_injective : Injective split :=
  fun _ _ h => cd_injective (congrFun h 0)

theorem hub_injective (d : P → P) : Injective (hub d) :=
  fun _ _ h => cd_injective (congrFun h 0)

open scoped Classical in
/-- The six actual finite hypotheses of the three-role sampler, before its three
`fiberBound_pair_iff` and three `roleRange_eq_image` rewrites. -/
structure Caps {E X Y H : Type*} (W : Finset E) (n : ℕ) (x : E → X) (y : E → Y)
    (h : E → H) : Prop where
  width_a : (W.image x).card ≤ n
  width_b : (W.image y).card ≤ n
  width_h : (W.image h).card ≤ n
  pair_ab : ∀ u v, (W.filter fun e => x e = u ∧ y e = v).card ≤ 2
  pair_ah : ∀ u v, (W.filter fun e => x e = u ∧ h e = v).card ≤ 2
  pair_bh : ∀ u v, (W.filter fun e => y e = u ∧ h e = v).card ≤ 2

open scoped Classical in
/-- Codes may depend on the stage and the third code may include any amount of auxiliary
information determined by `c`. Works for either orientation of the first two endpoints. -/
theorem caps {E X Y H : Type*} (W T : Finset E) (hWT : W ⊆ T) (q a b c : E → P) (n : ℕ)
    (hq : Set.InjOn q W)
    (budget : (T.image a).card ≤ n ∧ (T.image b).card ≤ n ∧ (T.image c).card ≤ n)
    (proper : ∀ z ∈ W, a z ≠ b z ∧ a z ≠ c z ∧ b z ≠ c z)
    (unit : ∀ z ∈ W, dist (q z) (a z) = 1 ∧ dist (q z) (b z) = 1 ∧ dist (q z) (c z) = 1)
    (A : P → X) (B : P → Y) (C : P → H) (hA : Injective A) (hB : Injective B)
    (hC : Injective C) : Caps W n (A ∘ a) (B ∘ b) (C ∘ c) where
  width_a := encoded_size W T hWT a A budget.1
  width_b := encoded_size W T hWT b B budget.2.1
  width_h := encoded_size W T hWT c C budget.2.2
  pair_ab := encoded_cap W q a b hq (fun z hz => (proper z hz).1)
    (fun z hz => (unit z hz).1) (fun z hz => (unit z hz).2.1) A B hA hB
  pair_ah := encoded_cap W q a c hq (fun z hz => (proper z hz).2.1)
    (fun z hz => (unit z hz).1) (fun z hz => (unit z hz).2.2) A C hA hC
  pair_bh := encoded_cap W q b c hq (fun z hz => (proper z hz).2.2)
    (fun z hz => (unit z hz).2.1) (fun z hz => (unit z hz).2.2) B C hB hC

end Erdos104.PairCapsAssist25
