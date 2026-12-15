import Mathlib
import Submission.RoundNet

/-!
# A group of rounded permutations

Equip the separated net of permutations with a group law. The error in products
is much smaller than the separation, so ordinary group identities in the
ambient symmetric group give exact identities in the net. The representatives
from the frame provide enough involutions to force this group to be a 2-group.
-/

open Finset
open scoped Classical BigOperators
namespace EP713
noncomputable section

namespace Round
variable {X G : Type} [Fintype X] [Nonempty X]

namespace Net
variable {F : Frame X} (N : Net F G)

/-- The rounded multiplication, inversion and unit satisfy the group axioms. -/
lemma round_group : ∃ _ : Group G, Close (1/50) (N.f 1) 1 ∧
    ∀ g h, Close (1/50) (N.f (g * h)) (N.f g * N.f h) := by
  choose m hm using N.mul_approx
  choose i hi using N.inv_approx
  obtain ⟨e, he⟩ := N.one_approx
  have assoc (a b c : G) : m (m a b) c = m a (m b c) := by
    have h := (hm (m a b) c).trans ((hm a b).right (N.f c))
    have k := (hm a (m b c)).trans ((hm b c).left (N.f a))
    rw [mul_assoc] at h
    exact N.sep _ _ ((h.trans k.symm).lt (by norm_num))
  have unit (a : G) : m e a = a := by
    have h := (hm e a).trans (he.right (N.f a))
    rw [one_mul] at h
    exact N.sep _ _ (h.lt (by norm_num))
  have inv (a : G) : m (i a) a = e := by
    have h := (hm (i a) a).trans ((hi a).right (N.f a))
    rw [inv_mul_cancel] at h
    exact N.sep _ _ ((h.trans he.symm).lt (by norm_num))
  let : Mul G := ⟨m⟩
  let : Inv G := ⟨i⟩
  let : One G := ⟨e⟩
  exact ⟨Group.ofLeftAxioms assoc unit inv, he, hm⟩

/-- Each good point yields a distinct group element squaring to the identity. -/
lemma lower [Group G] [Fintype G] (he : Close (1/50) (N.f 1) 1)
    (hm : ∀ g h, Close (1/50) (N.f (g * h)) (N.f g * N.f h)) :
    (1 - 1/1000) * (Fintype.card X : ℝ) ≤ (#{g : G | g * g = 1} : ℝ) := by
  choose r hr using N.rep_approx
  apply F.dense.card_le r
  · intro a _
    refine mem_filter.mpr ⟨mem_univ _, N.sep _ _ ?_⟩
    have ht := (hm (r a) (r a)).trans ((hr a).mul (hr a))
    exact (ht.trans ((F.square a).trans he.symm)).lt (by norm_num)
  · intro a b ha hb hab
    have h := hr a
    rw [hab] at h
    by_contra hn
    exact ((h.symm.trans (hr b)).lt (d := 9/10) (by norm_num)).not_ge (F.far a b ha hb hn)

end Net

/-- More than three quarters of a finite group squaring to one forces every
square to be one. To prove centrality of `x`, find `z` with all four of
`z, x*z, y*z, x*(y*z)` squaring to one. -/
lemma two_group [Group G] [Fintype G] (h : Likely (1/5) (fun x : G => x * x = 1)) :
    IsPGroup 2 G := by
  have pair (x : G) : Likely (1/5 + 1/5) (fun z => z * z = 1 ∧ (x*z) * (x*z) = 1) :=
    h.and (h.comp (Equiv.mulLeft x))
  have comm (x y : G) (hx : x * x = 1) (hy : y * y = 1) (hxy : (x*y) * (x*y) = 1) :
      x * y = y * x := by
    calc
      x * y = (x * y)⁻¹ := (inv_eq_of_mul_eq_one_left hxy).symm
      _ = y * x := by rw [mul_inv_rev, inv_eq_of_mul_eq_one_left hx, inv_eq_of_mul_eq_one_left hy]
  have central (x y : G) (hx : x * x = 1) : x * y = y * x := by
    obtain ⟨z, ⟨hz, hxz⟩, ⟨hyz, hxyz⟩⟩ :=
      ((pair x).and ((pair x).comp (Equiv.mulLeft y))).witness (by norm_num)
    exact mul_right_cancel (calc
      x * y * z = x * (y * z) := mul_assoc ..
      _ = y * z * x := comm x (y*z) hx hyz hxyz
      _ = y * (x * z) := by rw [mul_assoc, comm x z hx hz hxz]
      _ = y * x * z := (mul_assoc ..).symm)
  intro x
  obtain ⟨z, hz, hxz⟩ := (pair x).witness (by norm_num)
  refine ⟨1, ?_⟩
  rw [pow_one, pow_two]
  calc
    x * x = x * x * (z * z) := by rw [hz, mul_one]
    _ = x * (z * x) * z := by rw [central z x hz]; simp only [mul_assoc]
    _ = (x * z) * (x * z) := by simp only [mul_assoc]
    _ = 1 := hxz

lemma Frame.round (F : Frame X) :
    ∃ r : ℕ, 10 * 2^r ≥ 9 * Fintype.card X ∧ 10 * 2^r ≤ 11 * Fintype.card X := by
  obtain ⟨G, fG, ⟨N⟩⟩ := F.hasNet
  obtain ⟨gG, he, hm⟩ := N.round_group
  have hupper := N.upper
  have hlower := N.lower he hm
  have hpos : (0 : ℝ) ≤ Fintype.card X := by positivity
  have hmany : Likely (1/5) (fun x : G => x * x = 1) := by
    rw [Likely.iff_card]
    linarith only [hupper, hlower, hpos]
  obtain ⟨r, hr⟩ := IsPGroup.iff_card.mp (two_group hmany)
  rw [Nat.card_eq_fintype_card] at hr
  have hle : (#{g : G | g * g = 1} : ℝ) ≤ Fintype.card G := by
    exact_mod_cast card_le_univ _
  refine ⟨r, ?_, ?_⟩ <;> rw [← hr]
  · have hh : 10 * (Fintype.card G : ℝ) ≥ 9 * Fintype.card X := by
      linarith only [hlower, hle, hpos]
    exact_mod_cast hh
  · have hh : 10 * (Fintype.card G : ℝ) ≤ 11 * Fintype.card X := by
      linarith only [hupper, hpos]
    exact_mod_cast hh

end Round

variable {X I : Type} [Fintype X] [Nonempty X] [Fintype I] [Nonempty I]

/-- Finite group rounding lemma: the underlying cardinality is close to a power of two. -/
theorem round_perm (H : I → Equiv.Perm X) (o : X)
    (hmix : ∀ s : Finset X, (s.card : ℝ) / Fintype.card X ≤
      (𝔼 i, if H i o ∈ s then (1:ℝ) else 0) + 1/10^24)
    (hbase : (𝔼 i, 𝔼 j, if H i (H j o) = H j (H i o) then (0:ℝ) else 1) ≤ 1/10^24)
    (hcomm : (𝔼 i, 𝔼 j, hd (H i * H j) (H j * H i)) ≤ 1/10^24)
    (hinv : (𝔼 i, hd (H i * H i) 1) ≤ 1/10^24) :
    ∃ r : ℕ, 10 * 2^r ≥ 9 * Fintype.card X ∧ 10 * 2^r ≤ 11 * Fintype.card X := by
  obtain ⟨F⟩ := Round.makeFrame (H := H) (o := o) hmix (Round.good_samples hbase hcomm hinv)
  exact F.round

end
end EP713
