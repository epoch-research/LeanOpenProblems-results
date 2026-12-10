import Submission.Proof.Group127Keys

/-! # Signed reindexing before taking any absolute values

For a fixed numerical key the inverse of the slot designation is single
valued. We zero-extend on the whole Cartesian box, then use normalized
integer means; the exact price is the box volume, not the number of names. -/
namespace Erdos970.Research.Group127
open Finset Supply126 Surplus127 ClassSmooth126
open scoped BigOperators
open scoped Classical
noncomputable section
variable (F : Family)

def scalar (g : Key F.r) := F.fixedCoeff g.d g.e g.f g.t * 2^(F.r+1)
def prefactor (g : Key F.r) := |scalar F g| * g.1.vol

def entry (N b k H p R : ℕ) (g : Key F.r) (q : ℕ) (u : Fin F.r → ℕ) : ℂ := by
  classical exact if mask F H g q u then (tariff q u:ℂ) * mode N b k R (p*g.m*q*∏ i,u i) g.h else 0

def inner (N b k H p R : ℕ) (g : Key F.r) (q : ℕ) := 𝔼 u ∈ g.1.rows, entry F N b k H p R g q u
def joint (N b k H p R : ℕ) (g : Key F.r) := 𝔼 q ∈ ints g.Q, inner F N b k H p R g q
def qscore (N b k H p R : ℕ) (g : Key F.r) := 𝔼 q ∈ ints g.Q, ‖inner F N b k H p R g q‖

theorem retained_atoms (N b k H p R : ℕ) : F.retainedSum N b k H p R =
    ∑ x ∈ atoms F H, F.parent N b k p R x.d x.a x.e x.h := by
  classical
  rw [atoms,sum_sigma,sum_product,Family.retainedSum]
  apply sum_congr rfl; intro d _; apply sum_congr rfl; intro a _
  rw [sum_product,sum_filter]; rfl

/-- Exact finite reindexing of *any* signed or complex atom test. -/
theorem fiber_box {M : Type*} [AddCommMonoid M] (H : ℕ) (g : Key F.r) (z : Atom → M) :
    ∑ x ∈ atoms F H with key F x = g, z x = ∑ v ∈ g.1.points, if mask F H g v.1 v.2 then z (rebuild g v) else 0 := by
  classical
  rw [← sum_filter]; apply sum_nbij' (readPoint F) (rebuild g)
  · intro x hx; obtain ⟨hr,hg⟩ := mem_filter.mp hx; subst g
    exact mem_filter.mpr ⟨readPoint_mem F hr,by unfold mask; dsimp only; rw [rebuild_read F hr]; exact ⟨hr,rfl,rfl⟩⟩
  · intro v hv; obtain ⟨_,hx,hk,_⟩ := mem_filter.mp hv; exact mem_filter.mpr ⟨hx,hk⟩
  · intro x hx; obtain ⟨hr,rfl⟩ := mem_filter.mp hx; exact rebuild_read F hr
  · exact fun v hv => (mem_filter.mp hv).2.2.2
  · intro x hx; obtain ⟨hr,rfl⟩ := mem_filter.mp hx; rw [rebuild_read F hr]

theorem sum_entry (N b k H p R : ℕ) (g : Key F.r) :
    ∑ x ∈ atoms F H with key F x = g, F.parent N b k p R x.d x.a x.e x.h =
      scalar F g * ∑ v ∈ g.1.points, (entry F N b k H p R g v.1 v.2).re := by
  classical
  rw [fiber_box,mul_sum]; apply sum_congr rfl; rintro ⟨q,u⟩ _
  by_cases ok : mask F H g q u
  · have spec := (mask_iff F H g q u).mp ok
    obtain ⟨_,ha,_,_,_,ef,eu,_,_⟩ := spec
    have hs : List.ofFn u = slots F.S F.r (decode g q u).2.2 := (congrArg List.ofFn eu.symm).trans (row_spec F ha)
    have ep : F.slotProd (decode g q u) = ∏ i,u i := by rw [← row_prod F ha,eu]
    rw [if_pos ok]; unfold entry; rw [if_pos ok,Complex.re_ofReal_mul]
    change F.parent N b k p R g.d (decode g q u) g.e g.h = _
    rw [F.parent_tariff ha u hs,ep,ef]; exact mul_assoc ..
  · simp [entry,ok]

/-- Signed normalized form of (5). The target mean is over all Q integers,
and the slot mean is over a full Cartesian product (no conditioning). -/
theorem retained_grouped (N b k H p R : ℕ) : F.retainedSum N b k H p R =
    ∑ g ∈ groups F H, (scalar F g*g.1.vol) * (joint F N b k H p R g).re := by
  classical
  rw [retained_atoms,← sum_fiberwise_of_maps_to (fun x hx => mem_image_of_mem (key F) hx : ∀ x ∈ atoms F H, key F x ∈ groups F H)]
  apply sum_congr rfl; intro g _; rw [sum_entry]
  have ej : joint F N b k H p R g = 𝔼 v ∈ g.1.points, entry F N b k H p R g v.1 v.2 := (expect_product' ..).symm
  rw [ej,expect_eq_sum_div_card,Box.card_points]
  by_cases hv : g.1.vol = 0
  · have hp : g.1.points = ∅ := card_eq_zero.mp ((Box.card_points _).trans hv); simp [hp,hv]
  · have nz : (g.1.vol:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hv
    rw [← Complex.ofReal_natCast, Complex.div_ofReal_re,Complex.re_sum]; field_simp

end
end Erdos970.Research.Group127
