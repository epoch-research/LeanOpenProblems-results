import Submission.D713Defs

/-! Finite uniform averages, normalized permutation Hamming distance, and a
three-quarters test for finite groups. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true
namespace D713.Latin
open Finset
open scoped Classical
noncomputable section
variable {X Y : Type*} [Fintype X] [Fintype Y]

def avg (f : X → ℝ) : ℝ := univ.expect f

theorem avg_mono {f g : X → ℝ} (h : ∀ x, f x ≤ g x) : avg f ≤ avg g :=
  expect_le_expect fun x _ ↦ h x

theorem avg_nn {f : X → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ avg f := expect_nonneg fun x _ ↦ h x

@[simp] theorem avg_const [Nonempty X] (a : ℝ) : avg (fun _ : X ↦ a) = a :=
  expect_const univ_nonempty _

@[simp] theorem avg_add (f g : X → ℝ) : avg (fun x ↦ f x + g x) = avg f + avg g :=
  expect_add_distrib _ _ _

@[simp] theorem avg_mul (a : ℝ) (f : X → ℝ) : avg (fun x ↦ a * f x) = a * avg f :=
  (mul_expect _ _ _).symm

theorem avg_swap (f : X → Y → ℝ) : avg (fun x ↦ avg (f x)) = avg (fun y ↦ avg (fun x ↦ f x y)) :=
  expect_comm _ _ _

@[simp] theorem avg_perm (p : Equiv.Perm X) (f : X → ℝ) : avg (fun x ↦ f (p x)) = avg f :=
  expect_equiv p (by simp) (by simp)

theorem exists_le_avg [Nonempty X] (f : X → ℝ) : ∃ x, f x ≤ avg f :=
  (exists_le_of_expect_le univ_nonempty (le_refl (avg f))).imp fun _ h ↦ h.2

def bit (p : Prop) : ℝ := if p then 1 else 0
@[simp] theorem bit_pos {p : Prop} (h : p) : bit p = 1 := if_pos h
@[simp] theorem bit_neg {p : Prop} (h : ¬p) : bit p = 0 := if_neg h
@[simp] theorem bit_nn (p : Prop) : 0 ≤ bit p := by unfold bit; split <;> norm_num

theorem bit_lt_one {p : Prop} (h : bit p < 1) : ¬p := fun hp ↦ by simp [hp] at h

theorem card_avg_bit (p : X → Prop) : (Fintype.card X : ℝ) * avg (fun x ↦ bit (p x)) =
    (univ.filter p).card := by simp [avg,bit]

theorem avg_markov (f : X → ℝ) (h : ∀ i, 0 ≤ f i) (a : ℝ) :
    a * avg (fun i ↦ bit (a < f i)) ≤ avg f := by
  rw [← avg_mul]; apply avg_mono; intro i; by_cases he : a < f i
  · simp [he, he.le]
  · simp [he, h i]

/-- Pointwise disagreement. -/
def err {Z : Type*} (a b : Z) : ℝ := bit (a ≠ b)
@[simp] theorem err_self {Z : Type*} (a : Z) : err a a = 0 := by simp [err]
@[simp] theorem err_nn {Z : Type*} (a b : Z) : 0 ≤ err a b := bit_nn _
theorem err_symm {Z : Type*} (a b : Z) : err a b = err b a := by unfold err; rw [ne_comm]
theorem err_tri {Z : Type*} (a b c : Z) : err a c ≤ err a b + err b c := by
  by_cases h : a = b
  · simp [h]
  · by_cases h' : b = c <;> by_cases h'' : a = c <;> simp_all [err,bit]
omit [Fintype X] in
@[simp] theorem err_perm (p : Equiv.Perm X) (a b : X) : err (p a) (p b) = err a b := by simp [err]

/-- Bi-invariant Hamming distance, on scale one. -/
def hd (a b : Equiv.Perm X) := avg fun x ↦ err (a x) (b x)
@[simp] theorem hd_nn (a b : Equiv.Perm X) : 0 ≤ hd a b := avg_nn fun _ ↦ err_nn ..
@[simp] theorem hd_self [Nonempty X] (a : Equiv.Perm X) : hd a a = 0 := by simp [hd]
theorem hd_symm (a b : Equiv.Perm X) : hd a b = hd b a := by simp only [hd,err_symm (a _) (b _)]
theorem hd_tri (a b c : Equiv.Perm X) : hd a c ≤ hd a b + hd b c := by
  unfold hd; rw [← avg_add]; exact avg_mono fun _ ↦ err_tri ..
@[simp] theorem hd_left (a b c : Equiv.Perm X) : hd (a*b) (a*c) = hd b c := by
  simp [hd, Equiv.Perm.mul_apply]
@[simp] theorem hd_right (a b c : Equiv.Perm X) : hd (a*c) (b*c) = hd a b :=
  avg_perm c (fun x ↦ err (a x) (b x))
@[simp] theorem hd_inv (a b : Equiv.Perm X) : hd a⁻¹ b⁻¹ = hd a b := by
  rw [← hd_left b, ← hd_right _ _ a]; simp [mul_assoc, hd_symm b a]
theorem hd_mul (a b c d : Equiv.Perm X) : hd (a*b) (c*d) ≤ hd a c + hd b d := by
  simpa using hd_tri (a*b) (c*b) (c*d)

/-- If fewer than one quarter of a finite group fail the square test, its order
is a power of two. Four translates of the good set have a common point. -/
theorem power_two_of_three_quarters {G : Type*} [Fintype G] [Group G]
    (h : avg (fun x : G ↦ bit (x⁻¹ ≠ x)) < 1/4) : ∃ j : ℕ, Fintype.card G = 2^j := by
  let b (x : G) := bit (x⁻¹ ≠ x)
  have tr (g : G) : avg (fun x ↦ b (g*x)) = avg b := avg_perm (Equiv.mulLeft g) b
  have pick (a g : G) : ∃ x : G, x⁻¹ = x ∧ (a*x)⁻¹ = a*x ∧
      (g*x)⁻¹ = g*x ∧ (a*(g*x))⁻¹ = a*(g*x) := by
    obtain ⟨x,hx⟩ := exists_le_avg fun x ↦ b x + b (a*x) + b (g*x) + b ((a*g)*x)
    simp only [avg_add,tr] at hx
    change avg b < 1/4 at h
    have H {z : G} (h' : b z < 1) : z⁻¹ = z := not_not.mp (bit_lt_one h')
    have nn (z : G) : 0 ≤ b z := bit_nn _
    rw [mul_assoc] at hx
    exact ⟨x,H (by linarith [nn (a*x),nn (g*x),nn (a*(g*x))]),
      H (by linarith [nn x,nn (g*x),nn (a*(g*x))]), H (by linarith [nn x,nn (a*x),nn (a*(g*x))]),
      H (by linarith [nn x,nn (a*x),nn (g*x)])⟩
  have central (a : G) (ha : a⁻¹ = a) (g : G) : a*g = g*a := by
    obtain ⟨x,hx,hy,hz,hw⟩ := pick a g
    rw [mul_inv_rev,hx,ha] at hy
    rw [mul_inv_rev,hz,ha] at hw
    apply mul_right_cancel (b := x); calc
      a*g*x = a*(g*x) := mul_assoc ..
      _ = g*(x*a) := by rw [← hw,mul_assoc]
      _ = g*a*x := by rw [hy,mul_assoc]
  have pg : IsPGroup 2 G := by
    intro g
    obtain ⟨x,hx,_,hz,_⟩ := pick 1 g
    have he := central x hx g⁻¹
    rw [mul_inv_rev,hx,he] at hz
    have hg : g⁻¹ = g := mul_right_cancel hz
    refine ⟨1,?_⟩; rw [pow_one,sq]; simpa only [hg] using inv_mul_cancel g
  simpa [Nat.card_eq_fintype_card] using pg.exists_card_eq

end
end D713.Latin
