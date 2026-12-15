import Submission.Elimination

/-!
An integer-density form of the list-pairing argument. We retain the full family
of pairs, rather than choosing and freezing two increments in each step.
-/
namespace Erdos431.Cube
noncomputable section
open Finset
set_option linter.unusedSectionVars false
variable {I Z X T : Type} [Fintype I] [Fintype X] [Fintype Z] {r b : ℕ}

open Classical in
def ind (p : Prop) : ℕ := if p then 1 else 0

@[simp] theorem ind_pos {p : Prop} (hp : p) : ind p = 1 := by simp [ind,hp]
@[simp] theorem ind_neg {p : Prop} (hp : ¬p) : ind p = 0 := by simp [ind,hp]

theorem sum_ind (p : X → Prop) [DecidablePred p] : ∑ x, ind (p x) = #{x | p x} := by
  classical
  rw [card_filter]; exact sum_congr rfl fun x _ ↦ by by_cases h : p x <;> simp [h]

omit [Fintype X] in
theorem cs_nat (s : Finset X) (f : X → ℕ) : (∑ x ∈ s, f x)^2 ≤ #s * ∑ x ∈ s, f x ^ 2 := by
  simpa using s.sum_mul_sq_le_sq_mul_sq (fun _ ↦ 1) f

theorem Few.collide {s : Finset I} {f : I → T} (hf : Few s f r)
    {p : I → I → Prop} (h : ∀ y ∈ s, ∀ y' ∈ s, f y = f y' → p y y') :
    (#s)^2 ≤ r * ∑ y, ∑ y', ind (p y y') := by
  classical
  let g t := #{x ∈ s | f x = t}
  have hi (x : I) (hx : x ∈ s) : f x ∈ s.image f := mem_image_of_mem _ hx
  have h1 : ∑ t ∈ s.image f, g t = #s := by
    simpa only [g,filter_true_of_mem hi] using sum_card_fiberwise_eq_card_filter s (s.image f) f
  have h2 : ∑ t ∈ s.image f, g t ^ 2 = ∑ x ∈ s, g (f x) := by
    conv_rhs => rw [← sum_fiberwise_of_maps_to hi]
    exact sum_congr rfl fun t _ ↦ by
      calc
        _ = ∑ _x ∈ s with f _x = t, g t := by simp [g,sq]
        _ = _ := sum_congr rfl fun x hx ↦ congrArg g (mem_filter.mp hx).2.symm
  have hh := cs_nat (s.image f) g
  rw [h1,h2] at hh
  refine hh.trans (Nat.mul_le_mul hf ?_)
  refine le_trans ?_ (sum_le_sum_of_subset (subset_univ s))
  refine sum_le_sum fun x hx ↦ ?_
  rw [sum_ind]
  exact card_le_card fun y hy ↦ mem_filter.mpr ⟨mem_univ _,h x hx y (mem_filter.mp hy).1
    (mem_filter.mp hy).2.symm⟩

open Classical in
def support (s : Z → Finset I) : Finset Z := {z | (s z).Nonempty}

/-- Discarding fibers of small anchoring density, then retaining all collisions. -/
theorem pairing (s : X → Z → Finset I) (p : X → Z → I → I → Prop)
    
    (h : Fintype.card X * Fintype.card Z * Fintype.card I ≤ b * ∑ x, ∑ z, #(s x z))
    (hf : ∀ x, Fintype.card Z ≤ 2*b*#(support (s x)) → ∀ z,
      (#(s x z))^2 ≤ r * ∑ y, ∑ y', ind (p x z y y')) :
    Fintype.card X * Fintype.card Z * Fintype.card I ^ 2 ≤
      4*b^2*r * ∑ x, ∑ z, ∑ y, ∑ y', ind (p x z y y') := by
  classical
  let N := Fintype.card X * Fintype.card Z
  let L := Fintype.card I
  let a x := Fintype.card Z ≤ 2*b*#(support (s x))
  let d (w : X × Z) := if a w.1 then #(s w.1 w.2) else 0
  have h1 (x : X) : 2*b * (∑ z, #(s x z)) ≤
      Fintype.card Z * L + 2*b * (∑ z, d (x,z)) := by
    by_cases hx : a x
    · simp [d,hx]
    have hu : ∑ z, #(s x z) ≤ #(support (s x)) * L := by
      calc
        _ = ∑ z ∈ support (s x), #(s x z) := by
          symm
          exact sum_subset (subset_univ _) (fun z _ hz ↦ by
            have hh : ¬(s x z).Nonempty := by simpa [support] using hz
            simp [not_nonempty_iff_eq_empty.mp hh])
        _ ≤ ∑ _z ∈ support (s x), L := sum_le_sum fun z _ ↦ card_le_univ _
        _ = _ := by simp
    refine le_trans (Nat.mul_le_mul_left _ hu) (le_add_right ?_)
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (le_of_not_ge hx)
  have h2 : N * L ≤ 2*b * (∑ w, d w) := by
    rw [Fintype.sum_prod_type]
    have ht := sum_le_sum (s := univ) fun x _ ↦ h1 x
    rw [← mul_sum,sum_add_distrib,sum_const,card_univ,smul_eq_mul,← mul_sum,← mul_assoc] at ht
    change N * L ≤ b * _ at h
    change _ ≤ N * L + _ at ht
    nlinarith only [h,ht]
  have h3 : (∑ w, d w ^ 2) ≤ r * ∑ x, ∑ z, ∑ y, ∑ y', ind (p x z y y') := by
    rw [Fintype.sum_prod_type,mul_sum]
    refine sum_le_sum fun x _ ↦ ?_
    rw [mul_sum]
    refine sum_le_sum fun z _ ↦ ?_
    simp only [d]
    split
    · rename_i hx; exact hf x hx z
    · simp
  have hn := cs_nat univ d
  rw [card_univ,Fintype.card_prod] at hn
  change _ ≤ N * _ at hn
  by_cases hN : N = 0
  · change N * L^2 ≤ _; simp [hN]
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hN)
  calc
    _ = (N*L)^2 := by change N * (N*L^2) = _; ring
    _ ≤ (2*b*∑ w, d w)^2 := Nat.pow_le_pow_left h2 _
    _ ≤ (2*b)^2 * (N * (r * ∑ x, ∑ z, ∑ y, ∑ y', ind (p x z y y'))) := by
      rw [mul_pow]; exact Nat.mul_le_mul_left _ (hn.trans (Nat.mul_le_mul_left _ h3))
    _ = _ := by ring

variable {J K : Type} [DecidableEq J] [Fintype J] [Fintype K]
open Function

abbrev Space (J K I : Type) := (J → K) × (J → I) × (J → I)

def put (x : Space J K I) (j : J) (z : K) (y v : I) : Space J K I :=
  (update x.1 j z, update x.2.1 j y, update x.2.2 j v)

theorem sum_put (j : J) (f : Space J K I → ℕ) :
    (∑ x : Space J K I, ∑ z, ∑ y, ∑ v, f (put x j z y v)) =
      Fintype.card K * Fintype.card I ^ 2 * ∑ x, f x := by
  let σ (p : Space J K I × K × I × I) :=
    (put p.1 j p.2.1 p.2.2.1 p.2.2.2, p.1.1 j, p.1.2.1 j, p.1.2.2 j)
  let e := Involutive.toPerm σ (by intro p; simp [σ,put])
  have h := Equiv.sum_comp e (fun p ↦ f p.1)
  conv_lhs at h => rw [Fintype.sum_prod_type]
  conv_rhs at h => rw [Fintype.sum_prod_type]
  change (∑ x : Space J K I, ∑ a : K × I × I, f (put x j a.1 a.2.1 a.2.2)) = ∑ x, ∑ _a : K × I × I, f x at h
  simpa only [Fintype.sum_prod_type, sum_const,card_univ,smul_eq_mul,
    Fintype.card_prod, sq,mul_assoc,mul_sum] using h

def Dense (P : X → Prop) (b : ℕ) := Fintype.card X ≤ b * ∑ x, ind (P x)

open Classical in
def choices (P : Space J K I → Prop) (j : J) (x : Space J K I) (z : K) :=
  univ.filter fun y ↦ ∃ v, P (put x j z y v)

theorem dense_step [Nonempty K] [Nonempty I] {P R : Space J K I → Prop} (j : J)
    (h : Dense P b)
    (hk : ∀ x, Fintype.card K ≤ 2*b*#(support (choices P j x)) → ∀ z,
      ∃ f : I → T, Few (choices P j x z) f r ∧
        ∀ y ∈ choices P j x z, ∀ v ∈ choices P j x z, f y = f v → R (put x j z y v)) :
    Dense R (4*b^2*r) := by
  classical
  have hI : 0 < Fintype.card I := Fintype.card_pos
  have hc : Fintype.card (Space J K I) * Fintype.card K * Fintype.card I ≤
      b * ∑ x, ∑ z, #(choices P j x z) := by
    apply Nat.le_of_mul_le_mul_left _ hI
    calc
      _ = Fintype.card K * Fintype.card I ^ 2 * Fintype.card (Space J K I) := by ring
      _ ≤ Fintype.card K * Fintype.card I ^ 2 * (b * ∑ x, ind (P x)) := Nat.mul_le_mul_left _ h
      _ = b * (∑ x, ∑ z, ∑ y, ∑ v, ind (P (put x j z y v))) := by
        rw [sum_put j (fun x ↦ ind (P x))]; ring
      _ ≤ _ := by
        rw [mul_left_comm (Fintype.card I), mul_sum (a := Fintype.card I)]
        refine Nat.mul_le_mul_left _ (sum_le_sum fun x _ ↦ ?_)
        rw [mul_sum]; refine sum_le_sum fun z _ ↦ ?_
        unfold choices
        rw [← sum_ind,mul_sum]
        refine sum_le_sum fun y _ ↦ ?_
        calc
          _ ≤ ∑ _v : I, ind (∃ v, P (put x j z y v)) := sum_le_sum fun v _ ↦ by
            by_cases hp : P (put x j z y v)
            · rw [ind_pos hp, ind_pos (show ∃ v, P (put x j z y v) from ⟨_,hp⟩)]
            · rw [ind_neg hp]; exact Nat.zero_le _
          _ = _ := by simp
  have hp := pairing (choices P j) (fun x z y v ↦ R (put x j z y v)) hc (r := r)
    (fun x hx z ↦ by obtain ⟨f,hf,he⟩ := hk x hx z; exact hf.collide he)
  rw [sum_put j (fun x ↦ ind (R x))] at hp
  unfold Dense
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (Fintype.card_pos (α := K)) (pow_pos hI 2))
  rw [mul_comm _ (Fintype.card (Space J K I)), ← mul_assoc,mul_left_comm _ (4*b^2*r)]
  exact hp
end
end Erdos431.Cube
