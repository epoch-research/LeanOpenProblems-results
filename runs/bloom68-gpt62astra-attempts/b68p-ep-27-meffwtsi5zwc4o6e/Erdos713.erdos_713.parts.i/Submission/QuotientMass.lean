import Submission.QuotientBase

/-! Finite block algebra; estimates retain the true cardinalities of both factors. -/
namespace E713.Quotient
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {X T : Type*} {G : SimpleGraph X}

theorem mass_add (A B : Finset X) (f g : X → X → ℝ) :
    mass A B (fun x y => f x y + g x y) = mass A B f + mass A B g := by simp [mass,sum_add_distrib]

theorem mass_sub (A B : Finset X) (f g : X → X → ℝ) :
    mass A B (fun x y => f x y - g x y) = mass A B f - mass A B g := by simp [mass,sum_sub_distrib]

theorem mass_lmul (A B : Finset X) (c : ℝ) (f : X → X → ℝ) :
    mass A B (fun x y => c*f x y) = c*mass A B f := by simp only [mass,mul_sum]

theorem mass_rmul (A B : Finset X) (f : X → X → ℝ) (c : ℝ) :
    mass A B (fun x y => f x y*c) = mass A B f*c := by simp only [mass,sum_mul]

theorem sum_mass (t : Finset T) (A B : Finset X) (f : T → X → X → ℝ) :
    ∑ i ∈ t, mass A B (f i) = mass A B (fun x y => ∑ i ∈ t, f i x y) := by
  unfold mass; rw [sum_comm]; apply sum_congr rfl; intro x _; exact sum_comm

/-- Marginal depending just on the first entry. -/
theorem mass_fst (A B : Finset X) (f : X → ℝ) : mass A B (fun x _ => f x) = B.card * ∑ x ∈ A, f x := by
  simp [mass,mul_sum]
theorem mass_snd (A B : Finset X) (f : X → ℝ) : mass A B (fun _ y => f y) = A.card * ∑ y ∈ B, f y := by
  simp [mass]

theorem mass_subset [Fintype X] (A B : Finset X) {f : X → X → ℝ} (hf : ∀ x y, 0 ≤ f x y) :
    mass A B f ≤ mass univ univ f := by
  calc mass A B f ≤ mass A univ f := sum_le_sum fun x _ => sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => hf ..
       _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sum_nonneg fun _ _ => hf ..)

variable [Fintype X]

theorem mass_edges_le (A B : Finset X) : mass A B (entry G) ≤ A.card*(B.card:ℝ) :=
  (mass_mono A B (fun x _ y _ => entry_le_one G x y)).trans_eq (by simp [mass])

theorem mass_edges_comm (A B : Finset X) : mass A B (entry G) = mass B A (entry G) := by
  rw [mass_swap]; simp only [entry_symm G _ _]

theorem uncovered_edges [DecidableEq X] {D : ℝ} (T : Finset X) (hd : ∀ x, ((nb G x).card : ℝ) ≤ D) :
    (arcs G : ℝ) ≤ mass T T (entry G) + 2*((univ \ T).card : ℝ)*D := by
  let W := univ \ T
  have part (B) : mass W B (entry G) + mass T B (entry G) = mass univ B (entry G) := sum_sdiff (subset_univ T)
  have bound (B) : mass W B (entry G) ≤ W.card*D := calc
    _ ≤ ∑ _ ∈ W, D := sum_le_sum fun x _ => (sum_le_sum_of_subset_of_nonneg (subset_univ B) (fun y _ _ => entry_nonneg G x y)).trans ((edges_nb G _).le.trans (hd _))
    _ = _ := by simp
  rw [← all_edges,← part univ,mass_edges_comm T univ,← part T]; change _ ≤ _ + 2*(W.card : ℝ)*D
  linarith only [bound univ,bound T]

end
end E713.Quotient
