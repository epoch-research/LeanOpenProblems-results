import Submission.Proof.BookFace20
import Submission.Proof.OriginArm13

/-! # Translate the *actual* paired witness for `Host20.PairedExit`

Unreduced presentations `a/u` and left deleted pivots may vary on each covered
edge. Under translation by `k`, each presentation becomes `(a+u*k)/u` and
its old deleted-pivot divisibility is unchanged. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.Origin13
open Finset HostArm20

theorem feed_shift {δ : ℝ} {w N Q U : ℕ} {D E : Finset ℕ} {Z : Finset (ℕ×ℕ)}
    {h : ℚ} {C r : ℕ→ℤ} (F : Feed δ w N Q U C r h D E Z) (k : ℤ) :
    Feed δ w N Q U (fun n => C n+k) (fun p=>r p+k) (h+k) D E Z := by
  refine ⟨F.dlive,F.elive,F.dsub,F.card,F.rough,?_,F.sub,F.dense,?_⟩
  · intro d hd p hp hpd
    simpa using F.compat d hd p hp hpd
  · intro x hx
    obtain ⟨a,u,q,hu,hidden,hf,hq,hqu,hqe,he⟩ := F.hosted x hx
    refine ⟨a+u*k,u,q,hu,hidden,?_,hq,hqu,hqe,?_⟩
    · rw [hf,Rat.divInt_eq_div,Rat.divInt_eq_div]
      push_cast
      field_simp
    · convert he using 1; ring

/-- `C` need not be recanonicalized *after* incidence extraction: `Feed`
has no box height for `C`, and shifting an integer does not change any pivot.
The final common representative `1-a` is valid at every queried prime. -/
theorem paired (a : ℤ) (H : ℕ) (P : Finset ℕ) {δ : ℝ} {w N Q U : ℕ}
    {D E : Finset ℕ} {Z : Finset (ℕ×ℕ)} {h : ℚ} {C r : ℕ→ℤ}
    (F : Feed δ w N Q U C r h D E Z) (hr : ∀ p∈P, Int.ModEq p (-a) (r p)) :
    Feed δ w N Q U (fun n => C n+1) (fun p=>r p+1) (h+1) D E Z ∧
    (∀ p∈P, Int.ModEq p (1-a) (r p+1)) ∧
    ((Ico a (a+H)).filter fun x => ∀ p∈P, ¬(p:ℤ)∣x).card =
      ((Ico 1 (1+(H:ℤ))).filter fun x => ∀p∈P,¬Int.ModEq p x (r p+1)).card := by
  have he : ∀ p∈P, Int.ModEq p (1-a) (r p+1) := by
    intro p hp; convert (hr p hp).add_right (1:ℤ) using 1; ring
  exact ⟨feed_shift F 1,he,exact_sieve a H P _ he⟩

end Erdos970.Origin13
