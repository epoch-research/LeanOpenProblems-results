import Submission.Proof66.Work66.TagCurvature

/-! At most three integer lifts of a modular sum of a compatible pair of tags. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

noncomputable section
namespace E66.TagCurvature
open Finset
open scoped Classical BigOperators

/-- Replacing the target by its residue does not change the reflected tag. -/
@[simp] theorem reflTag_mod {b : ℕ} (n : ℕ) (j : Fin b) : reflTag (n%b) j = reflTag n j := by
  apply Fin.ext
  apply Nat.ModEq.eq_of_lt_of_lt _ (reflTag ..).isLt (reflTag ..).isLt
  apply Nat.ModEq.add_left_cancel' j.val
  exact ((add_reflTag (n%b) j).trans (Nat.mod_modEq ..)).trans (add_reflTag n j).symm

theorem reflect_mod_eq {b : ℕ} (n : ℕ) (j : Fin b) :
    (n%b+b-j.val)%b=(n+b-j.val)%b := congrArg Fin.val (reflTag_mod n j)

/-- Bound the number of exceptional physical tags from the corresponding
  exceptional first labels at *each fixed ordinary label sum*. -/
theorem bad_tags_card_le {a b n e : ℕ} (ha : 0<a) (hab : a∣b) (hba : b≤2*a)
    (P : ℕ → ℕ → Prop)
    (h : ∀ H < a+b, (Finset.filter (fun u => u≤H ∧ H-u<b ∧ P u (H-u)) (range a)).card ≤ e) :
    (Finset.univ.filter (fun j : Fin b => P (j.val%a) ((n+b-j.val)%b))).card ≤ 3*e := by
  let U (j : Fin b) := j.val%a
  let V (j : Fin b) := (reflTag n j).val
  let H (j : Fin b) := U j+V j
  let k (j : Fin b) := H j / a
  let T (d : ℕ) := n%a+a*d
  let F (d : ℕ) := (range a).filter (fun u => u≤T d ∧ T d-u<b ∧ P u (T d-u))
  have hu (j : Fin b) : U j<a := Nat.mod_lt _ ha
  have hv (j : Fin b) : V j<b := (reflTag ..).isLt
  have hH (j : Fin b) : H j%a=n%a := by
    dsimp [H,U,V]; rw [Nat.mod_add_mod]
    exact (add_reflTag n j).of_dvd hab
  have hk (j : Fin b) : k j<3 :=
    (Nat.div_lt_iff_lt_mul ha).2 (by have := hu j; have := hv j; dsimp [H]; omega)
  have hT (j : Fin b) : T (k j) = H j := by
    change n%a+a*(H j/a)=H j
    rw [←hH]; apply Nat.mod_add_div
  have hf (d : ℕ) : (F d).card≤e := by
    by_cases hsa : T d < a+b
    · exact h (T d) hsa
    · have hnone : F d=∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro u hu'
        obtain ⟨hu0,huH,hv0,hp⟩ := Finset.mem_filter.mp hu'
        have hu' : u<a := mem_range.mp hu0
        omega
      simp [hnone]
  let f (j : Fin b) : Σ _d : ℕ, ℕ := ⟨k j,U j⟩
  have hi : (univ.filter (fun j : Fin b => P (j.val%a) ((n+b-j.val)%b))).card ≤ ((range 3).sigma F).card := by
    apply card_le_card_of_injOn f
    · intro j hj
      refine mem_sigma.mpr ⟨mem_range.mpr (hk j), mem_filter.mpr ⟨mem_range.mpr (hu j),?_⟩⟩
      change U j≤T (k j) ∧ T (k j)-U j<b ∧ P (U j) (T (k j)-U j)
      simpa only [hT,H,Nat.add_sub_cancel_left,Nat.le_add_right,true_and] using
        (show V j<b ∧ P (U j) (V j) from ⟨hv j,(mem_filter.mp hj).2⟩)
    · intro i _ j _ hij
      have h₁ : k i=k j := congrArg Sigma.fst hij
      have h₂ : U i=U j := congrArg (fun x : Σ _d : ℕ, ℕ => x.2) hij
      have h₃ := (hT i).symm.trans ((congrArg T h₁).trans (hT j))
      change U i+V i=U j+V j at h₃
      rw [h₂] at h₃
      have h₄ : reflTag n i=reflTag n j := Fin.ext (Nat.add_left_cancel h₃)
      simpa using congrArg (reflTag n) h₄
  calc
    _ ≤ _ := hi
    _ = ∑ d∈range 3, (F d).card := card_sigma ..
    _ ≤ ∑ _d∈range 3, e := Finset.sum_le_sum (fun _ _ => hf _)
    _ = _ := by simp

end E66.TagCurvature
