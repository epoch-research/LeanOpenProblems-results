import Submission.AvShape

/-! # Marks at arbitrary distinct residue classes -/

open Finset Real

namespace Erdos5.Av

theorem custom_marks {k p : ℕ} (W : ℕ → ℕ) (hk : 1 ≤ k) (hp : 4*k < p)
    (hi : ∀ i j : Fin k, W i.val ≡ W j.val [MOD p] → i = j) :
    ∃ x : Fin k → ℕ → ℝ, Marks p k W x := by
  have : NeZero p := ⟨by omega⟩
  obtain ⟨x, hx⟩ := marks hk hp (Nat.coprime_one_right p)
  have hW : Function.Injective (fun i : Fin k => -(W i.val : ZMod p)) := by
    intro i j h
    exact hi i j ((ZMod.natCast_eq_natCast_iff _ _ _).mp (neg_inj.mp h))
  have hidx : Function.Injective (fun i : Fin k => -(i.val : ZMod p)) := by
    intro i j h
    have e := (ZMod.natCast_eq_natCast_iff _ _ _).mp (neg_inj.mp h)
    exact Fin.ext (e.eq_of_lt_of_lt (by omega) (by omega))
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair _ _ hW hidx
  let T (n : ℕ) := (σ (n : ZMod p)).val
  have hdvd (i : Fin k) (n : ℕ) : p ∣ T n + 1*i.val ↔ p ∣ n + W i.val := by
    unfold T
    rw [one_mul, ← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_zero_iff,
      Nat.cast_add, Nat.cast_add, ZMod.natCast_zmod_val, ← eq_neg_iff_add_eq_zero,
      ← eq_neg_iff_add_eq_zero, ← hσ i, σ.injective.eq_iff]
  have hsum (f : ℕ → ℝ) : ∑ n ∈ range p, f (T n) = ∑ n ∈ range p, f n := by
    refine sum_nbij' T (fun n : ℕ => (σ.symm (n : ZMod p)).val)
      (fun _ _ => mem_range.mpr (ZMod.val_lt _)) (fun _ _ => mem_range.mpr (ZMod.val_lt _))
      ?_ ?_ (fun _ _ => rfl)
    · intro n hn
      unfold T
      rw [ZMod.natCast_zmod_val, σ.symm_apply_apply, ZMod.val_natCast_of_lt (mem_range.mp hn)]
    · intro n hn
      unfold T
      rw [ZMod.natCast_zmod_val, σ.apply_symm_apply, ZMod.val_natCast_of_lt (mem_range.mp hn)]
  refine ⟨fun i n => x i (T n), ?_, fun i n => hx.bound i (T n), ?_, ?_, ?_,
    fun i j hij n => hx.cross i j hij (T n), ?_, ?_⟩
  · intro i u v h
    simp only [T, (ZMod.natCast_eq_natCast_iff _ _ _).mpr h]
  · exact fun i => (hsum (fun n => |x i n|)).trans_le (hx.mass i)
  · exact fun i => (hsum (x i)).trans (hx.mean i)
  · intro i
    rw [hsum (fun n => (x i n)^2)]
    exact hx.square i
  · exact fun i j n hn => hx.target i j (T n) ((hdvd j n).mpr hn)
  · exact fun i n hn => hx.gentle i (T n) (mt (hdvd i n).mp hn)

end Erdos5.Av
