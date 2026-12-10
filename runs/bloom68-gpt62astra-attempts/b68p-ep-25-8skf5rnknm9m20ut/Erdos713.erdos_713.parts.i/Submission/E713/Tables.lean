import Submission.E713.TableExtract

/-! # Near-total sound paired Steiner tables in near-sharp hosts -/
namespace E713
open Filter Table
noncomputable section

/-- Small first mass above three and a near-total partial Steiner operation.
The operation consists of all full paired triples in the original host. -/
theorem tables {G : Hosts} (hf : Avoids G) (hd : FineDeg G) (hq : Sharp G) (hs : Saved G) (hS : ShadowSave G) :
    Small 2 (fun n => tail (G n) 4) ∧ ∃ D : Tables, Sound G D ∧ Small 2 (fun n => (D n).holes) := by
  obtain ⟨mass,l,_,halo⟩ := high_defects hf hd hs hS
  refine ⟨mass.small,fun n ↦ steiner (G n),fun n a b c h ↦ block_good _ ((steiner_iff ..).mp h),?_⟩
  have step (S : (n : ℕ) → Finset (Fin n × Fin n)) (h : Small 2 fun n ↦ (S n).card) :
      Small 2 fun n ↦ (grow (G n) (S n)).card :=
    small_mono (small_add (small_mul 10 h) halo.small) fun n ↦ grow_bound _ _ _ (Nat.le_ceil _)
  have h0 := defects_small hd hq mass.small
  have h1 := step (fun n ↦ defects (G n)) h0
  have h2 := step (fun n ↦ grow (G n) (defects (G n))) h1
  exact small_mono (small_add h2 (three_save hf hd).small) fun n ↦ holes_bound (G n)

end
end E713
