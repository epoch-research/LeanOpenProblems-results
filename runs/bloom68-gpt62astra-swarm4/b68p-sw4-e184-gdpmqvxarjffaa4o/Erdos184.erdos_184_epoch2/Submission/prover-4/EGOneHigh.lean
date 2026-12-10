import Submission.EGBase

/-! # Trimming vertices of high degree -/

namespace EG.One

variable {V : Type*} [DecidableEq V]

/-- Double-count incidences with `Y`. An edge contributes at most twice, a loop only once. -/
private theorem incidence_bound (F : Finset (Sym2 V)) (Y : Finset V) {d : ℕ}
    (hY : ∀ v ∈ Y, d ≤ deg F v) : Y.card * d ≤ F.card * 2 := by
  classical
  apply Finset.card_mul_le_card_mul (fun (v : V) (e : Sym2 V) ↦ v ∈ e) hY
  intro e _
  calc
    _ ≤ e.toFinset.card := Finset.card_le_card fun _ hv ↦
      Sym2.mem_toFinset.mpr ((Finset.mem_bipartiteBelow _).mp hv).2
    _ ≤ 2 := by rw [Sym2.card_toFinset]; split <;> decide

/-- The upper bound on `n` absorbs the extra factor in the 201st power estimate.
Only a power of `a` is cancelled, so `n` may be zero. -/
private theorem trim_power {k n a : ℕ} (ha : 2 ≤ a) (hw : n < (2 * a) ^ 100)
    (hk : k * a ^ 2 ≤ 2 * n) : k ^ 201 ≤ n ^ 200 := by
  have ha₀ : 0 < a := by omega
  have hn : n ≤ a ^ 201 := calc
    n ≤ (a * a) ^ 100 := hw.le.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right a ha) _)
    _ = a ^ (2 * 100) := by rw [← pow_two, ← pow_mul]
    _ ≤ a ^ 201 := Nat.pow_le_pow_right ha₀ (by decide)
  have hscale : 2 ^ 201 * n ≤ (a ^ 2) ^ 201 := calc
    2 ^ 201 * n ≤ a ^ 201 * a ^ 201 := Nat.mul_le_mul (Nat.pow_le_pow_left ha _) hn
    _ = (a ^ 2) ^ 201 := by rw [pow_two, mul_pow]
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (pow_pos ha₀ 2) 201)
  calc
    k ^ 201 * (a ^ 2) ^ 201 = (k * a ^ 2) ^ 201 := (mul_pow _ _ _).symm
    _ ≤ (2 * n) ^ 201 := Nat.pow_le_pow_left hk _
    _ = n ^ 200 * (2 ^ 201 * n) := by rw [mul_pow, pow_succ n 200]; ac_rfl
    _ ≤ n ^ 200 * (a ^ 2) ^ 201 := Nat.mul_le_mul_left _ hscale

/-- Remove all edges incident to a vertex of degree greater than `a ^ 3`. The heavy
vertices cover the removed edges and form a set of size at most `n ^ (200/201)`. -/
theorem trim_heavy (F : Finset (Sym2 V)) (n a : ℕ) (ha : 1024 ≤ a)
    (hw : n < (2 * a) ^ 100) (hf : F.card ≤ n * a) :
    ∃ G ⊆ F, ∃ Y : Finset V, cover (F \ G) Y ∧ Y.card ^ 201 ≤ n ^ 200 ∧ ∀ v, deg G v ≤ a ^ 3 := by
  classical
  let Y := (verts F).filter (fun v ↦ a ^ 3 < deg F v)
  let G := F.filter (fun e ↦ ∀ v ∈ e, deg F v ≤ a ^ 3)
  have hGF : G ⊆ F := Finset.filter_subset _ _
  refine ⟨G, hGF, Y, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨heF, heG⟩ := Finset.mem_sdiff.mp he
    have h : ¬ ∀ v ∈ e, deg F v ≤ a ^ 3 := fun h ↦ heG (Finset.mem_filter.mpr ⟨heF, h⟩)
    push Not at h
    obtain ⟨v, hve, hv⟩ := h
    have hvF : v ∈ verts F := Finset.mem_biUnion.mpr ⟨e, heF, Sym2.mem_toFinset.mpr hve⟩
    exact ⟨v, Finset.mem_filter.mpr ⟨hvF, hv⟩, hve⟩
  · apply trim_power (by omega : 2 ≤ a) hw
    apply Nat.le_of_mul_le_mul_right _ (show 0 < a by omega)
    calc
      Y.card * a ^ 2 * a = Y.card * a ^ 3 := by rw [pow_succ a 2, Nat.mul_assoc]
      _ ≤ F.card * 2 := incidence_bound F Y fun v hv ↦
        (show a ^ 3 < deg F v from (Finset.mem_filter.mp hv).2).le
      _ ≤ n * a * 2 := Nat.mul_le_mul_right 2 hf
      _ = 2 * n * a := by ac_rfl
  · intro v
    by_cases hz : deg G v = 0
    · exact hz.le.trans (Nat.zero_le _)
    obtain ⟨e, he⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hz)
    obtain ⟨heG, hve⟩ := Finset.mem_filter.mp he
    have hm : deg G v ≤ deg F v := Finset.card_le_card (Finset.filter_subset_filter _ hGF)
    exact hm.trans ((Finset.mem_filter.mp heG).2 v hve)

end EG.One
