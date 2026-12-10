import Mathlib

namespace Erdos571.Heavy

/-- Recursive thresholds for admissible paths. Shorter prefix/suffix estimates are always bounded
by the previous threshold, so this simple monotone recurrence suffices. -/
def caps (req : ℕ → ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | j+2 => max (caps req (j+1)) (req (j+2) (caps req (j+1)) + 1)

@[simp] theorem caps_zero (req) : caps req 0 = 1 := rfl
@[simp] theorem caps_one (req) : caps req 1 = 1 := rfl

theorem caps_mono (req) : Monotone (caps req) := by
  apply monotone_nat_of_le_succ
  rintro (_ | j)
  · simp
  · exact le_max_left _ _

theorem caps_pos (req) (j : ℕ) : 0 < caps req j :=
  Nat.lt_of_lt_of_le (by decide : 0 < 1) ((caps_mono req) (Nat.zero_le j))

theorem lt_caps (req) {j : ℕ} (hj : 2 ≤ j) : req j (caps req (j-1)) < caps req j := by
  rcases j with _ | _ | j
  · omega
  · omega
  · exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)

/-- Choose thresholds and a uniform lower bound on minimum degree, valid for every relevant
path length. `req` charges the two main costs (many heavy paths and enough mutually disjoint
paths). `dreq` covers the finite threshold for the minimum degree when applying the estimates. -/
theorem exists_caps (req dreq : ℕ → ℕ → ℕ) (k : ℕ) :
    ∃ f : ℕ → ℕ, ∃ m : ℕ, f 0 = 1 ∧ f 1 = 1 ∧ Monotone f ∧
      (∀ j, 0 < f j) ∧ (∀ j, 2 ≤ j → req j (f (j-1)) < f j) ∧
      (∀ j ≤ k, dreq j (f (j-1)) ≤ m) := by
  refine ⟨caps req, (Finset.range (k+1)).sup (fun j => dreq j (caps req (j-1))), rfl, rfl,
    caps_mono req, caps_pos req, fun _ hj => lt_caps req hj, ?_⟩
  intro j hj
  exact Finset.le_sup (f := fun j => dreq j (caps req (j-1))) (Finset.mem_range.mpr (by omega))

/-- Quantitative profile for the parameter choice in `heavy_interface`. `A` is the inverse of
the frequency of heavy paths, `K` is the almost-regularity ratio, and `m` is the requested
minimum degree of the penultimate interface. `cost` may additionally require arbitrary room
(for instance, `j^2*b^2*T`) for path routing after the interface has been selected. -/
theorem exists_caps_for_interface (k A K h m : ℕ) (cost : ℕ → ℕ → ℕ) :
    ∃ f : ℕ → ℕ, ∃ d₀ : ℕ, f 0 = 1 ∧ f 1 = 1 ∧ Monotone f ∧ (∀ i, 0 < f i) ∧
      ∀ j ≤ k, 2 ≤ j →
       let C := A * f (j-1)
       let Ky := K ^ (j-1)
       2*m*(2*C*Ky)*(K^j * (2*C*K*(4*C*Ky*K)^h) + K*f (j-1)) < f j ∧
       cost j (f (j-1)) < f j ∧ 4*C*Ky*(h+1) ≤ d₀ := by
  let bnd := fun (j t : ℕ) => 2*m*(2*(A*t)*K^(j-1))*(K^j * (2*(A*t)*K*(4*(A*t)*K^(j-1)*K)^h) + K*t)
  let minReq := fun (j t : ℕ) => 4*(A*t)*K^(j-1)*(h+1)
  obtain ⟨f, d₀, h0, h1, hmon, hp, hf, hd⟩ := exists_caps (fun j t => max (bnd j t) (cost j t)) minReq k
  refine ⟨f,d₀,h0,h1,hmon,hp, ?_⟩
  intro j hj hj'
  exact ⟨lt_of_le_of_lt (le_max_left _ _) (hf j hj'), lt_of_le_of_lt (le_max_right _ _) (hf j hj'), hd j hj⟩

end Erdos571.Heavy
