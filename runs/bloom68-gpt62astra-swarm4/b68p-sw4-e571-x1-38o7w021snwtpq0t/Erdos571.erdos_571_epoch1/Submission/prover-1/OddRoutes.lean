import Submission.OddReservoirOffer
import Submission.OddSubcritical
import Submission.OddCritical

/-! # Odd opposite-shore moves from actual finite reservoirs -/
namespace Erdos571.OddAcquire
open Finset SimpleGraph
noncomputable section

open Classical in
theorem pair_routes {j k : ℕ} (q : ℕ) (lo : j < k) (hi : k ≤ 2*j-3) :
    Routes .pair .two (j-2) j (k-j) q := by
  intro t θ η cap _
  obtain ⟨d₀,go⟩ := OddSubcritical.pair j k 1 θ η t q cap lo hi
  refine ⟨d₀,0,?_⟩
  intro d amp hd _ V inst G I w v L W S Y R degree hw _ a en
  exact go hd G I R (fun x ↦ by simpa only [Nat.card_eq_fintype_card,card_neighborSet_eq_degree,one_mul] using degree x) hw a en

open Classical in
theorem naked_routes {j k : ℕ} (q : ℕ) (lo : j < k) (hi : k ≤ 2*j-3) :
    Routes .naked .two (j-2) j (k-j) q := by
  intro t θ η cap _
  obtain ⟨d₀,go⟩ := OddSubcritical.naked j k 1 θ η t cap lo hi
  refine ⟨d₀,0,?_⟩
  intro d amp hd _ V inst G I w v L W S Y R degree hw _ a en
  exact go hd G I R (fun x ↦ by simpa only [Nat.card_eq_fintype_card,card_neighborSet_eq_degree,one_mul] using degree x) hw a en

open Classical in
theorem critical_naked_routes {j : ℕ} (q : ℕ) (hj : 2 ≤ j) : Routes .naked .one (j-1) j (j-1) q := by
  intro t θ η cap _
  obtain ⟨d₀,amp₀,go⟩ := OddCritical.naked j 1 η θ t cap hj
  refine ⟨d₀,amp₀,?_⟩
  intro d amp hd ha V inst G I w v L W S Y R degree hw _ a en
  refine go hd ha G I R (fun x ↦ by simpa only [Nat.card_eq_fintype_card,card_neighborSet_eq_degree,one_mul] using degree x) hw a ?_
  intro i; change a i ∈ (S : Set _); rw [←en]; exact ⟨i,rfl⟩

open Classical in
theorem buffer_routes {j : ℕ} (q : ℕ) (hj : 2 ≤ j) : Routes .buffer .one (j-1) j (j-1) q := by
  intro t θ η cap _
  obtain ⟨d₀,amp₀,go⟩ := OddCritical.buffer j 1 η θ t q cap hj
  refine ⟨d₀,amp₀,?_⟩
  intro d amp hd ha V inst G I w v L W S Y R degree hw hy a en
  refine go hd ha G I R (fun x ↦ by simpa only [Nat.card_eq_fintype_card,card_neighborSet_eq_degree,one_mul] using degree x) hw hy a ?_
  intro i; change a i ∈ (S : Set _); rw [←en]; exact ⟨i,rfl⟩
end
end Erdos571.OddAcquire
