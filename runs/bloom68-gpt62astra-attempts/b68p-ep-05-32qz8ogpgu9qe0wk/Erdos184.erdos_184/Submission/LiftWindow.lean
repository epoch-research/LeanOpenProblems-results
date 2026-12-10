import Submission.Stages

/-! Choose admissible turn hubs along one quotient tour. Reserve the first
hub and avoid the preceding window at each step. A shortest equal-hub
interval has no internal repeat and is either long or the whole short tour. -/
namespace EG184.Lifting
open Finset

private theorem choose_linear (A : ℕ → Block) (n t : ℕ) (hsize : ∀ i < n, t+2 ≤ (A i).card)
    (k : ℕ) (hk : k ≤ n) : ∃ h : ℕ → ℕ, (∀ i < k, h i ∈ A i) ∧
      ∀ i j, i < j → j < k → (i = 0 ∨ j < i+t) → h i ≠ h j := by
  classical
  induction k with
  | zero => exact ⟨fun _ => 0,by omega,by omega⟩
  | succ k ih =>
    obtain ⟨h,ha,hi⟩ := ih (by omega)
    let B := insert (h 0) ((Ico (k-t) k).image h)
    have hc : B.card ≤ t+1 := calc
      _ ≤ ((Ico (k-t) k).image h).card + 1 := card_insert_le ..
      _ ≤ (Ico (k-t) k).card + 1 := Nat.add_le_add_right card_image_le _
      _ ≤ _ := by rw [Nat.card_Ico]; omega
    have hnot : ¬ A k ⊆ B := fun hsub => by have := card_le_card hsub; have := hsize k (by omega); omega
    obtain ⟨v,hv,hvB⟩ := not_subset.mp hnot
    let g := Function.update h k v
    have gg (i) (hi : i < k) : g i = h i := Function.update_of_ne (Nat.ne_of_lt hi) ..
    have gk : g k = v := Function.update_self ..
    refine ⟨g,?_,?_⟩
    · intro i hi'; rcases lt_or_eq_of_le (by omega : i ≤ k) with hi' | rfl
      · rw [gg i hi']; exact ha i hi'
      · rwa [gk]
    · intro i j hij hj near; rw [gg i (by omega)]
      rcases lt_or_eq_of_le (by omega : j ≤ k) with hj | rfl
      · rw [gg j hj]; exact hi i j hij hj near
      · rw [gk]; intro eq; apply hvB; rw [← eq]
        rcases near with rfl | hnear
        · exact mem_insert_self ..
        · exact mem_insert_of_mem (mem_image_of_mem _ (mem_Ico.mpr ⟨by omega,hij⟩))

/-- `h n = h 0` is the reserved closing turn. The `d` junctions from `a`
up to (but not including) `a+d` are pairwise distinct. -/
theorem hub_window (A : ℕ → Block) (n t : ℕ) (hn : 0 < n) (hsize : ∀ i < n, t+2 ≤ (A i).card) :
    ∃ (h : ℕ → ℕ) (a d : ℕ), h n = h 0 ∧ (∀ i < n, h i ∈ A i) ∧
      0 < d ∧ a+d ≤ n ∧ min t n ≤ d ∧ h (a+d) = h a ∧
      ∀ i, i < d → ∀ j, j < d → h (a+i) = h (a+j) → i = j := by
  classical
  obtain ⟨g,hg,hne⟩ := choose_linear A n t hsize n le_rfl
  let h := Function.update g n (g 0)
  have hi {i} (hi : i < n) : h i = g i := Function.update_of_ne (Nat.ne_of_lt hi) ..
  have hc : h n = h 0 := (Function.update_self ..).trans (hi hn).symm
  let repeatLen (d : ℕ) := 0 < d ∧ ∃ a, a+d ≤ n ∧ h (a+d) = h a
  have ex : ∃ d, repeatLen d := ⟨n,hn,0,by omega,by simpa using hc⟩
  let d := Nat.find ex
  obtain ⟨hd,a,han,heq⟩ := (show repeatLen d from Nat.find_spec ex)
  have hlong : min t n ≤ d := by
    by_contra! hs
    by_cases he : a+d = n
    · have ha : a < n := by omega
      have eq : g a = g 0 := by rw [← hi ha, ← heq, he, hc, hi hn]
      by_cases haz : a = 0
      · omega
      · exact hne 0 a (by omega) ha (.inl rfl) eq.symm
    · have ha : a+d < n := by omega
      have eq := hne a (a+d) (by omega) ha (.inr (by omega))
      exact eq (by rw [← hi (by omega : a < n), ← hi ha, heq])
  have sep {i j} (hij : i < j) (hj : j < d) (eq : h (a+i) = h (a+j)) : False := by
    have small : repeatLen (j-i) := ⟨by omega,a+i,by omega,by
      rw [show a+i+(j-i) = a+j by omega]; exact eq.symm⟩
    have := Nat.find_min' ex small
    change d ≤ j-i at this; omega
  refine ⟨h,a,d,hc,fun i h' => hi h' ▸ hg i h',hd,han,hlong,heq,?_⟩
  intro i hh j hh' eq
  rcases lt_trichotomy i j with hl | hl | hl
  exacts [(sep hl hh' eq).elim,hl,(sep hl hh eq.symm).elim]

end EG184.Lifting
