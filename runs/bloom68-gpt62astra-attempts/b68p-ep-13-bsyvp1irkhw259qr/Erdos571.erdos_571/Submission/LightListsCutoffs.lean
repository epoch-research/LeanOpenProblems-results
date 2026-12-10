import Submission.RouteBase

/-! Choosing uniform increasing cutoffs and one common degree threshold. -/
namespace T571.LightLists
open Finset SimpleGraph

/-- The conclusion of `Heavy` at one set of parameter values. -/
def AtLength (D : Diagram) (m j K F A B d₀ : ℕ) : Prop :=
  ∀ (X : Type) [Fintype X] [Nonempty X] (G : SimpleGraph X) (c : X → Bool) (d : ℕ),
    Proper G c → Almost G d K → d₀ ≤ d → ¬ (stretch D m).Fits G c →
    ∀ P : Finset (Seq X j), (∀ p ∈ P, IsPath G p) → Caps P F →
      (∀ p ∈ P, B < (Fiber P (p 0) (p (Fin.last j))).card) →
        A * P.card ≤ Fintype.card X * d^j

theorem cutoffs {D : Diagram} {m : ℕ} (hh : Heavy D m) (K A : ℕ) (ha : 0 < A) :
    ∃ (f : ℕ → ℕ) (d₀ : ℕ), f 1 = 1 ∧ Monotone f ∧
      ∀ j, 2 ≤ j → j ≤ m+1 → AtLength D m j K (f (j-1)^2) A (f j) d₀ := by
  classical
  have pick (j F : ℕ) : ∃ B d₀ : ℕ, 2 ≤ j → j ≤ m+1 → AtLength D m j K F A B d₀ := by
    by_cases ok : 2 ≤ j ∧ j ≤ m+1
    · obtain ⟨B,d₀,h⟩ := hh j K F A ok.1 ok.2 ha
      exact ⟨B,d₀, fun _ _ ↦ h⟩
    · exact ⟨0,0,fun h h' ↦ (ok ⟨h,h'⟩).elim⟩
  choose B dmin spec using pick
  let f : ℕ → ℕ := Nat.rec 1 (fun i b ↦ if i=0 then 1 else max b (B (i+1) (b^2)))
  let d₀ := ∑ j ∈ range (m+2), dmin j (f (j-1)^2)
  have hf0 : f 1 = 1 := rfl
  have hnext (i) : f (i+1) = if i=0 then 1 else max (f i) (B (i+1) (f i ^ 2)) := rfl
  have mono : Monotone f := by
    apply monotone_nat_of_le_succ
    intro i
    rw [hnext]
    split_ifs with hi
    · subst i; rfl
    · exact le_max_left ..
  refine ⟨f, d₀, hf0, mono, ?_⟩
  intro j hj hm X inst ne G c d hc hg hd free P hp caps big
  have hB : B j (f (j-1)^2) ≤ f j := by
    obtain _ | i := j
    · omega
    · simpa only [hnext i, if_neg (show i ≠ 0 by omega), Nat.succ_sub_one] using
        (le_max_right (f i) (B (i+1) (f i^2)))
  have hmin : dmin j (f (j-1)^2) ≤ d₀ :=
    single_le_sum (f := fun t ↦ dmin t (f (t-1)^2)) (fun _ _ ↦ Nat.zero_le _) (mem_range.mpr (by omega))
  exact spec j _ hj hm X G c d hc hg (hmin.trans hd) free P hp caps (fun p h ↦ hB.trans_lt (big p h))

end T571.LightLists
