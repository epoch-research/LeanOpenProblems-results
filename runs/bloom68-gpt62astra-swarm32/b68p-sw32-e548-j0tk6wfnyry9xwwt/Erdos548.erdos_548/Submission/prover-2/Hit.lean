import FormalConjecturesUtil

/-! # Uniformly cut random permutation chains of a finite ground set

We give each subset `S ⊆ X` the weight `|S|! (|X|-|S|)!`, i.e. the number
of orders of `X` in which `S` is a prefix. The sum of these weights is
`(|X|+1)!`. The (normalized) waiting time for an increasing event is the
mass of the collection of subsets where it fails.
-/

namespace Erdos548.Hit
open Finset

variable {V : Type*}

/-- Number of orders, with a distinguished cut, at which the indicated
function is counted (with multiplicity). -/
def mass (X : Finset V) (f : Finset V → ℕ) : ℕ :=
  ∑ S ∈ X.powerset, S.card.factorial * (X.card - S.card).factorial * f S

lemma mass_congr {X : Finset V} {f g : Finset V → ℕ} (h : ∀ S ⊆ X, f S = g S) :
    mass X f = mass X g := by
  apply sum_congr rfl
  intro S hS
  rw [h S (mem_powerset.mp hS)]

lemma mass_mono {X : Finset V} {f g : Finset V → ℕ} (h : ∀ S ⊆ X, f S ≤ g S) :
    mass X f ≤ mass X g := by
  exact sum_le_sum (fun S hS => Nat.mul_le_mul_left _ (h S (mem_powerset.mp hS)))

lemma mass_add (X : Finset V) (f g : Finset V → ℕ) :
    mass X (fun S => f S + g S) = mass X f + mass X g := by
  simp [mass, Nat.mul_add, sum_add_distrib]

lemma mass_compl [DecidableEq V] (X : Finset V) (f : Finset V → ℕ) :
    mass X (fun S => f (X \ S)) = mass X f := by
  classical
  have inv {S : Finset V} (hs : S ⊆ X) : X \ (X \ S) = S := by
    ext v
    simp only [mem_sdiff]; constructor
    · tauto
    · intro hv; exact ⟨hs hv, fun ha => ha.2 hv⟩
  apply sum_bij' (fun S _ => X \ S) (fun S _ => X \ S)
  · intro S hS; exact mem_powerset.mpr sdiff_subset
  · intro S hS; exact mem_powerset.mpr sdiff_subset
  · intro S hS; exact inv (mem_powerset.mp hS)
  · intro S hS; exact inv (mem_powerset.mp hS)
  · intro S hS
    have hs := mem_powerset.mp hS
    rw [card_sdiff_of_subset hs, Nat.sub_sub_self (card_le_card hs)]
    dsimp only; ac_rfl

/-- Split the weighted sum by last vertex, except for the full set. -/
lemma mass_delete [DecidableEq V] (X : Finset V) (f : Finset V → ℕ) :
    mass X f = (∑ v ∈ X, mass (X.erase v) f) + X.card.factorial * f X := by
  classical
  let w (m : ℕ) (S : Finset V) := S.card.factorial * (m - S.card).factorial * f S
  have expand (v : V) (hv : v ∈ X) : mass (X.erase v) f = ∑ S ∈ X.powerset,
      if v ∉ S then w (X.card-1) S else 0 := by
    rw [← Finset.sum_filter]
    have eqps : (X.erase v).powerset = X.powerset.filter (v ∉ ·) := by ext S; simp [subset_erase]
    simp [mass,eqps,w,card_erase_of_mem hv]
  have replace : ∑ v ∈ X, mass (X.erase v) f = ∑ S ∈ X.powerset,
      (X \ S).card * w (X.card-1) S := by
    calc
      _ = ∑ v ∈ X, ∑ S ∈ X.powerset, if v ∉ S then w (X.card-1) S else 0 :=
        sum_congr rfl expand
      _ = ∑ S ∈ X.powerset, ∑ v ∈ X, if v ∉ S then w (X.card-1) S else 0 := sum_comm
      _ = _ := by
        apply sum_congr rfl; intro S hS
        rw [← sum_filter, filter_notMem_eq_sdiff]; simp
  rw [replace]
  let D := X.powerset.erase X
  have hX : X ∈ X.powerset := mem_powerset.mpr Subset.rfl
  have eq₁ := sum_erase_add X.powerset (w X.card) hX
  have eq₂ := sum_erase_add X.powerset (fun S => (X \ S).card * w (X.card-1) S) hX
  have eq₃ : ∑ S ∈ D, w X.card S = ∑ S ∈ D, (X \ S).card * w (X.card-1) S := by
    apply sum_congr rfl; intro S hS
    obtain ⟨hne, hp⟩ := mem_erase.mp hS
    have hs := mem_powerset.mp hp
    have hlt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hs,hne⟩)
    rw [card_sdiff_of_subset hs]
    obtain ⟨r, hr⟩ : ∃ r : ℕ, X.card - 1 - S.card = r := ⟨_, rfl⟩
    have hh : X.card - S.card = r+1 := by omega
    simp only [w,hh,hr,Nat.factorial_succ]; ac_rfl
  change ∑ S ∈ X.powerset, w X.card S = _
  change ∑ S ∈ D, w X.card S + w X.card X = _ at eq₁
  change ∑ S ∈ D, (X \ S).card * w (X.card-1) S + (X \ X).card * _ = _ at eq₂
  simp only [sdiff_self] at eq₂
  rw [← eq₁, ← eq₂, eq₃]; simp [w]

lemma mass_one (X : Finset V) : mass X (fun _ => 1) = (X.card+1).factorial := by
  classical
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    rw [mass_delete]
    calc
      _ = (∑ _v ∈ X, X.card.factorial) + X.card.factorial := by
        simp only [mul_one]
        congr 1
        apply sum_congr rfl; intro v hv
        rw [ih (X.erase v) (erase_ssubset hv), card_erase_add_one hv]
      _ = _ := by simp [Nat.factorial_succ,Nat.add_mul]

/-- Integral mass of failure. -/
noncomputable def fail (P : Finset V → Prop) : Finset V → ℕ := by
  classical
  exact fun S => if P S then 0 else 1

lemma mass_fail_le (X : Finset V) (P : Finset V → Prop) :
    mass X (fail P) ≤ (X.card+1).factorial := by
  rw [← mass_one X]
  apply mass_mono
  intro S hS; simp [fail]; split <;> omega

/-- The mass of a disjoint-witness convolution's failure is subadditive. -/
lemma mass_subadd [DecidableEq V] (X : Finset V) (P Q R : Finset V → Prop)
    (hr : ∀ S ⊆ X, ∀ A ⊆ S, P A → Q (S \ A) → R S) :
    mass X (fail R) ≤ mass X (fail P) + mass X (fail Q) := by
  classical
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    by_cases hh : R X
    · rw [mass_delete X (fail R), mass_delete X (fail P), mass_delete X (fail Q)]
      have hR : fail R X = 0 := by simp [fail, hh]
      have hx : (∑ v ∈ X, mass (X.erase v) (fail R)) ≤
          ∑ v ∈ X, (mass (X.erase v) (fail P) + mass (X.erase v) (fail Q)) := by
        apply sum_le_sum; intro v hv
        exact ih (X.erase v) (erase_ssubset hv) (fun S hS => hr S (hS.trans <| erase_subset ..))
      rw [sum_add_distrib] at hx
      simp only [hR, mul_zero, add_zero]
      omega
    · calc
        _ ≤ (X.card+1).factorial := mass_fail_le X R
        _ = mass X (fun _ => 1) := (mass_one X).symm
        _ ≤ mass X (fun S => fail P S + fail Q (X \ S)) := by
          apply mass_mono; intro S hs
          have ex : ¬(P S ∧ Q (X \ S)) := fun h => hh (hr X Subset.rfl S hs h.1 h.2)
          by_cases hP : P S <;> by_cases hQ : Q (X \ S) <;> simp_all [fail]
        _ = _ := by rw [mass_add, mass_compl]

/-- First-vertex version of `mass_delete`. -/
lemma mass_insert [DecidableEq V] (X : Finset V) (f : Finset V → ℕ) :
    mass X f = (∑ v ∈ X, mass (X.erase v) (fun S => f (insert v S))) +
      X.card.factorial * f ∅ := by
  classical
  calc
    _ = mass X (fun S => f (X \ S)) := (mass_compl ..).symm
    _ = (∑ v ∈ X, mass (X.erase v) (fun S => f (X \ S))) + _ := mass_delete ..
    _ = _ := by
      simp only [sdiff_self]
      congr 1
      apply sum_congr rfl
      intro v hv
      rw [← mass_compl (X.erase v) (fun S => f (insert v S))]
      apply mass_congr; intro S hS
      have hnot : v ∉ S := (subset_erase.mp hS).2
      congr 1
      ext w
      simp only [mem_sdiff, mem_erase, mem_insert]
      by_cases h : w = v
      · subst w; simp [hv,hnot]
      · simp [h]

/-- Every increasing event has a total expected number of pivots at most one,
when tested along an order from bottom to top. The `≤` form applies on any
subfamily of test vertices and allows a different sufficient event at each. -/
lemma mass_pivots [DecidableEq V] {X Y : Finset V} (hY : Y ⊆ X)
    {P : Finset V → Prop} {B : V → Finset V → Prop}
    (hm : ∀ v ∈ X, ∀ S ⊆ X.erase v, P S → P (insert v S))
    (hb : ∀ v ∈ Y, ∀ S ⊆ X.erase v, B v S → P (insert v S)) :
    ∑ v ∈ Y, mass (X.erase v) (fail P) ≤
      (∑ v ∈ Y, mass (X.erase v) (fail (B v))) + X.card.factorial := by
  classical
  let a := fun v => mass (X.erase v) (fail P)
  let b := fun v => mass (X.erase v) (fun S => fail P (insert v S))
  have hle (v) (hv : v ∈ X) : b v ≤ a v := by
    apply mass_mono; intro S hs
    by_cases h : P S
    · simp [fail,h,hm v hv S hs h]
    · simp [fail,h]; split <;> omega
  have hle' (v) (hv : v ∈ Y) : b v ≤ mass (X.erase v) (fail (B v)) := by
    apply mass_mono; intro S hs
    by_cases h : B v S
    · simp [fail,h,hb v hv S hs h]
    · simp [fail,h]; split <;> omega
  have hX : (∑ v ∈ X, (a v - b v)) ≤ X.card.factorial := by
    rw [sum_tsub_distrib _ hle]
    have hd := mass_delete X (fail P)
    have hi := mass_insert X (fail P)
    change _ = (∑ v ∈ X, a v) + _ at hd
    change _ = (∑ v ∈ X, b v) + _ at hi
    by_cases h0 : P ∅ <;> simp [fail,h0] at hi <;> omega
  calc
    ∑ v ∈ Y, a v = ∑ v ∈ Y, (b v + (a v - b v)) := by
      exact sum_congr rfl fun v hv => by have := hle v (hY hv); omega
    _ = _ + _ := sum_add_distrib
    _ ≤ _ := Nat.add_le_add (sum_le_sum hle') ((sum_le_sum_of_subset_of_nonneg hY
      (fun _ _ _ => Nat.zero_le _)).trans hX)

/-- Normalized mass of failure. -/
noncomputable def tau (X : Finset V) (P : Finset V → Prop) : ℚ :=
  (mass X (fail P) : ℚ) / (X.card+1).factorial

lemma tau_subadd [DecidableEq V] (X : Finset V) (P Q R : Finset V → Prop)
    (hr : ∀ S ⊆ X, ∀ A ⊆ S, P A → Q (S \ A) → R S) :
    tau X R ≤ tau X P + tau X Q := by
  unfold tau; rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast mass_subadd X P Q R hr

lemma tau_nonneg (X : Finset V) (P : Finset V → Prop) : 0 ≤ tau X P := by unfold tau; positivity

lemma tau_le_one (X : Finset V) (P : Finset V → Prop) : tau X P ≤ 1 := by
  unfold tau
  have ht := mass_fail_le X P
  have hp : 0 < ((X.card+1).factorial : ℚ) := by positivity
  rw [div_le_iff₀ hp, one_mul]; exact_mod_cast ht

lemma tau_mono {X : Finset V} {P Q : Finset V → Prop} (h : ∀ S ⊆ X, P S → Q S) :
    tau X Q ≤ tau X P := by
  classical
  unfold tau
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr; apply mass_mono; intro S hs
  by_cases hp : P S
  · simp [fail,hp,h S hs hp]
  · simp [fail,hp]; split <;> omega

lemma tau_false_of {X : Finset V} {P : Finset V → Prop} (h : ∀ S ⊆ X, ¬P S) :
    tau X P = 1 := by
  unfold tau
  rw [mass_congr (g := fun _ => 1) (fun S hs => by simp [fail,h S hs]), mass_one]
  apply div_self; positivity

lemma tau_true_of {X : Finset V} {P : Finset V → Prop} (h : ∀ S ⊆ X, P S) :
    tau X P = 0 := by
  unfold tau
  rw [mass_congr (g := fun _ => 0) (fun S hs => by simp [fail,h S hs])]
  simp [mass]

lemma tau_unary [DecidableEq V] {X Y : Finset V} (hY : Y ⊆ X)
    {P : Finset V → Prop} {B : V → Finset V → Prop}
    (hm : ∀ v ∈ X, ∀ S ⊆ X.erase v, P S → P (insert v S))
    (hb : ∀ v ∈ Y, ∀ S ⊆ X.erase v, B v S → P (insert v S)) :
    ∑ v ∈ Y, tau (X.erase v) P ≤ (∑ v ∈ Y, tau (X.erase v) (B v)) + 1 := by
  have sum_eq (Q : V → Finset V → Prop) :
      ∑ v ∈ Y, tau (X.erase v) (Q v) = ((∑ v ∈ Y, mass (X.erase v) (fail (Q v)) : ℕ) : ℚ) /
        X.card.factorial := by
    push_cast
    rw [Finset.sum_div]; apply sum_congr rfl
    intro v hv; simp [tau, card_erase_add_one (hY hv)]
  rw [sum_eq (fun _ => P), sum_eq B]
  have hp : 0 < (X.card.factorial : ℚ) := by positivity
  have hh := mass_pivots hY hm hb
  have hhq : ((∑ v ∈ Y, mass (X.erase v) (fail P) : ℕ) : ℚ) ≤
      ((∑ v ∈ Y, mass (X.erase v) (fail (B v)) : ℕ) : ℚ) + ↑X.card.factorial := by exact_mod_cast hh
  simpa only [add_div, div_self hp.ne'] using div_le_div_of_nonneg_right hhq hp.le

end Erdos548.Hit
