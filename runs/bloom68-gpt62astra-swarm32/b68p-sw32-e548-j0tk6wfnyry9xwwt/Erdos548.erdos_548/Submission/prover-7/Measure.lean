import FormalConjecturesUtil

/-!
# Counts of insertion positions in random orders

`mass x f` counts orders of `x` together with a distinguished cut, weighted by `f`
at their prefix. Factorial weights make both deletion recurrences integer identities.
-/
namespace Erdos548.Measure
open Finset
variable {V : Type*} [DecidableEq V]

/-- Unnormalized expectation on a random prefix. -/
def mass (x : Finset V) (f : Finset V → ℕ) : ℕ :=
  ∑ s ∈ x.powerset, s.card.factorial * (x \ s).card.factorial * f s

lemma mass_mono {x : Finset V} {f g : Finset V → ℕ} (h : ∀ s ⊆ x, f s ≤ g s) :
    mass x f ≤ mass x g :=
  sum_le_sum fun s hs => Nat.mul_le_mul_left _ (h s (mem_powerset.mp hs))

lemma mass_add (x : Finset V) (f g : Finset V → ℕ) :
    mass x (fun s ↦ f s + g s) = mass x f + mass x g := by simp [mass, mul_add, sum_add_distrib]

lemma mass_compl (x : Finset V) (f : Finset V → ℕ) :
    mass x (fun s ↦ f (x \ s)) = mass x f := by
  unfold mass
  apply sum_bij' (fun s _ ↦ x \ s) (fun s _ ↦ x \ s)
  · intro _ _; exact mem_powerset.mpr sdiff_subset
  · intro _ _; exact mem_powerset.mpr sdiff_subset
  · intro s hs; exact Finset.sdiff_sdiff_eq_self (mem_powerset.mp hs)
  · intro s hs; exact Finset.sdiff_sdiff_eq_self (mem_powerset.mp hs)
  · intro s hs; rw [Finset.sdiff_sdiff_eq_self (mem_powerset.mp hs), mul_comm s.card.factorial]

/-- Count orders by their last vertex. -/
lemma mass_del (x : Finset V) (f : Finset V → ℕ) :
    mass x f = x.card.factorial * f x + ∑ z ∈ x, mass (x.erase z) f := by
  classical
  let term (s : Finset V) := s.card.factorial * ((x \ s).card - 1).factorial * f s
  have he (z : V) (hz : z ∈ x) : mass (x.erase z) f =
      ∑ s ∈ x.powerset, if z ∈ x \ s then term s else 0 := by
    have hpow : (x.erase z).powerset = x.powerset.filter (fun s ↦ z ∉ s) := by
      ext s; simp only [mem_powerset, mem_filter, subset_erase]
    unfold mass
    rw [hpow, Finset.sum_filter]
    apply sum_congr rfl
    intro s hs
    simp only [mem_sdiff, hz, true_and]
    split_ifs with h
    · rfl
    · have heq : (x.erase z) \ s = (x \ s).erase z := by
        ext w; simp only [mem_sdiff, mem_erase]; tauto
      simp [heq, card_erase_of_mem (show z ∈ x \ s from mem_sdiff.mpr ⟨hz, h⟩), term]
  simp_rw [sum_congr rfl he, Finset.sum_comm (s := x)]
  have hsum (s : Finset V) : (∑ z ∈ x, if z ∈ x \ s then term s else 0) =
      (x \ s).card * term s := by
    simp only [← Finset.sum_filter, filter_mem_eq_inter, inter_eq_right.mpr sdiff_subset,
      sum_const, nsmul_eq_mul, Nat.cast_id]
  simp_rw [hsum]
  have hadd : x ∈ x.powerset := mem_powerset.mpr (Subset.rfl)
  have hterm : (∑ s ∈ x.powerset, if s = x then x.card.factorial * f x else 0) =
      x.card.factorial * f x := by rw [sum_ite_eq' _ _ (fun _ ↦ _), if_pos hadd]
  rw [← hterm, ← sum_add_distrib]
  apply sum_congr rfl
  intro s hs
  by_cases h : s = x
  · subst s; simp [term]
  · have hne : x \ s ≠ ∅ := fun h0 => h (Subset.antisymm (mem_powerset.mp hs)
        (sdiff_eq_empty_iff_subset.mp h0))
    have ht : 0 < (x \ s).card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
    have hfac : (x \ s).card * ((x \ s).card - 1).factorial = (x \ s).card.factorial := by
      conv_rhs => rw [← Nat.sub_add_cancel ht, Nat.factorial_succ]
      rw [Nat.sub_add_cancel ht]
    simp only [h, if_false, zero_add, term]
    rw [← hfac]; ac_rfl


lemma mass_congr {x : Finset V} {f g : Finset V → ℕ} (h : ∀ s ⊆ x, f s = g s) :
    mass x f = mass x g := le_antisymm (mass_mono fun s hs ↦ (h s hs).le)
      (mass_mono fun s hs ↦ (h s hs).ge)

/-- Count orders by their first vertex. -/
lemma mass_insert (x : Finset V) (f : Finset V → ℕ) :
    mass x f = x.card.factorial * f ∅ + ∑ z ∈ x, mass (x.erase z) (fun s ↦ f (insert z s)) := by
  classical
  calc
    mass x f = mass x (fun s ↦ f (x \ s)) := (mass_compl _ _).symm
    _ = x.card.factorial * f ∅ + ∑ z ∈ x, mass (x.erase z) (fun s ↦ f (x \ s)) := by
      rw [mass_del]; simp
    _ = _ := by
      congr 1
      apply sum_congr rfl
      intro z hz
      rw [← mass_compl (x.erase z) (fun s ↦ f (insert z s))]
      apply mass_congr
      intro s hs
      congr 1
      ext w
      simp only [mem_insert, mem_sdiff, mem_erase]
      have ha (hw : w ∈ s) := mem_erase.mp (hs hw)
      grind

@[simp] lemma mass_one (x : Finset V) : mass x (fun _ ↦ 1) = (x.card + 1).factorial := by
  classical
  induction x using Finset.strongInductionOn with
  | _ x ih =>
    rw [mass_del]
    have hz (z : V) (hz : z ∈ x) : mass (x.erase z) (fun _ ↦ 1) = x.card.factorial := by
      rw [ih _ (Finset.erase_ssubset hz), Finset.card_erase_of_mem hz,
        Nat.sub_add_cancel (Finset.card_pos.mpr ⟨_, hz⟩)]
    rw [sum_congr rfl hz]
    simp [Nat.factorial_succ, Nat.add_mul, Nat.add_comm]

/-- The loss at a given prefix: zero if it is successful, one otherwise. -/
noncomputable def miss (p : Finset V → Prop) (s : Finset V) : ℕ := by
  classical exact if p s then 0 else 1

lemma mass_missing {x : Finset V} {p : Finset V → Prop} (h : ∀ s ⊆ x, ¬p s) :
    mass x (miss p) = (x.card + 1).factorial := by
  rw [← mass_one]
  exact mass_congr (fun s hs => by simp [miss, h s hs])

lemma mass_present {x : Finset V} {p : Finset V → Prop} (h : ∀ s ⊆ x, p s) :
    mass x (miss p) = 0 := by
  unfold mass
  exact sum_eq_zero fun s hs => by simp [miss, h s (mem_powerset.mp hs)]

/-- Subadditivity of losses under disjoint gluing. If the entire ground set
contains no compatible pair then each failed split is accounted for by the
left family or by the right family on the complementary prefix. Otherwise,
we delete the last element, ignoring the successful full prefix. -/
lemma mass_merge {p q r : Finset V → Prop} (x : Finset V)
    (h : ∀ s ⊆ x, ∀ a ⊆ s, p a → q (s \ a) → r s) :
    mass x (miss r) ≤ mass x (miss p) + mass x (miss q) := by
  classical
  induction x using Finset.strongInductionOn with
  | _ x ih =>
    by_cases hr : r x
    · have hpiv (z : V) (hz : z ∈ x) := ih (x.erase z) (erase_ssubset hz)
          (fun s hs ↦ h s (hs.trans (erase_subset z x)))
      calc
        mass x (miss r) = ∑ z ∈ x, mass (x.erase z) (miss r) := by
          rw [mass_del]; simp [miss, hr]
        _ ≤ (∑ z ∈ x, mass (x.erase z) (miss p)) + ∑ z ∈ x, mass (x.erase z) (miss q) := by
          rw [← sum_add_distrib]; exact sum_le_sum hpiv
        _ ≤ _ := by rw [mass_del x (miss p), mass_del x (miss q)]; omega
    · rw [← mass_compl x (miss q), ← mass_add]
      apply mass_mono
      intro s hs
      by_cases hp : p s
      · have hq : ¬q (x \ s) := fun hq => hr (h x (Subset.rfl) s hs hp hq)
        simp [miss, hp, hq]; split <;> omega
      · simp [miss, hp]; split <;> omega

/-- Loss charged to the element that changes failure to success. -/
noncomputable def piv (p : Finset V → Prop) (z : V) (s : Finset V) : ℕ :=
  miss p s - miss p (insert z s)

lemma mass_piv (x : Finset V) (p : Finset V → Prop)
    (hm : ∀ s t : Finset V, s ⊆ t → p s → p t) :
    (∑ z ∈ x, mass (x.erase z) (piv p z)) ≤ x.card.factorial := by
  classical
  have hsub (z : V) (s : Finset V) : miss p (insert z s) ≤ miss p s := by
    by_cases h : p s
    · simp [miss, h, hm _ _ (subset_insert z s) h]
    · simp [miss, h]; split <;> omega
  have hadd (z : V) : mass (x.erase z) (piv p z) +
      mass (x.erase z) (fun s ↦ miss p (insert z s)) = mass (x.erase z) (miss p) := by
    rw [← mass_add]; exact mass_congr (fun s _ => Nat.sub_add_cancel (hsub z s))
  have h := mass_del x (miss p)
  have h' := mass_insert x (miss p)
  simp_rw [← hadd] at h
  rw [sum_add_distrib] at h
  have he : x.card.factorial * miss p ∅ ≤ x.card.factorial := by
    simp only [miss]; split_ifs <;> simp
  omega

end Erdos548.Measure
