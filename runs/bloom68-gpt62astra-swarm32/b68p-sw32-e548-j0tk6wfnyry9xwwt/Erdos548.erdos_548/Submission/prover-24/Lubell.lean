import FormalConjecturesUtil

/-! # A deletion recurrence for averaging over prefixes of random orders -/

namespace Erdos548.Rank
open Finset
variable {α : Type*} [DecidableEq α]

/-- Averaging a function over a uniform random prefix of a uniform permutation of `X`.
This recursive presentation suffices without using probability spaces. -/
noncomputable def avg (X : Finset α) (f : Finset α → ℚ) : ℚ :=
  (f X + ∑ x ∈ X.attach, avg (X.erase x.val) f) / (X.card + 1 : ℚ)
termination_by X.card
decreasing_by exact card_erase_lt_of_mem x.prop

theorem avg_eq (X : Finset α) (f : Finset α → ℚ) :
    avg X f = (f X + ∑ x ∈ X, avg (X.erase x) f) / (X.card + 1 : ℚ) := by
  rw [avg, sum_attach X (fun x => avg (X.erase x) f)]

theorem avg_mul (X : Finset α) (f : Finset α → ℚ) :
    (X.card + 1 : ℚ) * avg X f = f X + ∑ x ∈ X, avg (X.erase x) f := by
  rw [avg_eq]
  field_simp

@[simp] theorem avg_const (X : Finset α) (c : ℚ) : avg X (fun _ => c) = c := by
  induction X using strongInductionOn with | _ X ih =>
  rw [avg_eq, div_eq_iff (by positivity)]
  have h : ∑ x ∈ X, avg (X.erase x) (fun _ => c) = X.card * c := by
    calc
      _ = ∑ _x ∈ X, c := sum_congr rfl fun x hx => ih _ (erase_ssubset hx)
      _ = _ := by simp
  rw [h]; ring

theorem avg_add (X : Finset α) (f g : Finset α → ℚ) :
    avg X (fun s => f s + g s) = avg X f + avg X g := by
  induction X using strongInductionOn with | _ X ih =>
  conv_lhs => rw [avg_eq]
  conv_rhs => rw [avg_eq, avg_eq X g]
  rw [← add_div]
  congr 1
  have h : ∑ x ∈ X, avg (X.erase x) (fun s => f s + g s) =
      ∑ x ∈ X, avg (X.erase x) f + ∑ x ∈ X, avg (X.erase x) g := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun x hx => ih _ (erase_ssubset hx)
  rw [h]; ring

theorem avg_mono (X : Finset α) (f g : Finset α → ℚ) (h : ∀ s ⊆ X, f s ≤ g s) :
    avg X f ≤ avg X g := by
  induction X using strongInductionOn with | _ X ih =>
  rw [avg_eq, avg_eq X g]
  apply (div_le_div_iff_of_pos_right (by positivity)).2
  apply add_le_add (h _ Subset.rfl)
  exact sum_le_sum fun x hx => ih _ (erase_ssubset hx) fun s hs => h s (hs.trans (erase_subset ..))

theorem avg_congr (X : Finset α) (f g : Finset α → ℚ) (h : ∀ s ⊆ X, f s = g s) :
    avg X f = avg X g :=
  le_antisymm (avg_mono _ _ _ fun s hs => (h s hs).le) (avg_mono _ _ _ fun s hs => (h s hs).ge)

private theorem sum_erase_swap {β : Type*} [AddCommMonoid β] (X : Finset α) (F : α → α → β) :
    (∑ x ∈ X, ∑ y ∈ X.erase x, F x y) = ∑ y ∈ X, ∑ x ∈ X.erase y, F x y := by
  have e (x : α) : X.erase x = X.filter (fun y => y ≠ x) := by ext; simp [and_comm]
  simp_rw [e, sum_filter]
  rw [sum_comm]
  simp [ne_comm]

/-- A telescoping identity: a chain has one net change of `f`, the difference between
its values at the two ends. The identity holds without monotonicity. -/
theorem pivot (X : Finset α) (f : Finset α → ℚ) :
    ∑ v ∈ X, (avg (X.erase v) f - avg (X.erase v) (fun s => f (insert v s))) = f ∅ - f X := by
  induction X using strongInductionOn with | _ X ih =>
  rcases X.eq_empty_or_nonempty with rfl | hx
  · simp
  have hp : (0 : ℚ) < X.card := by exact_mod_cast card_pos.mpr hx
  have hs (v : α) (hv : v ∈ X) : ((X.erase v).card + 1 : ℚ) = X.card := by
    exact_mod_cast card_erase_add_one hv
  have hlocal (v : α) (hv : v ∈ X) :
      (X.card : ℚ) * (avg (X.erase v) f - avg (X.erase v) (fun s => f (insert v s))) =
      f (X.erase v) - f X + ∑ x ∈ X.erase v,
        (avg ((X.erase x).erase v) f - avg ((X.erase x).erase v) (fun s => f (insert v s))) := by
    rw [← hs v hv, mul_sub, avg_mul, avg_mul, insert_erase hv, sum_sub_distrib]
    simp_rw [@erase_right_comm _ _ v _ X]
    ring
  have hmain : (X.card : ℚ) * (∑ v ∈ X, (avg (X.erase v) f - avg (X.erase v) (fun s => f (insert v s)))) =
      (X.card : ℚ) * (f ∅ - f X) := by
    rw [Finset.mul_sum]
    calc
      _ = ∑ v ∈ X, (f (X.erase v) - f X + ∑ x ∈ X.erase v,
            (avg ((X.erase x).erase v) f - avg ((X.erase x).erase v) (fun s => f (insert v s)))) :=
        sum_congr rfl hlocal
      _ = _ := by
        rw [sum_add_distrib, sum_erase_swap]
        have he : (∑ x ∈ X, ∑ v ∈ X.erase x,
            (avg ((X.erase x).erase v) f - avg ((X.erase x).erase v) (fun s => f (insert v s)))) =
            ∑ x ∈ X, (f ∅ - f (X.erase x)) := sum_congr rfl fun x hx => ih _ (erase_ssubset hx)
        rw [he, sum_sub_distrib, sum_sub_distrib]
        simp; ring
  exact mul_left_cancel₀ hp.ne' hmain

theorem avg_reverse_mul (X : Finset α) (f : Finset α → ℚ) :
    (X.card + 1 : ℚ) * avg X f = f ∅ + ∑ x ∈ X, avg (X.erase x) (fun s => f (insert x s)) := by
  rw [avg_mul]; have h := pivot X f; rw [sum_sub_distrib] at h; linarith

/-- Reversing a random permutation interchanges a prefix and its complement. -/
theorem avg_compl (X : Finset α) (f : Finset α → ℚ) :
    avg X (fun s => f (X \ s)) = avg X f := by
  induction X using strongInductionOn generalizing f with | _ X ih =>
  apply mul_left_cancel₀ (a := (X.card + 1 : ℚ)) (by positivity)
  rw [avg_mul, avg_reverse_mul X f, sdiff_self]
  congr 1
  apply sum_congr rfl; intro x hx
  rw [← ih _ (erase_ssubset hx) (fun s => f (insert x s))]
  apply avg_congr; intro s hs
  congr 1
  have hn : x ∉ s := fun h => (mem_erase.mp (hs h)).1 rfl
  rw [← insert_erase hx, insert_sdiff_of_notMem _ hn]
  simp

/-- A one-zero loss predicate and its normalized mass. -/
noncomputable def bad (P : Finset α → Prop) (s : Finset α) : ℚ := by classical exact if P s then 0 else 1
noncomputable def loss (X : Finset α) (P : Finset α → Prop) : ℚ := avg X (bad P)

theorem loss_subadd (X : Finset α) (P Q R : Finset α → Prop)
    (glue : ∀ s ⊆ X, ∀ a ⊆ s, P a → Q (s \ a) → R s) :
    loss X R ≤ loss X P + loss X Q := by
  classical
  induction X using strongInductionOn with | _ X ih =>
  by_cases h : R X
  · unfold loss
    apply (le_of_mul_le_mul_left _ (by positivity : (0 : ℚ) < X.card + 1))
    rw [mul_add, avg_mul, avg_mul, avg_mul]
    have hsum := sum_le_sum (s := X) (fun v hv => ih _ (erase_ssubset hv) (fun s hs => glue s (hs.trans (erase_subset ..))))
    unfold loss at hsum
    rw [sum_add_distrib] at hsum
    have hP : 0 ≤ bad P X := by unfold bad; split <;> norm_num
    have hQ : 0 ≤ bad Q X := by unfold bad; split <;> norm_num
    have hR : bad R X = 0 := by simp [bad,h]
    linarith
  · have hb : ∀ s ⊆ X, (1 : ℚ) ≤ bad P s + bad Q (X \ s) := by
      intro s hs
      have h' := fun p q => h (glue X Subset.rfl s hs p q)
      by_cases hp : P s <;> by_cases hq : Q (X \ s) <;> simp_all [bad]
    have h1 := avg_mono X (fun _ => (1 : ℚ)) _ hb
    rw [avg_const, avg_add, avg_compl] at h1
    have h2 := avg_mono X (bad R) (fun _ => (1 : ℚ)) (by intro s _; unfold bad; split <;> norm_num)
    simpa [loss] using h2.trans (by simpa using h1)

end Erdos548.Rank
