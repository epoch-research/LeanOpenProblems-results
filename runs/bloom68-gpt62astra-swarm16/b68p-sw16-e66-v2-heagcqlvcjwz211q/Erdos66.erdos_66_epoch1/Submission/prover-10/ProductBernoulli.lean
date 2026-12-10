import FormalConjecturesUtil

/-! # Elementary finite product Bernoulli law

Real finite sums for sampling a random subset of a finite set of vertices.
The inclusion probabilities may vary from vertex to vertex.
-/

namespace Erdos66.ProductBernoulli

open Finset

variable {V : Type*} [DecidableEq V]

/-- Probability that a list of vertices is all selected. -/
def coeff (p : V → ℝ) (s : Finset V) := ∏ v ∈ s, p v

/-- Probability of exactly `s`, within the ground set `U`. -/
def atom (U : Finset V) (p : V → ℝ) (s : Finset V) : ℝ :=
  coeff p s * coeff (fun x ↦ 1 - p x) (U \ s)

/-- Expectation with independent Bernoulli choices on `U`. -/
def Expect (U : Finset V) (p : V → ℝ) (f : Finset V → ℝ) : ℝ :=
  ∑ s ∈ U.powerset, atom U p s * f s

/-- Real-valued probability of an event. -/
noncomputable def prob (U : Finset V) (p : V → ℝ) (E : Set (Finset V)) : ℝ := by
  classical exact Expect U p (fun s ↦ if s ∈ E then 1 else 0)

/-- Indicator of a cylinder where all vertices in `T` are included. -/
def hit (T s : Finset V) : ℝ := if T ⊆ s then 1 else 0

/-- Each inclusion parameter is a probability. -/
def Legal (p : V → ℝ) := ∀ v, 0 ≤ p v ∧ p v ≤ 1

lemma coeff_nonneg {p : V → ℝ} (hp : ∀ v, 0 ≤ p v) (s : Finset V) : 0 ≤ coeff p s :=
  Finset.prod_nonneg (fun i _ ↦ hp i)

lemma coeff_empty {p : V → ℝ} : coeff p ∅ = 1 := by simp [coeff]

lemma coeff_insert {p : V → ℝ} {v : V} {s : Finset V} (hv : v ∉ s) :
    coeff p (insert v s) = p v * coeff p s := Finset.prod_insert hv

lemma coeff_union {p : V → ℝ} {a b : Finset V} (hab : Disjoint a b) :
    coeff p (a ∪ b) = coeff p a * coeff p b := Finset.prod_union hab

lemma atom_nonneg {p : V → ℝ} (hp : Legal p) (U s : Finset V) : 0 ≤ atom U p s :=
  mul_nonneg (coeff_nonneg (fun v ↦ (hp v).1) _) (coeff_nonneg (fun v ↦ sub_nonneg.mpr (hp v).2) _)

lemma hit_nonneg (T s : Finset V) : 0 ≤ hit T s := by unfold hit; split <;> norm_num
lemma hit_le_one (T s : Finset V) : hit T s ≤ 1 := by unfold hit; split <;> norm_num
lemma hit_eq_one {T s : Finset V} (h : T ⊆ s) : hit T s = 1 := by simp [hit, h]
lemma hit_mono (T : Finset V) : Monotone (hit T) := by
  intro a b hab
  by_cases h : T ⊆ a
  · simp [hit, h, h.trans hab]
  · simpa [hit, h] using hit_nonneg T b
lemma hit_mul (A B s : Finset V) : hit A s * hit B s = hit (A ∪ B) s := by
  simp only [hit, Finset.union_subset_iff]; split_ifs <;> simp_all

lemma expect_congr (U : Finset V) (p : V → ℝ) {f g : Finset V → ℝ}
    (heq : ∀ s ⊆ U, f s = g s) : Expect U p f = Expect U p g := by
  apply Finset.sum_congr rfl
  intro s hs
  rw [heq s (Finset.mem_powerset.mp hs)]

lemma expect_mono {U : Finset V} {p : V → ℝ} (hp : Legal p) {f g : Finset V → ℝ}
    (h : ∀ s ⊆ U, f s ≤ g s) : Expect U p f ≤ Expect U p g := by
  apply Finset.sum_le_sum
  intro s hs
  exact mul_le_mul_of_nonneg_left (h s (Finset.mem_powerset.mp hs)) (atom_nonneg hp U s)

lemma expect_nonneg {U : Finset V} {p : V → ℝ} (hp : Legal p) {f : Finset V → ℝ}
    (hf : ∀ s ⊆ U, 0 ≤ f s) : 0 ≤ Expect U p f :=
  Finset.sum_nonneg (fun s hs ↦ mul_nonneg (atom_nonneg hp U s) (hf s (mem_powerset.mp hs)))

lemma expect_const (U : Finset V) (p : V → ℝ) (c : ℝ) : Expect U p (fun _ ↦ c) = c := by
  rw [Expect, ← Finset.sum_mul]
  unfold atom coeff
  rw [← Finset.prod_add]
  simp

@[simp] lemma expect_one (U : Finset V) (p : V → ℝ) : Expect U p (fun _ ↦ 1) = 1 :=
  expect_const U p 1

lemma expect_const_mul (U : Finset V) (p : V → ℝ) (c : ℝ) (f : Finset V → ℝ) :
    Expect U p (fun s ↦ c * f s) = c * Expect U p f := by
  simp only [Expect, Finset.mul_sum]; apply Finset.sum_congr rfl; intro; intros; ring

lemma expect_add (U : Finset V) (p : V → ℝ) (f g : Finset V → ℝ) :
    Expect U p (fun s ↦ f s + g s) = Expect U p f + Expect U p g := by
  simp [Expect, mul_add, Finset.sum_add_distrib]

lemma expect_sub (U : Finset V) (p : V → ℝ) (f g : Finset V → ℝ) :
    Expect U p (fun s ↦ f s - g s) = Expect U p f - Expect U p g := by
  simp [Expect, mul_sub, Finset.sum_sub_distrib]

lemma expect_sum {ι : Type*} (U : Finset V) (p : V → ℝ) (E : Finset ι)
    (f : ι → Finset V → ℝ) :
    Expect U p (fun s ↦ ∑ i ∈ E, f i s) = ∑ i ∈ E, Expect U p (f i) := by
  unfold Expect
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]

lemma expect_empty (p : V → ℝ) (f : Finset V → ℝ) : Expect ∅ p f = f ∅ := by
  simp [Expect, atom, coeff]

lemma expect_insert (U : Finset V) {v : V} (hv : v ∉ U) (p : V → ℝ) (f : Finset V → ℝ) :
    Expect (insert v U) p f = (1-p v) * Expect U p f +
      p v * Expect U p (fun s ↦ f (insert v s)) := by
  simp only [Expect, Finset.sum_powerset_insert hv, Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro s hs
  · have hvs : v ∉ s := fun h ↦ hv (mem_powerset.mp hs h)
    have he : insert v U \ s = insert v (U \ s) := by ext x; simp; grind
    simp only [atom, he, coeff_insert (p := fun x ↦ 1-p x) (show v ∉ U \ s from fun h ↦ hv (mem_sdiff.mp h).1)]; ring
  · have hvs : v ∉ s := fun h ↦ hv (mem_powerset.mp hs h)
    have he : insert v U \ insert v s = U \ s := by ext x; simp; grind
    simp only [atom, he, coeff_insert hvs]; ring

/-- Conditioning on a set of selected vertices means forcibly adding those vertices. -/
lemma expect_hit_mul {U T : Finset V} (hTU : T ⊆ U) (p : V → ℝ) (f : Finset V → ℝ) :
    Expect U p (fun s ↦ hit T s * f s) = coeff p T * Expect U p (fun s ↦ f (s ∪ T)) := by
  induction U using Finset.induction generalizing T f with
  | empty => simp_all [expect_empty, hit, coeff]
  | @insert v U hv ih =>
    rw [expect_insert _ hv, expect_insert _ hv]
    by_cases hvT : v ∈ T
    · let R := T.erase v
      have hR : R ⊆ U := by
        intro x hx
        rcases mem_insert.mp (hTU (mem_erase.mp hx).2) with h | h
        · exact ((mem_erase.mp hx).1 h).elim
        · exact h
      have hTR : T = insert v R := (insert_erase hvT).symm
      have h0 : Expect U p (fun s ↦ hit T s * f s) = 0 := by
        rw [← expect_const U p 0]; apply expect_congr
        intro s hs; simp [hit, show ¬ T ⊆ s from fun h ↦ hv (hs (h hvT))]
      have h1 : Expect U p (fun s ↦ hit T (insert v s) * f (insert v s)) =
          coeff p R * Expect U p (fun s ↦ f (s ∪ T)) := by
        convert ih hR (fun s ↦ f (insert v s)) using 1
        · apply expect_congr; intro s hs
          have h : T ⊆ insert v s ↔ R ⊆ s := by
            constructor
            · intro h x hx
              exact (mem_insert.mp (h (mem_erase.mp hx).2)).resolve_left (mem_erase.mp hx).1
            · intro h x hx
              by_cases eq : x = v
              · exact mem_insert.mpr (Or.inl eq)
              · exact mem_insert.mpr (Or.inr (h (mem_erase.mpr ⟨eq,hx⟩)))
          simp [hit, h]
        · congr 1; apply expect_congr; intro s hs; congr 1; ext x; simp [R]; grind
      have hf (s : Finset V) : insert v s ∪ T = s ∪ T := by rw [insert_union, insert_eq_of_mem (mem_union_right s hvT)]
      simp only [h0, h1, hf, mul_zero, zero_add]
      rw [hTR, coeff_insert (notMem_erase v T)]
      ring
    · have hTU' : T ⊆ U := by
        intro x hx
        rcases mem_insert.mp (hTU hx) with h | h
        · exact (hvT (h ▸ hx)).elim
        · exact h
      have hh (s : Finset V) : hit T (insert v s) = hit T s := by
        have iff : T ⊆ insert v s ↔ T ⊆ s := by
          refine ⟨fun h x hx ↦ ?_, fun h ↦ h.trans (subset_insert v s)⟩
          rcases mem_insert.mp (h hx) with hxv | hxv
          · exact (hvT (hxv ▸ hx)).elim
          · exact hxv
        simp [hit, iff]
      simp only [hh, ih hTU', insert_union]
      ring

end Erdos66.ProductBernoulli
