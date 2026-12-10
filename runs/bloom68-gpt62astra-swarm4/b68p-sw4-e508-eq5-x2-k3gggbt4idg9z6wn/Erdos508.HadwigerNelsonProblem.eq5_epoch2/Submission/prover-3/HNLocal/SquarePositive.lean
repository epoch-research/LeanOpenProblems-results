import Submission.HNLocal.TraceLists

/-! The two ordinary square types each have positive length: if one is null, the two
remaining unequal neighboring types give the forbidden two-fixed-label orbit word. -/
namespace HNLocal.Square
open Set MeasureTheory Filter Metric Complex HNLocal.Trace
open scoped ENNReal Topology

/-- Wrapping a slot index does not change the value of a periodic angular test. -/
theorem slot_next_of_periodic {α : Type*} {f : ℝ → α} (h : Function.Periodic f period) (t : ℝ) (j : Slot) :
    f (t + (j.val : ℝ)*step + step) = f (t + ((j+1 : Slot).val : ℝ)*step) := by
  by_cases hj : j.val < 5
  · have he : (j+1 : Slot).val = j.val + 1 := by
      rw [Fin.val_add, Nat.mod_eq_of_lt]; · rfl
      change j.val + 1 < 6; omega
    rw [he, Nat.cast_add, Nat.cast_one]; congr 1; ring
  · have hj' : j.val = 5 := by omega
    have he : (j+1 : Slot).val = 0 := by rw [Fin.val_add,hj']; rfl
    rw [he,hj']; norm_num
    convert! h t using 2; unfold step period; ring

/-- A periodic a.e. proper angular selector in two labels contradicts the fixed-list `NoAlt`.
All six words are in the lists at the original root, not translated lists. -/
theorem not_noAlt_of_selector {L : ℝ → Finset Ink} {f : ℝ → Ink} {a b : Ink} (hab : a ≠ b)
    (hp : Function.Periodic f period)
    (ht : ∀ᵐ t : ℝ, f t ∈ L t ∧ f t ≠ f (t+step) ∧ (f t = a ∨ f t = b)) : ¬NoAlt L := by
  intro hn
  apply hn a b hab
  have h (j : Slot) := (measurePreserving_add_right volume ((j.val:ℝ)*step)).quasiMeasurePreserving.ae ht
  filter_upwards [ae_all_iff.2 h] with t hslot
  exact ⟨fun j => f (t+(j.val : ℝ)*step),⟨fun j => (hslot j).1,fun j he =>
    (hslot j).2.1 (he.trans (slot_next_of_periodic hp t j).symm)⟩,fun j => (hslot j).2.2⟩

/-- Three arbitrary periodic types with unequal neighbors. If fixed distinct labels can always
be used on two of the types, the third has positive measure in a period, by `NoAlt`. Call
once with `(x,y,z)=(A,B,S)` and once with `(B,A,S)`. No measurability of the finite
encoding is needed beyond that implicit in the almost-everywhere hypotheses. -/
theorem positive_type {α : Type*} {T : ℝ → α} {L : ℝ → Finset Ink} (hno : NoAlt L)
    {x y z : α} {a b : Ink} (hab : a ≠ b) (hp : Function.Periodic T period)
    (hcov : ∀ᵐ t : ℝ, T t = x ∨ T t = y ∨ T t = z) (hadj : ∀ᵐ t : ℝ, T t ≠ T (t+step))
    (hy : ∀ᵐ t : ℝ, T t = y → a ∈ L t) (hz : ∀ᵐ t : ℝ, T t = z → b ∈ L t) :
    0 < angular {t | T t = x} := by
  classical
  by_contra! hzero
  have hn : ∀ᵐ t : ℝ, T t ≠ x := ae_of_ae_angular (fun t => by rw [hp t])
    (by simpa only [ae_iff,not_not] using nonpos_iff_eq_zero.mp hzero)
  have htwo : ∀ᵐ t : ℝ, T t = y ∨ T t = z := by
    filter_upwards [hn,hcov] with t h1 h2; exact h2.resolve_left h1
  let f (t : ℝ) : Ink := if T t = y then a else b
  have hfp : Function.Periodic f period := fun t => by simp only [f,hp t]
  apply not_noAlt_of_selector hab hfp _ hno
  filter_upwards [htwo, (measurePreserving_add_right volume step).quasiMeasurePreserving.ae htwo,hadj,hy,hz]
    with t hc hc' hd hy' hz'
  by_cases h : T t = y <;> by_cases h' : T (t+step) = y
  · exact (hd (h.trans h'.symm)).elim
  · simp [f,h,h',hab,hy' h]
  · simp [f,h,h',hab.symm,hz' (hc.resolve_left h)]
  · exact (hd ((hc.resolve_left h).trans (hc'.resolve_left h').symm)).elim

end HNLocal.Square
