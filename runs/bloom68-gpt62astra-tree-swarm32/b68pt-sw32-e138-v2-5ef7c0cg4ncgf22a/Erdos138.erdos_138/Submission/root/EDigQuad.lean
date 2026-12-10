import Submission.ECommon

/-! Arithmetic-fiber enumeration and the common quadratic leading coefficient of squared norms. -/

namespace E138
open Finset

private theorem apSet_enum {k h : ℕ} (hh : 0 < h) (s : Finset (Fin k))
    (hne : s.Nonempty)
    (hs : ∀ t ∈ s, ∀ u ∈ s, t ≤ u → h ∣ (u.val - t.val))
    (hc : ∀ t ∈ s, ∀ u ∈ s, ∀ v : Fin k,
      t ≤ v → v ≤ u → h ∣ (v.val - t.val) → v ∈ s) :
    ∃ a ∈ s, ∃ e : Fin s.card ≃ ↥s, ∀ j, (e j).val.val = a.val + h * j.val := by
  classical
  let a := s.min' hne
  let b := s.max' hne
  have ha : a ∈ s := s.min'_mem _
  have hb : b ∈ s := s.max'_mem _
  have hab : a.val ≤ b.val := s.min'_le b hb
  let n := (b.val - a.val)/h + 1
  have bnd (j : Fin n) : a.val + h * j.val ≤ b.val := by
    have hj := j.isLt
    change j.val < (b.val - a.val)/h+1 at hj
    have aux := (Nat.le_div_iff_mul_le hh).mp (Nat.le_of_lt_succ hj)
    rw [Nat.mul_comm] at aux
    omega
  let f (j : Fin n) : ↥s :=
    ⟨⟨a.val + h * j.val, (bnd j).trans_lt b.isLt⟩,
      hc a ha b hb _ (show a.val ≤ a.val + h*j.val by omega) (bnd j) (by simp)⟩
  have hfb : Function.Bijective f := by
    constructor
    · intro i j hij
      have he : a.val + h*i.val = a.val + h*j.val := congrArg (fun x : ↥s => x.val.val) hij
      exact Fin.ext (Nat.eq_of_mul_eq_mul_left hh (Nat.add_left_cancel he))
    · intro x
      have hax : a.val ≤ x.val.val := s.min'_le _ x.prop
      have hxb : x.val.val ≤ b.val := s.le_max' _ x.prop
      obtain ⟨d, hd⟩ := hs a ha x.val x.prop hax
      have hd' : d < n := by
        apply Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hh).mpr ?_)
        rw [Nat.mul_comm, ← hd]
        omega
      refine ⟨⟨d,hd'⟩, Subtype.ext (Fin.ext ?_)⟩
      dsimp [f]
      omega
  let e := Equiv.ofBijective f hfb
  have he : n = s.card := by simpa using Fintype.card_congr e
  exact ⟨a, ha, (finCongr he.symm).trans e, fun _ => rfl⟩

/-- Every fiber of size at most one supports a quadratic with any specified leading coefficient. -/
theorem quadraticFiber_subsingleton {Y : Type*} {k : ℕ} (w : Fin k → Y) (z : Fin k → ℕ)
    (A : ℕ) (y : Y) (hc : (fiber w y).card ≤ 1) : QuadraticFiber w z A y := by
  classical
  let e := ((fiber w y).orderIsoOfFin rfl).toEquiv
  by_cases hn : (fiber w y).Nonempty
  · let j₀ : Fin (fiber w y).card := ⟨0,card_pos.mpr hn⟩
    refine ⟨e,0,(z (e j₀).val : ℤ),?_⟩
    intro j
    have he : j = j₀ := by
      apply Fin.ext
      change j.val = 0
      omega
    subst j
    simp [j₀]
  · refine ⟨e,0,0,fun j => ?_⟩
    exact (hn ⟨(e j).val,(e j).property⟩).elim

/-- The path on each arithmetic finite fiber has coordinates affine in its rank in that fiber.
Its squared norm therefore has a common quadratic leading coefficient across all fibers. -/
theorem quadraticFiber_of_affine {Y : Type*} {k m h : ℕ} (hh : 0 < h) (w : Fin k → Y)
    (z : Fin k → ℕ) (x : Fin m → Fin k → ℕ) (v : Fin m → ℤ)
    (hd : ∀ t s, w t = w s → t ≤ s → h ∣ (s.val-t.val))
    (hc : ∀ t s, w t = w s → ∀ u : Fin k, t ≤ u → u ≤ s → h ∣ (u.val-t.val) → w u = w t)
    (hv : ∀ t s, w t = w s → ∀ i, (h : ℤ) * ((x i s : ℤ)-x i t) =
      ((s.val : ℤ)-t.val) * v i)
    (hz : ∀ t, z t = ∑ i, (x i t)^2) (y : Y) :
    QuadraticFiber w z (Int.toNat (∑ i, (v i)^2)) y := by
  classical
  by_cases hn : (fiber w y).Nonempty
  · obtain ⟨a,ha,e,he⟩ := apSet_enum hh _ hn
      (fun t ht s hs hts => hd t s ((mem_fiber _ _ _).mp ht |>.trans ((mem_fiber _ _ _).mp hs).symm) hts)
      (fun t ht s hs hts u hu h => by
        simp only [mem_fiber] at *
        exact (hc t s (ht.trans hs.symm) hts u hu h).trans ht)
    have A0 : 0 ≤ ∑ i, (v i)^2 := sum_nonneg (fun i _ => sq_nonneg _)
    refine ⟨e, ∑ i, 2*(x i a : ℤ)*v i, ∑ i, (x i a : ℤ)^2, fun j => ?_⟩
    have wj : w a = w (e j).val :=
      ((mem_fiber _ _ _).mp ha).trans ((mem_fiber _ _ _).mp (e j).2).symm
    have rep (i : Fin m) : (x i (e j).val : ℤ) = (x i a : ℤ) + j.val * v i := by
      have H := hv a (e j).val wj i
      have H' : ((e j).val.val : ℤ) = a.val + (h : ℤ)*j.val := by exact_mod_cast he j
      rw [H'] at H
      have H'' : (h : ℤ) * ((x i (e j).val : ℤ) - x i a) = h * (j.val * v i) := by linarith [H]
      have hn0 : (h : ℤ) ≠ 0 := by exact_mod_cast hh.ne'
      linarith [mul_left_cancel₀ hn0 H'']
    simp only [hz, Nat.cast_sum, Nat.cast_pow, rep, Int.toNat_of_nonneg A0, sum_mul, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  · exact quadraticFiber_subsingleton _ _ _ _ (by simp [Finset.not_nonempty_iff_eq_empty.mp hn])

end E138
