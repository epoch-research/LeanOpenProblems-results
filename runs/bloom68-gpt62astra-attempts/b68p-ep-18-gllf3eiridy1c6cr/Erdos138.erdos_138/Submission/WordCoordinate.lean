import Submission.Interfaces

/-! # Finite codes for the quotient word of one chart coordinate -/

namespace VDW.WordProof

open Finset
open scoped Classical

/-- For fixed `m` the vectors `(⌊tr/m⌋)_{t<k}` are ordered pointwise as `r`
varies. Thus one integer, the sum of the entries, identifies the vector. -/
private def slopeRank (k m r : ℕ) : ℕ := ∑ t : Fin k, t.val * r / m

private lemma slopeRank_le {k m r : ℕ} (hr : r ≤ m) : slopeRank k m r ≤ k*k := calc
  _ ≤ ∑ _t : Fin k, k := by
    apply sum_le_sum
    intro t _
    exact Nat.div_le_of_le_mul ((Nat.mul_le_mul t.isLt.le hr).trans_eq (Nat.mul_comm k m))
  _ = _ := by simp

private lemma floor_eq_of_rank_eq {k m r s : ℕ} (he : slopeRank k m r = slopeRank k m s)
    (t : Fin k) : t.val * r / m = t.val * s / m := by
  have aux {u v : ℕ} (huv : u ≤ v) (h : slopeRank k m u = slopeRank k m v) :
      t.val * u / m = t.val * v / m := by
    exact (sum_eq_sum_iff_of_le (s := (univ : Finset (Fin k)))
      (f := fun j ↦ j.val * u / m) (g := fun j ↦ j.val * v / m)
      (fun j _ ↦ Nat.div_le_div_right (Nat.mul_le_mul_left j.val huv))).mp h t (mem_univ t)
  rcases le_total r s with hrs | hsr
  · exact aux hrs he
  · exact (aux hsr he.symm).symm

private def FirstMin {k : ℕ} (f : Fin k → ℕ) (u : Fin k) : Prop :=
  ∀ j, f u ≤ f j ∧ (j < u → f u < f j)

private lemma firstMin_exists {k : ℕ} (hk : 0 < k) (f : Fin k → ℕ) : ∃ u, FirstMin f u := by
  let : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  obtain ⟨u, hu⟩ := Finite.exists_min (fun j : Fin k ↦ toLex (f j, j))
  refine ⟨u, fun j ↦ ?_⟩
  rcases Prod.Lex.toLex_le_toLex.mp (hu j) with h | ⟨h, h'⟩
  · exact ⟨h.le, fun _ ↦ h⟩
  · exact ⟨h.le, fun hj ↦ (not_lt_of_ge h' hj).elim⟩

/-- The quotient picks up an extra unit exactly when the remainder decreases. -/
private lemma add_div_carry {x y m : ℕ} (hm : 0 < m) :
    (x+y)/m = x/m + y/m + if (x+y)%m < x%m then 1 else 0 := by
  have h : m ≤ x%m + y%m ↔ (x+y)%m < x%m := by
    by_cases hc : m ≤ x%m + y%m
    · have := Nat.add_mod_add_of_le_add_mod hc
      have := Nat.mod_lt y hm
      omega
    · have := Nat.add_mod_of_add_mod_lt (lt_of_not_ge hc)
      omega
  simp only [Nat.add_div hm, h]

private lemma quotient_gap {a d m l j : ℕ} (hm : 0 < m) (hlj : l ≤ j) :
    (a+j*d)/m = (a+l*d)/m + (j-l)*d/m + if (a+j*d)%m < (a+l*d)%m then 1 else 0 := by
  have hx : a+j*d = (a+l*d) + (j-l)*d := by
    rw [add_assoc, ← add_mul, show l + (j-l) = j by omega]
  rw [hx]
  exact add_div_carry hm

private lemma mul_div_split (t d m : ℕ) (hm : 0 < m) :
    t*d/m = t*(d/m) + t*(d%m)/m := calc
  _ = (m*(t*(d/m)) + t*(d%m))/m := by
    congr 1
    calc
      t*d = t*(m*(d/m) + d%m) := by rw [Nat.div_add_mod]
      _ = _ := by ring
  _ = _ := Nat.mul_add_div hm _ _

/-- First minimum remainder index, quotient residue there, integer slope
residue, and rank of the residual slope. None of the ranges depend on `m`. -/
abbrev CoordCode (k q : ℕ) := Fin k × Fin q × Fin q × Fin (k*k+1)

private structure Describes {k q : ℕ} (a d m : ℕ) (c : CoordCode k q) : Prop where
  anchor : FirstMin (fun j : Fin k ↦ (a+j.val*d)%m) c.1
  value : (a+c.1.val*d)/m % q = c.2.1.val
  step : d/m % q = c.2.2.1.val
  rank : slopeRank k m (d%m) = c.2.2.2.val

private lemma exists_code {k q m : ℕ} (hk : 0 < k) (hq : 0 < q) (hm : 0 < m) (a d : ℕ) :
    ∃ c : CoordCode k q, Describes a d m c := by
  obtain ⟨u, hu⟩ := firstMin_exists hk (fun j : Fin k ↦ (a+j.val*d)%m)
  let c : CoordCode k q := (u, ⟨_, Nat.mod_lt ((a+u.val*d)/m) hq⟩, ⟨_, Nat.mod_lt (d/m) hq⟩,
    ⟨_, Nat.lt_succ_of_le (slopeRank_le (k := k) (Nat.mod_lt d hm).le)⟩)
  exact ⟨c, hu, rfl, rfl, rfl⟩

private lemma determines {k q m a d a' d' : ℕ} {c : CoordCode k q} (hm : 0 < m)
    (h₁ : Describes a d m c) (h₂ : Describes a' d' m c) (j : Fin k) :
    (a+j.val*d)/m ≡ (a'+j.val*d')/m [MOD q] := by
  have hstep : d/m ≡ d'/m [MOD q] := h₁.step.trans h₂.step.symm
  have gaps (t : ℕ) (ht : t < k) : t*d/m ≡ t*d'/m [MOD q] := by
    have hf := floor_eq_of_rank_eq (h₁.rank.trans h₂.rank.symm) (⟨t, ht⟩ : Fin k)
    rw [mul_div_split t d m hm, mul_div_split t d' m hm, hf]
    exact (hstep.mul_left t).add_right _
  have hu : (a+c.1.val*d)/m ≡ (a'+c.1.val*d')/m [MOD q] := h₁.value.trans h₂.value.symm
  rcases le_or_gt c.1 j with hj | hj
  · rw [quotient_gap (a := a) (d := d) hm (Fin.le_def.mp hj),
      if_neg (not_lt_of_ge (h₁.anchor j).1), add_zero,
      quotient_gap (a := a') (d := d') hm (Fin.le_def.mp hj),
      if_neg (not_lt_of_ge (h₂.anchor j).1), add_zero]
    exact hu.add (gaps _ (lt_of_le_of_lt (Nat.sub_le ..) j.isLt))
  · rw [quotient_gap (a := a) (d := d) hm (Fin.le_def.mp hj.le),
      if_pos ((h₁.anchor j).2 hj),
      quotient_gap (a := a') (d := d') hm (Fin.le_def.mp hj.le),
      if_pos ((h₂.anchor j).2 hj)] at hu
    exact (gaps _ (lt_of_le_of_lt (Nat.sub_le ..) c.1.isLt)).add_right_cancel
      (Nat.ModEq.add_right_cancel' 1 hu)

noncomputable def encode {k q m : ℕ} (hk : 0 < k) (hq : 0 < q) (hm : 0 < m) (a d : ℕ) :
    CoordCode k q := (exists_code hk hq hm a d).choose

/-- Equal codes at a given coordinate imply equal symbols throughout the word. -/
theorem encode_det {k q m a d a' d' : ℕ} (hk : 0 < k) (hq : 0 < q) (hm : 0 < m)
    (he : encode hk hq hm a d = encode hk hq hm a' d') (j : Fin k) :
    (a+j.val*d)/m % q = (a'+j.val*d')/m % q := by
  have h₁ : Describes a d m (encode hk hq hm a d) := (exists_code hk hq hm a d).choose_spec
  rw [he] at h₁
  exact determines hm h₁ (exists_code hk hq hm a' d').choose_spec j

end VDW.WordProof
