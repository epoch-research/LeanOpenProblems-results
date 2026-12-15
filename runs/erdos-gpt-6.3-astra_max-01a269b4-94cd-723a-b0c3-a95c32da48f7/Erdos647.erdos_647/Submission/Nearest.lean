import Submission.Path
import Submission.Interval

/-! # The unique maximal crossing path for Erdős 647

The predecessor nearest to a cut is unique. In the other direction, if
we want a path of nearest edges to continue forever, there is again only
one choice: take the *largest* possible successor. This gives a deterministic
iteration, and every vertex of every infinite crossing path must occur on it.
-/

namespace Erdos647
open Finset

/-- `m` is the last predecessor of `n` whose interval reaches `n`. -/
def Close (m n : ℕ) : Prop :=
  Crosses m n ∧ ∀ j, m < j → j < n → ¬ Crosses j n

/-- Every cut to the right can be crossed without using vertices below `m`. -/
def Active (m : ℕ) : Prop := ∀ n > m, ∃ j, m ≤ j ∧ Crosses j n

variable {m n j k : ℕ}

theorem fits_24 : Fits 24 := by
  intro k hk hu
  interval_cases k <;> decide +kernel

theorem active_24_iff : Active 24 ↔ ∀ n > 24, ¬ Fits n := by
  constructor
  · intro h n hn
    obtain ⟨j,_,hj⟩ := h n hn
    exact not_fits_iff_crossing.mpr ⟨j,hj⟩
  · intro h n hn
    obtain ⟨j,hp,hj,ht⟩ := not_fits_iff_crossing.mp (h n hn)
    refine ⟨j,?_,hp,hj,ht⟩
    by_contra! hs
    exact not_fits_iff_crossing.mpr ⟨j,hp,hs,by omega⟩ fits_24

theorem Crosses.close (h : Crosses j n) : ∃ a ≥ j, Close a n := by
  classical
  let S := (range n).filter fun a ↦ Crosses a n
  have hj : j ∈ S := mem_filter.mpr ⟨mem_range.mpr h.2.1,h⟩
  obtain ⟨a,ha,hmax⟩ := exists_max_image S id ⟨j,hj⟩
  exact ⟨a,hmax j hj,(mem_filter.mp ha).2,fun b hb hbn h' ↦
    hb.not_ge (hmax b (mem_filter.mpr ⟨mem_range.mpr hbn,h'⟩))⟩

theorem Close.skip (h : Close m n) (hmj : m < j) (hjn : j < n) : ¬ Active j := by
  intro hj
  obtain ⟨a,ha,he⟩ := hj n hjn
  exact h.2 a (hmj.trans_le ha) he.2.1 he

theorem Close.short (h : Close m n) (hg : 2*k < n-m) : Interval.Short k n := by
  intro i hi hik
  by_contra! ht
  exact h.2 (n-i) (by omega) (by omega) ⟨by omega,by omega,by omega⟩

namespace Nearest

/-- Potential successors of `m` in the nearest-predecessor forest. -/
def children (m : ℕ) : Finset ℕ :=
  (Ioo m (m + m.divisors.card)).filter fun n ↦
    0 < m ∧ n+2 < m+m.divisors.card ∧ ∀ j ∈ Ioo m n, j+j.divisors.card ≤ n+2

theorem child_iff : n ∈ children m ↔ Close m n := by
  rw [children,mem_filter,mem_Ioo]
  constructor
  · rintro ⟨⟨hmn,_⟩,hp,ht,hj⟩
    exact ⟨⟨hp,hmn,ht⟩,fun j h₁ h₂ hc ↦
      hc.2.2.not_ge (hj j (mem_Ioo.mpr ⟨h₁,h₂⟩))⟩
  · rintro ⟨⟨hp,hmn,ht⟩,h⟩
    refine ⟨⟨hmn,by omega⟩,hp,ht,?_⟩
    intro j hj
    obtain ⟨ha,hb⟩ := mem_Ioo.mp hj
    exact le_of_not_gt fun hg ↦ h j ha hb ⟨by omega,hb,hg⟩

/-- Always choose the largest child; return zero if none exists. -/
def jump (m : ℕ) : ℕ := (children m).sup id

theorem le_jump (h : Close m n) : n ≤ jump m :=
  le_sup (f := id) (child_iff.mpr h)

theorem close_jump (h : Active m) : Close m (jump m) := by
  obtain ⟨j,hj,hc⟩ := h (m+1) (by omega)
  obtain ⟨a,ha,he⟩ := hc.close
  have he' : Close m (m+1) := (show a = m by have := he.1.2.1; omega) ▸ he
  obtain ⟨a,ha,he⟩ := exists_mem_eq_sup (s := children m) ⟨m+1,child_iff.mpr he'⟩ id
  unfold jump
  rw [he]
  exact child_iff.mp ha

theorem active_jump (h : Active m) : Active (jump m) := by
  have hc := close_jump h
  intro n hn
  obtain ⟨j,hj,hx⟩ := h n (hc.1.2.1.trans hn)
  obtain ⟨a,ha,he⟩ := hx.close
  refine ⟨a,?_,he.1⟩
  by_contra! hlt
  rcases (hj.trans ha).eq_or_lt with heq|hlt'
  · subst a; exact hn.not_ge (le_jump he)
  · exact hc.2 a hlt' hlt ⟨he.1.1,hlt,by have := he.1.2.2; omega⟩

/-- Orbit of the largest-child rule. -/
def orbit : ℕ → ℕ
  | 0 => 24
  | i+1 => jump (orbit i)

theorem active_orbit (h : Active 24) (i : ℕ) : Active (orbit i) := by
  induction i with
  | zero => exact h
  | succ i ih => exact active_jump ih

theorem close_orbit (h : Active 24) (i : ℕ) : Close (orbit i) (orbit (i+1)) :=
  close_jump (active_orbit h i)

theorem path (h : Active 24) : CrossingPath orbit :=
  ⟨le_rfl,fun i ↦ (close_orbit h i).1⟩

theorem range_iff (h : Active 24) : m ∈ Set.range orbit ↔ 24 ≤ m ∧ Active m := by
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨(path h).mono.monotone (Nat.zero_le i),active_orbit h i⟩
  · rintro ⟨hm,hm'⟩
    have hx : ∃ i, m ≤ orbit i := ⟨m,(path h).mono.id_le m⟩
    have hu := Nat.find_spec hx
    refine ⟨Nat.find hx,le_antisymm ?_ hu⟩
    by_contra! hlt
    cases hi : Nat.find hx with
    | zero => rw [hi,orbit] at hlt; omega
    | succ i =>
      rw [hi] at hlt
      exact (close_orbit h i).skip (lt_of_not_ge (Nat.find_min hx (by omega : i < _))) hlt hm'

/-- Not just uniqueness among nearest paths: all infinite crossing paths
from 24 are subsequences of this one. -/
theorem maximal {f : ℕ → ℕ} (hf : CrossingPath f) : Set.range f ⊆ Set.range orbit := by
  have h := active_24_iff.mpr fun _ hn ↦ hf.no_fit hn
  rintro _ ⟨i,rfl⟩
  have ha : Active (f i) := by
    intro n hn
    have hx : ∃ j, n ≤ f j := ⟨n,hf.mono.id_le n⟩
    have hu := Nat.find_spec hx
    have hi : i < Nat.find hx := hf.mono.lt_iff_lt.mp (hn.trans_le hu)
    cases he : Nat.find hx with
    | zero => omega
    | succ j =>
      have hj : f j < n := lt_of_not_ge (Nat.find_min hx (by omega : j < _))
      rw [he] at hu
      exact ⟨f j,hf.mono.monotone (by omega),(hf.2 j).1,hj,
        by have := (hf.2 j).2.2; omega⟩
  apply (range_iff h).mpr
  refine ⟨?_,ha⟩
  by_contra! hlt
  obtain ⟨j,_,hj⟩ := ha 24 hlt
  exact not_fits_iff_crossing.mpr ⟨j,hj⟩ fits_24

open ArithmeticFunction.sigma

theorem characterization :
    (¬∃ n > 24, ⨆ m : Fin n, m + σ 0 m ≤ n + 2) ↔ CrossingPath orbit := by
  constructor
  · intro h
    exact path (active_24_iff.mpr fun n hn hf ↦ h ⟨n,hn,(fits_iff (by omega)).mp hf⟩)
  · exact fun h ↦ CrossingPath.characterization.mpr ⟨orbit,h⟩

end Nearest
end Erdos647
