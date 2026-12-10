import Mathlib

/-! A finite dictionary for one entire row of carries. Constructive Farey-chamber
    encoding, including all boundary inputs, with denominator at most `2k`. -/
namespace CarryLibrary138
open Finset

/-- The whole real floor word agrees with an ordinary rational-grid carry word whose
    denominator is `≤ 2k`, independent of the original (possibly exponential) row modulus. -/
theorem small_code {k : ℕ} (hk : 0 < k) (x y : ℝ)
    (hx : 0 ≤ x ∧ x < 1) (hy : 0 ≤ y ∧ y < 1) :
    ∃ n a d : ℤ, 0<n ∧ n≤2*(k:ℤ) ∧ 0≤a ∧ a<n ∧ 0≤d ∧ d<n ∧
      ∀ j : Fin k, ⌊x+(j.val:ℝ)*y⌋ = ⌊((a:ℝ)+j.val*d)/n⌋ := by
  classical
  let o : Fin k := ⟨0,hk⟩
  let v (j : Fin k) : ℤ := ⌊x+(j.val:ℝ)*y⌋
  have vo : v o = 0 := by simpa [v,o] using (Int.floor_eq_iff.mpr (by simpa using hx) : ⌊x⌋ = (0:ℤ))
  have bounds (j : Fin k) := (Int.floor_eq_iff.mp (rfl : ⌊x+(j.val:ℝ)*y⌋=v j))
  let den (e : Fin k × Fin k) : ℤ := if e.1.val<e.2.val then (e.2.val:ℤ)-e.1.val else 1
  let lo (e : Fin k × Fin k) : ℤ := if e.1.val<e.2.val then v e.2-v e.1-1 else 0
  let hi (e : Fin k × Fin k) : ℤ := if e.1.val<e.2.val then v e.2-v e.1+1 else 1
  have hden (e) : 0<den e ∧ den e≤k := by
    dsimp [den];split <;> have h := e.2.isLt <;> omega
  have lo_y (e) : (lo e : ℝ)/den e ≤ y := by
    apply (div_le_iff₀ (by exact_mod_cast (hden e).1)).mpr
    dsimp only [lo,den];split
    · push_cast; nlinarith [(bounds e.1).2,(bounds e.2).1]
    · simpa using hy.1
  have y_hi (e) : y < (hi e : ℝ)/den e := by
    apply (lt_div_iff₀ (by exact_mod_cast (hden e).1)).mpr
    dsimp only [hi,den];split
    · push_cast; nlinarith [(bounds e.1).1,(bounds e.2).2]
    · simpa using hy.2
  have ne : (univ : Finset (Fin k × Fin k)).Nonempty := ⟨(o,o),mem_univ _⟩
  obtain ⟨l,_,hl⟩ := exists_max_image univ (fun e => (lo e : ℝ)/den e) ne
  obtain ⟨h,_,hh⟩ := exists_min_image univ (fun e => (hi e : ℝ)/den e) ne
  let n := den l + den h
  let d := lo l + hi h
  have hn : 0 < n := by dsimp [n];linarith [(hden l).1,(hden h).1]
  have hnk : n ≤ 2*(k:ℤ) := by dsimp [n];linarith [(hden l).2,(hden h).2]
  let Y : ℝ := (d:ℝ)/n
  have hlt := (lo_y l).trans_lt (y_hi h)
  have cross := (div_lt_div_iff₀ (by exact_mod_cast (hden l).1) (by exact_mod_cast (hden h).1)).mp hlt
  have hL (e) : (lo e:ℝ)/den e < Y := by
    refine (hl e (mem_univ _)).trans_lt ?_
    apply (div_lt_div_iff₀ (by exact_mod_cast (hden l).1) (by exact_mod_cast hn)).mpr
    dsimp [n,d];push_cast;nlinarith
  have hU (e) : Y < (hi e:ℝ)/den e := by
    refine lt_of_lt_of_le ?_ (hh e (mem_univ _))
    apply (div_lt_div_iff₀ (by exact_mod_cast hn) (by exact_mod_cast (hden h).1)).mpr
    dsimp [n,d];push_cast;nlinarith
  have hYlo : 0 < Y := by simpa [lo,den] using hL (o,o)
  have hYhi : Y < 1 := by simpa [hi,den] using hU (o,o)
  have hnp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hdpos : 0 < d := by exact_mod_cast (div_pos_iff_of_pos_right hnp).mp hYlo
  have hdlt : d < n := by exact_mod_cast (show (d:ℝ)<n by simpa using (div_lt_iff₀ hnp).mp hYhi)
  let bot (i : Fin k) : ℤ := v i*n-i.val*d
  have allpair (i j : Fin k) : bot i < bot j+n := by
    rcases lt_trichotomy i.val j.val with hij|he|hji
    · have hi1 := (div_lt_div_iff₀ hnp (by exact_mod_cast (hden (i,j)).1)).mp (hU (i,j))
      simp only [den,hi,hij,if_pos,Int.cast_sub,Int.cast_natCast,Int.cast_add,Int.cast_one] at hi1
      have hh' : d*((j.val:ℤ)-i.val)<(v j-v i+1)*n := by exact_mod_cast hi1
      dsimp [bot];nlinarith
    · obtain rfl := Fin.ext he; omega
    · have hi1 := (div_lt_div_iff₀ (by exact_mod_cast (hden (j,i)).1) hnp).mp (hL (j,i))
      simp only [den,lo,hji,if_pos,Int.cast_sub,Int.cast_natCast,Int.cast_one] at hi1
      have hh' : (v i-v j-1)*n < d*((i.val:ℤ)-j.val) := by exact_mod_cast hi1
      dsimp [bot];nlinarith
  obtain ⟨a,_,ha⟩ := exists_max_image univ bot (show (univ : Finset (Fin k)).Nonempty from ⟨o,mem_univ _⟩)
  have ho : bot o = 0 := by simp [bot,vo,o]
  refine ⟨n,bot a,d,hn,hnk,ho ▸ ha o (mem_univ _),?_,hdpos.le,hdlt,?_⟩
  · simpa [ho] using allpair a o
  · intro j
    symm;apply Int.floor_eq_iff.mpr
    have hbot := ha j (mem_univ _);have htop := allpair a j
    change _ ≤ bot a at hbot;dsimp only [bot] at hbot htop
    constructor
    · apply (le_div_iff₀ hnp).mpr
      exact_mod_cast (show v j*n ≤ bot a+j.val*d by dsimp [bot];omega)
    · apply (div_lt_iff₀ hnp).mpr
      exact_mod_cast (show bot a+j.val*d < (v j+1)*n by dsimp [bot];nlinarith)

end CarryLibrary138
#print axioms CarryLibrary138.small_code
