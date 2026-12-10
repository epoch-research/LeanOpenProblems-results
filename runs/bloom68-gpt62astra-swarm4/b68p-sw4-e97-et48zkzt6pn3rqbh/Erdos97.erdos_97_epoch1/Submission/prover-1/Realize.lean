import Submission.Center
import Submission.Exact

/-! # Interpretation of the certified zero as coordinates

The auxiliary variables in rows 31–48 give the rotated positions in the nine
between-slice equations. Substituting them leaves precisely the 29 squared
unit distances in `Geom`. The root is inside the same box used for the support test.
-/

namespace E97Witness

open QuadBox.E97Exact

set_option maxHeartbeats 4000000 in
private theorem geometry (x : Vec) (hF : ∀ i, (F i).eval x = 0) : Geom x := by
  have aux0 : turn (-x 29) (-x 30) (base x 10) = (x 31, x 40) := by
    apply Prod.ext
    · change -(x 29) * x 10 - (-(x 30)) * 0 = x 31
      have h := hF 31
      change (poly31).eval x = 0 at h
      norm_num [poly31, QuadBox.Row.eval, QuadBox.Term.eval] at h
      linear_combination -h
    · change -(x 30) * x 10 + (-(x 29)) * 0 = x 40
      have h := hF 40
      change (poly40).eval x = 0 at h
      norm_num [poly40, QuadBox.Row.eval, QuadBox.Term.eval] at h
      linear_combination -h
  have aux1 : turn (-x 29) (-x 30) (base x 11) = (x 32, x 41) := by
    apply Prod.ext
    · dsimp [turn, base]
      have h := hF 32
      change (poly32).eval x = 0 at h
      norm_num [poly32, QuadBox.Row.eval, QuadBox.Term.eval] at h
      linear_combination -h
    · dsimp [turn, base]
      have h := hF 41
      change (poly41).eval x = 0 at h
      norm_num [poly41, QuadBox.Row.eval, QuadBox.Term.eval] at h
      linear_combination -h
  have aux2 : turn (-x 29) (-x 30) (base x 12) = (x 33, x 42) := by
    apply Prod.ext
    · dsimp [turn, base]
      have h := hF 33
      change (poly33).eval x = 0 at h
      norm_num [poly33, QuadBox.Row.eval, QuadBox.Term.eval] at h
      linear_combination -h
    · dsimp [turn, base]
      have h := hF 42
      change (poly42).eval x = 0 at h
      norm_num [poly42, QuadBox.Row.eval, QuadBox.Term.eval] at h
      linear_combination -h
  have aux3 : turn (-x 29) (-x 30) (base x 13) = (x 34, x 43) := by
    apply Prod.ext
    · dsimp [turn, base]
      have h := hF 34
      change (poly34).eval x = 0 at h
      norm_num [poly34, QuadBox.Row.eval, QuadBox.Term.eval] at h
      linear_combination -h
    · dsimp [turn, base]
      have h := hF 43
      change (poly43).eval x = 0 at h
      norm_num [poly43, QuadBox.Row.eval, QuadBox.Term.eval] at h
      linear_combination -h
  have aux4 : turn (-x 29) (-x 30) (base x 14) = (x 35, x 44) := by
    apply Prod.ext
    · dsimp [turn, base]
      have h := hF 35
      change (poly35).eval x = 0 at h
      norm_num [poly35, QuadBox.Row.eval, QuadBox.Term.eval] at h
      linear_combination -h
    · dsimp [turn, base]
      have h := hF 44
      change (poly44).eval x = 0 at h
      norm_num [poly44, QuadBox.Row.eval, QuadBox.Term.eval] at h
      linear_combination -h
  have aux5 : turn (-x 29) (-x 30) (base x 15) = (x 36, x 45) := by
    apply Prod.ext
    · dsimp [turn, base]
      have h := hF 36
      change (poly36).eval x = 0 at h
      norm_num [poly36, QuadBox.Row.eval, QuadBox.Term.eval] at h
      linear_combination -h
    · dsimp [turn, base]
      have h := hF 45
      change (poly45).eval x = 0 at h
      norm_num [poly45, QuadBox.Row.eval, QuadBox.Term.eval] at h
      linear_combination -h
  have aux6 : turn (-x 29) (-x 30) (base x 16) = (x 37, x 46) := by
    apply Prod.ext
    · dsimp [turn, base]
      have h := hF 37
      change (poly37).eval x = 0 at h
      norm_num [poly37, QuadBox.Row.eval, QuadBox.Term.eval] at h
      linear_combination -h
    · dsimp [turn, base]
      have h := hF 46
      change (poly46).eval x = 0 at h
      norm_num [poly46, QuadBox.Row.eval, QuadBox.Term.eval] at h
      linear_combination -h
  have aux7 : turn (-x 29) (-x 30) (base x 17) = (x 38, x 47) := by
    apply Prod.ext
    · dsimp [turn, base]
      have h := hF 38
      change (poly38).eval x = 0 at h
      norm_num [poly38, QuadBox.Row.eval, QuadBox.Term.eval] at h
      linear_combination -h
    · dsimp [turn, base]
      have h := hF 47
      change (poly47).eval x = 0 at h
      norm_num [poly47, QuadBox.Row.eval, QuadBox.Term.eval] at h
      linear_combination -h
  have aux8 : turn (-x 29) (-x 30) (base x 18) = (x 39, x 48) := by
    apply Prod.ext
    · dsimp [turn, base]
      have h := hF 39
      change (poly39).eval x = 0 at h
      norm_num [poly39, QuadBox.Row.eval, QuadBox.Term.eval] at h
      linear_combination -h
    · dsimp [turn, base]
      have h := hF 48
      change (poly48).eval x = 0 at h
      norm_num [poly48, QuadBox.Row.eval, QuadBox.Term.eval] at h
      linear_combination -h
  constructor
  · have h := hF 29
    change (poly29).eval x = 0 at h
    norm_num [poly29, QuadBox.Row.eval, QuadBox.Term.eval] at h
    linear_combination h
  · have h := hF 30
    change (poly30).eval x = 0 at h
    norm_num [poly30, QuadBox.Row.eval, QuadBox.Term.eval] at h
    linear_combination h
  · change (x 4 - x 10) ^ 2 + (x 9 - 0) ^ 2 = 1
    have h := hF 0
    change (poly0).eval x = 0 at h
    norm_num [poly0, QuadBox.Row.eval, QuadBox.Term.eval] at h
    linear_combination h
  · change (x 0 - x 11) ^ 2 + (-x 5 - x 20) ^ 2 = 1
    have h := hF 1
    change (poly1).eval x = 0 at h
    norm_num [poly1, QuadBox.Row.eval, QuadBox.Term.eval] at h
    linear_combination h
  · change (x 1 - x 11) ^ 2 + (x 6 - x 20) ^ 2 = 1
    have h := hF 2
    change (poly2).eval x = 0 at h
    norm_num [poly2, QuadBox.Row.eval, QuadBox.Term.eval] at h
    linear_combination h
  · change (x 1 - x 12) ^ 2 + (-x 6 - x 21) ^ 2 = 1
    have h := hF 3
    change (poly3).eval x = 0 at h
    norm_num [poly3, QuadBox.Row.eval, QuadBox.Term.eval] at h
    linear_combination h
  · change (x 3 - x 12) ^ 2 + (x 8 - x 21) ^ 2 = 1
    have h := hF 4
    change (poly4).eval x = 0 at h
    norm_num [poly4, QuadBox.Row.eval, QuadBox.Term.eval] at h
    linear_combination h
  · change (x 0 - x 13) ^ 2 + (-x 5 - x 22) ^ 2 = 1
    have h := hF 5
    change (poly5).eval x = 0 at h
    norm_num [poly5, QuadBox.Row.eval, QuadBox.Term.eval] at h
    linear_combination h
  · change (x 3 - x 13) ^ 2 + (x 8 - x 22) ^ 2 = 1
    have h := hF 6
    change (poly6).eval x = 0 at h
    norm_num [poly6, QuadBox.Row.eval, QuadBox.Term.eval] at h
    linear_combination h
  · change (x 2 - x 14) ^ 2 + (-x 7 - x 23) ^ 2 = 1
    have h := hF 7
    change (poly7).eval x = 0 at h
    norm_num [poly7, QuadBox.Row.eval, QuadBox.Term.eval] at h
    linear_combination h
  · change (x 4 - x 14) ^ 2 + (x 9 - x 23) ^ 2 = 1
    have h := hF 8
    change (poly8).eval x = 0 at h
    norm_num [poly8, QuadBox.Row.eval, QuadBox.Term.eval] at h
    linear_combination h
  · change (x 0 - x 15) ^ 2 + (x 5 - x 24) ^ 2 = 1
    have h := hF 9
    change (poly9).eval x = 0 at h
    norm_num [poly9, QuadBox.Row.eval, QuadBox.Term.eval] at h
    linear_combination h
  · change (x 2 - x 15) ^ 2 + (x 7 - x 24) ^ 2 = 1
    have h := hF 10
    change (poly10).eval x = 0 at h
    norm_num [poly10, QuadBox.Row.eval, QuadBox.Term.eval] at h
    linear_combination h
  · change (x 1 - x 16) ^ 2 + (x 6 - x 25) ^ 2 = 1
    have h := hF 11
    change (poly11).eval x = 0 at h
    norm_num [poly11, QuadBox.Row.eval, QuadBox.Term.eval] at h
    linear_combination h
  · change (x 2 - x 16) ^ 2 + (x 7 - x 25) ^ 2 = 1
    have h := hF 12
    change (poly12).eval x = 0 at h
    norm_num [poly12, QuadBox.Row.eval, QuadBox.Term.eval] at h
    linear_combination h
  · change (x 1 - x 17) ^ 2 + (x 6 - x 26) ^ 2 = 1
    have h := hF 13
    change (poly13).eval x = 0 at h
    norm_num [poly13, QuadBox.Row.eval, QuadBox.Term.eval] at h
    linear_combination h
  · change (x 3 - x 17) ^ 2 + (x 8 - x 26) ^ 2 = 1
    have h := hF 14
    change (poly14).eval x = 0 at h
    norm_num [poly14, QuadBox.Row.eval, QuadBox.Term.eval] at h
    linear_combination h
  · change (x 0 - x 18) ^ 2 + (x 5 - x 27) ^ 2 = 1
    have h := hF 15
    change (poly15).eval x = 0 at h
    norm_num [poly15, QuadBox.Row.eval, QuadBox.Term.eval] at h
    linear_combination h
  · change (x 4 - x 18) ^ 2 + (x 9 - x 27) ^ 2 = 1
    have h := hF 16
    change (poly16).eval x = 0 at h
    norm_num [poly16, QuadBox.Row.eval, QuadBox.Term.eval] at h
    linear_combination h
  · change (x 2 - x 19) ^ 2 + (x 7 - x 28) ^ 2 = 1
    have h := hF 17
    change (poly17).eval x = 0 at h
    norm_num [poly17, QuadBox.Row.eval, QuadBox.Term.eval] at h
    linear_combination h
  · change (x 3 - x 19) ^ 2 + (x 8 - x 28) ^ 2 = 1
    have h := hF 18
    change (poly18).eval x = 0 at h
    norm_num [poly18, QuadBox.Row.eval, QuadBox.Term.eval] at h
    linear_combination h
  · change (x 4 - x 19) ^ 2 + (x 9 - x 28) ^ 2 = 1
    have h := hF 19
    change (poly19).eval x = 0 at h
    norm_num [poly19, QuadBox.Row.eval, QuadBox.Term.eval] at h
    linear_combination h
  · rw [aux0]
    dsimp [d2, base]
    have h := hF 20
    change (poly20).eval x = 0 at h
    norm_num [poly20, QuadBox.Row.eval, QuadBox.Term.eval] at h
    linear_combination h
  · rw [aux1]
    dsimp [d2, base]
    have h := hF 21
    change (poly21).eval x = 0 at h
    norm_num [poly21, QuadBox.Row.eval, QuadBox.Term.eval] at h
    linear_combination h
  · rw [aux2]
    dsimp [d2, base]
    have h := hF 22
    change (poly22).eval x = 0 at h
    norm_num [poly22, QuadBox.Row.eval, QuadBox.Term.eval] at h
    linear_combination h
  · rw [aux3]
    dsimp [d2, base]
    have h := hF 23
    change (poly23).eval x = 0 at h
    norm_num [poly23, QuadBox.Row.eval, QuadBox.Term.eval] at h
    linear_combination h
  · rw [aux4]
    dsimp [d2, base]
    have h := hF 24
    change (poly24).eval x = 0 at h
    norm_num [poly24, QuadBox.Row.eval, QuadBox.Term.eval] at h
    linear_combination h
  · rw [aux5]
    dsimp [d2, base]
    have h := hF 25
    change (poly25).eval x = 0 at h
    norm_num [poly25, QuadBox.Row.eval, QuadBox.Term.eval] at h
    linear_combination h
  · rw [aux6]
    dsimp [d2, base]
    have h := hF 26
    change (poly26).eval x = 0 at h
    norm_num [poly26, QuadBox.Row.eval, QuadBox.Term.eval] at h
    linear_combination h
  · rw [aux7]
    dsimp [d2, base]
    have h := hF 27
    change (poly27).eval x = 0 at h
    norm_num [poly27, QuadBox.Row.eval, QuadBox.Term.eval] at h
    linear_combination h
  · rw [aux8]
    dsimp [d2, base]
    have h := hF 28
    change (poly28).eval x = 0 at h
    norm_num [poly28, QuadBox.Row.eval, QuadBox.Term.eval] at h
    linear_combination h

private theorem zmid : QuadBox.E97Exact.z = mid := by
  funext i
  exact (by decide +kernel : ∀ j, QuadBox.E97Exact.z j = mid j) i

private theorem rad_eq (i : Fin 49) : r i = rad :=
  (by decide +kernel : ∀ j, r j = rad) i

/-- A configuration in the certified coordinate box satisfying all seed distances. -/
theorem exists_configuration : ∃ x : Vec, Enclosed x ∧ Geom x := by
  obtain ⟨x, hx, hF⟩ := QuadBox.E97Exact.root
  refine ⟨x, ?_, geometry x hF⟩
  intro i
  simpa only [zmid, rad_eq] using hx i

end E97Witness
