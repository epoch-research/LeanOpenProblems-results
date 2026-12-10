import Submission.Hexagon.Model
import Submission.Hexagon.Product

/-! Soundness of all permitted core keys. Unknown or invalid keys yield tautologies,
not conflicts. The replay need not trust the program that selected the keys. -/
set_option autoImplicit true

open EuclideanGeometry Erdos107.Small Std.Sat
namespace Hexshort

abbrev Good (v : ℕ → Bool) (ls : List L) := ∃ l ∈ ls, l.Holds v
private def yes : List L := [.fixed true]
private theorem yes_good (v) : Good v yes := ⟨.fixed true,by simp [yes],rfl⟩

private def imp₂ (a b c : L) := [a.flip,b.flip,c]
private def imp₃ (a b c d : L) := [a.flip,b.flip,c.flip,d]

private theorem good₂ (v) (a b c : L) (h : a.Holds v → b.Holds v → c.Holds v) : Good v (imp₂ a b c) := by
  classical
  simp [Good,imp₂]; tauto
private theorem good₃ (v) (a b c d : L) (h : a.Holds v → b.Holds v → c.Holds v → d.Holds v) :
    Good v (imp₃ a b c d) := by
  classical
  simp [Good,imp₃]; tauto

private def oriented (neg : Bool) (l : L) := if neg then l.flip else l

def angular (a b c d : I) (neg : Bool) : List L :=
  if a < b ∧ b < c ∧ c < d then
    imp₂ (oriented neg (orient a b c)) (oriented neg (orient a c d)) (oriented neg (orient a b d))
  else yes

def maskRow (o a b c d : I) (m : ℕ) : List L :=
  if o ≠ a ∧ o ≠ b ∧ o ≠ c ∧ o ≠ d ∧ a < b ∧ b < c ∧ c < d ∧ forbidden m.testBit then
    [L.mismatch (m.testBit 0) (orient o a b), L.mismatch (m.testBit 1) (orient o c d),
     L.mismatch (m.testBit 2) (orient o a c), L.mismatch (m.testBit 3) (orient o b d),
     L.mismatch (m.testBit 4) (orient o a d), L.mismatch (m.testBit 5) (orient o b c)]
  else yes

def extendRow (s : ℕ) (i p j k : I) : List L :=
  if s ≤ 2 ∧ i < p ∧ i < j ∧ i < k ∧ p ≠ j ∧ p ≠ k ∧ j ≠ k then
    imp₃ (flag s i p j) (orient i j k) (orient p j k) (flag (s+1) i j k)
  else yes

variable {P : Set ℝ²} (g : Data P)

private theorem angular_sound (a b c d : I) (s : Bool) : Good g.μ (angular a b c d s) := by
  unfold angular
  split_ifs with h
  · obtain ⟨ab,bc,cd⟩ := h
    have ac := ab.trans bc
    have bd := bc.trans cd
    have ad := ab.trans bd
    have A := holds_orient g ab.ne bc.ne ac.ne
    have B := holds_orient g ac.ne cd.ne ad.ne
    have C := holds_orient g ab.ne bd.ne ad.ne
    apply good₂
    cases s <;> simp only [oriented, Bool.false_eq_true, if_false, if_true,L.holds_flip,A,B,C]
    · exact g.norm.tr a b c d ab ac ad
    · intro h₁ h₂ h₃
      have neg := lt_of_le_of_ne (not_lt.mp h₂) (g.nz a c d ac.ne cd.ne ad.ne)
      have h₄ : Left g.v a d c := by unfold Left; rw [turn_swap]; exact neg_pos.mpr neg
      exact h₁ (g.norm.tr a b d c ab ad ac h₃ h₄)
  · exact yes_good _

private theorem block₆ (v : ℕ → Bool) (u : ℕ → Bool) (a b c d e f : L)
    (contra : ¬ ((a.Holds v ↔ u 0 = true) ∧ (b.Holds v ↔ u 1 = true) ∧
      (c.Holds v ↔ u 2 = true) ∧ (d.Holds v ↔ u 3 = true) ∧
      (e.Holds v ↔ u 4 = true) ∧ (f.Holds v ↔ u 5 = true))) : Good v
        [L.mismatch (u 0) a,L.mismatch (u 1) b,L.mismatch (u 2) c,
         L.mismatch (u 3) d,L.mismatch (u 4) e,L.mismatch (u 5) f] := by
  by_contra h
  apply contra
  let ls := [L.mismatch (u 0) a,L.mismatch (u 1) b,L.mismatch (u 2) c,
             L.mismatch (u 3) d,L.mismatch (u 4) e,L.mismatch (u 5) f]
  have ok {k l} (mem : L.mismatch (u k) l ∈ ls) : l.Holds v ↔ u k = true := by
    by_contra fail
    exact h ⟨_,mem,(L.holds_mismatch ..).mpr fail⟩
  exact ⟨ok (by simp [ls]),ok (by simp [ls]),ok (by simp [ls]),ok (by simp [ls]),
    ok (by simp [ls]),ok (by simp [ls])⟩

private theorem mask_sound (o a b c d : I) (m : ℕ) : Good g.μ (maskRow o a b c d m) := by
  unfold maskRow
  split_ifs with h
  · obtain ⟨oa,ob,oc,od,ab,bc,cd,f⟩ := h
    apply block₆
    rintro ⟨pa,pb,pc,pd,pe,pf⟩
    have ac := (ab.trans bc).ne
    have bd := (bc.trans cd).ne
    have ad := (ab.trans (bc.trans cd)).ne
    exact exclude_mask (g.nz o a b oa ab.ne ob) (g.nz o c d oc cd.ne od)
      (g.nz o a c oa ac oc) (g.nz o b d ob bd od) (g.nz o a d oa ad od) (g.nz o b c ob bc.ne oc)
      (pluecker ..) m.testBit f ((holds_orient g oa ab.ne ob).symm.trans pa)
      ((holds_orient g oc cd.ne od).symm.trans pb) ((holds_orient g oa ac oc).symm.trans pc)
      ((holds_orient g ob bd od).symm.trans pd) ((holds_orient g oa ad od).symm.trans pe)
      ((holds_orient g ob bc.ne oc).symm.trans pf)
  · exact yes_good _

private theorem extend_sound (s : ℕ) (i p j k : I) : Good g.μ (extendRow s i p j k) := by
  unfold extendRow
  split_ifs with h
  · obtain ⟨hs,ip,ij,ik,pj,pk,jk⟩ := h
    apply good₃
    rw [holds_flag g (show s ≤ 3 by omega) ip ij pj, holds_orient g ij.ne jk ik.ne,
      holds_orient g pj jk pk, holds_flag g (show s+1 ≤ 3 by omega) ij ik jk]
    exact fun a b c => ⟨p,ip,a,b,c⟩
  · exact yes_good _

/-- No trust in parsing: every integer list decodes to a valid initial clause. -/
private def idx (z : ℤ) : I := Fin.ofNat 17 z.natAbs

def row : List ℤ → List L
  | [0,a,b,c,d,e] => angular (idx a) (idx b) (idx c) (idx d) (decide (e < 0))
  | [1,o,a,b,c,d,m] => maskRow (idx o) (idx a) (idx b) (idx c) (idx d) m.natAbs
  | [2,t,i,p,j,k] => extendRow (t.natAbs-3) (idx i) (idx p) (idx j) (idx k)
  | _ => yes

theorem row_good (key : List ℤ) : Good g.μ (row key) := by
  unfold row; split <;> first | exact angular_sound g .. | exact mask_sound g .. | exact extend_sound g .. | exact yes_good _

def formula (keys : List (List ℤ)) : CNF ℕ := ⟨(keys.map (fun key => L.clause (row key))).toArray⟩

theorem formula_good (keys : List (List ℤ)) : (formula keys).Sat g.μ := by
  apply Array.all_eq_true_iff_forall_mem.mpr
  intro c hc
  obtain ⟨key,_,rfl⟩ := List.mem_map.mp (List.mem_toArray.mp hc)
  exact (L.eval_clause ..).mpr (row_good g key)

/-- The whole Euclidean/SAT bridge; no assumption about abstract order-type realizability. -/
theorem good_of_unsat (keys : List (List ℤ)) (unsat : (formula keys).Unsat)
    (P : Finset ℝ²) (hc : P.card = 17) (hg : NonTrilinear (P : Set ℝ²)) : HasConvexNGon 6 P := by
  by_contra bad
  obtain ⟨v,hm,norm,nz⟩ := normal_enumerate (N:=16) hc hg
  let g : Data (P : Set ℝ²) := ⟨v,hm,norm,nz,bad⟩
  have yes := formula_good g keys
  have no := unsat g.μ
  rw [CNF.sat_def,no] at yes; contradiction

end Hexshort
