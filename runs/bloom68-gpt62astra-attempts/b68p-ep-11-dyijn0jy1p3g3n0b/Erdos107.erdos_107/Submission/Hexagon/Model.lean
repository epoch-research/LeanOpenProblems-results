import Submission.Hexagon.Fans
import Submission.Hexagon.Literals

/-! Model of the propositional variables supplied by a putative bad set. -/
set_option autoImplicit true

open EuclideanGeometry Erdos107.Small
namespace Hexshort

abbrev I := Fin 17
abbrev Key := Fin 3 × I × I × I

def address (u : Key) : ℕ := (finProdFinEquiv (u.1,finProdFinEquiv (u.2.1,finProdFinEquiv u.2.2))).val

private theorem address_inj : Function.Injective address := by
  rintro ⟨d,i,j,k⟩ ⟨d',i',j',k'⟩ h
  have e := finProdFinEquiv.injective (Fin.ext h)
  have f := finProdFinEquiv.injective (congrArg Prod.snd e)
  have g := finProdFinEquiv.injective (congrArg Prod.snd f)
  have ed : d = d' := congrArg (fun u : Fin 3 × Fin (17*(17*17)) => u.1) e
  have ei : i = i' := congrArg (fun u : I × Fin (17*17) => u.1) f
  exact Prod.ext ed (Prod.ext ei g)

structure Data (P : Set ℝ²) where
  v : I → ℝ²
  mem : ∀ i, v i ∈ P
  norm : Normal v
  nz : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → turn (v i) (v j) (v k) ≠ 0
  bad : ¬ HasConvexNGon 6 P

variable {P : Set ℝ²} (g : Data P)

noncomputable def Data.μ : ℕ → Bool := by
  classical exact Function.extend address (fun (d,i,j,k) => decide (Reach g.v i d.val j k)) (fun _ => false)

@[simp] theorem Data.bit (d : Fin 3) (i j k : I) :
    g.μ (address (d,i,j,k)) = true ↔ Reach g.v i d.val j k := by
  classical
  unfold Data.μ
  rw [address_inj.extend_apply]; simp

/-- Increasing position triple. The adjacent-support unit is folded before emitting CNF. -/
def sorted (i j k : I) : L :=
  if i.val+1 = j.val then .fixed true else .var (address (0,i,j,k)) true

theorem holds_sorted {i j k : I} (hjk : j < k) : (sorted i j k).Holds g.μ ↔ Left g.v i j k := by
  unfold sorted
  split_ifs with h
  · exact iff_of_true rfl (g.norm.edge _ _ _ h hjk)
  · exact g.bit 0 i j k

/-- Oriented sign literal for an arbitrary order. -/
def orient (a b c : I) : L :=
  if a < b then
    if b < c then sorted a b c else if a < c then (sorted a c b).flip else sorted c a b
  else
    if a < c then (sorted b a c).flip else if b < c then sorted b c a else (sorted c b a).flip

theorem holds_orient {a b c : I} (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c) :
    (orient a b c).Holds g.μ ↔ Left g.v a b c := by
  have neg {x y z : I} (xy : x ≠ y) (yz : y ≠ z) (xz : x ≠ z) :
      (¬ Left g.v x y z) ↔ Left g.v x z y := by
    unfold Left; rw [turn_swap (g.v x) (g.v y) (g.v z)]
    have hn := g.nz x y z xy yz xz
    rw [neg_pos]; exact ⟨fun h => lt_of_le_of_ne (not_lt.mp h) hn, fun h => not_lt.mpr h.le⟩
  have cyc (x y z : I) : Left g.v y z x ↔ Left g.v x y z := by
    unfold Left; rw [turn_cycle]
  unfold orient
  split_ifs
  · exact holds_sorted g (i:=a) (j:=b) (k:=c) (by omega)
  · rw [L.holds_flip, holds_sorted g (i:=a) (j:=c) (k:=b) (lt_of_le_of_ne (not_lt.mp (by assumption)) bc.symm)]; exact neg ac bc.symm ab
  · rw [holds_sorted g (i:=c) (j:=a) (k:=b) (by omega)]; exact (cyc c a b).symm
  · rw [L.holds_flip,holds_sorted g (i:=b) (j:=a) (k:=c) (by omega)]; exact (neg ab.symm ac bc).trans (cyc a b c)
  · rw [holds_sorted g (i:=b) (j:=c) (k:=a) (lt_of_le_of_ne (not_lt.mp (by assumption)) ac.symm)]; exact cyc a b c
  · rw [L.holds_flip,holds_sorted g (i:=c) (j:=b) (k:=a) (lt_of_le_of_ne (not_lt.mp (by assumption)) ab.symm)]; exact (neg bc.symm ab.symm ac.symm).trans (cyc c a b).symm

/-- `d` counts chain vertices after the first two (0..3). -/
def flag (d : ℕ) (i j k : I) : L :=
  match d with
  | 0 => orient i j k
  | 1 => .var (address (1,i,j,k)) true
  | 2 => .var (address (2,i,j,k)) true
  | _ => .fixed false

theorem holds_flag {d : ℕ} {i j k : I} (hd : d ≤ 3) (ij : i < j) (ik : i < k) (jk : j ≠ k) :
    (flag d i j k).Holds g.μ ↔ Reach g.v i d j k := by
  interval_cases d
  · exact holds_orient g ij.ne jk ik.ne
  · exact g.bit 1 i j k
  · exact g.bit 2 i j k
  · exact iff_of_false (by change ¬ false = true; decide) (fun h => g.bad (overflow g.mem g.norm ij ik h))

end Hexshort
