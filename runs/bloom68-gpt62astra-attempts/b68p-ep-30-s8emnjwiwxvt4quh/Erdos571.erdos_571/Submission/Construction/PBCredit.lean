import Submission.Construction.PBIndex

/-! The lifting certificate. A contracted link sends `u` of its `h=n+1`
credits left. On its segment `s` send `u+s*p` left out of `a=h+(k-1)*p`.
Consecutive segments then pay `a+p` at every new interior, while the two
ends still receive `u` and `h-u`. A private edge pays all `a` to its hub. -/
namespace PP.PB
open Finset SimpleGraph
noncomputable section
open Classical

variable {n d k : ℕ}

def quota : LinkId n d → ℕ
  | .inl i => BC.Quota.rem n d (i.val+1)
  | .inr _ => n+1

theorem quota_le (z : LinkId n d) : quota z ≤ n+1 := by
  cases z; exacts [BC.Quota.rem_le ..,le_rfl]

def leftAt (z : LinkId n d) (s : ℕ) := quota z + s*(n+1+d)

theorem left_le (z : LinkId n d) {s : ℕ} (hs : s<k) : leftAt z s ≤ cap k n d :=
  Nat.add_le_add (quota_le z) (Nat.mul_le_mul_right _ (by omega))

@[simp] theorem left_zero (z : LinkId n d) : leftAt z 0=quota z := by simp [leftAt]

theorem last_share (z : LinkId n d) : cap k n d - leftAt z (k-1) = n+1-quota z :=
  Nat.add_sub_add_right ..

@[simp] theorem left_succ (z : LinkId n d) (s : ℕ) : leftAt z (s+1)=leftAt z s+(n+1+d) := by
  simp only [leftAt,Nat.succ_mul,add_assoc]

def firstShare : EdgeId k n d → ℕ
  | .inl _ => cap k n d
  | .inr (z,s) => leftAt z s

theorem firstShare_le (j : EdgeId k n d) : firstShare j≤cap k n d := by
  rcases j with i|⟨z,s⟩; exacts [le_rfl,left_le z s.isLt]

def gift (x y : Pos) (c : ℕ) := if x=y then c else 0

/-- Splitting an edge's supply; this is defined on positions even though
only the nonroot positions can count towards demand. -/
def payment (j : EdgeId k n d) (x : Pos) :=
  gift x (arc j).1 (firstShare j) + gift x (arc j).2 (cap k n d - firstShare j)

@[simp] theorem private_pay (i : Fin (n+1)) (x : Pos) :
    payment (k:=k) (d:=d) (.inl i) x=gift x (.hub i) (cap k n d) := by
  change gift x (.hub i) (cap k n d) + gift x (.direct i) (cap k n d-cap k n d) = _
  rw [Nat.sub_self]; simp only [gift,ite_self,add_zero]

theorem link_pay (z : LinkId n d) (s : Fin k) (x : Pos) : payment (.inr (z,s)) x =
    gift x ((linkOf z).atPos k s) (leftAt z s) +
    gift x ((linkOf z).atPos k (s.val+1)) (cap k n d-leftAt z s) := rfl

/-- Actual weight array to be fed to `BC.balanced_of_credits`. -/
def weight (j : EdgeId k n d) (i : Fin (schedule k n d).interiors.card) :=
  payment j (pos (schedule k n d) (.inr i))

theorem weight_support (j : EdgeId k n d) (i : Fin (schedule k n d).interiors.card)
    (hw : weight j i ≠ 0) : Sum.inr i ∈ symEdge (schedule k n d) (edgeIndex j) := by
  let T := schedule k n d
  have atEnd : pos T (.inr i)=(arc j).1 ∨ pos T (.inr i)=(arc j).2 := by
    by_contra! h; apply hw; change payment j (pos T (.inr i))=0
    simp only [payment,gift,if_neg h.1,if_neg h.2,add_zero]
  apply Sym2.mem_iff.mpr
  rcases atEnd with h|h
  · exact Or.inl (pos_injective T (h.trans (pos_label ..).symm))
  · exact Or.inr (pos_injective T (h.trans (pos_label ..).symm))

/-- No endpoint can be counted twice under an injective naming. -/
theorem gift_sum_le {I : Type} [Fintype I] (f : I→Pos) (hi : Function.Injective f) (y : Pos) (c : ℕ) :
    ∑ i, gift (f i) y c ≤ c := by
  by_cases h : ∃ i, f i=y
  · obtain ⟨v,rfl⟩ := h; simp [gift,hi.eq_iff]
  · push Not at h; simp [gift,h]

theorem weight_capacity (j : EdgeId k n d) : ∑ i, weight j i ≤ cap k n d := by
  let f := fun i => pos (schedule k n d) (Sum.inr i)
  have inj : Function.Injective f := (pos_injective _).comp Sum.inr_injective
  simp only [weight,payment,sum_add_distrib]
  exact (Nat.add_le_add (gift_sum_le f inj _ _) (gift_sum_le f inj _ _)).trans_eq
    (Nat.add_sub_of_le (firstShare_le j))

end
end PP.PB
