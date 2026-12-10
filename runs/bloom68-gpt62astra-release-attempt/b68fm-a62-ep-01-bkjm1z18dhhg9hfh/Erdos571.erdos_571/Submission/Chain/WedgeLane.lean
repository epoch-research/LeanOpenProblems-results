import Submission.Chain.WedgeModel

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! A lane is one original named arm or rail. At a B endpoint the incident
actual edge uses a reserved port. Every remaining pair of edges uses one
independently keyed gap. The counter `base+(j-s)/2` changes zone exactly
across these gaps, *not* across a B site and its reserved port. -/
namespace SC.Wedge
open scoped Classical
noncomputable section

def bit (n : ℕ) : Bool := decide (n%2=1)

def endpoint {I} (b z : Bool) (p : I × I) (id : I) : Atom I :=
  if b then hub z p.1 p.2 else leaf z (p.1,p.2,id)

structure Lane (I : Type) where
  k : ℕ
  base : ℕ
  s : ℕ
  start : I × I
  stop : I × I
  key : ℕ → I

namespace Lane
variable {I : Type} (a : Lane I)

def zone (j : ℕ) := bit (a.base+(j-a.s)/2)

def stem (j : ℕ) := if j=0 ∨ (j=1 ∧ a.s=1) then a.start
    else if j=a.k ∨ (j+1=a.k ∧ (a.s+a.k)%2=1) then a.stop else (a.key j,a.key j)

def port (j : ℕ) : Port I := ((a.stem j).1,(a.stem j).2,a.key j)

def put (j : ℕ) : Atom I :=
  if (a.s+j)%2=1 then
    if j=0 ∨ j=a.k then hub (a.zone j) (a.stem j).1 (a.stem j).2
    else gap (a.key j) (a.zone (j-1)) (a.port (j-1)) (a.port (j+1))
  else leaf (a.zone j) (a.port j)

def OK := 2 ≤ a.k ∧ a.s ≤ 1 ∧ (a.s=1 → a.k%2=1)

@[simp] theorem zone_zero : a.zone 0 = bit a.base := by simp [zone]

private theorem zone_end (ok : a.OK) : a.zone a.k = bit (a.base+a.k/2) := by
  rcases ok with ⟨hk,hs,h⟩; unfold zone; congr 2; omega

@[simp] theorem put_zero : a.put 0 = endpoint (bit a.s) (bit a.base) a.start (a.key 0) := by
  by_cases h : a.s%2=1 <;> simp [put,endpoint,bit,port,stem,h,zone]

theorem put_end (ok : a.OK) : a.put a.k = endpoint (bit (a.s+a.k)) (bit (a.base+a.k/2)) a.stop (a.key a.k) := by
  have hk := ok.1
  have h0 : a.k≠0 := by omega
  have h1 : a.k≠1 := by omega
  by_cases h : (a.s+a.k)%2=1 <;> simp [put,endpoint,bit,port,stem,h,zone_end a ok,h0,h1]

@[simp] theorem shade_put (j : ℕ) : shade (a.put j) = bit (a.s+j) := by
  unfold put; split_ifs <;> simp_all [shade,hub,leaf,gap,bit]

theorem ident_internal {j : ℕ} (h0 : 0<j) (hk : j<a.k) : ident (a.put j) = a.key j := by
  by_cases h : (a.s+j)%2=1 <;> simp [put,h,h0.ne',hk.ne,port,ident,gap,leaf]

private theorem zone_flip (ok : a.OK) {j} (hj : 0<j) (h : (a.s+j)%2=1) : a.zone (j+1) = !a.zone (j-1) := by
  have hs := ok.2.1
  unfold zone bit
  apply Bool.eq_not_of_ne
  by_cases h1 : (a.base+(j+1-a.s)/2)%2=1 <;> by_cases h2 : (a.base+(j-1-a.s)/2)%2=1 <;> simp_all <;> omega

/-- Actual named steps at both ends are checked, including `k=2,3`. -/
theorem near_put (ok : a.OK) {j} (hj : j<a.k) : Near (a.put j) (a.put (j+1)) := by
  obtain ⟨hk,hs,hsk⟩ := ok
  by_cases h : (a.s+j)%2=1
  · have hn : (a.s+(j+1))%2 ≠ 1 := by omega
    by_cases h0 : j=0
    · subst j
      have hs' : a.s=1 := by omega
      simpa [Near,put,port,stem,hs',zone] using
        (Or.inl (Touch.hl (bit a.base) a.start.1 a.start.2 (a.key 1)) : Near _ _)
    · have hf := zone_flip a ⟨hk,hs,hsk⟩ (Nat.pos_of_ne_zero h0) h
      simpa only [Near,put,if_pos h,if_neg hn,or_false,h0,hj.ne,if_false,hf] using
        (Or.inl (Touch.right (a.key j) (a.zone (j-1)) (a.port (j-1)) (a.port (j+1))) : Near _ _)
  · have hn : (a.s+(j+1))%2=1 := by omega
    by_cases he : j+1=a.k
    · have en : (a.s+a.k)%2=1 := he ▸ hn
      have h0 : j≠0 := by omega
      have h1 : ¬ (j=1 ∧ a.s=1) := by omega
      have ez : a.zone j = a.zone a.k := by unfold zone; congr 2; omega
      have st : a.stem j = a.stop := by simp [stem,h0,h1,he,en]
      have sk : a.stem a.k = a.stop := by simp [stem,show a.k≠0 by omega,show a.k≠1 by omega]
      simp only [put,if_neg h,he,if_pos en,or_true,if_true,port,st,sk,ez]
      exact Or.inr (Touch.hl ..)
    · simp only [put,if_neg h,if_pos hn,Nat.succ_ne_zero,he,or_self,if_false,Nat.add_sub_cancel]
      exact Or.inr (Touch.left ..)

end Lane
end
end SC.Wedge
