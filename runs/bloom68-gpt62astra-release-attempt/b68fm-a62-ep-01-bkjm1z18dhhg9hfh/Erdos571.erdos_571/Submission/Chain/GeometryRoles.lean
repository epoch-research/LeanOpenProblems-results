import Submission.Chain.Contract

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Arithmetic of the global vertex names from `Shape`. Positions on a leg/rail
include its endpoints; `arm` and `link` themselves are disjoint role tags. -/
namespace SC
open Finset
open scoped Classical
noncomputable section

@[simp] theorem site_eq_site {i t} : site i = site t ↔ i = t := by simp [site]
@[simp] theorem pin_eq_pin {i t} : pin i = pin t ↔ i = t := by simp [pin]
@[simp] theorem arm_eq_arm {i a j t b s} : arm i a j = arm t b s ↔ i=t ∧ a=b ∧ j=s := by
  simp [arm]
@[simp] theorem link_eq_link {i j t s} : link i j = link t s ↔ i=t ∧ j=s := by simp [link]

@[simp] theorem site_ne_pin (i t) : site i ≠ pin t := by unfold site pin; omega
@[simp] theorem site_ne_arm (i t a j) : site i ≠ arm t a j := by unfold site arm; omega
@[simp] theorem site_ne_link (i t j) : site i ≠ link t j := by unfold site link; omega
@[simp] theorem pin_ne_arm (i t a j) : pin i ≠ arm t a j := by unfold pin arm; omega
@[simp] theorem pin_ne_link (i t j) : pin i ≠ link t j := by unfold pin link; omega
@[simp] theorem arm_ne_link (i a j t s) : arm i a j ≠ link t s := by unfold arm link; omega
@[simp] theorem pin_ne_site (i t) : pin i ≠ site t := Ne.symm (site_ne_pin t i)
@[simp] theorem arm_ne_site (i a j t) : arm i a j ≠ site t := Ne.symm (site_ne_arm t i a j)
@[simp] theorem link_ne_site (i j t) : link i j ≠ site t := Ne.symm (site_ne_link t i j)
@[simp] theorem arm_ne_pin (i a j t) : arm i a j ≠ pin t := Ne.symm (pin_ne_arm t i a j)
@[simp] theorem link_ne_pin (i j t) : link i j ≠ pin t := Ne.symm (pin_ne_link t i j)
@[simp] theorem link_ne_arm (i j t a s) : link i j ≠ arm t a s := Ne.symm (arm_ne_link t a s i j)

/-- Exhaustive even outside the vertex set of any particular guard. -/
theorem role_cases (x : ℕ) : (∃ i, x = site i) ∨ (∃ i, x = pin i) ∨
    (∃ i a j, x = arm i a j) ∨ ∃ i j, x = link i j := by
  let z := x/4
  have hz : x = 4*z + x%4 := by dsimp [z]; omega
  have hm : x%4 < 4 := Nat.mod_lt _ (by decide)
  rcases (show x%4=0 ∨ x%4=1 ∨ x%4=2 ∨ x%4=3 by omega) with e|e|e|e
  · exact Or.inl ⟨z, by simpa [e, site] using hz⟩
  · exact Or.inr (.inl ⟨z, by simpa [e, pin] using hz⟩)
  · exact Or.inr (.inr (.inl ⟨z.unpair.1,z.unpair.2.unpair.1,z.unpair.2.unpair.2,
      by simpa [arm,e] using hz⟩))
  · exact Or.inr (.inr (.inr ⟨z.unpair.1,z.unpair.2,by simpa [link,e] using hz⟩))

@[simp] theorem leg_zero (i a) : leg i a 0 = site i := rfl
@[simp] theorem leg_of_pos {i a j} (hj : 0 < j) : leg i a j = arm i a j := if_neg (by omega)
@[simp] theorem leg_succ (i a j) : leg i a (j+1) = arm i a (j+1) := rfl
@[simp] theorem rail_zero (k i) : rail k i 0 = site i := rfl
@[simp] theorem rail_end {k i} (hk : 0 < k) : rail k i k = site (i+1) := by simp [rail, hk.ne']
@[simp] theorem rail_internal {k i j} (hj : 0 < j) (hjk : j < k) : rail k i j = link i j := by
  simp [rail, hj.ne', hjk.ne]

@[simp] theorem leg_eq_site_iff {i a j t} : leg i a j = site t ↔ j=0 ∧ i=t := by
  by_cases h : j=0 <;> simp [leg,h]
@[simp] theorem leg_ne_pin (i a j t) : leg i a j ≠ pin t := by unfold leg; split_ifs <;> simp
@[simp] theorem leg_ne_link (i a j t s) : leg i a j ≠ link t s := by unfold leg; split_ifs <;> simp
@[simp] theorem leg_eq_arm_iff {i a j t b s} : leg i a j = arm t b s ↔ 0<j ∧ i=t ∧ a=b ∧ j=s := by
  by_cases h : j=0 <;> simp [leg,h,Nat.pos_iff_ne_zero]
@[simp] theorem rail_ne_pin (k i j t) : rail k i j ≠ pin t := by unfold rail; split_ifs <;> simp
@[simp] theorem rail_ne_arm (k i j t a s) : rail k i j ≠ arm t a s := by unfold rail; split_ifs <;> simp
@[simp] theorem rail_eq_site_iff {k i j t} : rail k i j = site t ↔
    (j=0 ∧ i=t) ∨ (0<j ∧ j=k ∧ i+1=t) := by
  by_cases h : j=0 <;> by_cases e : j=k <;> simp_all [rail,Nat.pos_iff_ne_zero]
@[simp] theorem rail_eq_link_iff {k i j t s} : rail k i j = link t s ↔
    0<j ∧ j≠k ∧ i=t ∧ j=s := by
  by_cases h : j=0 <;> by_cases e : j=k <;> simp_all [rail,Nat.pos_iff_ne_zero]
@[simp] theorem leg_eq_leg {i a j t b s} : leg i a j = leg t b s ↔ i=t ∧ j=s ∧ (j=0 ∨ a=b) := by
  by_cases h : j=0 <;> by_cases e : s=0 <;> simp [leg,h,e,and_comm]
  omega
/-- Positive rail positions uniquely identify both their rail and their step,
including the final step onto the next site. -/
@[simp] theorem rail_succ_eq_rail_succ {k i j t s} : rail k i (j+1) = rail k t (s+1) ↔ i=t ∧ j=s := by
  unfold rail; simp only [Nat.succ_ne_zero,if_false]; split_ifs <;> simp_all <;> omega
@[simp] theorem rail_eq_rail_same {k i j s} : rail k i j = rail k i s ↔ j=s := by
  unfold rail; split_ifs <;> simp_all <;> omega

@[simp] theorem site_eq_rail_iff {k i j t} : site t = rail k i j ↔
    (j=0 ∧ i=t) ∨ (0<j ∧ j=k ∧ i+1=t) := eq_comm.trans rail_eq_site_iff
@[simp] theorem leg_eq_rail_iff {k i a j t s} : leg i a j = rail k t s ↔
    j=0 ∧ ((s=0 ∧ t=i) ∨ (0<s ∧ s=k ∧ t+1=i)) := by
  cases j with
  | zero => simp
  | succ j => simp [Ne.symm (rail_ne_arm k t s i a (j+1))]
@[simp] theorem rail_eq_leg_iff {k i a j t s} : rail k t s = leg i a j ↔
    j=0 ∧ ((s=0 ∧ t=i) ∨ (0<s ∧ s=k ∧ t+1=i)) := eq_comm.trans leg_eq_rail_iff
/-- Two rails can coincide only at the same position or at their common site. -/
theorem rail_eq_rail_iff {k i j t s} : rail k i j = rail k t s ↔
    (i=t ∧ j=s) ∨ (j=0 ∧ s=k ∧ 0<k ∧ i=t+1) ∨ (s=0 ∧ j=k ∧ 0<k ∧ t=i+1) := by
  cases j <;> cases s <;>
    simp <;> omega

theorem leg_injective (i a) : Function.Injective (leg i a) := fun _ _ e ↦ (leg_eq_leg.mp e).2.1
theorem rail_injective (k i) : Function.Injective (rail k i) := fun _ _ e ↦ rail_eq_rail_same.mp e

/-- Integer grading of the named vertices. Each stored edge advances exactly one
unit, and its parity is the side function from `Shape`. -/
def chainDepth (k x : ℕ) : ℕ :=
  let z := x/4
  match x%4 with
  | 0 => z*k
  | 1 => z*k+1
  | 2 => z.unpair.1*k+z.unpair.2.unpair.2
  | _ => z.unpair.1*k+z.unpair.2

theorem chainSide_depth (k x) : chainSide k x = decide (chainDepth k x % 2 = 1) := rfl

@[simp] theorem chainDepth_site (k i) : chainDepth k (site i) = i*k := by simp [chainDepth,site]
@[simp] theorem chainDepth_pin (k i) : chainDepth k (pin i) = i*k+1 := by
  simp [chainDepth,pin,Nat.mul_add_div]
@[simp] theorem chainDepth_arm (k i a j) : chainDepth k (arm i a j) = i*k+j := by
  simp [chainDepth,arm,Nat.mul_add_div]
@[simp] theorem chainDepth_link (k i j) : chainDepth k (link i j) = i*k+j := by
  simp [chainDepth,link,Nat.mul_add_div]
@[simp] theorem chainDepth_leg (k i a j) : chainDepth k (leg i a j) = i*k+j := by
  by_cases e : j=0 <;> simp [leg,e]
@[simp] theorem chainDepth_rail (k i j) : chainDepth k (rail k i j) = i*k+j := by
  unfold rail; split_ifs <;> simp_all [Nat.succ_mul]

@[simp] theorem chainSide_site (k i) : chainSide k (site i) = decide ((i*k)%2=1) := by
  simp [chainSide_depth]
@[simp] theorem chainSide_pin (k i) : chainSide k (pin i) = decide ((i*k+1)%2=1) := by
  simp [chainSide_depth]
@[simp] theorem chainSide_arm (k i a j) : chainSide k (arm i a j) = decide ((i*k+j)%2=1) := by
  simp [chainSide_depth]
@[simp] theorem chainSide_link (k i j) : chainSide k (link i j) = decide ((i*k+j)%2=1) := by
  simp [chainSide_depth]
@[simp] theorem chainSide_leg (k i a j) : chainSide k (leg i a j) = decide ((i*k+j)%2=1) := by
  simp [chainSide_depth]
@[simp] theorem chainSide_rail (k i j) : chainSide k (rail k i j) = decide ((i*k+j)%2=1) := by
  simp [chainSide_depth]
@[simp] theorem guard_side (k m l h bl br x) : (guard k m l h bl br).side x = chainSide k x := rfl
@[simp] theorem path_side (d j) : (pathForm d).side j = decide (j%2=1) := rfl

theorem parity_succ_ne (x : ℕ) : decide (x%2=1) ≠ decide ((x+1)%2=1) := by
  by_cases h : x%2=1 <;> simp [h] <;> omega

theorem parity_add_xor (u v : ℕ) : decide ((u+v)%2=1) = xor (decide (u%2=1)) (decide (v%2=1)) := by
  by_cases hu : u%2=1 <;> by_cases hv : v%2=1 <;> simp [hu,hv] <;> omega

theorem chainSide_leg_xor (k i a j) : chainSide k (leg i a j) = xor (chainSide k (site i)) (decide (j%2=1)) := by
  rw [chainSide_leg,chainSide_site,parity_add_xor]
theorem chainSide_rail_xor (k i j) : chainSide k (rail k i j) = xor (chainSide k (site i)) (decide (j%2=1)) := by
  rw [chainSide_rail,chainSide_site,parity_add_xor]
theorem chainSide_pin_not (k i) : chainSide k (pin i) = !chainSide k (site i) :=
  Bool.eq_not_of_ne (by simpa using Ne.symm (parity_succ_ne (i*k)))

@[simp] theorem mem_roleSites {i l h} : i ∈ roleSites l h ↔ l ≤ i ∧ i < l+h := by
  simp only [roleSites,mem_image,mem_range]; constructor
  · rintro ⟨s,hs,rfl⟩; omega
  · rintro ⟨ha,hb⟩; exact ⟨i-l,by omega,by omega⟩
@[simp] theorem card_roleSites (l h) : (roleSites l h).card = h := by
  rw [roleSites,card_image_of_injective _ (by intro i j; simp),card_range]

theorem mem_railIdx {i l h bl br} : i ∈ railIdx l h bl br ↔
    i ∈ roleSites l (h-1) ∨ (bl=true ∧ i=l-1) ∨ (br=true ∧ i=l+h-1) := by
  cases bl <;> cases br <;> simp [railIdx] <;> tauto

/-- The included sites (including exterior boundary sites) form a half-open
interval, and the included rails are exactly consecutive pairs in it. -/
theorem mem_railIdx_interval {i l h bl br} (hh : 0<h) (hl : bl=true → 0<l) :
    i ∈ railIdx l h bl br ↔ l-bl.toNat ≤ i ∧ i+1 < l+h+br.toNat := by
  rw [mem_railIdx,mem_roleSites]
  cases bl <;> cases br <;> simp_all [Bool.toNat] <;> omega

theorem mem_railIdx_incident {i l h bl br} (hh : 0<h) (hl : bl=true → 0<l)
    (hi : i ∈ railIdx l h bl br) : i ∈ roleSites l h ∨ i+1 ∈ roleSites l h := by
  rw [mem_railIdx_interval hh hl] at hi
  cases bl <;> cases br <;> simp_all [Bool.toNat] <;> omega

end
end SC
