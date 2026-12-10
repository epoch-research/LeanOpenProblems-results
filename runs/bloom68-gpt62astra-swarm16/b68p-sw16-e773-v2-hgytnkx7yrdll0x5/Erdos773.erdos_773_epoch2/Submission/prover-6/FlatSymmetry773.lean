import Mathlib

/-! Symmetry of the exact prime-row sampling law. The Klein four-group on the
observed slots is transitive. Thus one physical target, not both norm sides,
suffices for an all-slot inverse. -/

namespace Erdos773.FlatSymmetry
open Finset
noncomputable section

abbrev Row := (ℕ × ℕ) × (ℤ × ℤ)

/-- Short-coordinate interchange `s`; long second-coordinate negation `f`. -/
def act (s f : Bool) (u : Row) : Row :=
  ((if s then u.1.swap else u.1), (u.2.1, if f then -u.2.2 else u.2.2))

theorem act_involutive (s f : Bool) : Function.Involutive (act s f) := by
  rintro ⟨⟨m,n⟩,t,h⟩; cases s <;> cases f <;> simp [act]

/-- Output order is physical `(mt+nh,nt−mh,mt−nh,nt+mh)`. -/
def out (u : Row) : Fin 4 → ℤ :=
  let m := (u.1.1:ℤ); let n := (u.1.2:ℤ); let t := u.2.1; let h := u.2.2
  ![m*t+n*h, n*t-m*h, m*t-n*h, n*t+m*h]

def perm : Bool → Bool → Fin 4 → Fin 4
  | false, false => id
  | false, true  => ![2,3,0,1]
  | true,  false => ![3,2,1,0]
  | true,  true  => ![1,0,3,2]

theorem perm_involutive (s f : Bool) : Function.Involutive (perm s f) := by
  intro j; cases s <;> cases f <;> fin_cases j <;> rfl

theorem transitive (i j : Fin 4) : ∃ (s f : Bool), perm s f i = j := by
  decide +revert

theorem out_act (s f : Bool) (u : Row) : out (act s f u) = out u ∘ perm s f := by
  rcases u with ⟨⟨m,n⟩,t,h⟩
  ext i; cases s <;> cases f <;> fin_cases i <;> simp [out, act, perm] <;> ring

abbrev InLaw (P : Finset ℕ) (S V : ℕ) (u : Row) : Prop :=
  u.1.1 ∈ P ∧ u.1.2 ∈ P ∧ u.2.1 ∈ Icc (-((S/(u.1.1*u.1.2):ℕ):ℤ)) ((S/(u.1.1*u.1.2):ℕ):ℤ) ∧
    u.2.2 ∈ Icc (-(V:ℤ)) (V:ℤ)

def weight (P : Finset ℕ) (S V : ℕ) (u : Row) : ℝ :=
  1 / ((P.card:ℝ)^2 * (2*((S/(u.1.1*u.1.2):ℕ):ℝ)+1) * (2*(V:ℝ)+1))

theorem weight_act (P : Finset ℕ) (S V : ℕ) (s f : Bool) (u : Row) :
    weight P S V (act s f u) = weight P S V u := by
  cases s <;> simp [weight, act, Nat.mul_comm]

theorem inLaw_act (P : Finset ℕ) (S V : ℕ) (s f : Bool) (u : Row) :
    InLaw P S V (act s f u) ↔ InLaw P S V u := by
  rcases u with ⟨⟨m,n⟩,t,h⟩
  cases s <;> cases f <;> simp [InLaw, act, Nat.mul_comm n m, Prod.swap, and_left_comm] <;> omega

/-- Reindex the *actual* sample support, without extending the long rectangle
or discarding either diagonal prime samples or repeated-root samples. -/
theorem sample_symm {A : Type*} [AddCommMonoid A] (P : Finset ℕ) (S V : ℕ)
    (U : Finset Row) (hU : ∀ u, u ∈ U ↔ InLaw P S V u) (s f : Bool) (F : Row → A) :
    ∑ u ∈ U, F (act s f u) = ∑ u ∈ U, F u := by
  have hpres (u : Row) (_hu : u ∈ U) : act s f u ∈ U :=
    (hU _).mpr ((inLaw_act ..).mpr ((hU _).mp _hu))
  exact sum_nbij' (act s f) (act s f) hpres hpres (fun u _ => act_involutive s f u)
    (fun u _ => act_involutive s f u) (fun _ _ => rfl)

/-- Literal `DenseRoots.FourDistinct` mask in `FrameForm`; it does not exclude
zero. Its evaluation is allowed to be zero on zero roots independently. -/
abbrev Clean (z : Fin 4 → ℤ) := [ (z 0).natAbs, (z 1).natAbs, (z 2).natAbs, (z 3).natAbs ].Nodup

theorem clean_perm (z : Fin 4 → ℤ) (s f : Bool) : Clean (z ∘ perm s f) ↔ Clean z := by
  have hN (z : Fin 4 → ℤ) : Clean z ↔ Function.Injective (fun i => (z i).natAbs) := by
    simpa only [Clean, List.ofFn_succ, List.ofFn_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      (show (2:Fin 3).succ=3 by decide)] using (List.nodup_ofFn (f := fun i => (z i).natAbs))
  rw [hN, hN]
  constructor
  · intro h
    convert h.comp (perm_involutive s f).injective using 1
    ext i; simp [perm_involutive s f i]
  · intro h
    exact h.comp (perm_involutive s f).injective

def slots {A : Type*} [CommMonoid A] (g : Fin 4 → ℤ → A) (z : Fin 4 → ℤ) : A :=
  g 0 (z 0) * g 1 (z 1) * g 2 (z 2) * g 3 (z 3)

theorem slots_perm {A : Type*} [CommMonoid A] (g : Fin 4 → ℤ → A) (z : Fin 4 → ℤ) (s f : Bool) :
    slots g (z ∘ perm s f) = slots (g ∘ perm s f) z := by
  cases s <;> cases f <;> simp [slots, perm] <;> ac_rfl

def value (P : Finset ℕ) (S V : ℕ) (g : Fin 4 → ℤ → ℝ) (u : Row) : ℝ :=
  if Clean (out u) then weight P S V u * slots g (out u) else 0

theorem value_act (P : Finset ℕ) (S V : ℕ) (s f : Bool) (g : Fin 4 → ℤ → ℝ) (u : Row) :
    value P S V g (act s f u) = value P S V (g ∘ perm s f) u := by
  simp only [value, out_act, clean_perm, weight_act, slots_perm]

/-- Physical word order on *both* sides; this is exactly `Q g₀ g₁ g₃ g₂`
when `Q` is `FrameForm.form` on the true law. -/
theorem law_symm (P : Finset ℕ) (S V : ℕ) (U : Finset Row)
    (hU : ∀ u, u ∈ U ↔ InLaw P S V u) (s f : Bool) (g : Fin 4 → ℤ → ℝ) :
    ∑ u ∈ U, value P S V (g ∘ perm s f) u = ∑ u ∈ U, value P S V g u := by
  simpa only [value_act] using (sample_symm P S V U hU s f (value P S V g))

/-- Test against an arbitrary *single* target. Admissibility of `g` may depend
on sample size or its other words, provided it is stable under this relabeling. -/
theorem all_slots {X : Type*} {admit : (Fin 4 → X) → Prop} {good : X → Prop}
    (relab : ∀ g s f, admit g → admit (g ∘ perm s f)) (i : Fin 4)
    (oneSlot : ∀ g, admit g → good (g i)) (g : Fin 4 → X) (h : admit g) (j : Fin 4) : good (g j) := by
  obtain ⟨s,f,hij⟩ := transitive i j
  simpa only [Function.comp_apply, hij] using (oneSlot _ (relab _ s f h))

/-- Pointwise relabeling of a whole sequence uses the *same* two bits, so
normalizations and budgets in any `atTop` estimates apply unchanged. -/
theorem all_slots_seq {X : ℕ → Type*} {admit : ((k:ℕ) → Fin 4 → X k) → Prop}
    {good : ((k:ℕ) → X k) → Prop} (relab : ∀ g s f, admit g → admit (fun k => g k ∘ perm s f))
    (i : Fin 4) (oneSlot : ∀ g, admit g → good (fun k => g k i)) (g : (k:ℕ) → Fin 4 → X k)
    (h : admit g) (j : Fin 4) : good (fun k => g k j) := by
  obtain ⟨s,f,hij⟩ := transitive i j
  simpa only [Function.comp_apply, hij] using (oneSlot _ (relab _ s f h))

end
end Erdos773.FlatSymmetry
