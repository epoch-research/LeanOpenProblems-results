import Submission.Erdos672FourCubicGlobalReduction

/-! Positive primitive counterexamples to eliminating the mixed profile by
looking at only one of its four three-equation projections. -/

namespace Erdos672FourCubicProjectionWitnesses
open Erdos672FourCubicRows

set_option maxHeartbeats 2000000 in
lemma miss0_residue : ∀ a : ZMod 13, 9*a^3 ≠ 2 := by decide
set_option maxHeartbeats 2000000 in
lemma miss1_residue : ∀ b : ZMod 19, 4*b^3 ≠ 18 := by decide
set_option maxHeartbeats 2000000 in
lemma miss2_residue : ∀ c : ZMod 13, c^3 ≠ 9 := by decide
set_option maxHeartbeats 2000000 in
lemma miss3_residue : ∀ e : ZMod 7, 6*e^3 ≠ 2 := by decide

set_option maxRecDepth 20000 in
/-- Three mixed-profile equations can hold for a positive primitive AP
when the first equation is omitted. -/
theorem positive_primitive_without_first :
    ∃ n d b c e : ℕ,
      0 < n ∧ 0 < d ∧ n.Coprime d ∧
      n+d=4*b^3 ∧ n+2*d=c^3 ∧ n+3*d=6*e^3 ∧
      ¬ CubeProfile n d 9 4 1 6 := by
  let n : ℕ := 2197320675170774656658143167772885474232771250180403016838468039
  let d : ℕ := 6236584389866142957450471385966588479998069517244645533151126805
  let b : ℕ := 1282299793323988869671
  let c : ℕ := 2448019471461667668049
  let e : ℕ := 1516051662263738506369
  refine ⟨n,d,b,c,e,?_,?_,?_,?_,?_,?_,?_⟩
  · norm_num [n]
  · norm_num [d]
  · norm_num [n,d,Nat.Coprime]
  · norm_num [n,d,b]
  · norm_num [n,d,c]
  · norm_num [n,d,e]
  · dsimp [n,d]
    rintro ⟨a,b,c,e,h0,h1,h2,h3⟩
    have hh := congrArg (fun x : ℕ => (x : ZMod 13)) h0
    norm_num at hh
    exact miss0_residue a hh.symm

/-- Three mixed-profile equations can hold when the second is omitted. -/
theorem positive_primitive_without_second :
    ∃ n d a c e : ℕ,
      0 < n ∧ 0 < d ∧ n.Coprime d ∧
      n=9*a^3 ∧ n+2*d=c^3 ∧ n+3*d=6*e^3 ∧
      ¬ CubeProfile n d 9 4 1 6 := by
  refine ⟨710631993228309,8989476540403315,42901,265379,166469,?_,?_,?_,?_,?_,?_,?_⟩
  · norm_num
  · norm_num
  · norm_num [Nat.Coprime]
  · norm_num
  · norm_num
  · norm_num
  · rintro ⟨a,b,c,e,h0,h1,h2,h3⟩
    have hh := congrArg (fun x : ℕ => (x : ZMod 19)) h1
    norm_num at hh
    exact miss1_residue b hh.symm

/-- Three mixed-profile equations can hold when the third is omitted. -/
theorem positive_primitive_without_third :
    ∃ n d a b e : ℕ,
      0 < n ∧ 0 < d ∧ n.Coprime d ∧
      n=9*a^3 ∧ n+d=4*b^3 ∧ n+3*d=6*e^3 ∧
      ¬ CubeProfile n d 9 4 1 6 := by
  refine ⟨9,247,1,4,5,?_,?_,?_,?_,?_,?_,?_⟩
  · norm_num
  · norm_num
  · norm_num [Nat.Coprime]
  · norm_num
  · norm_num
  · norm_num
  · rintro ⟨a,b,c,e,h0,h1,h2,h3⟩
    have hh := congrArg (fun x : ℕ => (x : ZMod 13)) h2
    norm_num at hh
    exact miss2_residue c hh.symm

/-- Three mixed-profile equations can hold when the fourth is omitted. -/
theorem positive_primitive_without_fourth :
    ∃ n d a b c : ℕ,
      0 < n ∧ 0 < d ∧ n.Coprime d ∧
      n=9*a^3 ∧ n+d=4*b^3 ∧ n+2*d=c^3 ∧
      ¬ CubeProfile n d 9 4 1 6 := by
  refine ⟨3087,913,7,10,17,?_,?_,?_,?_,?_,?_,?_⟩
  · norm_num
  · norm_num
  · norm_num [Nat.Coprime]
  · norm_num
  · norm_num
  · norm_num
  · rintro ⟨a,b,c,e,h0,h1,h2,h3⟩
    have hh := congrArg (fun x : ℕ => (x : ZMod 7)) h3
    norm_num at hh
    exact miss3_residue e hh.symm


/-- A mixed profile with the equation at the indicated index removed. -/
def MixedExcept (j : Fin 4) (n d : ℕ) : Prop :=
  ∃ a b c e : ℕ,
    (j ≠ 0 → n=9*a^3) ∧
    (j ≠ 1 → n+d=4*b^3) ∧
    (j ≠ 2 → n+2*d=c^3) ∧
    (j ≠ 3 → n+3*d=6*e^3)

/-- None of the four separate three-equation projections can be ruled out
by positivity and primitivity alone: all four have genuine examples, and
the missing equation is genuinely false in each example. -/
theorem every_mixed_triple_has_positive_primitive_point :
    ∀ j : Fin 4, ∃ n d : ℕ,
      0 < n ∧ 0 < d ∧ n.Coprime d ∧ MixedExcept j n d ∧
        ¬ CubeProfile n d 9 4 1 6 := by
  intro j
  fin_cases j
  · obtain ⟨n,d,b,c,e,hn,hd,hcop,h1,h2,h3,hnot⟩ := positive_primitive_without_first
    refine ⟨n,d,hn,hd,hcop,⟨0,b,c,e,?_,?_,?_,?_⟩,hnot⟩
    · simp
    · intro _; exact h1
    · intro _; exact h2
    · intro _; exact h3
  · obtain ⟨n,d,a,c,e,hn,hd,hcop,h0,h2,h3,hnot⟩ := positive_primitive_without_second
    refine ⟨n,d,hn,hd,hcop,⟨a,0,c,e,?_,?_,?_,?_⟩,hnot⟩
    · intro _; exact h0
    · simp
    · intro _; exact h2
    · intro _; exact h3
  · obtain ⟨n,d,a,b,e,hn,hd,hcop,h0,h1,h3,hnot⟩ := positive_primitive_without_third
    refine ⟨n,d,hn,hd,hcop,⟨a,b,0,e,?_,?_,?_,?_⟩,hnot⟩
    · intro _; exact h0
    · intro _; exact h1
    · simp
    · intro _; exact h3
  · obtain ⟨n,d,a,b,c,hn,hd,hcop,h0,h1,h2,hnot⟩ := positive_primitive_without_fourth
    refine ⟨n,d,hn,hd,hcop,⟨a,b,c,0,?_,?_,?_,?_⟩,hnot⟩
    · intro _; exact h0
    · intro _; exact h1
    · intro _; exact h2
    · simp


#print axioms positive_primitive_without_first
#print axioms positive_primitive_without_second
#print axioms positive_primitive_without_third
#print axioms positive_primitive_without_fourth
#print axioms every_mixed_triple_has_positive_primitive_point
end Erdos672FourCubicProjectionWitnesses
