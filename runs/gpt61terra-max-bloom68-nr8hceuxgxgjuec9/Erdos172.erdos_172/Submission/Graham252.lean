import Mathlib

/-!
# Two-color positive-pair certificate at 252

Adapted from `Erdos172LiteratureChecks/Graham252.lean`.  The `res...` lemmas
are a propositional resolution certificate, elaborated into ordinary Lean
proofs.  `mono_pair_fin2` is the only result used by `Partial172.lean`: every
2-coloring has positive, distinct `a < b` for which `a`, `b`, `a+b`, and
`a*b` have one color and all relevant values are at most 252.  The certificate
has no dependency on the Erdős 172 specification.
-/
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 0
namespace Partial172.Graham

def Edge (c : ℕ → Prop) (a b : ℕ) : Prop :=
  (c a ∨ c b ∨ c (a + b) ∨ c (a * b)) ∧
  (¬ c a ∨ ¬ c b ∨ ¬ c (a + b) ∨ ¬ c (a * b))

theorem res258 (c : ℕ → Prop) (h253 : (c 1)) (h169 : (c 4) ∨ (c 6) ∨ (c 10) ∨ (c 24)) (h133 : (c 3) ∨ (c 8) ∨ (c 11) ∨ (c 24)) (h14 : ¬ (c 1) ∨ ¬ (c 10) ∨ ¬ (c 11)) : (c 24) ∨ (c 3) ∨ (c 4) ∨ (c 6) ∨ (c 8) := by
  classical
  by_contra bad
  have n0 : ¬ (c 24) := by
    clear * - bad
    tauto
  have n1 : ¬ (c 3) := by
    clear * - bad
    tauto
  have n2 : ¬ (c 4) := by
    clear * - bad
    tauto
  have n3 : ¬ (c 6) := by
    clear * - bad
    tauto
  have n4 : ¬ (c 8) := by
    clear * - bad
    tauto
  have u0 : (c 1) := by
    clear * - h253
    tauto
  have u1 : (c 10) := by
    clear * - h169 n2 n3 n0
    tauto
  have u2 : (c 11) := by
    clear * - h133 n1 n4 n0
    tauto
  clear * - h14 u0 u1 u2
  tauto
theorem res262 (c : ℕ → Prop) (h253 : (c 1)) (h133 : (c 3) ∨ (c 8) ∨ (c 11) ∨ (c 24)) (h14 : ¬ (c 1) ∨ ¬ (c 10) ∨ ¬ (c 11)) (h243 : (c 10) ∨ (c 14) ∨ (c 24) ∨ (c 140)) : (c 24) ∨ (c 3) ∨ (c 8) ∨ (c 14) ∨ (c 140) := by
  classical
  by_contra bad
  have n0 : ¬ (c 24) := by
    clear * - bad
    tauto
  have n1 : ¬ (c 3) := by
    clear * - bad
    tauto
  have n2 : ¬ (c 8) := by
    clear * - bad
    tauto
  have n3 : ¬ (c 14) := by
    clear * - bad
    tauto
  have n4 : ¬ (c 140) := by
    clear * - bad
    tauto
  have u0 : (c 1) := by
    clear * - h253
    tauto
  have u1 : (c 11) := by
    clear * - h133 n1 n2 n0
    tauto
  have u2 : ¬ (c 10) := by
    clear * - h14 u0 u1
    tauto
  clear * - h243 u2 n3 n0 n4
  tauto
theorem res269 (c : ℕ → Prop) (h253 : (c 1)) (h127 : (c 3) ∨ (c 5) ∨ (c 8) ∨ (c 15)) (h203 : (c 5) ∨ (c 8) ∨ (c 13) ∨ (c 40)) (h20 : ¬ (c 1) ∨ ¬ (c 15) ∨ ¬ (c 16)) (h52 : ¬ (c 1) ∨ ¬ (c 39) ∨ ¬ (c 40)) (h143 : (c 3) ∨ (c 13) ∨ (c 16) ∨ (c 39)) : (c 13) ∨ (c 3) ∨ (c 5) ∨ (c 8) := by
  classical
  by_contra bad
  have n0 : ¬ (c 13) := by
    clear * - bad
    tauto
  have n1 : ¬ (c 3) := by
    clear * - bad
    tauto
  have n2 : ¬ (c 5) := by
    clear * - bad
    tauto
  have n3 : ¬ (c 8) := by
    clear * - bad
    tauto
  have u0 : (c 1) := by
    clear * - h253
    tauto
  have u1 : (c 15) := by
    clear * - h127 n1 n2 n3
    tauto
  have u2 : (c 40) := by
    clear * - h203 n2 n3 n0
    tauto
  have u3 : ¬ (c 16) := by
    clear * - h20 u0 u1
    tauto
  have u4 : ¬ (c 39) := by
    clear * - h52 u0 u2
    tauto
  clear * - h143 n1 n0 u3 u4
  tauto
theorem res275 (c : ℕ → Prop) (h253 : (c 1)) (h2 : ¬ (c 1) ∨ ¬ (c 2) ∨ ¬ (c 3)) (h4 : ¬ (c 1) ∨ ¬ (c 4) ∨ ¬ (c 5)) (h93 : (c 2) ∨ (c 5) ∨ (c 7) ∨ (c 10)) (h12 : ¬ (c 1) ∨ ¬ (c 9) ∨ ¬ (c 10)) (h14 : ¬ (c 1) ∨ ¬ (c 10) ∨ ¬ (c 11)) (h97 : (c 2) ∨ (c 7) ∨ (c 9) ∨ (c 14)) (h101 : (c 2) ∨ (c 9) ∨ (c 11) ∨ (c 18)) (h18 : ¬ (c 1) ∨ ¬ (c 14) ∨ ¬ (c 15)) (h24 : ¬ (c 1) ∨ ¬ (c 17) ∨ ¬ (c 18)) (h111 : (c 2) ∨ (c 15) ∨ (c 17) ∨ (c 30)) (h138 : ¬ (c 3) ∨ ¬ (c 10) ∨ ¬ (c 13) ∨ ¬ (c 30)) (h178 : ¬ (c 4) ∨ ¬ (c 10) ∨ ¬ (c 14) ∨ ¬ (c 40)) (h203 : (c 5) ∨ (c 8) ∨ (c 13) ∨ (c 40)) : (c 7) ∨ ¬ (c 3) ∨ ¬ (c 4) ∨ (c 8) := by
  classical
  by_contra bad
  have n0 : ¬ (c 7) := by
    clear * - bad
    tauto
  have n1 : (c 3) := by
    clear * - bad
    tauto
  have n2 : (c 4) := by
    clear * - bad
    tauto
  have n3 : ¬ (c 8) := by
    clear * - bad
    tauto
  have u0 : (c 1) := by
    clear * - h253
    tauto
  have u1 : ¬ (c 2) := by
    clear * - h2 u0 n1
    tauto
  have u2 : ¬ (c 5) := by
    clear * - h4 u0 n2
    tauto
  have u3 : (c 10) := by
    clear * - h93 u1 u2 n0
    tauto
  have u4 : ¬ (c 9) := by
    clear * - h12 u0 u3
    tauto
  have u5 : ¬ (c 11) := by
    clear * - h14 u0 u3
    tauto
  have u6 : (c 14) := by
    clear * - h97 u1 n0 u4
    tauto
  have u7 : (c 18) := by
    clear * - h101 u1 u4 u5
    tauto
  have u8 : ¬ (c 15) := by
    clear * - h18 u0 u6
    tauto
  have u9 : ¬ (c 17) := by
    clear * - h24 u0 u7
    tauto
  have u10 : (c 30) := by
    clear * - h111 u1 u8 u9
    tauto
  have u11 : ¬ (c 13) := by
    clear * - h138 n1 u3 u10
    tauto
  have u12 : ¬ (c 40) := by
    clear * - h178 n2 u3 u6
    tauto
  clear * - h203 u2 n3 u11 u12
  tauto
theorem res278 (c : ℕ → Prop) (h253 : (c 1)) (h14 : ¬ (c 1) ∨ ¬ (c 10) ∨ ¬ (c 11)) (h101 : (c 2) ∨ (c 9) ∨ (c 11) ∨ (c 18)) (h171 : (c 4) ∨ (c 7) ∨ (c 11) ∨ (c 28)) (h246 : ¬ (c 10) ∨ ¬ (c 18) ∨ ¬ (c 28) ∨ ¬ (c 180)) : ¬ (c 10) ∨ (c 2) ∨ (c 4) ∨ (c 7) ∨ (c 9) ∨ ¬ (c 180) := by
  classical
  by_contra bad
  have n0 : (c 10) := by
    clear * - bad
    tauto
  have n1 : ¬ (c 2) := by
    clear * - bad
    tauto
  have n2 : ¬ (c 4) := by
    clear * - bad
    tauto
  have n3 : ¬ (c 7) := by
    clear * - bad
    tauto
  have n4 : ¬ (c 9) := by
    clear * - bad
    tauto
  have n5 : (c 180) := by
    clear * - bad
    tauto
  have u0 : (c 1) := by
    clear * - h253
    tauto
  have u1 : ¬ (c 11) := by
    clear * - h14 u0 n0
    tauto
  have u2 : (c 18) := by
    clear * - h101 n1 n4 u1
    tauto
  have u3 : (c 28) := by
    clear * - h171 n2 n3 u1
    tauto
  clear * - h246 n0 u2 u3 n5
  tauto
theorem res280 (c : ℕ → Prop) (h253 : (c 1)) (h229 : (c 7) ∨ (c 13) ∨ (c 20) ∨ (c 91)) (h109 : (c 2) ∨ (c 13) ∨ (c 15) ∨ (c 26)) (h28 : ¬ (c 1) ∨ ¬ (c 20) ∨ ¬ (c 21)) (h38 : ¬ (c 1) ∨ ¬ (c 25) ∨ ¬ (c 26)) (h187 : (c 4) ∨ (c 21) ∨ (c 25) ∨ (c 84)) : (c 13) ∨ (c 2) ∨ (c 4) ∨ (c 7) ∨ (c 15) ∨ (c 84) ∨ (c 91) := by
  classical
  by_contra bad
  have n0 : ¬ (c 13) := by
    clear * - bad
    tauto
  have n1 : ¬ (c 2) := by
    clear * - bad
    tauto
  have n2 : ¬ (c 4) := by
    clear * - bad
    tauto
  have n3 : ¬ (c 7) := by
    clear * - bad
    tauto
  have n4 : ¬ (c 15) := by
    clear * - bad
    tauto
  have n5 : ¬ (c 84) := by
    clear * - bad
    tauto
  have n6 : ¬ (c 91) := by
    clear * - bad
    tauto
  have u0 : (c 1) := by
    clear * - h253
    tauto
  have u1 : (c 20) := by
    clear * - h229 n3 n0 n6
    tauto
  have u2 : (c 26) := by
    clear * - h109 n1 n0 n4
    tauto
  have u3 : ¬ (c 21) := by
    clear * - h28 u0 u1
    tauto
  have u4 : ¬ (c 25) := by
    clear * - h38 u0 u2
    tauto
  clear * - h187 n2 u3 u4 n5
  tauto
theorem res283 (c : ℕ → Prop) (h253 : (c 1)) (h4 : ¬ (c 1) ∨ ¬ (c 4) ∨ ¬ (c 5)) (h127 : (c 3) ∨ (c 5) ∨ (c 8) ∨ (c 15)) (h18 : ¬ (c 1) ∨ ¬ (c 14) ∨ ¬ (c 15)) (h205 : (c 5) ∨ (c 14) ∨ (c 19) ∨ (c 70)) (h262 : (c 24) ∨ (c 3) ∨ (c 8) ∨ (c 14) ∨ (c 140)) (h26 : ¬ (c 1) ∨ ¬ (c 19) ∨ ¬ (c 20)) (h182 : ¬ (c 4) ∨ ¬ (c 15) ∨ ¬ (c 19) ∨ ¬ (c 60)) (h34 : ¬ (c 1) ∨ ¬ (c 23) ∨ ¬ (c 24)) (h149 : (c 3) ∨ (c 20) ∨ (c 23) ∨ (c 60)) : ¬ (c 4) ∨ (c 3) ∨ (c 8) ∨ (c 70) ∨ (c 140) := by
  classical
  by_contra bad
  have n0 : (c 4) := by
    clear * - bad
    tauto
  have n1 : ¬ (c 3) := by
    clear * - bad
    tauto
  have n2 : ¬ (c 8) := by
    clear * - bad
    tauto
  have n3 : ¬ (c 70) := by
    clear * - bad
    tauto
  have n4 : ¬ (c 140) := by
    clear * - bad
    tauto
  have u0 : (c 1) := by
    clear * - h253
    tauto
  have u1 : ¬ (c 5) := by
    clear * - h4 u0 n0
    tauto
  have u2 : (c 15) := by
    clear * - h127 n1 u1 n2
    tauto
  have u3 : ¬ (c 14) := by
    clear * - h18 u0 u2
    tauto
  have u4 : (c 19) := by
    clear * - h205 u1 u3 n3
    tauto
  have u5 : (c 24) := by
    clear * - h262 n1 n2 u3 n4
    tauto
  have u6 : ¬ (c 20) := by
    clear * - h26 u0 u4
    tauto
  have u7 : ¬ (c 60) := by
    clear * - h182 n0 u2 u4
    tauto
  have u8 : ¬ (c 23) := by
    clear * - h34 u0 u5
    tauto
  clear * - h149 n1 u6 u8 u7
  tauto
theorem res291 (c : ℕ → Prop) (h253 : (c 1)) (h8 : ¬ (c 1) ∨ ¬ (c 7) ∨ ¬ (c 8)) (h10 : ¬ (c 1) ∨ ¬ (c 8) ∨ ¬ (c 9)) (h4 : ¬ (c 1) ∨ ¬ (c 4) ∨ ¬ (c 5)) (h93 : (c 2) ∨ (c 5) ∨ (c 7) ∨ (c 10)) (h97 : (c 2) ∨ (c 7) ∨ (c 9) ∨ (c 14)) (h14 : ¬ (c 1) ∨ ¬ (c 10) ∨ ¬ (c 11)) (h18 : ¬ (c 1) ∨ ¬ (c 14) ∨ ¬ (c 15)) (h101 : (c 2) ∨ (c 9) ∨ (c 11) ∨ (c 18)) (h24 : ¬ (c 1) ∨ ¬ (c 17) ∨ ¬ (c 18)) (h231 : (c 7) ∨ (c 17) ∨ (c 24) ∨ (c 119)) (h34 : ¬ (c 1) ∨ ¬ (c 23) ∨ ¬ (c 24)) (h36 : ¬ (c 1) ∨ ¬ (c 24) ∨ ¬ (c 25)) (h170 : ¬ (c 4) ∨ ¬ (c 6) ∨ ¬ (c 10) ∨ ¬ (c 24)) (h115 : (c 2) ∨ (c 23) ∨ (c 25) ∨ (c 46)) (h58 : ¬ (c 1) ∨ ¬ (c 46) ∨ ¬ (c 47)) (h223 : (c 6) ∨ (c 41) ∨ (c 47) ∨ (c 246)) (h54 : ¬ (c 1) ∨ ¬ (c 41) ∨ ¬ (c 42)) (h211 : (c 6) ∨ (c 7) ∨ (c 13) ∨ (c 42)) (h16 : ¬ (c 1) ∨ ¬ (c 12) ∨ ¬ (c 13)) (h201 : (c 5) ∨ (c 7) ∨ (c 12) ∨ (c 35)) (h141 : (c 3) ∨ (c 12) ∨ (c 15) ∨ (c 36)) (h48 : ¬ (c 1) ∨ ¬ (c 35) ∨ ¬ (c 36)) : ¬ (c 4) ∨ (c 2) ∨ (c 3) ∨ ¬ (c 8) ∨ (c 119) ∨ (c 246) := by
  classical
  by_contra bad
  have n0 : (c 4) := by
    clear * - bad
    tauto
  have n1 : ¬ (c 2) := by
    clear * - bad
    tauto
  have n2 : ¬ (c 3) := by
    clear * - bad
    tauto
  have n3 : (c 8) := by
    clear * - bad
    tauto
  have n4 : ¬ (c 119) := by
    clear * - bad
    tauto
  have n5 : ¬ (c 246) := by
    clear * - bad
    tauto
  have u0 : (c 1) := by
    clear * - h253
    tauto
  have u1 : ¬ (c 7) := by
    clear * - h8 u0 n3
    tauto
  have u2 : ¬ (c 9) := by
    clear * - h10 u0 n3
    tauto
  have u3 : ¬ (c 5) := by
    clear * - h4 u0 n0
    tauto
  have u4 : (c 10) := by
    clear * - h93 n1 u3 u1
    tauto
  have u5 : (c 14) := by
    clear * - h97 n1 u1 u2
    tauto
  have u6 : ¬ (c 11) := by
    clear * - h14 u0 u4
    tauto
  have u7 : ¬ (c 15) := by
    clear * - h18 u0 u5
    tauto
  have u8 : (c 18) := by
    clear * - h101 n1 u2 u6
    tauto
  have u9 : ¬ (c 17) := by
    clear * - h24 u0 u8
    tauto
  have u10 : (c 24) := by
    clear * - h231 u1 u9 n4
    tauto
  have u11 : ¬ (c 23) := by
    clear * - h34 u0 u10
    tauto
  have u12 : ¬ (c 25) := by
    clear * - h36 u0 u10
    tauto
  have u13 : ¬ (c 6) := by
    clear * - h170 n0 u4 u10
    tauto
  have u14 : (c 46) := by
    clear * - h115 n1 u11 u12
    tauto
  have u15 : ¬ (c 47) := by
    clear * - h58 u0 u14
    tauto
  have u16 : (c 41) := by
    clear * - h223 u13 u15 n5
    tauto
  have u17 : ¬ (c 42) := by
    clear * - h54 u0 u16
    tauto
  have u18 : (c 13) := by
    clear * - h211 u13 u1 u17
    tauto
  have u19 : ¬ (c 12) := by
    clear * - h16 u0 u18
    tauto
  have u20 : (c 35) := by
    clear * - h201 u3 u1 u19
    tauto
  have u21 : (c 36) := by
    clear * - h141 n2 u19 u7
    tauto
  clear * - h48 u0 u20 u21
  tauto
theorem res304 (c : ℕ → Prop) (h253 : (c 1)) (h2 : ¬ (c 1) ∨ ¬ (c 2) ∨ ¬ (c 3)) (h4 : ¬ (c 1) ∨ ¬ (c 4) ∨ ¬ (c 5)) (h275 : (c 7) ∨ ¬ (c 3) ∨ ¬ (c 4) ∨ (c 8)) (h93 : (c 2) ∨ (c 5) ∨ (c 7) ∨ (c 10)) (h10 : ¬ (c 1) ∨ ¬ (c 8) ∨ ¬ (c 9)) (h14 : ¬ (c 1) ∨ ¬ (c 10) ∨ ¬ (c 11)) (h97 : (c 2) ∨ (c 7) ∨ (c 9) ∨ (c 14)) (h101 : (c 2) ∨ (c 9) ∨ (c 11) ∨ (c 18)) (h18 : ¬ (c 1) ∨ ¬ (c 14) ∨ ¬ (c 15)) (h24 : ¬ (c 1) ∨ ¬ (c 17) ∨ ¬ (c 18)) (h111 : (c 2) ∨ (c 15) ∨ (c 17) ∨ (c 30)) (h231 : (c 7) ∨ (c 17) ∨ (c 24) ∨ (c 119)) (h138 : ¬ (c 3) ∨ ¬ (c 10) ∨ ¬ (c 13) ∨ ¬ (c 30)) (h34 : ¬ (c 1) ∨ ¬ (c 23) ∨ ¬ (c 24)) (h36 : ¬ (c 1) ∨ ¬ (c 24) ∨ ¬ (c 25)) (h170 : ¬ (c 4) ∨ ¬ (c 6) ∨ ¬ (c 10) ∨ ¬ (c 24)) (h211 : (c 6) ∨ (c 7) ∨ (c 13) ∨ (c 42)) (h115 : (c 2) ∨ (c 23) ∨ (c 25) ∨ (c 46)) (h54 : ¬ (c 1) ∨ ¬ (c 41) ∨ ¬ (c 42)) (h58 : ¬ (c 1) ∨ ¬ (c 46) ∨ ¬ (c 47)) (h223 : (c 6) ∨ (c 41) ∨ (c 47) ∨ (c 246)) : ¬ (c 4) ∨ ¬ (c 3) ∨ (c 7) ∨ (c 119) ∨ (c 246) := by
  classical
  by_contra bad
  have n0 : (c 4) := by
    clear * - bad
    tauto
  have n1 : (c 3) := by
    clear * - bad
    tauto
  have n2 : ¬ (c 7) := by
    clear * - bad
    tauto
  have n3 : ¬ (c 119) := by
    clear * - bad
    tauto
  have n4 : ¬ (c 246) := by
    clear * - bad
    tauto
  have u0 : (c 1) := by
    clear * - h253
    tauto
  have u1 : ¬ (c 2) := by
    clear * - h2 u0 n1
    tauto
  have u2 : ¬ (c 5) := by
    clear * - h4 u0 n0
    tauto
  have u3 : (c 8) := by
    clear * - h275 n2 n1 n0
    tauto
  have u4 : (c 10) := by
    clear * - h93 u1 u2 n2
    tauto
  have u5 : ¬ (c 9) := by
    clear * - h10 u0 u3
    tauto
  have u6 : ¬ (c 11) := by
    clear * - h14 u0 u4
    tauto
  have u7 : (c 14) := by
    clear * - h97 u1 n2 u5
    tauto
  have u8 : (c 18) := by
    clear * - h101 u1 u5 u6
    tauto
  have u9 : ¬ (c 15) := by
    clear * - h18 u0 u7
    tauto
  have u10 : ¬ (c 17) := by
    clear * - h24 u0 u8
    tauto
  have u11 : (c 30) := by
    clear * - h111 u1 u9 u10
    tauto
  have u12 : (c 24) := by
    clear * - h231 n2 u10 n3
    tauto
  have u13 : ¬ (c 13) := by
    clear * - h138 n1 u4 u11
    tauto
  have u14 : ¬ (c 23) := by
    clear * - h34 u0 u12
    tauto
  have u15 : ¬ (c 25) := by
    clear * - h36 u0 u12
    tauto
  have u16 : ¬ (c 6) := by
    clear * - h170 n0 u4 u12
    tauto
  have u17 : (c 42) := by
    clear * - h211 u16 n2 u13
    tauto
  have u18 : (c 46) := by
    clear * - h115 u1 u14 u15
    tauto
  have u19 : ¬ (c 41) := by
    clear * - h54 u0 u17
    tauto
  have u20 : ¬ (c 47) := by
    clear * - h58 u0 u18
    tauto
  clear * - h223 u16 u19 u20 n4
  tauto
theorem res314 (c : ℕ → Prop) (h253 : (c 1)) (h26 : ¬ (c 1) ∨ ¬ (c 19) ∨ ¬ (c 20)) (h182 : ¬ (c 4) ∨ ¬ (c 15) ∨ ¬ (c 19) ∨ ¬ (c 60)) (h149 : (c 3) ∨ (c 20) ∨ (c 23) ∨ (c 60)) : ¬ (c 19) ∨ (c 3) ∨ ¬ (c 4) ∨ ¬ (c 15) ∨ (c 23) := by
  classical
  by_contra bad
  have n0 : (c 19) := by
    clear * - bad
    tauto
  have n1 : ¬ (c 3) := by
    clear * - bad
    tauto
  have n2 : (c 4) := by
    clear * - bad
    tauto
  have n3 : (c 15) := by
    clear * - bad
    tauto
  have n4 : ¬ (c 23) := by
    clear * - bad
    tauto
  have u0 : (c 1) := by
    clear * - h253
    tauto
  have u1 : ¬ (c 20) := by
    clear * - h26 u0 n0
    tauto
  have u2 : ¬ (c 60) := by
    clear * - h182 n2 n3 n0
    tauto
  clear * - h149 n1 u1 n4 u2
  tauto
theorem res327 (c : ℕ → Prop) (h253 : (c 1)) (h6 : ¬ (c 1) ∨ ¬ (c 6) ∨ ¬ (c 7)) (h8 : ¬ (c 1) ∨ ¬ (c 7) ∨ ¬ (c 8)) (h2 : ¬ (c 1) ∨ ¬ (c 2) ∨ ¬ (c 3)) (h91 : (c 2) ∨ (c 4) ∨ (c 6) ∨ (c 8)) (h95 : (c 2) ∨ (c 6) ∨ (c 8) ∨ (c 12)) (h126 : ¬ (c 3) ∨ ¬ (c 4) ∨ ¬ (c 7) ∨ ¬ (c 12)) : ¬ (c 7) ∨ ¬ (c 3) := by
  classical
  by_contra bad
  have n0 : (c 7) := by
    clear * - bad
    tauto
  have n1 : (c 3) := by
    clear * - bad
    tauto
  have u0 : (c 1) := by
    clear * - h253
    tauto
  have u1 : ¬ (c 6) := by
    clear * - h6 u0 n0
    tauto
  have u2 : ¬ (c 8) := by
    clear * - h8 u0 n0
    tauto
  have u3 : ¬ (c 2) := by
    clear * - h2 u0 n1
    tauto
  have u4 : (c 4) := by
    clear * - h91 u3 u1 u2
    tauto
  have u5 : (c 12) := by
    clear * - h95 u3 u1 u2
    tauto
  clear * - h126 n1 u4 n0 u5
  tauto
theorem res338 (c : ℕ → Prop) (h253 : (c 1)) (h127 : (c 3) ∨ (c 5) ∨ (c 8) ∨ (c 15)) (h269 : (c 13) ∨ (c 3) ∨ (c 5) ∨ (c 8)) (h18 : ¬ (c 1) ∨ ¬ (c 14) ∨ ¬ (c 15)) (h20 : ¬ (c 1) ∨ ¬ (c 15) ∨ ¬ (c 16)) (h16 : ¬ (c 1) ∨ ¬ (c 12) ∨ ¬ (c 13)) (h262 : (c 24) ∨ (c 3) ∨ (c 8) ∨ (c 14) ∨ (c 140)) (h125 : (c 3) ∨ (c 4) ∨ (c 7) ∨ (c 12)) (h34 : ¬ (c 1) ∨ ¬ (c 23) ∨ ¬ (c 24)) (h283 : ¬ (c 4) ∨ (c 3) ∨ (c 8) ∨ (c 70) ∨ (c 140)) (h314 : ¬ (c 19) ∨ (c 3) ∨ ¬ (c 4) ∨ ¬ (c 15) ∨ (c 23)) (h70 : ¬ (c 1) ∨ ¬ (c 69) ∨ ¬ (c 70)) (h145 : (c 3) ∨ (c 16) ∨ (c 19) ∨ (c 48)) (h153 : (c 3) ∨ (c 23) ∨ (c 26) ∨ (c 69)) (h118 : ¬ (c 2) ∨ ¬ (c 24) ∨ ¬ (c 26) ∨ ¬ (c 48)) (h97 : (c 2) ∨ (c 7) ∨ (c 9) ∨ (c 14)) (h99 : (c 2) ∨ (c 8) ∨ (c 10) ∨ (c 16)) (h12 : ¬ (c 1) ∨ ¬ (c 9) ∨ ¬ (c 10)) : (c 8) ∨ (c 3) ∨ (c 5) ∨ (c 7) ∨ (c 140) := by
  classical
  by_contra bad
  have n0 : ¬ (c 8) := by
    clear * - bad
    tauto
  have n1 : ¬ (c 3) := by
    clear * - bad
    tauto
  have n2 : ¬ (c 5) := by
    clear * - bad
    tauto
  have n3 : ¬ (c 7) := by
    clear * - bad
    tauto
  have n4 : ¬ (c 140) := by
    clear * - bad
    tauto
  have u0 : (c 1) := by
    clear * - h253
    tauto
  have u1 : (c 15) := by
    clear * - h127 n1 n2 n0
    tauto
  have u2 : (c 13) := by
    clear * - h269 n1 n2 n0
    tauto
  have u3 : ¬ (c 14) := by
    clear * - h18 u0 u1
    tauto
  have u4 : ¬ (c 16) := by
    clear * - h20 u0 u1
    tauto
  have u5 : ¬ (c 12) := by
    clear * - h16 u0 u2
    tauto
  have u6 : (c 24) := by
    clear * - h262 n1 n0 u3 n4
    tauto
  have u7 : (c 4) := by
    clear * - h125 n1 n3 u5
    tauto
  have u8 : ¬ (c 23) := by
    clear * - h34 u0 u6
    tauto
  have u9 : (c 70) := by
    clear * - h283 u7 n1 n0 n4
    tauto
  have u10 : ¬ (c 19) := by
    clear * - h314 n1 u7 u1 u8
    tauto
  have u11 : ¬ (c 69) := by
    clear * - h70 u0 u9
    tauto
  have u12 : (c 48) := by
    clear * - h145 n1 u4 u10
    tauto
  have u13 : (c 26) := by
    clear * - h153 n1 u8 u11
    tauto
  have u14 : ¬ (c 2) := by
    clear * - h118 u6 u13 u12
    tauto
  have u15 : (c 9) := by
    clear * - h97 u14 n3 u3
    tauto
  have u16 : (c 10) := by
    clear * - h99 u14 n0 u4
    tauto
  clear * - h12 u0 u15 u16
  tauto
theorem res341 (c : ℕ → Prop) (h253 : (c 1)) (h18 : ¬ (c 1) ∨ ¬ (c 14) ∨ ¬ (c 15)) (h20 : ¬ (c 1) ∨ ¬ (c 15) ∨ ¬ (c 16)) (h34 : ¬ (c 1) ∨ ¬ (c 23) ∨ ¬ (c 24)) (h4 : ¬ (c 1) ∨ ¬ (c 4) ∨ ¬ (c 5)) (h314 : ¬ (c 19) ∨ (c 3) ∨ ¬ (c 4) ∨ ¬ (c 15) ∨ (c 23)) (h145 : (c 3) ∨ (c 16) ∨ (c 19) ∨ (c 48)) (h118 : ¬ (c 2) ∨ ¬ (c 24) ∨ ¬ (c 26) ∨ ¬ (c 48)) (h153 : (c 3) ∨ (c 23) ∨ (c 26) ∨ (c 69)) (h70 : ¬ (c 1) ∨ ¬ (c 69) ∨ ¬ (c 70)) (h205 : (c 5) ∨ (c 14) ∨ (c 19) ∨ (c 70)) : ¬ (c 24) ∨ ¬ (c 2) ∨ (c 3) ∨ ¬ (c 4) ∨ ¬ (c 15) := by
  classical
  by_contra bad
  have n0 : (c 24) := by
    clear * - bad
    tauto
  have n1 : (c 2) := by
    clear * - bad
    tauto
  have n2 : ¬ (c 3) := by
    clear * - bad
    tauto
  have n3 : (c 4) := by
    clear * - bad
    tauto
  have n4 : (c 15) := by
    clear * - bad
    tauto
  have u0 : (c 1) := by
    clear * - h253
    tauto
  have u1 : ¬ (c 14) := by
    clear * - h18 u0 n4
    tauto
  have u2 : ¬ (c 16) := by
    clear * - h20 u0 n4
    tauto
  have u3 : ¬ (c 23) := by
    clear * - h34 u0 n0
    tauto
  have u4 : ¬ (c 5) := by
    clear * - h4 u0 n3
    tauto
  have u5 : ¬ (c 19) := by
    clear * - h314 n2 n3 n4 u3
    tauto
  have u6 : (c 48) := by
    clear * - h145 n2 u2 u5
    tauto
  have u7 : ¬ (c 26) := by
    clear * - h118 n1 n0 u6
    tauto
  have u8 : (c 69) := by
    clear * - h153 n2 u3 u7
    tauto
  have u9 : ¬ (c 70) := by
    clear * - h70 u0 u8
    tauto
  clear * - h205 u4 u1 u5 u9
  tauto
theorem res343 (c : ℕ → Prop) (h253 : (c 1)) (h137 : (c 3) ∨ (c 10) ∨ (c 13) ∨ (c 30)) (h199 : (c 5) ∨ (c 6) ∨ (c 11) ∨ (c 30)) (h14 : ¬ (c 1) ∨ ¬ (c 10) ∨ ¬ (c 11)) : (c 30) ∨ (c 3) ∨ (c 5) ∨ (c 6) ∨ (c 13) := by
  classical
  by_contra bad
  have n0 : ¬ (c 30) := by
    clear * - bad
    tauto
  have n1 : ¬ (c 3) := by
    clear * - bad
    tauto
  have n2 : ¬ (c 5) := by
    clear * - bad
    tauto
  have n3 : ¬ (c 6) := by
    clear * - bad
    tauto
  have n4 : ¬ (c 13) := by
    clear * - bad
    tauto
  have u0 : (c 1) := by
    clear * - h253
    tauto
  have u1 : (c 10) := by
    clear * - h137 n1 n4 n0
    tauto
  have u2 : (c 11) := by
    clear * - h199 n2 n3 n0
    tauto
  clear * - h14 u0 u1 u2
  tauto
theorem res344 (c : ℕ → Prop) (h253 : (c 1)) (h104 : ¬ (c 2) ∨ ¬ (c 10) ∨ ¬ (c 12) ∨ ¬ (c 20)) (h16 : ¬ (c 1) ∨ ¬ (c 12) ∨ ¬ (c 13)) (h217 : (c 6) ∨ (c 14) ∨ (c 20) ∨ (c 84)) (h229 : (c 7) ∨ (c 13) ∨ (c 20) ∨ (c 91)) (h147 : (c 3) ∨ (c 17) ∨ (c 20) ∨ (c 51)) (h76 : ¬ (c 1) ∨ ¬ (c 84) ∨ ¬ (c 85)) (h78 : ¬ (c 1) ∨ ¬ (c 90) ∨ ¬ (c 91)) (h64 : ¬ (c 1) ∨ ¬ (c 51) ∨ ¬ (c 52)) (h219 : (c 6) ∨ (c 15) ∨ (c 21) ∨ (c 90)) (h179 : (c 4) ∨ (c 13) ∨ (c 17) ∨ (c 52)) (h30 : ¬ (c 1) ∨ ¬ (c 21) ∨ ¬ (c 22)) (h4 : ¬ (c 1) ∨ ¬ (c 4) ∨ ¬ (c 5)) (h207 : (c 5) ∨ (c 17) ∨ (c 22) ∨ (c 85)) : ¬ (c 10) ∨ ¬ (c 2) ∨ (c 3) ∨ (c 6) ∨ (c 7) ∨ ¬ (c 12) ∨ (c 14) ∨ (c 15) ∨ (c 17) := by
  classical
  by_contra bad
  have n0 : (c 10) := by
    clear * - bad
    tauto
  have n1 : (c 2) := by
    clear * - bad
    tauto
  have n2 : ¬ (c 3) := by
    clear * - bad
    tauto
  have n3 : ¬ (c 6) := by
    clear * - bad
    tauto
  have n4 : ¬ (c 7) := by
    clear * - bad
    tauto
  have n5 : (c 12) := by
    clear * - bad
    tauto
  have n6 : ¬ (c 14) := by
    clear * - bad
    tauto
  have n7 : ¬ (c 15) := by
    clear * - bad
    tauto
  have n8 : ¬ (c 17) := by
    clear * - bad
    tauto
  have u0 : (c 1) := by
    clear * - h253
    tauto
  have u1 : ¬ (c 20) := by
    clear * - h104 n1 n0 n5
    tauto
  have u2 : ¬ (c 13) := by
    clear * - h16 u0 n5
    tauto
  have u3 : (c 84) := by
    clear * - h217 n3 n6 u1
    tauto
  have u4 : (c 91) := by
    clear * - h229 n4 u2 u1
    tauto
  have u5 : (c 51) := by
    clear * - h147 n2 n8 u1
    tauto
  have u6 : ¬ (c 85) := by
    clear * - h76 u0 u3
    tauto
  have u7 : ¬ (c 90) := by
    clear * - h78 u0 u4
    tauto
  have u8 : ¬ (c 52) := by
    clear * - h64 u0 u5
    tauto
  have u9 : (c 21) := by
    clear * - h219 n3 n7 u7
    tauto
  have u10 : (c 4) := by
    clear * - h179 u2 n8 u8
    tauto
  have u11 : ¬ (c 22) := by
    clear * - h30 u0 u9
    tauto
  have u12 : ¬ (c 5) := by
    clear * - h4 u0 u10
    tauto
  clear * - h207 u12 n8 u11 u6
  tauto
theorem res345 (c : ℕ → Prop) (h253 : (c 1)) (h16 : ¬ (c 1) ∨ ¬ (c 12) ∨ ¬ (c 13)) (h4 : ¬ (c 1) ∨ ¬ (c 4) ∨ ¬ (c 5)) (h343 : (c 30) ∨ (c 3) ∨ (c 5) ∨ (c 6) ∨ (c 13)) (h42 : ¬ (c 1) ∨ ¬ (c 29) ∨ ¬ (c 30)) (h209 : (c 5) ∨ (c 24) ∨ (c 29) ∨ (c 120)) (h341 : ¬ (c 24) ∨ ¬ (c 2) ∨ (c 3) ∨ ¬ (c 4) ∨ ¬ (c 15)) (h108 : ¬ (c 2) ∨ ¬ (c 12) ∨ ¬ (c 14) ∨ ¬ (c 24)) (h344 : ¬ (c 10) ∨ ¬ (c 2) ∨ (c 3) ∨ (c 6) ∨ (c 7) ∨ ¬ (c 12) ∨ (c 14) ∨ (c 15) ∨ (c 17)) (h131 : (c 3) ∨ (c 7) ∨ (c 10) ∨ (c 21)) (h28 : ¬ (c 1) ∨ ¬ (c 20) ∨ ¬ (c 21)) (h30 : ¬ (c 1) ∨ ¬ (c 21) ∨ ¬ (c 22)) (h217 : (c 6) ∨ (c 14) ∨ (c 20) ∨ (c 84)) (h207 : (c 5) ∨ (c 17) ∨ (c 22) ∨ (c 85)) (h76 : ¬ (c 1) ∨ ¬ (c 84) ∨ ¬ (c 85)) : ¬ (c 4) ∨ ¬ (c 2) ∨ (c 3) ∨ (c 6) ∨ (c 7) ∨ ¬ (c 12) ∨ (c 17) ∨ (c 120) := by
  classical
  by_contra bad
  have n0 : (c 4) := by
    clear * - bad
    tauto
  have n1 : (c 2) := by
    clear * - bad
    tauto
  have n2 : ¬ (c 3) := by
    clear * - bad
    tauto
  have n3 : ¬ (c 6) := by
    clear * - bad
    tauto
  have n4 : ¬ (c 7) := by
    clear * - bad
    tauto
  have n5 : (c 12) := by
    clear * - bad
    tauto
  have n6 : ¬ (c 17) := by
    clear * - bad
    tauto
  have n7 : ¬ (c 120) := by
    clear * - bad
    tauto
  have u0 : (c 1) := by
    clear * - h253
    tauto
  have u1 : ¬ (c 13) := by
    clear * - h16 u0 n5
    tauto
  have u2 : ¬ (c 5) := by
    clear * - h4 u0 n0
    tauto
  have u3 : (c 30) := by
    clear * - h343 n2 u2 n3 u1
    tauto
  have u4 : ¬ (c 29) := by
    clear * - h42 u0 u3
    tauto
  have u5 : (c 24) := by
    clear * - h209 u2 u4 n7
    tauto
  have u6 : ¬ (c 15) := by
    clear * - h341 u5 n1 n2 n0
    tauto
  have u7 : ¬ (c 14) := by
    clear * - h108 n1 n5 u5
    tauto
  have u8 : ¬ (c 10) := by
    clear * - h344 n1 n2 n3 n4 n5 u7 u6 n6
    tauto
  have u9 : (c 21) := by
    clear * - h131 n2 n4 u8
    tauto
  have u10 : ¬ (c 20) := by
    clear * - h28 u0 u9
    tauto
  have u11 : ¬ (c 22) := by
    clear * - h30 u0 u9
    tauto
  have u12 : (c 84) := by
    clear * - h217 n3 u7 u10
    tauto
  have u13 : (c 85) := by
    clear * - h207 u2 n6 u11
    tauto
  clear * - h76 u0 u12 u13
  tauto
theorem res353 (c : ℕ → Prop) (h253 : (c 1)) (h175 : (c 4) ∨ (c 9) ∨ (c 13) ∨ (c 36)) (h2 : ¬ (c 1) ∨ ¬ (c 2) ∨ ¬ (c 3)) (h327 : ¬ (c 7) ∨ ¬ (c 3)) (h48 : ¬ (c 1) ∨ ¬ (c 35) ∨ ¬ (c 36)) (h50 : ¬ (c 1) ∨ ¬ (c 36) ∨ ¬ (c 37)) (h97 : (c 2) ∨ (c 7) ∨ (c 9) ∨ (c 14)) (h121 : (c 2) ∨ (c 35) ∨ (c 37) ∨ (c 70)) (h18 : ¬ (c 1) ∨ ¬ (c 14) ∨ ¬ (c 15)) (h109 : (c 2) ∨ (c 13) ∨ (c 15) ∨ (c 26)) (h38 : ¬ (c 1) ∨ ¬ (c 25) ∨ ¬ (c 26)) (h278 : ¬ (c 10) ∨ (c 2) ∨ (c 4) ∨ (c 7) ∨ (c 9) ∨ ¬ (c 180)) (h93 : (c 2) ∨ (c 5) ∨ (c 7) ∨ (c 10)) (h206 : ¬ (c 5) ∨ ¬ (c 14) ∨ ¬ (c 19) ∨ ¬ (c 70)) (h239 : (c 9) ∨ (c 10) ∨ (c 19) ∨ (c 90)) (h181 : (c 4) ∨ (c 15) ∨ (c 19) ∨ (c 60)) (h78 : ¬ (c 1) ∨ ¬ (c 90) ∨ ¬ (c 91)) (h229 : (c 7) ∨ (c 13) ∨ (c 20) ∨ (c 91)) (h280 : (c 13) ∨ (c 2) ∨ (c 4) ∨ (c 7) ∨ (c 15) ∨ (c 84) ∨ (c 91)) (h150 : ¬ (c 3) ∨ ¬ (c 20) ∨ ¬ (c 23) ∨ ¬ (c 60)) (h218 : ¬ (c 6) ∨ ¬ (c 14) ∨ ¬ (c 20) ∨ ¬ (c 84)) (h115 : (c 2) ∨ (c 23) ∨ (c 25) ∨ (c 46)) (h211 : (c 6) ∨ (c 7) ∨ (c 13) ∨ (c 42)) (h58 : ¬ (c 1) ∨ ¬ (c 46) ∨ ¬ (c 47)) (h54 : ¬ (c 1) ∨ ¬ (c 41) ∨ ¬ (c 42)) (h223 : (c 6) ∨ (c 41) ∨ (c 47) ∨ (c 246)) : (c 4) ∨ ¬ (c 3) ∨ (c 9) ∨ (c 13) ∨ ¬ (c 180) ∨ (c 246) := by
  classical
  by_contra bad
  have n0 : ¬ (c 4) := by
    clear * - bad
    tauto
  have n1 : (c 3) := by
    clear * - bad
    tauto
  have n2 : ¬ (c 9) := by
    clear * - bad
    tauto
  have n3 : ¬ (c 13) := by
    clear * - bad
    tauto
  have n4 : (c 180) := by
    clear * - bad
    tauto
  have n5 : ¬ (c 246) := by
    clear * - bad
    tauto
  have u0 : (c 1) := by
    clear * - h253
    tauto
  have u1 : (c 36) := by
    clear * - h175 n0 n2 n3
    tauto
  have u2 : ¬ (c 2) := by
    clear * - h2 u0 n1
    tauto
  have u3 : ¬ (c 7) := by
    clear * - h327 n1
    tauto
  have u4 : ¬ (c 35) := by
    clear * - h48 u0 u1
    tauto
  have u5 : ¬ (c 37) := by
    clear * - h50 u0 u1
    tauto
  have u6 : (c 14) := by
    clear * - h97 u2 u3 n2
    tauto
  have u7 : (c 70) := by
    clear * - h121 u2 u4 u5
    tauto
  have u8 : ¬ (c 15) := by
    clear * - h18 u0 u6
    tauto
  have u9 : (c 26) := by
    clear * - h109 u2 n3 u8
    tauto
  have u10 : ¬ (c 25) := by
    clear * - h38 u0 u9
    tauto
  have u11 : ¬ (c 10) := by
    clear * - h278 u2 n0 u3 n2 n4
    tauto
  have u12 : (c 5) := by
    clear * - h93 u2 u3 u11
    tauto
  have u13 : ¬ (c 19) := by
    clear * - h206 u12 u6 u7
    tauto
  have u14 : (c 90) := by
    clear * - h239 n2 u11 u13
    tauto
  have u15 : (c 60) := by
    clear * - h181 n0 u8 u13
    tauto
  have u16 : ¬ (c 91) := by
    clear * - h78 u0 u14
    tauto
  have u17 : (c 20) := by
    clear * - h229 u3 n3 u16
    tauto
  have u18 : (c 84) := by
    clear * - h280 n3 u2 n0 u3 u8 u16
    tauto
  have u19 : ¬ (c 23) := by
    clear * - h150 n1 u17 u15
    tauto
  have u20 : ¬ (c 6) := by
    clear * - h218 u6 u17 u18
    tauto
  have u21 : (c 46) := by
    clear * - h115 u2 u19 u10
    tauto
  have u22 : (c 42) := by
    clear * - h211 u20 u3 n3
    tauto
  have u23 : ¬ (c 47) := by
    clear * - h58 u0 u21
    tauto
  have u24 : ¬ (c 41) := by
    clear * - h54 u0 u22
    tauto
  clear * - h223 u20 u24 u23 n5
  tauto
theorem res355 (c : ℕ → Prop) (h253 : (c 1)) (h2 : ¬ (c 1) ∨ ¬ (c 2) ∨ ¬ (c 3)) (h327 : ¬ (c 7) ∨ ¬ (c 3)) (h14 : ¬ (c 1) ∨ ¬ (c 10) ∨ ¬ (c 11)) (h97 : (c 2) ∨ (c 7) ∨ (c 9) ∨ (c 14)) (h101 : (c 2) ∨ (c 9) ∨ (c 11) ∨ (c 18)) (h18 : ¬ (c 1) ∨ ¬ (c 14) ∨ ¬ (c 15)) (h24 : ¬ (c 1) ∨ ¬ (c 17) ∨ ¬ (c 18)) (h111 : (c 2) ∨ (c 15) ∨ (c 17) ∨ (c 30)) (h138 : ¬ (c 3) ∨ ¬ (c 10) ∨ ¬ (c 13) ∨ ¬ (c 30)) : ¬ (c 10) ∨ ¬ (c 3) ∨ (c 9) ∨ ¬ (c 13) := by
  classical
  by_contra bad
  have n0 : (c 10) := by
    clear * - bad
    tauto
  have n1 : (c 3) := by
    clear * - bad
    tauto
  have n2 : ¬ (c 9) := by
    clear * - bad
    tauto
  have n3 : (c 13) := by
    clear * - bad
    tauto
  have u0 : (c 1) := by
    clear * - h253
    tauto
  have u1 : ¬ (c 2) := by
    clear * - h2 u0 n1
    tauto
  have u2 : ¬ (c 7) := by
    clear * - h327 n1
    tauto
  have u3 : ¬ (c 11) := by
    clear * - h14 u0 n0
    tauto
  have u4 : (c 14) := by
    clear * - h97 u1 u2 n2
    tauto
  have u5 : (c 18) := by
    clear * - h101 u1 n2 u3
    tauto
  have u6 : ¬ (c 15) := by
    clear * - h18 u0 u4
    tauto
  have u7 : ¬ (c 17) := by
    clear * - h24 u0 u5
    tauto
  have u8 : (c 30) := by
    clear * - h111 u1 u6 u7
    tauto
  clear * - h138 n1 n0 n3 u8
  tauto
theorem res365 (c : ℕ → Prop) (h253 : (c 1)) (h141 : (c 3) ∨ (c 12) ∨ (c 15) ∨ (c 36)) (h201 : (c 5) ∨ (c 7) ∨ (c 12) ∨ (c 35)) (h48 : ¬ (c 1) ∨ ¬ (c 35) ∨ ¬ (c 36)) : (c 12) ∨ (c 3) ∨ (c 5) ∨ (c 7) ∨ (c 15) := by
  classical
  by_contra bad
  have n0 : ¬ (c 12) := by
    clear * - bad
    tauto
  have n1 : ¬ (c 3) := by
    clear * - bad
    tauto
  have n2 : ¬ (c 5) := by
    clear * - bad
    tauto
  have n3 : ¬ (c 7) := by
    clear * - bad
    tauto
  have n4 : ¬ (c 15) := by
    clear * - bad
    tauto
  have u0 : (c 1) := by
    clear * - h253
    tauto
  have u1 : (c 36) := by
    clear * - h141 n1 n0 n4
    tauto
  have u2 : (c 35) := by
    clear * - h201 n2 n3 n0
    tauto
  clear * - h48 u0 u2 u1
  tauto
theorem res371 (c : ℕ → Prop) (h253 : (c 1)) (h4 : ¬ (c 1) ∨ ¬ (c 4) ∨ ¬ (c 5)) (h127 : (c 3) ∨ (c 5) ∨ (c 8) ∨ (c 15)) (h269 : (c 13) ∨ (c 3) ∨ (c 5) ∨ (c 8)) (h18 : ¬ (c 1) ∨ ¬ (c 14) ∨ ¬ (c 15)) (h20 : ¬ (c 1) ∨ ¬ (c 15) ∨ ¬ (c 16)) (h341 : ¬ (c 24) ∨ ¬ (c 2) ∨ (c 3) ∨ ¬ (c 4) ∨ ¬ (c 15)) (h213 : (c 6) ∨ (c 8) ∨ (c 14) ∨ (c 48)) (h133 : (c 3) ∨ (c 8) ∨ (c 11) ∨ (c 24)) (h106 : ¬ (c 2) ∨ ¬ (c 11) ∨ ¬ (c 13) ∨ ¬ (c 22)) (h221 : (c 6) ∨ (c 16) ∨ (c 22) ∨ (c 96)) (h60 : ¬ (c 1) ∨ ¬ (c 47) ∨ ¬ (c 48)) (h124 : ¬ (c 2) ∨ ¬ (c 48) ∨ ¬ (c 50) ∨ ¬ (c 96)) (h163 : (c 3) ∨ (c 47) ∨ (c 50) ∨ (c 141)) : (c 6) ∨ ¬ (c 2) ∨ (c 3) ∨ ¬ (c 4) ∨ (c 8) ∨ (c 141) := by
  classical
  by_contra bad
  have n0 : ¬ (c 6) := by
    clear * - bad
    tauto
  have n1 : (c 2) := by
    clear * - bad
    tauto
  have n2 : ¬ (c 3) := by
    clear * - bad
    tauto
  have n3 : (c 4) := by
    clear * - bad
    tauto
  have n4 : ¬ (c 8) := by
    clear * - bad
    tauto
  have n5 : ¬ (c 141) := by
    clear * - bad
    tauto
  have u0 : (c 1) := by
    clear * - h253
    tauto
  have u1 : ¬ (c 5) := by
    clear * - h4 u0 n3
    tauto
  have u2 : (c 15) := by
    clear * - h127 n2 u1 n4
    tauto
  have u3 : (c 13) := by
    clear * - h269 n2 u1 n4
    tauto
  have u4 : ¬ (c 14) := by
    clear * - h18 u0 u2
    tauto
  have u5 : ¬ (c 16) := by
    clear * - h20 u0 u2
    tauto
  have u6 : ¬ (c 24) := by
    clear * - h341 n1 n2 n3 u2
    tauto
  have u7 : (c 48) := by
    clear * - h213 n0 n4 u4
    tauto
  have u8 : (c 11) := by
    clear * - h133 n2 n4 u6
    tauto
  have u9 : ¬ (c 22) := by
    clear * - h106 n1 u8 u3
    tauto
  have u10 : (c 96) := by
    clear * - h221 n0 u5 u9
    tauto
  have u11 : ¬ (c 47) := by
    clear * - h60 u0 u7
    tauto
  have u12 : ¬ (c 50) := by
    clear * - h124 n1 u7 u10
    tauto
  clear * - h163 n2 u11 u12 n5
  tauto
theorem res372 (c : ℕ → Prop) (h253 : (c 1)) (h76 : ¬ (c 1) ∨ ¬ (c 84) ∨ ¬ (c 85)) (h4 : ¬ (c 1) ∨ ¬ (c 4) ∨ ¬ (c 5)) (h207 : (c 5) ∨ (c 17) ∨ (c 22) ∨ (c 85)) (h188 : ¬ (c 4) ∨ ¬ (c 21) ∨ ¬ (c 25) ∨ ¬ (c 84)) (h151 : (c 3) ∨ (c 22) ∨ (c 25) ∨ (c 66)) (h216 : ¬ (c 6) ∨ ¬ (c 11) ∨ ¬ (c 17) ∨ ¬ (c 66)) : ¬ (c 84) ∨ (c 3) ∨ ¬ (c 4) ∨ ¬ (c 6) ∨ ¬ (c 11) ∨ ¬ (c 21) ∨ (c 22) := by
  classical
  by_contra bad
  have n0 : (c 84) := by
    clear * - bad
    tauto
  have n1 : ¬ (c 3) := by
    clear * - bad
    tauto
  have n2 : (c 4) := by
    clear * - bad
    tauto
  have n3 : (c 6) := by
    clear * - bad
    tauto
  have n4 : (c 11) := by
    clear * - bad
    tauto
  have n5 : (c 21) := by
    clear * - bad
    tauto
  have n6 : ¬ (c 22) := by
    clear * - bad
    tauto
  have u0 : (c 1) := by
    clear * - h253
    tauto
  have u1 : ¬ (c 85) := by
    clear * - h76 u0 n0
    tauto
  have u2 : ¬ (c 5) := by
    clear * - h4 u0 n2
    tauto
  have u3 : (c 17) := by
    clear * - h207 u2 n6 u1
    tauto
  have u4 : ¬ (c 25) := by
    clear * - h188 n2 n5 n0
    tauto
  have u5 : (c 66) := by
    clear * - h151 n1 n6 u4
    tauto
  clear * - h216 n3 n4 u3 u5
  tauto
theorem res374 (c : ℕ → Prop) (h253 : (c 1)) (h40 : ¬ (c 1) ∨ ¬ (c 27) ∨ ¬ (c 28)) (h192 : ¬ (c 4) ∨ ¬ (c 27) ∨ ¬ (c 31) ∨ ¬ (c 108)) (h157 : (c 3) ∨ (c 28) ∨ (c 31) ∨ (c 84)) : ¬ (c 27) ∨ (c 3) ∨ ¬ (c 4) ∨ (c 84) ∨ ¬ (c 108) := by
  classical
  by_contra bad
  have n0 : (c 27) := by
    clear * - bad
    tauto
  have n1 : ¬ (c 3) := by
    clear * - bad
    tauto
  have n2 : (c 4) := by
    clear * - bad
    tauto
  have n3 : ¬ (c 84) := by
    clear * - bad
    tauto
  have n4 : (c 108) := by
    clear * - bad
    tauto
  have u0 : (c 1) := by
    clear * - h253
    tauto
  have u1 : ¬ (c 28) := by
    clear * - h40 u0 n0
    tauto
  have u2 : ¬ (c 31) := by
    clear * - h192 n2 n0 n4
    tauto
  clear * - h157 n1 u1 u2 n3
  tauto
theorem res375 (c : ℕ → Prop) (h253 : (c 1)) (h84 : ¬ (c 1) ∨ ¬ (c 140) ∨ ¬ (c 141)) (h4 : ¬ (c 1) ∨ ¬ (c 4) ∨ ¬ (c 5)) (h371 : (c 6) ∨ ¬ (c 2) ∨ (c 3) ∨ ¬ (c 4) ∨ (c 8) ∨ (c 141)) (h127 : (c 3) ∨ (c 5) ∨ (c 8) ∨ (c 15)) (h269 : (c 13) ∨ (c 3) ∨ (c 5) ∨ (c 8)) (h341 : ¬ (c 24) ∨ ¬ (c 2) ∨ (c 3) ∨ ¬ (c 4) ∨ ¬ (c 15)) (h16 : ¬ (c 1) ∨ ¬ (c 12) ∨ ¬ (c 13)) (h133 : (c 3) ∨ (c 8) ∨ (c 11) ∨ (c 24)) (h201 : (c 5) ∨ (c 7) ∨ (c 12) ∨ (c 35)) (h14 : ¬ (c 1) ∨ ¬ (c 10) ∨ ¬ (c 11)) (h106 : ¬ (c 2) ∨ ¬ (c 11) ∨ ¬ (c 13) ∨ ¬ (c 22)) (h48 : ¬ (c 1) ∨ ¬ (c 35) ∨ ¬ (c 36)) (h131 : (c 3) ∨ (c 7) ∨ (c 10) ∨ (c 21)) (h194 : ¬ (c 4) ∨ ¬ (c 35) ∨ ¬ (c 39) ∨ ¬ (c 140)) (h161 : (c 3) ∨ (c 36) ∨ (c 39) ∨ (c 108)) (h372 : ¬ (c 84) ∨ (c 3) ∨ ¬ (c 4) ∨ ¬ (c 6) ∨ ¬ (c 11) ∨ ¬ (c 21) ∨ (c 22)) (h374 : ¬ (c 27) ∨ (c 3) ∨ ¬ (c 4) ∨ (c 84) ∨ ¬ (c 108)) (h135 : (c 3) ∨ (c 9) ∨ (c 12) ∨ (c 27)) (h102 : ¬ (c 2) ∨ ¬ (c 9) ∨ ¬ (c 11) ∨ ¬ (c 18)) (h235 : (c 8) ∨ (c 10) ∨ (c 18) ∨ (c 80)) (h74 : ¬ (c 1) ∨ ¬ (c 80) ∨ ¬ (c 81)) (h155 : (c 3) ∨ (c 27) ∨ (c 30) ∨ (c 81)) (h42 : ¬ (c 1) ∨ ¬ (c 29) ∨ ¬ (c 30)) (h209 : (c 5) ∨ (c 24) ∨ (c 29) ∨ (c 120)) (h82 : ¬ (c 1) ∨ ¬ (c 119) ∨ ¬ (c 120)) (h231 : (c 7) ∨ (c 17) ∨ (c 24) ∨ (c 119)) (h112 : ¬ (c 2) ∨ ¬ (c 15) ∨ ¬ (c 17) ∨ ¬ (c 30)) : ¬ (c 4) ∨ ¬ (c 2) ∨ (c 3) ∨ (c 7) ∨ (c 8) ∨ ¬ (c 140) := by
  classical
  by_contra bad
  have n0 : (c 4) := by
    clear * - bad
    tauto
  have n1 : (c 2) := by
    clear * - bad
    tauto
  have n2 : ¬ (c 3) := by
    clear * - bad
    tauto
  have n3 : ¬ (c 7) := by
    clear * - bad
    tauto
  have n4 : ¬ (c 8) := by
    clear * - bad
    tauto
  have n5 : (c 140) := by
    clear * - bad
    tauto
  have u0 : (c 1) := by
    clear * - h253
    tauto
  have u1 : ¬ (c 141) := by
    clear * - h84 u0 n5
    tauto
  have u2 : ¬ (c 5) := by
    clear * - h4 u0 n0
    tauto
  have u3 : (c 6) := by
    clear * - h371 n1 n2 n0 n4 u1
    tauto
  have u4 : (c 15) := by
    clear * - h127 n2 u2 n4
    tauto
  have u5 : (c 13) := by
    clear * - h269 n2 u2 n4
    tauto
  have u6 : ¬ (c 24) := by
    clear * - h341 n1 n2 n0 u4
    tauto
  have u7 : ¬ (c 12) := by
    clear * - h16 u0 u5
    tauto
  have u8 : (c 11) := by
    clear * - h133 n2 n4 u6
    tauto
  have u9 : (c 35) := by
    clear * - h201 u2 n3 u7
    tauto
  have u10 : ¬ (c 10) := by
    clear * - h14 u0 u8
    tauto
  have u11 : ¬ (c 22) := by
    clear * - h106 n1 u8 u5
    tauto
  have u12 : ¬ (c 36) := by
    clear * - h48 u0 u9
    tauto
  have u13 : (c 21) := by
    clear * - h131 n2 n3 u10
    tauto
  have u14 : ¬ (c 39) := by
    clear * - h194 n0 u9 n5
    tauto
  have u15 : (c 108) := by
    clear * - h161 n2 u12 u14
    tauto
  have u16 : ¬ (c 84) := by
    clear * - h372 n2 n0 u3 u8 u13 u11
    tauto
  have u17 : ¬ (c 27) := by
    clear * - h374 n2 n0 u16 u15
    tauto
  have u18 : (c 9) := by
    clear * - h135 n2 u7 u17
    tauto
  have u19 : ¬ (c 18) := by
    clear * - h102 n1 u18 u8
    tauto
  have u20 : (c 80) := by
    clear * - h235 n4 u10 u19
    tauto
  have u21 : ¬ (c 81) := by
    clear * - h74 u0 u20
    tauto
  have u22 : (c 30) := by
    clear * - h155 n2 u17 u21
    tauto
  have u23 : ¬ (c 29) := by
    clear * - h42 u0 u22
    tauto
  have u24 : (c 120) := by
    clear * - h209 u2 u6 u23
    tauto
  have u25 : ¬ (c 119) := by
    clear * - h82 u0 u24
    tauto
  have u26 : (c 17) := by
    clear * - h231 n3 u6 u25
    tauto
  clear * - h112 n1 u4 u26 u22
  tauto
theorem res379 (c : ℕ → Prop) (h253 : (c 1)) (h4 : ¬ (c 1) ∨ ¬ (c 4) ∨ ¬ (c 5)) (h269 : (c 13) ∨ (c 3) ∨ (c 5) ∨ (c 8)) (h16 : ¬ (c 1) ∨ ¬ (c 12) ∨ ¬ (c 13)) (h95 : (c 2) ∨ (c 6) ∨ (c 8) ∨ (c 12)) (h371 : (c 6) ∨ ¬ (c 2) ∨ (c 3) ∨ ¬ (c 4) ∨ (c 8) ∨ (c 141)) : (c 8) ∨ (c 3) ∨ ¬ (c 4) ∨ (c 6) ∨ (c 141) := by
  classical
  by_contra bad
  have n0 : ¬ (c 8) := by
    clear * - bad
    tauto
  have n1 : ¬ (c 3) := by
    clear * - bad
    tauto
  have n2 : (c 4) := by
    clear * - bad
    tauto
  have n3 : ¬ (c 6) := by
    clear * - bad
    tauto
  have n4 : ¬ (c 141) := by
    clear * - bad
    tauto
  have u0 : (c 1) := by
    clear * - h253
    tauto
  have u1 : ¬ (c 5) := by
    clear * - h4 u0 n2
    tauto
  have u2 : (c 13) := by
    clear * - h269 n1 u1 n0
    tauto
  have u3 : ¬ (c 12) := by
    clear * - h16 u0 u2
    tauto
  have u4 : (c 2) := by
    clear * - h95 n3 n0 u3
    tauto
  clear * - h371 n3 u4 n1 n2 n0 n4
  tauto
theorem res380 (c : ℕ → Prop) (h253 : (c 1)) (h84 : ¬ (c 1) ∨ ¬ (c 140) ∨ ¬ (c 141)) (h4 : ¬ (c 1) ∨ ¬ (c 4) ∨ ¬ (c 5)) (h379 : (c 8) ∨ (c 3) ∨ ¬ (c 4) ∨ (c 6) ∨ (c 141)) (h8 : ¬ (c 1) ∨ ¬ (c 7) ∨ ¬ (c 8)) (h10 : ¬ (c 1) ∨ ¬ (c 8) ∨ ¬ (c 9)) (h291 : ¬ (c 4) ∨ (c 2) ∨ (c 3) ∨ ¬ (c 8) ∨ (c 119) ∨ (c 246)) (h93 : (c 2) ∨ (c 5) ∨ (c 7) ∨ (c 10)) (h97 : (c 2) ∨ (c 7) ∨ (c 9) ∨ (c 14)) (h82 : ¬ (c 1) ∨ ¬ (c 119) ∨ ¬ (c 120)) (h14 : ¬ (c 1) ∨ ¬ (c 10) ∨ ¬ (c 11)) (h18 : ¬ (c 1) ∨ ¬ (c 14) ∨ ¬ (c 15)) (h199 : (c 5) ∨ (c 6) ∨ (c 11) ∨ (c 30)) (h365 : (c 12) ∨ (c 3) ∨ (c 5) ∨ (c 7) ∨ (c 15)) (h42 : ¬ (c 1) ∨ ¬ (c 29) ∨ ¬ (c 30)) (h16 : ¬ (c 1) ∨ ¬ (c 12) ∨ ¬ (c 13)) (h209 : (c 5) ∨ (c 24) ∨ (c 29) ∨ (c 120)) (h211 : (c 6) ∨ (c 7) ∨ (c 13) ∨ (c 42)) (h34 : ¬ (c 1) ∨ ¬ (c 23) ∨ ¬ (c 24)) (h36 : ¬ (c 1) ∨ ¬ (c 24) ∨ ¬ (c 25)) (h54 : ¬ (c 1) ∨ ¬ (c 41) ∨ ¬ (c 42)) (h115 : (c 2) ∨ (c 23) ∨ (c 25) ∨ (c 46)) (h223 : (c 6) ∨ (c 41) ∨ (c 47) ∨ (c 246)) (h58 : ¬ (c 1) ∨ ¬ (c 46) ∨ ¬ (c 47)) : (c 2) ∨ (c 3) ∨ ¬ (c 4) ∨ (c 6) ∨ ¬ (c 140) ∨ (c 246) := by
  classical
  by_contra bad
  have n0 : ¬ (c 2) := by
    clear * - bad
    tauto
  have n1 : ¬ (c 3) := by
    clear * - bad
    tauto
  have n2 : (c 4) := by
    clear * - bad
    tauto
  have n3 : ¬ (c 6) := by
    clear * - bad
    tauto
  have n4 : (c 140) := by
    clear * - bad
    tauto
  have n5 : ¬ (c 246) := by
    clear * - bad
    tauto
  have u0 : (c 1) := by
    clear * - h253
    tauto
  have u1 : ¬ (c 141) := by
    clear * - h84 u0 n4
    tauto
  have u2 : ¬ (c 5) := by
    clear * - h4 u0 n2
    tauto
  have u3 : (c 8) := by
    clear * - h379 n1 n2 n3 u1
    tauto
  have u4 : ¬ (c 7) := by
    clear * - h8 u0 u3
    tauto
  have u5 : ¬ (c 9) := by
    clear * - h10 u0 u3
    tauto
  have u6 : (c 119) := by
    clear * - h291 n2 n0 n1 u3 n5
    tauto
  have u7 : (c 10) := by
    clear * - h93 n0 u2 u4
    tauto
  have u8 : (c 14) := by
    clear * - h97 n0 u4 u5
    tauto
  have u9 : ¬ (c 120) := by
    clear * - h82 u0 u6
    tauto
  have u10 : ¬ (c 11) := by
    clear * - h14 u0 u7
    tauto
  have u11 : ¬ (c 15) := by
    clear * - h18 u0 u8
    tauto
  have u12 : (c 30) := by
    clear * - h199 u2 n3 u10
    tauto
  have u13 : (c 12) := by
    clear * - h365 n1 u2 u4 u11
    tauto
  have u14 : ¬ (c 29) := by
    clear * - h42 u0 u12
    tauto
  have u15 : ¬ (c 13) := by
    clear * - h16 u0 u13
    tauto
  have u16 : (c 24) := by
    clear * - h209 u2 u14 u9
    tauto
  have u17 : (c 42) := by
    clear * - h211 n3 u4 u15
    tauto
  have u18 : ¬ (c 23) := by
    clear * - h34 u0 u16
    tauto
  have u19 : ¬ (c 25) := by
    clear * - h36 u0 u16
    tauto
  have u20 : ¬ (c 41) := by
    clear * - h54 u0 u17
    tauto
  have u21 : (c 46) := by
    clear * - h115 n0 u18 u19
    tauto
  have u22 : (c 47) := by
    clear * - h223 n3 u20 n5
    tauto
  clear * - h58 u0 u21 u22
  tauto
theorem res381 (c : ℕ → Prop) (h253 : (c 1)) (h84 : ¬ (c 1) ∨ ¬ (c 140) ∨ ¬ (c 141)) (h4 : ¬ (c 1) ∨ ¬ (c 4) ∨ ¬ (c 5)) (h379 : (c 8) ∨ (c 3) ∨ ¬ (c 4) ∨ (c 6) ∨ (c 141)) (h8 : ¬ (c 1) ∨ ¬ (c 7) ∨ ¬ (c 8)) (h10 : ¬ (c 1) ∨ ¬ (c 8) ∨ ¬ (c 9)) (h129 : (c 3) ∨ (c 6) ∨ (c 9) ∨ (c 18)) (h24 : ¬ (c 1) ∨ ¬ (c 17) ∨ ¬ (c 18)) (h231 : (c 7) ∨ (c 17) ∨ (c 24) ∨ (c 119)) (h82 : ¬ (c 1) ∨ ¬ (c 119) ∨ ¬ (c 120)) (h345 : ¬ (c 4) ∨ ¬ (c 2) ∨ (c 3) ∨ (c 6) ∨ (c 7) ∨ ¬ (c 12) ∨ (c 17) ∨ (c 120)) (h209 : (c 5) ∨ (c 24) ∨ (c 29) ∨ (c 120)) (h365 : (c 12) ∨ (c 3) ∨ (c 5) ∨ (c 7) ∨ (c 15)) (h42 : ¬ (c 1) ∨ ¬ (c 29) ∨ ¬ (c 30)) (h18 : ¬ (c 1) ∨ ¬ (c 14) ∨ ¬ (c 15)) (h199 : (c 5) ∨ (c 6) ∨ (c 11) ∨ (c 30)) (h14 : ¬ (c 1) ∨ ¬ (c 10) ∨ ¬ (c 11)) (h137 : (c 3) ∨ (c 10) ∨ (c 13) ∨ (c 30)) (h131 : (c 3) ∨ (c 7) ∨ (c 10) ∨ (c 21)) (h106 : ¬ (c 2) ∨ ¬ (c 11) ∨ ¬ (c 13) ∨ ¬ (c 22)) (h28 : ¬ (c 1) ∨ ¬ (c 20) ∨ ¬ (c 21)) (h207 : (c 5) ∨ (c 17) ∨ (c 22) ∨ (c 85)) (h217 : (c 6) ∨ (c 14) ∨ (c 20) ∨ (c 84)) (h76 : ¬ (c 1) ∨ ¬ (c 84) ∨ ¬ (c 85)) : (c 24) ∨ ¬ (c 2) ∨ (c 3) ∨ ¬ (c 4) ∨ (c 6) ∨ ¬ (c 140) := by
  classical
  by_contra bad
  have n0 : ¬ (c 24) := by
    clear * - bad
    tauto
  have n1 : (c 2) := by
    clear * - bad
    tauto
  have n2 : ¬ (c 3) := by
    clear * - bad
    tauto
  have n3 : (c 4) := by
    clear * - bad
    tauto
  have n4 : ¬ (c 6) := by
    clear * - bad
    tauto
  have n5 : (c 140) := by
    clear * - bad
    tauto
  have u0 : (c 1) := by
    clear * - h253
    tauto
  have u1 : ¬ (c 141) := by
    clear * - h84 u0 n5
    tauto
  have u2 : ¬ (c 5) := by
    clear * - h4 u0 n3
    tauto
  have u3 : (c 8) := by
    clear * - h379 n2 n3 n4 u1
    tauto
  have u4 : ¬ (c 7) := by
    clear * - h8 u0 u3
    tauto
  have u5 : ¬ (c 9) := by
    clear * - h10 u0 u3
    tauto
  have u6 : (c 18) := by
    clear * - h129 n2 n4 u5
    tauto
  have u7 : ¬ (c 17) := by
    clear * - h24 u0 u6
    tauto
  have u8 : (c 119) := by
    clear * - h231 u4 u7 n0
    tauto
  have u9 : ¬ (c 120) := by
    clear * - h82 u0 u8
    tauto
  have u10 : ¬ (c 12) := by
    clear * - h345 n3 n1 n2 n4 u4 u7 u9
    tauto
  have u11 : (c 29) := by
    clear * - h209 u2 n0 u9
    tauto
  have u12 : (c 15) := by
    clear * - h365 u10 n2 u2 u4
    tauto
  have u13 : ¬ (c 30) := by
    clear * - h42 u0 u11
    tauto
  have u14 : ¬ (c 14) := by
    clear * - h18 u0 u12
    tauto
  have u15 : (c 11) := by
    clear * - h199 u2 n4 u13
    tauto
  have u16 : ¬ (c 10) := by
    clear * - h14 u0 u15
    tauto
  have u17 : (c 13) := by
    clear * - h137 n2 u16 u13
    tauto
  have u18 : (c 21) := by
    clear * - h131 n2 u4 u16
    tauto
  have u19 : ¬ (c 22) := by
    clear * - h106 n1 u15 u17
    tauto
  have u20 : ¬ (c 20) := by
    clear * - h28 u0 u18
    tauto
  have u21 : (c 85) := by
    clear * - h207 u2 u7 u19
    tauto
  have u22 : (c 84) := by
    clear * - h217 n4 u14 u20
    tauto
  clear * - h76 u0 u22 u21
  tauto
theorem res382 (c : ℕ → Prop) (h253 : (c 1)) (h4 : ¬ (c 1) ∨ ¬ (c 4) ∨ ¬ (c 5)) (h84 : ¬ (c 1) ∨ ¬ (c 140) ∨ ¬ (c 141)) (h379 : (c 8) ∨ (c 3) ∨ ¬ (c 4) ∨ (c 6) ∨ (c 141)) (h8 : ¬ (c 1) ∨ ¬ (c 7) ∨ ¬ (c 8)) (h10 : ¬ (c 1) ∨ ¬ (c 8) ∨ ¬ (c 9)) (h129 : (c 3) ∨ (c 6) ∨ (c 9) ∨ (c 18)) (h24 : ¬ (c 1) ∨ ¬ (c 17) ∨ ¬ (c 18)) (h380 : (c 2) ∨ (c 3) ∨ ¬ (c 4) ∨ (c 6) ∨ ¬ (c 140) ∨ (c 246)) (h381 : (c 24) ∨ ¬ (c 2) ∨ (c 3) ∨ ¬ (c 4) ∨ (c 6) ∨ ¬ (c 140)) (h341 : ¬ (c 24) ∨ ¬ (c 2) ∨ (c 3) ∨ ¬ (c 4) ∨ ¬ (c 15)) (h365 : (c 12) ∨ (c 3) ∨ (c 5) ∨ (c 7) ∨ (c 15)) (h108 : ¬ (c 2) ∨ ¬ (c 12) ∨ ¬ (c 14) ∨ ¬ (c 24)) (h344 : ¬ (c 10) ∨ ¬ (c 2) ∨ (c 3) ∨ (c 6) ∨ (c 7) ∨ ¬ (c 12) ∨ (c 14) ∨ (c 15) ∨ (c 17)) (h131 : (c 3) ∨ (c 7) ∨ (c 10) ∨ (c 21)) (h28 : ¬ (c 1) ∨ ¬ (c 20) ∨ ¬ (c 21)) (h30 : ¬ (c 1) ∨ ¬ (c 21) ∨ ¬ (c 22)) (h217 : (c 6) ∨ (c 14) ∨ (c 20) ∨ (c 84)) (h207 : (c 5) ∨ (c 17) ∨ (c 22) ∨ (c 85)) (h76 : ¬ (c 1) ∨ ¬ (c 84) ∨ ¬ (c 85)) : (c 6) ∨ (c 3) ∨ ¬ (c 4) ∨ ¬ (c 140) ∨ (c 246) := by
  classical
  by_contra bad
  have n0 : ¬ (c 6) := by
    clear * - bad
    tauto
  have n1 : ¬ (c 3) := by
    clear * - bad
    tauto
  have n2 : (c 4) := by
    clear * - bad
    tauto
  have n3 : (c 140) := by
    clear * - bad
    tauto
  have n4 : ¬ (c 246) := by
    clear * - bad
    tauto
  have u0 : (c 1) := by
    clear * - h253
    tauto
  have u1 : ¬ (c 5) := by
    clear * - h4 u0 n2
    tauto
  have u2 : ¬ (c 141) := by
    clear * - h84 u0 n3
    tauto
  have u3 : (c 8) := by
    clear * - h379 n1 n2 n0 u2
    tauto
  have u4 : ¬ (c 7) := by
    clear * - h8 u0 u3
    tauto
  have u5 : ¬ (c 9) := by
    clear * - h10 u0 u3
    tauto
  have u6 : (c 18) := by
    clear * - h129 n1 n0 u5
    tauto
  have u7 : ¬ (c 17) := by
    clear * - h24 u0 u6
    tauto
  have u8 : (c 2) := by
    clear * - h380 n1 n2 n0 n3 n4
    tauto
  have u9 : (c 24) := by
    clear * - h381 u8 n1 n2 n0 n3
    tauto
  have u10 : ¬ (c 15) := by
    clear * - h341 u9 u8 n1 n2
    tauto
  have u11 : (c 12) := by
    clear * - h365 n1 u1 u4 u10
    tauto
  have u12 : ¬ (c 14) := by
    clear * - h108 u8 u11 u9
    tauto
  have u13 : ¬ (c 10) := by
    clear * - h344 u8 n1 n0 u4 u11 u12 u10 u7
    tauto
  have u14 : (c 21) := by
    clear * - h131 n1 u4 u13
    tauto
  have u15 : ¬ (c 20) := by
    clear * - h28 u0 u14
    tauto
  have u16 : ¬ (c 22) := by
    clear * - h30 u0 u14
    tauto
  have u17 : (c 84) := by
    clear * - h217 n0 u12 u15
    tauto
  have u18 : (c 85) := by
    clear * - h207 u1 u7 u16
    tauto
  clear * - h76 u0 u17 u18
  tauto
theorem res383 (c : ℕ → Prop) (h253 : (c 1)) (h8 : ¬ (c 1) ∨ ¬ (c 7) ∨ ¬ (c 8)) (h10 : ¬ (c 1) ∨ ¬ (c 8) ∨ ¬ (c 9)) (h4 : ¬ (c 1) ∨ ¬ (c 4) ∨ ¬ (c 5)) (h382 : (c 6) ∨ (c 3) ∨ ¬ (c 4) ∨ ¬ (c 140) ∨ (c 246)) (h92 : ¬ (c 2) ∨ ¬ (c 4) ∨ ¬ (c 6) ∨ ¬ (c 8)) (h291 : ¬ (c 4) ∨ (c 2) ∨ (c 3) ∨ ¬ (c 8) ∨ (c 119) ∨ (c 246)) (h93 : (c 2) ∨ (c 5) ∨ (c 7) ∨ (c 10)) (h97 : (c 2) ∨ (c 7) ∨ (c 9) ∨ (c 14)) (h82 : ¬ (c 1) ∨ ¬ (c 119) ∨ ¬ (c 120)) (h14 : ¬ (c 1) ∨ ¬ (c 10) ∨ ¬ (c 11)) (h170 : ¬ (c 4) ∨ ¬ (c 6) ∨ ¬ (c 10) ∨ ¬ (c 24)) (h18 : ¬ (c 1) ∨ ¬ (c 14) ∨ ¬ (c 15)) (h101 : (c 2) ∨ (c 9) ∨ (c 11) ∨ (c 18)) (h209 : (c 5) ∨ (c 24) ∨ (c 29) ∨ (c 120)) (h24 : ¬ (c 1) ∨ ¬ (c 17) ∨ ¬ (c 18)) (h42 : ¬ (c 1) ∨ ¬ (c 29) ∨ ¬ (c 30)) (h111 : (c 2) ∨ (c 15) ∨ (c 17) ∨ (c 30)) : ¬ (c 8) ∨ (c 3) ∨ ¬ (c 4) ∨ ¬ (c 140) ∨ (c 246) := by
  classical
  by_contra bad
  have n0 : (c 8) := by
    clear * - bad
    tauto
  have n1 : ¬ (c 3) := by
    clear * - bad
    tauto
  have n2 : (c 4) := by
    clear * - bad
    tauto
  have n3 : (c 140) := by
    clear * - bad
    tauto
  have n4 : ¬ (c 246) := by
    clear * - bad
    tauto
  have u0 : (c 1) := by
    clear * - h253
    tauto
  have u1 : ¬ (c 7) := by
    clear * - h8 u0 n0
    tauto
  have u2 : ¬ (c 9) := by
    clear * - h10 u0 n0
    tauto
  have u3 : ¬ (c 5) := by
    clear * - h4 u0 n2
    tauto
  have u4 : (c 6) := by
    clear * - h382 n1 n2 n3 n4
    tauto
  have u5 : ¬ (c 2) := by
    clear * - h92 n2 u4 n0
    tauto
  have u6 : (c 119) := by
    clear * - h291 n2 u5 n1 n0 n4
    tauto
  have u7 : (c 10) := by
    clear * - h93 u5 u3 u1
    tauto
  have u8 : (c 14) := by
    clear * - h97 u5 u1 u2
    tauto
  have u9 : ¬ (c 120) := by
    clear * - h82 u0 u6
    tauto
  have u10 : ¬ (c 11) := by
    clear * - h14 u0 u7
    tauto
  have u11 : ¬ (c 24) := by
    clear * - h170 n2 u4 u7
    tauto
  have u12 : ¬ (c 15) := by
    clear * - h18 u0 u8
    tauto
  have u13 : (c 18) := by
    clear * - h101 u5 u2 u10
    tauto
  have u14 : (c 29) := by
    clear * - h209 u3 u11 u9
    tauto
  have u15 : ¬ (c 17) := by
    clear * - h24 u0 u13
    tauto
  have u16 : ¬ (c 30) := by
    clear * - h42 u0 u14
    tauto
  clear * - h111 u5 u12 u15 u16
  tauto
theorem res384 (c : ℕ → Prop) (h253 : (c 1)) (h84 : ¬ (c 1) ∨ ¬ (c 140) ∨ ¬ (c 141)) (h4 : ¬ (c 1) ∨ ¬ (c 4) ∨ ¬ (c 5)) (h383 : ¬ (c 8) ∨ (c 3) ∨ ¬ (c 4) ∨ ¬ (c 140) ∨ (c 246)) (h127 : (c 3) ∨ (c 5) ∨ (c 8) ∨ (c 15)) (h379 : (c 8) ∨ (c 3) ∨ ¬ (c 4) ∨ (c 6) ∨ (c 141)) (h18 : ¬ (c 1) ∨ ¬ (c 14) ∨ ¬ (c 15)) (h20 : ¬ (c 1) ∨ ¬ (c 15) ∨ ¬ (c 16)) (h6 : ¬ (c 1) ∨ ¬ (c 6) ∨ ¬ (c 7)) (h375 : ¬ (c 4) ∨ ¬ (c 2) ∨ (c 3) ∨ (c 7) ∨ (c 8) ∨ ¬ (c 140)) (h99 : (c 2) ∨ (c 8) ∨ (c 10) ∨ (c 16)) (h97 : (c 2) ∨ (c 7) ∨ (c 9) ∨ (c 14)) (h12 : ¬ (c 1) ∨ ¬ (c 9) ∨ ¬ (c 10)) : ¬ (c 140) ∨ (c 3) ∨ ¬ (c 4) ∨ (c 246) := by
  classical
  by_contra bad
  have n0 : (c 140) := by
    clear * - bad
    tauto
  have n1 : ¬ (c 3) := by
    clear * - bad
    tauto
  have n2 : (c 4) := by
    clear * - bad
    tauto
  have n3 : ¬ (c 246) := by
    clear * - bad
    tauto
  have u0 : (c 1) := by
    clear * - h253
    tauto
  have u1 : ¬ (c 141) := by
    clear * - h84 u0 n0
    tauto
  have u2 : ¬ (c 5) := by
    clear * - h4 u0 n2
    tauto
  have u3 : ¬ (c 8) := by
    clear * - h383 n1 n2 n0 n3
    tauto
  have u4 : (c 15) := by
    clear * - h127 n1 u2 u3
    tauto
  have u5 : (c 6) := by
    clear * - h379 u3 n1 n2 u1
    tauto
  have u6 : ¬ (c 14) := by
    clear * - h18 u0 u4
    tauto
  have u7 : ¬ (c 16) := by
    clear * - h20 u0 u4
    tauto
  have u8 : ¬ (c 7) := by
    clear * - h6 u0 u5
    tauto
  have u9 : ¬ (c 2) := by
    clear * - h375 n2 n1 u8 u3 n0
    tauto
  have u10 : (c 10) := by
    clear * - h99 u9 u3 u7
    tauto
  have u11 : (c 9) := by
    clear * - h97 u9 u8 u6
    tauto
  clear * - h12 u0 u11 u10
  tauto
theorem res386 (c : ℕ → Prop) (h253 : (c 1)) (h384 : ¬ (c 140) ∨ (c 3) ∨ ¬ (c 4) ∨ (c 246)) (h4 : ¬ (c 1) ∨ ¬ (c 4) ∨ ¬ (c 5)) (h338 : (c 8) ∨ (c 3) ∨ (c 5) ∨ (c 7) ∨ (c 140)) (h93 : (c 2) ∨ (c 5) ∨ (c 7) ∨ (c 10)) (h10 : ¬ (c 1) ∨ ¬ (c 8) ∨ ¬ (c 9)) (h14 : ¬ (c 1) ∨ ¬ (c 10) ∨ ¬ (c 11)) (h97 : (c 2) ∨ (c 7) ∨ (c 9) ∨ (c 14)) (h101 : (c 2) ∨ (c 9) ∨ (c 11) ∨ (c 18)) (h18 : ¬ (c 1) ∨ ¬ (c 14) ∨ ¬ (c 15)) (h24 : ¬ (c 1) ∨ ¬ (c 17) ∨ ¬ (c 18)) (h365 : (c 12) ∨ (c 3) ∨ (c 5) ∨ (c 7) ∨ (c 15)) (h111 : (c 2) ∨ (c 15) ∨ (c 17) ∨ (c 30)) (h16 : ¬ (c 1) ∨ ¬ (c 12) ∨ ¬ (c 13)) (h42 : ¬ (c 1) ∨ ¬ (c 29) ∨ ¬ (c 30)) (h105 : (c 2) ∨ (c 11) ∨ (c 13) ∨ (c 22)) (h109 : (c 2) ∨ (c 13) ∨ (c 15) ∨ (c 26)) (h32 : ¬ (c 1) ∨ ¬ (c 22) ∨ ¬ (c 23)) (h38 : ¬ (c 1) ∨ ¬ (c 25) ∨ ¬ (c 26)) (h115 : (c 2) ∨ (c 23) ∨ (c 25) ∨ (c 46)) (h58 : ¬ (c 1) ∨ ¬ (c 46) ∨ ¬ (c 47)) (h291 : ¬ (c 4) ∨ (c 2) ∨ (c 3) ∨ ¬ (c 8) ∨ (c 119) ∨ (c 246)) (h82 : ¬ (c 1) ∨ ¬ (c 119) ∨ ¬ (c 120)) (h209 : (c 5) ∨ (c 24) ∨ (c 29) ∨ (c 120)) (h170 : ¬ (c 4) ∨ ¬ (c 6) ∨ ¬ (c 10) ∨ ¬ (c 24)) (h223 : (c 6) ∨ (c 41) ∨ (c 47) ∨ (c 246)) (h211 : (c 6) ∨ (c 7) ∨ (c 13) ∨ (c 42)) (h54 : ¬ (c 1) ∨ ¬ (c 41) ∨ ¬ (c 42)) : (c 2) ∨ (c 3) ∨ ¬ (c 4) ∨ (c 7) ∨ (c 246) := by
  classical
  by_contra bad
  have n0 : ¬ (c 2) := by
    clear * - bad
    tauto
  have n1 : ¬ (c 3) := by
    clear * - bad
    tauto
  have n2 : (c 4) := by
    clear * - bad
    tauto
  have n3 : ¬ (c 7) := by
    clear * - bad
    tauto
  have n4 : ¬ (c 246) := by
    clear * - bad
    tauto
  have u0 : (c 1) := by
    clear * - h253
    tauto
  have u1 : ¬ (c 140) := by
    clear * - h384 n1 n2 n4
    tauto
  have u2 : ¬ (c 5) := by
    clear * - h4 u0 n2
    tauto
  have u3 : (c 8) := by
    clear * - h338 n1 u2 n3 u1
    tauto
  have u4 : (c 10) := by
    clear * - h93 n0 u2 n3
    tauto
  have u5 : ¬ (c 9) := by
    clear * - h10 u0 u3
    tauto
  have u6 : ¬ (c 11) := by
    clear * - h14 u0 u4
    tauto
  have u7 : (c 14) := by
    clear * - h97 n0 n3 u5
    tauto
  have u8 : (c 18) := by
    clear * - h101 n0 u5 u6
    tauto
  have u9 : ¬ (c 15) := by
    clear * - h18 u0 u7
    tauto
  have u10 : ¬ (c 17) := by
    clear * - h24 u0 u8
    tauto
  have u11 : (c 12) := by
    clear * - h365 n1 u2 n3 u9
    tauto
  have u12 : (c 30) := by
    clear * - h111 n0 u9 u10
    tauto
  have u13 : ¬ (c 13) := by
    clear * - h16 u0 u11
    tauto
  have u14 : ¬ (c 29) := by
    clear * - h42 u0 u12
    tauto
  have u15 : (c 22) := by
    clear * - h105 n0 u6 u13
    tauto
  have u16 : (c 26) := by
    clear * - h109 n0 u13 u9
    tauto
  have u17 : ¬ (c 23) := by
    clear * - h32 u0 u15
    tauto
  have u18 : ¬ (c 25) := by
    clear * - h38 u0 u16
    tauto
  have u19 : (c 46) := by
    clear * - h115 n0 u17 u18
    tauto
  have u20 : ¬ (c 47) := by
    clear * - h58 u0 u19
    tauto
  have u21 : (c 119) := by
    clear * - h291 n2 n0 n1 u3 n4
    tauto
  have u22 : ¬ (c 120) := by
    clear * - h82 u0 u21
    tauto
  have u23 : (c 24) := by
    clear * - h209 u2 u14 u22
    tauto
  have u24 : ¬ (c 6) := by
    clear * - h170 n2 u4 u23
    tauto
  have u25 : (c 41) := by
    clear * - h223 u24 u20 n4
    tauto
  have u26 : (c 42) := by
    clear * - h211 u24 n3 u13
    tauto
  clear * - h54 u0 u25 u26
  tauto
theorem res387 (c : ℕ → Prop) (h253 : (c 1)) (h18 : ¬ (c 1) ∨ ¬ (c 14) ∨ ¬ (c 15)) (h365 : (c 12) ∨ (c 3) ∨ (c 5) ∨ (c 7) ∨ (c 15)) (h96 : ¬ (c 2) ∨ ¬ (c 6) ∨ ¬ (c 8) ∨ ¬ (c 12)) (h108 : ¬ (c 2) ∨ ¬ (c 12) ∨ ¬ (c 14) ∨ ¬ (c 24)) (h231 : (c 7) ∨ (c 17) ∨ (c 24) ∨ (c 119)) (h82 : ¬ (c 1) ∨ ¬ (c 119) ∨ ¬ (c 120)) (h209 : (c 5) ∨ (c 24) ∨ (c 29) ∨ (c 120)) (h345 : ¬ (c 4) ∨ ¬ (c 2) ∨ (c 3) ∨ (c 6) ∨ (c 7) ∨ ¬ (c 12) ∨ (c 17) ∨ (c 120)) (h42 : ¬ (c 1) ∨ ¬ (c 29) ∨ ¬ (c 30)) (h169 : (c 4) ∨ (c 6) ∨ (c 10) ∨ (c 24)) (h199 : (c 5) ∨ (c 6) ∨ (c 11) ∨ (c 30)) (h14 : ¬ (c 1) ∨ ¬ (c 10) ∨ ¬ (c 11)) : ¬ (c 14) ∨ ¬ (c 2) ∨ (c 3) ∨ (c 5) ∨ (c 7) ∨ ¬ (c 8) ∨ (c 17) := by
  classical
  by_contra bad
  have n0 : (c 14) := by
    clear * - bad
    tauto
  have n1 : (c 2) := by
    clear * - bad
    tauto
  have n2 : ¬ (c 3) := by
    clear * - bad
    tauto
  have n3 : ¬ (c 5) := by
    clear * - bad
    tauto
  have n4 : ¬ (c 7) := by
    clear * - bad
    tauto
  have n5 : (c 8) := by
    clear * - bad
    tauto
  have n6 : ¬ (c 17) := by
    clear * - bad
    tauto
  have u0 : (c 1) := by
    clear * - h253
    tauto
  have u1 : ¬ (c 15) := by
    clear * - h18 u0 n0
    tauto
  have u2 : (c 12) := by
    clear * - h365 n2 n3 n4 u1
    tauto
  have u3 : ¬ (c 6) := by
    clear * - h96 n1 n5 u2
    tauto
  have u4 : ¬ (c 24) := by
    clear * - h108 n1 u2 n0
    tauto
  have u5 : (c 119) := by
    clear * - h231 n4 n6 u4
    tauto
  have u6 : ¬ (c 120) := by
    clear * - h82 u0 u5
    tauto
  have u7 : (c 29) := by
    clear * - h209 n3 u4 u6
    tauto
  have u8 : ¬ (c 4) := by
    clear * - h345 n1 n2 u3 n4 u2 n6 u6
    tauto
  have u9 : ¬ (c 30) := by
    clear * - h42 u0 u7
    tauto
  have u10 : (c 10) := by
    clear * - h169 u8 u3 u4
    tauto
  have u11 : (c 11) := by
    clear * - h199 n3 u3 u9
    tauto
  clear * - h14 u0 u10 u11
  tauto
theorem res388 (c : ℕ → Prop) (h253 : (c 1)) (h365 : (c 12) ∨ (c 3) ∨ (c 5) ∨ (c 7) ∨ (c 15)) (h16 : ¬ (c 1) ∨ ¬ (c 12) ∨ ¬ (c 13)) (h104 : ¬ (c 2) ∨ ¬ (c 10) ∨ ¬ (c 12) ∨ ¬ (c 20)) (h229 : (c 7) ∨ (c 13) ∨ (c 20) ∨ (c 91)) (h217 : (c 6) ∨ (c 14) ∨ (c 20) ∨ (c 84)) (h78 : ¬ (c 1) ∨ ¬ (c 90) ∨ ¬ (c 91)) (h76 : ¬ (c 1) ∨ ¬ (c 84) ∨ ¬ (c 85)) (h219 : (c 6) ∨ (c 15) ∨ (c 21) ∨ (c 90)) (h207 : (c 5) ∨ (c 17) ∨ (c 22) ∨ (c 85)) (h30 : ¬ (c 1) ∨ ¬ (c 21) ∨ ¬ (c 22)) : (c 15) ∨ ¬ (c 2) ∨ (c 3) ∨ (c 5) ∨ (c 6) ∨ (c 7) ∨ ¬ (c 10) ∨ (c 14) ∨ (c 17) := by
  classical
  by_contra bad
  have n0 : ¬ (c 15) := by
    clear * - bad
    tauto
  have n1 : (c 2) := by
    clear * - bad
    tauto
  have n2 : ¬ (c 3) := by
    clear * - bad
    tauto
  have n3 : ¬ (c 5) := by
    clear * - bad
    tauto
  have n4 : ¬ (c 6) := by
    clear * - bad
    tauto
  have n5 : ¬ (c 7) := by
    clear * - bad
    tauto
  have n6 : (c 10) := by
    clear * - bad
    tauto
  have n7 : ¬ (c 14) := by
    clear * - bad
    tauto
  have n8 : ¬ (c 17) := by
    clear * - bad
    tauto
  have u0 : (c 1) := by
    clear * - h253
    tauto
  have u1 : (c 12) := by
    clear * - h365 n2 n3 n5 n0
    tauto
  have u2 : ¬ (c 13) := by
    clear * - h16 u0 u1
    tauto
  have u3 : ¬ (c 20) := by
    clear * - h104 n1 n6 u1
    tauto
  have u4 : (c 91) := by
    clear * - h229 n5 u2 u3
    tauto
  have u5 : (c 84) := by
    clear * - h217 n4 n7 u3
    tauto
  have u6 : ¬ (c 90) := by
    clear * - h78 u0 u4
    tauto
  have u7 : ¬ (c 85) := by
    clear * - h76 u0 u5
    tauto
  have u8 : (c 21) := by
    clear * - h219 n4 n0 u6
    tauto
  have u9 : (c 22) := by
    clear * - h207 n3 n8 u7
    tauto
  clear * - h30 u0 u8 u9
  tauto
theorem res389 (c : ℕ → Prop) (h253 : (c 1)) (h4 : ¬ (c 1) ∨ ¬ (c 4) ∨ ¬ (c 5)) (h14 : ¬ (c 1) ∨ ¬ (c 10) ∨ ¬ (c 11)) (h388 : (c 15) ∨ ¬ (c 2) ∨ (c 3) ∨ (c 5) ∨ (c 6) ∨ (c 7) ∨ ¬ (c 10) ∨ (c 14) ∨ (c 17)) (h199 : (c 5) ∨ (c 6) ∨ (c 11) ∨ (c 30)) (h42 : ¬ (c 1) ∨ ¬ (c 29) ∨ ¬ (c 30)) (h341 : ¬ (c 24) ∨ ¬ (c 2) ∨ (c 3) ∨ ¬ (c 4) ∨ ¬ (c 15)) (h231 : (c 7) ∨ (c 17) ∨ (c 24) ∨ (c 119)) (h209 : (c 5) ∨ (c 24) ∨ (c 29) ∨ (c 120)) (h82 : ¬ (c 1) ∨ ¬ (c 119) ∨ ¬ (c 120)) : ¬ (c 10) ∨ ¬ (c 2) ∨ (c 3) ∨ ¬ (c 4) ∨ (c 6) ∨ (c 7) ∨ (c 14) ∨ (c 17) := by
  classical
  by_contra bad
  have n0 : (c 10) := by
    clear * - bad
    tauto
  have n1 : (c 2) := by
    clear * - bad
    tauto
  have n2 : ¬ (c 3) := by
    clear * - bad
    tauto
  have n3 : (c 4) := by
    clear * - bad
    tauto
  have n4 : ¬ (c 6) := by
    clear * - bad
    tauto
  have n5 : ¬ (c 7) := by
    clear * - bad
    tauto
  have n6 : ¬ (c 14) := by
    clear * - bad
    tauto
  have n7 : ¬ (c 17) := by
    clear * - bad
    tauto
  have u0 : (c 1) := by
    clear * - h253
    tauto
  have u1 : ¬ (c 5) := by
    clear * - h4 u0 n3
    tauto
  have u2 : ¬ (c 11) := by
    clear * - h14 u0 n0
    tauto
  have u3 : (c 15) := by
    clear * - h388 n1 n2 u1 n4 n5 n0 n6 n7
    tauto
  have u4 : (c 30) := by
    clear * - h199 u1 n4 u2
    tauto
  have u5 : ¬ (c 29) := by
    clear * - h42 u0 u4
    tauto
  have u6 : ¬ (c 24) := by
    clear * - h341 n1 n2 n3 u3
    tauto
  have u7 : (c 119) := by
    clear * - h231 n5 n7 u6
    tauto
  have u8 : (c 120) := by
    clear * - h209 u1 u6 u5
    tauto
  clear * - h82 u0 u7 u8
  tauto
theorem res391 (c : ℕ → Prop) (h253 : (c 1)) (h10 : ¬ (c 1) ∨ ¬ (c 8) ∨ ¬ (c 9)) (h125 : (c 3) ∨ (c 4) ∨ (c 7) ∨ (c 12)) (h16 : ¬ (c 1) ∨ ¬ (c 12) ∨ ¬ (c 13)) (h96 : ¬ (c 2) ∨ ¬ (c 6) ∨ ¬ (c 8) ∨ ¬ (c 12)) (h129 : (c 3) ∨ (c 6) ∨ (c 9) ∨ (c 18)) (h24 : ¬ (c 1) ∨ ¬ (c 17) ∨ ¬ (c 18)) (h179 : (c 4) ∨ (c 13) ∨ (c 17) ∨ (c 52)) (h64 : ¬ (c 1) ∨ ¬ (c 51) ∨ ¬ (c 52)) (h147 : (c 3) ∨ (c 17) ∨ (c 20) ∨ (c 51)) (h28 : ¬ (c 1) ∨ ¬ (c 20) ∨ ¬ (c 21)) (h104 : ¬ (c 2) ∨ ¬ (c 10) ∨ ¬ (c 12) ∨ ¬ (c 20)) (h131 : (c 3) ∨ (c 7) ∨ (c 10) ∨ (c 21)) : ¬ (c 2) ∨ (c 3) ∨ (c 4) ∨ (c 7) ∨ ¬ (c 8) ∨ (c 40) := by
  classical
  by_contra bad
  have n0 : (c 2) := by
    clear * - bad
    tauto
  have n1 : ¬ (c 3) := by
    clear * - bad
    tauto
  have n2 : ¬ (c 4) := by
    clear * - bad
    tauto
  have n3 : ¬ (c 7) := by
    clear * - bad
    tauto
  have n4 : (c 8) := by
    clear * - bad
    tauto
  have n5 : ¬ (c 40) := by
    clear * - bad
    tauto
  have u0 : (c 1) := by
    clear * - h253
    tauto
  have u1 : ¬ (c 9) := by
    clear * - h10 u0 n4
    tauto
  have u2 : (c 12) := by
    clear * - h125 n1 n2 n3
    tauto
  have u3 : ¬ (c 13) := by
    clear * - h16 u0 u2
    tauto
  have u4 : ¬ (c 6) := by
    clear * - h96 n0 n4 u2
    tauto
  have u5 : (c 18) := by
    clear * - h129 n1 u4 u1
    tauto
  have u6 : ¬ (c 17) := by
    clear * - h24 u0 u5
    tauto
  have u7 : (c 52) := by
    clear * - h179 n2 u3 u6
    tauto
  have u8 : ¬ (c 51) := by
    clear * - h64 u0 u7
    tauto
  have u9 : (c 20) := by
    clear * - h147 n1 u6 u8
    tauto
  have u10 : ¬ (c 21) := by
    clear * - h28 u0 u9
    tauto
  have u11 : ¬ (c 10) := by
    clear * - h104 n0 u2 u9
    tauto
  clear * - h131 n1 n3 u11 u10
  tauto
theorem res393 (c : ℕ → Prop) (h253 : (c 1)) (h147 : (c 3) ∨ (c 17) ∨ (c 20) ∨ (c 51)) (h179 : (c 4) ∨ (c 13) ∨ (c 17) ∨ (c 52)) (h64 : ¬ (c 1) ∨ ¬ (c 51) ∨ ¬ (c 52)) : (c 17) ∨ (c 3) ∨ (c 4) ∨ (c 13) ∨ (c 20) := by
  classical
  by_contra bad
  have n0 : ¬ (c 17) := by
    clear * - bad
    tauto
  have n1 : ¬ (c 3) := by
    clear * - bad
    tauto
  have n2 : ¬ (c 4) := by
    clear * - bad
    tauto
  have n3 : ¬ (c 13) := by
    clear * - bad
    tauto
  have n4 : ¬ (c 20) := by
    clear * - bad
    tauto
  have u0 : (c 1) := by
    clear * - h253
    tauto
  have u1 : (c 51) := by
    clear * - h147 n1 n0 n4
    tauto
  have u2 : (c 52) := by
    clear * - h179 n2 n3 n0
    tauto
  clear * - h64 u0 u1 u2
  tauto
theorem res402 (c : ℕ → Prop) (h253 : (c 1)) (h12 : ¬ (c 1) ∨ ¬ (c 9) ∨ ¬ (c 10)) (h26 : ¬ (c 1) ∨ ¬ (c 19) ∨ ¬ (c 20)) (h2 : ¬ (c 1) ∨ ¬ (c 2) ∨ ¬ (c 3)) (h327 : ¬ (c 7) ∨ ¬ (c 3)) (h99 : (c 2) ∨ (c 8) ∨ (c 10) ∨ (c 16)) (h93 : (c 2) ∨ (c 5) ∨ (c 7) ∨ (c 10)) (h91 : (c 2) ∨ (c 4) ∨ (c 6) ∨ (c 8)) (h20 : ¬ (c 1) ∨ ¬ (c 15) ∨ ¬ (c 16)) (h22 : ¬ (c 1) ∨ ¬ (c 16) ∨ ¬ (c 17)) (h181 : (c 4) ∨ (c 15) ∨ (c 19) ∨ (c 60)) (h111 : (c 2) ∨ (c 15) ∨ (c 17) ∨ (c 30)) (h200 : ¬ (c 5) ∨ ¬ (c 6) ∨ ¬ (c 11) ∨ ¬ (c 30)) (h130 : ¬ (c 3) ∨ ¬ (c 6) ∨ ¬ (c 9) ∨ ¬ (c 18)) (h150 : ¬ (c 3) ∨ ¬ (c 20) ∨ ¬ (c 23) ∨ ¬ (c 60)) (h225 : (c 7) ∨ (c 11) ∨ (c 18) ∨ (c 77)) (h185 : (c 4) ∨ (c 19) ∨ (c 23) ∨ (c 76)) (h72 : ¬ (c 1) ∨ ¬ (c 76) ∨ ¬ (c 77)) : ¬ (c 9) ∨ ¬ (c 3) ∨ (c 4) ∨ (c 8) ∨ ¬ (c 20) := by
  classical
  by_contra bad
  have n0 : (c 9) := by
    clear * - bad
    tauto
  have n1 : (c 3) := by
    clear * - bad
    tauto
  have n2 : ¬ (c 4) := by
    clear * - bad
    tauto
  have n3 : ¬ (c 8) := by
    clear * - bad
    tauto
  have n4 : (c 20) := by
    clear * - bad
    tauto
  have u0 : (c 1) := by
    clear * - h253
    tauto
  have u1 : ¬ (c 10) := by
    clear * - h12 u0 n0
    tauto
  have u2 : ¬ (c 19) := by
    clear * - h26 u0 n4
    tauto
  have u3 : ¬ (c 2) := by
    clear * - h2 u0 n1
    tauto
  have u4 : ¬ (c 7) := by
    clear * - h327 n1
    tauto
  have u5 : (c 16) := by
    clear * - h99 u3 n3 u1
    tauto
  have u6 : (c 5) := by
    clear * - h93 u3 u4 u1
    tauto
  have u7 : (c 6) := by
    clear * - h91 u3 n2 n3
    tauto
  have u8 : ¬ (c 15) := by
    clear * - h20 u0 u5
    tauto
  have u9 : ¬ (c 17) := by
    clear * - h22 u0 u5
    tauto
  have u10 : (c 60) := by
    clear * - h181 n2 u8 u2
    tauto
  have u11 : (c 30) := by
    clear * - h111 u3 u8 u9
    tauto
  have u12 : ¬ (c 11) := by
    clear * - h200 u6 u7 u11
    tauto
  have u13 : ¬ (c 18) := by
    clear * - h130 n1 u7 n0
    tauto
  have u14 : ¬ (c 23) := by
    clear * - h150 n1 n4 u10
    tauto
  have u15 : (c 77) := by
    clear * - h225 u4 u12 u13
    tauto
  have u16 : (c 76) := by
    clear * - h185 n2 u2 u14
    tauto
  clear * - h72 u0 u16 u15
  tauto
theorem res403 (c : ℕ → Prop) (h253 : (c 1)) (h26 : ¬ (c 1) ∨ ¬ (c 19) ∨ ¬ (c 20)) (h402 : ¬ (c 9) ∨ ¬ (c 3) ∨ (c 4) ∨ (c 8) ∨ ¬ (c 20)) (h2 : ¬ (c 1) ∨ ¬ (c 2) ∨ ¬ (c 3)) (h327 : ¬ (c 7) ∨ ¬ (c 3)) (h97 : (c 2) ∨ (c 7) ∨ (c 9) ∨ (c 14)) (h91 : (c 2) ∨ (c 4) ∨ (c 6) ∨ (c 8)) (h18 : ¬ (c 1) ∨ ¬ (c 14) ∨ ¬ (c 15)) (h218 : ¬ (c 6) ∨ ¬ (c 14) ∨ ¬ (c 20) ∨ ¬ (c 84)) (h280 : (c 13) ∨ (c 2) ∨ (c 4) ∨ (c 7) ∨ (c 15) ∨ (c 84) ∨ (c 91)) (h78 : ¬ (c 1) ∨ ¬ (c 90) ∨ ¬ (c 91)) (h80 : ¬ (c 1) ∨ ¬ (c 91) ∨ ¬ (c 92)) (h239 : (c 9) ∨ (c 10) ∨ (c 19) ∨ (c 90)) (h14 : ¬ (c 1) ∨ ¬ (c 10) ∨ ¬ (c 11)) (h171 : (c 4) ∨ (c 7) ∨ (c 11) ∨ (c 28)) (h105 : (c 2) ∨ (c 11) ∨ (c 13) ∨ (c 22)) (h40 : ¬ (c 1) ∨ ¬ (c 27) ∨ ¬ (c 28)) (h32 : ¬ (c 1) ∨ ¬ (c 22) ∨ ¬ (c 23)) (h189 : (c 4) ∨ (c 23) ∨ (c 27) ∨ (c 92)) : ¬ (c 20) ∨ ¬ (c 3) ∨ (c 4) ∨ (c 8) ∨ (c 13) := by
  classical
  by_contra bad
  have n0 : (c 20) := by
    clear * - bad
    tauto
  have n1 : (c 3) := by
    clear * - bad
    tauto
  have n2 : ¬ (c 4) := by
    clear * - bad
    tauto
  have n3 : ¬ (c 8) := by
    clear * - bad
    tauto
  have n4 : ¬ (c 13) := by
    clear * - bad
    tauto
  have u0 : (c 1) := by
    clear * - h253
    tauto
  have u1 : ¬ (c 19) := by
    clear * - h26 u0 n0
    tauto
  have u2 : ¬ (c 9) := by
    clear * - h402 n1 n2 n3 n0
    tauto
  have u3 : ¬ (c 2) := by
    clear * - h2 u0 n1
    tauto
  have u4 : ¬ (c 7) := by
    clear * - h327 n1
    tauto
  have u5 : (c 14) := by
    clear * - h97 u3 u4 u2
    tauto
  have u6 : (c 6) := by
    clear * - h91 u3 n2 n3
    tauto
  have u7 : ¬ (c 15) := by
    clear * - h18 u0 u5
    tauto
  have u8 : ¬ (c 84) := by
    clear * - h218 u6 u5 n0
    tauto
  have u9 : (c 91) := by
    clear * - h280 n4 u3 n2 u4 u7 u8
    tauto
  have u10 : ¬ (c 90) := by
    clear * - h78 u0 u9
    tauto
  have u11 : ¬ (c 92) := by
    clear * - h80 u0 u9
    tauto
  have u12 : (c 10) := by
    clear * - h239 u2 u1 u10
    tauto
  have u13 : ¬ (c 11) := by
    clear * - h14 u0 u12
    tauto
  have u14 : (c 28) := by
    clear * - h171 n2 u4 u13
    tauto
  have u15 : (c 22) := by
    clear * - h105 u3 u13 n4
    tauto
  have u16 : ¬ (c 27) := by
    clear * - h40 u0 u14
    tauto
  have u17 : ¬ (c 23) := by
    clear * - h32 u0 u15
    tauto
  clear * - h189 n2 u17 u16 u11
  tauto
theorem res404 (c : ℕ → Prop) (h253 : (c 1)) (h2 : ¬ (c 1) ∨ ¬ (c 2) ∨ ¬ (c 3)) (h327 : ¬ (c 7) ∨ ¬ (c 3)) (h105 : (c 2) ∨ (c 11) ∨ (c 13) ∨ (c 22)) (h171 : (c 4) ∨ (c 7) ∨ (c 11) ∨ (c 28)) (h32 : ¬ (c 1) ∨ ¬ (c 22) ∨ ¬ (c 23)) (h40 : ¬ (c 1) ∨ ¬ (c 27) ∨ ¬ (c 28)) (h189 : (c 4) ∨ (c 23) ∨ (c 27) ∨ (c 92)) : (c 11) ∨ ¬ (c 3) ∨ (c 4) ∨ (c 13) ∨ (c 92) := by
  classical
  by_contra bad
  have n0 : ¬ (c 11) := by
    clear * - bad
    tauto
  have n1 : (c 3) := by
    clear * - bad
    tauto
  have n2 : ¬ (c 4) := by
    clear * - bad
    tauto
  have n3 : ¬ (c 13) := by
    clear * - bad
    tauto
  have n4 : ¬ (c 92) := by
    clear * - bad
    tauto
  have u0 : (c 1) := by
    clear * - h253
    tauto
  have u1 : ¬ (c 2) := by
    clear * - h2 u0 n1
    tauto
  have u2 : ¬ (c 7) := by
    clear * - h327 n1
    tauto
  have u3 : (c 22) := by
    clear * - h105 u1 n0 n3
    tauto
  have u4 : (c 28) := by
    clear * - h171 n2 u2 n0
    tauto
  have u5 : ¬ (c 23) := by
    clear * - h32 u0 u3
    tauto
  have u6 : ¬ (c 27) := by
    clear * - h40 u0 u4
    tauto
  clear * - h189 n2 u5 u6 n4
  tauto
theorem res405 (c : ℕ → Prop) (h253 : (c 1)) (h2 : ¬ (c 1) ∨ ¬ (c 2) ∨ ¬ (c 3)) (h327 : ¬ (c 7) ∨ ¬ (c 3)) (h91 : (c 2) ∨ (c 4) ∨ (c 6) ∨ (c 8)) (h403 : ¬ (c 20) ∨ ¬ (c 3) ∨ (c 4) ∨ (c 8) ∨ (c 13)) (h229 : (c 7) ∨ (c 13) ∨ (c 20) ∨ (c 91)) (h80 : ¬ (c 1) ∨ ¬ (c 91) ∨ ¬ (c 92)) (h404 : (c 11) ∨ ¬ (c 3) ∨ (c 4) ∨ (c 13) ∨ (c 92)) (h14 : ¬ (c 1) ∨ ¬ (c 10) ∨ ¬ (c 11)) (h93 : (c 2) ∨ (c 5) ∨ (c 7) ∨ (c 10)) (h200 : ¬ (c 5) ∨ ¬ (c 6) ∨ ¬ (c 11) ∨ ¬ (c 30)) (h99 : (c 2) ∨ (c 8) ∨ (c 10) ∨ (c 16)) (h22 : ¬ (c 1) ∨ ¬ (c 16) ∨ ¬ (c 17)) (h111 : (c 2) ∨ (c 15) ∨ (c 17) ∨ (c 30)) (h20 : ¬ (c 1) ∨ ¬ (c 15) ∨ ¬ (c 16)) : (c 8) ∨ ¬ (c 3) ∨ (c 4) ∨ (c 13) := by
  classical
  by_contra bad
  have n0 : ¬ (c 8) := by
    clear * - bad
    tauto
  have n1 : (c 3) := by
    clear * - bad
    tauto
  have n2 : ¬ (c 4) := by
    clear * - bad
    tauto
  have n3 : ¬ (c 13) := by
    clear * - bad
    tauto
  have u0 : (c 1) := by
    clear * - h253
    tauto
  have u1 : ¬ (c 2) := by
    clear * - h2 u0 n1
    tauto
  have u2 : ¬ (c 7) := by
    clear * - h327 n1
    tauto
  have u3 : (c 6) := by
    clear * - h91 u1 n2 n0
    tauto
  have u4 : ¬ (c 20) := by
    clear * - h403 n1 n2 n0 n3
    tauto
  have u5 : (c 91) := by
    clear * - h229 u2 n3 u4
    tauto
  have u6 : ¬ (c 92) := by
    clear * - h80 u0 u5
    tauto
  have u7 : (c 11) := by
    clear * - h404 n1 n2 n3 u6
    tauto
  have u8 : ¬ (c 10) := by
    clear * - h14 u0 u7
    tauto
  have u9 : (c 5) := by
    clear * - h93 u1 u2 u8
    tauto
  have u10 : ¬ (c 30) := by
    clear * - h200 u9 u3 u7
    tauto
  have u11 : (c 16) := by
    clear * - h99 u1 n0 u8
    tauto
  have u12 : ¬ (c 17) := by
    clear * - h22 u0 u11
    tauto
  have u13 : (c 15) := by
    clear * - h111 u1 u12 u10
    tauto
  clear * - h20 u0 u13 u11
  tauto
theorem res406 (c : ℕ → Prop) (h253 : (c 1)) (h14 : ¬ (c 1) ∨ ¬ (c 10) ∨ ¬ (c 11)) (h2 : ¬ (c 1) ∨ ¬ (c 2) ∨ ¬ (c 3)) (h327 : ¬ (c 7) ∨ ¬ (c 3)) (h405 : (c 8) ∨ ¬ (c 3) ∨ (c 4) ∨ (c 13)) (h93 : (c 2) ∨ (c 5) ∨ (c 7) ∨ (c 10)) (h10 : ¬ (c 1) ∨ ¬ (c 8) ∨ ¬ (c 9)) (h134 : ¬ (c 3) ∨ ¬ (c 8) ∨ ¬ (c 11) ∨ ¬ (c 24)) (h128 : ¬ (c 3) ∨ ¬ (c 5) ∨ ¬ (c 8) ∨ ¬ (c 15)) (h97 : (c 2) ∨ (c 7) ∨ (c 9) ∨ (c 14)) (h175 : (c 4) ∨ (c 9) ∨ (c 13) ∨ (c 36)) (h169 : (c 4) ∨ (c 6) ∨ (c 10) ∨ (c 24)) (h48 : ¬ (c 1) ∨ ¬ (c 35) ∨ ¬ (c 36)) (h50 : ¬ (c 1) ∨ ¬ (c 36) ∨ ¬ (c 37)) (h121 : (c 2) ∨ (c 35) ∨ (c 37) ∨ (c 70)) (h206 : ¬ (c 5) ∨ ¬ (c 14) ∨ ¬ (c 19) ∨ ¬ (c 70)) (h239 : (c 9) ∨ (c 10) ∨ (c 19) ∨ (c 90)) (h78 : ¬ (c 1) ∨ ¬ (c 90) ∨ ¬ (c 91)) (h229 : (c 7) ∨ (c 13) ∨ (c 20) ∨ (c 91)) (h280 : (c 13) ∨ (c 2) ∨ (c 4) ∨ (c 7) ∨ (c 15) ∨ (c 84) ∨ (c 91)) (h218 : ¬ (c 6) ∨ ¬ (c 14) ∨ ¬ (c 20) ∨ ¬ (c 84)) : ¬ (c 11) ∨ ¬ (c 3) ∨ (c 4) ∨ (c 13) := by
  classical
  by_contra bad
  have n0 : (c 11) := by
    clear * - bad
    tauto
  have n1 : (c 3) := by
    clear * - bad
    tauto
  have n2 : ¬ (c 4) := by
    clear * - bad
    tauto
  have n3 : ¬ (c 13) := by
    clear * - bad
    tauto
  have u0 : (c 1) := by
    clear * - h253
    tauto
  have u1 : ¬ (c 10) := by
    clear * - h14 u0 n0
    tauto
  have u2 : ¬ (c 2) := by
    clear * - h2 u0 n1
    tauto
  have u3 : ¬ (c 7) := by
    clear * - h327 n1
    tauto
  have u4 : (c 8) := by
    clear * - h405 n1 n2 n3
    tauto
  have u5 : (c 5) := by
    clear * - h93 u2 u3 u1
    tauto
  have u6 : ¬ (c 9) := by
    clear * - h10 u0 u4
    tauto
  have u7 : ¬ (c 24) := by
    clear * - h134 n1 u4 n0
    tauto
  have u8 : ¬ (c 15) := by
    clear * - h128 n1 u5 u4
    tauto
  have u9 : (c 14) := by
    clear * - h97 u2 u3 u6
    tauto
  have u10 : (c 36) := by
    clear * - h175 n2 u6 n3
    tauto
  have u11 : (c 6) := by
    clear * - h169 n2 u1 u7
    tauto
  have u12 : ¬ (c 35) := by
    clear * - h48 u0 u10
    tauto
  have u13 : ¬ (c 37) := by
    clear * - h50 u0 u10
    tauto
  have u14 : (c 70) := by
    clear * - h121 u2 u12 u13
    tauto
  have u15 : ¬ (c 19) := by
    clear * - h206 u5 u9 u14
    tauto
  have u16 : (c 90) := by
    clear * - h239 u6 u1 u15
    tauto
  have u17 : ¬ (c 91) := by
    clear * - h78 u0 u16
    tauto
  have u18 : (c 20) := by
    clear * - h229 u3 n3 u17
    tauto
  have u19 : (c 84) := by
    clear * - h280 n3 u2 n2 u3 u8 u17
    tauto
  clear * - h218 u11 u9 u18 u19
  tauto
theorem res408 (c : ℕ → Prop) (h253 : (c 1)) (h16 : ¬ (c 1) ∨ ¬ (c 12) ∨ ¬ (c 13)) (h2 : ¬ (c 1) ∨ ¬ (c 2) ∨ ¬ (c 3)) (h327 : ¬ (c 7) ∨ ¬ (c 3)) (h101 : (c 2) ∨ (c 9) ∨ (c 11) ∨ (c 18)) (h355 : ¬ (c 10) ∨ ¬ (c 3) ∨ (c 9) ∨ ¬ (c 13)) (h97 : (c 2) ∨ (c 7) ∨ (c 9) ∨ (c 14)) (h24 : ¬ (c 1) ∨ ¬ (c 17) ∨ ¬ (c 18)) (h103 : (c 2) ∨ (c 10) ∨ (c 12) ∨ (c 20)) (h18 : ¬ (c 1) ∨ ¬ (c 14) ∨ ¬ (c 15)) (h111 : (c 2) ∨ (c 15) ∨ (c 17) ∨ (c 30)) (h26 : ¬ (c 1) ∨ ¬ (c 19) ∨ ¬ (c 20)) (h239 : (c 9) ∨ (c 10) ∨ (c 19) ∨ (c 90)) (h227 : (c 7) ∨ (c 12) ∨ (c 19) ∨ (c 84)) (h160 : ¬ (c 3) ∨ ¬ (c 30) ∨ ¬ (c 33) ∨ ¬ (c 90)) (h218 : ¬ (c 6) ∨ ¬ (c 14) ∨ ¬ (c 20) ∨ ¬ (c 84)) (h169 : (c 4) ∨ (c 6) ∨ (c 10) ∨ (c 24)) (h34 : ¬ (c 1) ∨ ¬ (c 23) ∨ ¬ (c 24)) (h247 : (c 10) ∨ (c 23) ∨ (c 33) ∨ (c 230)) : (c 9) ∨ ¬ (c 3) ∨ (c 4) ∨ (c 11) ∨ ¬ (c 13) ∨ (c 230) := by
  classical
  by_contra bad
  have n0 : ¬ (c 9) := by
    clear * - bad
    tauto
  have n1 : (c 3) := by
    clear * - bad
    tauto
  have n2 : ¬ (c 4) := by
    clear * - bad
    tauto
  have n3 : ¬ (c 11) := by
    clear * - bad
    tauto
  have n4 : (c 13) := by
    clear * - bad
    tauto
  have n5 : ¬ (c 230) := by
    clear * - bad
    tauto
  have u0 : (c 1) := by
    clear * - h253
    tauto
  have u1 : ¬ (c 12) := by
    clear * - h16 u0 n4
    tauto
  have u2 : ¬ (c 2) := by
    clear * - h2 u0 n1
    tauto
  have u3 : ¬ (c 7) := by
    clear * - h327 n1
    tauto
  have u4 : (c 18) := by
    clear * - h101 u2 n0 n3
    tauto
  have u5 : ¬ (c 10) := by
    clear * - h355 n1 n0 n4
    tauto
  have u6 : (c 14) := by
    clear * - h97 u2 u3 n0
    tauto
  have u7 : ¬ (c 17) := by
    clear * - h24 u0 u4
    tauto
  have u8 : (c 20) := by
    clear * - h103 u2 u5 u1
    tauto
  have u9 : ¬ (c 15) := by
    clear * - h18 u0 u6
    tauto
  have u10 : (c 30) := by
    clear * - h111 u2 u9 u7
    tauto
  have u11 : ¬ (c 19) := by
    clear * - h26 u0 u8
    tauto
  have u12 : (c 90) := by
    clear * - h239 n0 u5 u11
    tauto
  have u13 : (c 84) := by
    clear * - h227 u3 u1 u11
    tauto
  have u14 : ¬ (c 33) := by
    clear * - h160 n1 u10 u12
    tauto
  have u15 : ¬ (c 6) := by
    clear * - h218 u6 u8 u13
    tauto
  have u16 : (c 24) := by
    clear * - h169 n2 u15 u5
    tauto
  have u17 : ¬ (c 23) := by
    clear * - h34 u0 u16
    tauto
  clear * - h247 u5 u17 u14 n5
  tauto
theorem res412 (c : ℕ → Prop) (h253 : (c 1)) (h4 : ¬ (c 1) ∨ ¬ (c 4) ∨ ¬ (c 5)) (h2 : ¬ (c 1) ∨ ¬ (c 2) ∨ ¬ (c 3)) (h327 : ¬ (c 7) ∨ ¬ (c 3)) (h275 : (c 7) ∨ ¬ (c 3) ∨ ¬ (c 4) ∨ (c 8)) (h93 : (c 2) ∨ (c 5) ∨ (c 7) ∨ (c 10)) (h10 : ¬ (c 1) ∨ ¬ (c 8) ∨ ¬ (c 9)) (h14 : ¬ (c 1) ∨ ¬ (c 10) ∨ ¬ (c 11)) (h355 : ¬ (c 10) ∨ ¬ (c 3) ∨ (c 9) ∨ ¬ (c 13)) (h97 : (c 2) ∨ (c 7) ∨ (c 9) ∨ (c 14)) (h101 : (c 2) ∨ (c 9) ∨ (c 11) ∨ (c 18)) (h105 : (c 2) ∨ (c 11) ∨ (c 13) ∨ (c 22)) (h18 : ¬ (c 1) ∨ ¬ (c 14) ∨ ¬ (c 15)) (h24 : ¬ (c 1) ∨ ¬ (c 17) ∨ ¬ (c 18)) (h32 : ¬ (c 1) ∨ ¬ (c 22) ∨ ¬ (c 23)) (h109 : (c 2) ∨ (c 13) ∨ (c 15) ∨ (c 26)) (h111 : (c 2) ∨ (c 15) ∨ (c 17) ∨ (c 30)) (h38 : ¬ (c 1) ∨ ¬ (c 25) ∨ ¬ (c 26)) (h42 : ¬ (c 1) ∨ ¬ (c 29) ∨ ¬ (c 30)) (h115 : (c 2) ∨ (c 23) ∨ (c 25) ∨ (c 46)) (h304 : ¬ (c 4) ∨ ¬ (c 3) ∨ (c 7) ∨ (c 119) ∨ (c 246)) (h82 : ¬ (c 1) ∨ ¬ (c 119) ∨ ¬ (c 120)) (h209 : (c 5) ∨ (c 24) ∨ (c 29) ∨ (c 120)) (h170 : ¬ (c 4) ∨ ¬ (c 6) ∨ ¬ (c 10) ∨ ¬ (c 24)) (h211 : (c 6) ∨ (c 7) ∨ (c 13) ∨ (c 42)) (h58 : ¬ (c 1) ∨ ¬ (c 46) ∨ ¬ (c 47)) (h223 : (c 6) ∨ (c 41) ∨ (c 47) ∨ (c 246)) (h54 : ¬ (c 1) ∨ ¬ (c 41) ∨ ¬ (c 42)) : ¬ (c 4) ∨ ¬ (c 3) ∨ (c 246) := by
  classical
  by_contra bad
  have n0 : (c 4) := by
    clear * - bad
    tauto
  have n1 : (c 3) := by
    clear * - bad
    tauto
  have n2 : ¬ (c 246) := by
    clear * - bad
    tauto
  have u0 : (c 1) := by
    clear * - h253
    tauto
  have u1 : ¬ (c 5) := by
    clear * - h4 u0 n0
    tauto
  have u2 : ¬ (c 2) := by
    clear * - h2 u0 n1
    tauto
  have u3 : ¬ (c 7) := by
    clear * - h327 n1
    tauto
  have u4 : (c 8) := by
    clear * - h275 u3 n1 n0
    tauto
  have u5 : (c 10) := by
    clear * - h93 u2 u1 u3
    tauto
  have u6 : ¬ (c 9) := by
    clear * - h10 u0 u4
    tauto
  have u7 : ¬ (c 11) := by
    clear * - h14 u0 u5
    tauto
  have u8 : ¬ (c 13) := by
    clear * - h355 u5 n1 u6
    tauto
  have u9 : (c 14) := by
    clear * - h97 u2 u3 u6
    tauto
  have u10 : (c 18) := by
    clear * - h101 u2 u6 u7
    tauto
  have u11 : (c 22) := by
    clear * - h105 u2 u7 u8
    tauto
  have u12 : ¬ (c 15) := by
    clear * - h18 u0 u9
    tauto
  have u13 : ¬ (c 17) := by
    clear * - h24 u0 u10
    tauto
  have u14 : ¬ (c 23) := by
    clear * - h32 u0 u11
    tauto
  have u15 : (c 26) := by
    clear * - h109 u2 u8 u12
    tauto
  have u16 : (c 30) := by
    clear * - h111 u2 u12 u13
    tauto
  have u17 : ¬ (c 25) := by
    clear * - h38 u0 u15
    tauto
  have u18 : ¬ (c 29) := by
    clear * - h42 u0 u16
    tauto
  have u19 : (c 46) := by
    clear * - h115 u2 u14 u17
    tauto
  have u20 : (c 119) := by
    clear * - h304 n0 n1 u3 n2
    tauto
  have u21 : ¬ (c 120) := by
    clear * - h82 u0 u20
    tauto
  have u22 : (c 24) := by
    clear * - h209 u1 u18 u21
    tauto
  have u23 : ¬ (c 6) := by
    clear * - h170 n0 u5 u22
    tauto
  have u24 : (c 42) := by
    clear * - h211 u23 u3 u8
    tauto
  have u25 : ¬ (c 47) := by
    clear * - h58 u0 u19
    tauto
  have u26 : (c 41) := by
    clear * - h223 u23 u25 n2
    tauto
  clear * - h54 u0 u26 u24
  tauto
theorem res418 (c : ℕ → Prop) (h253 : (c 1)) (h4 : ¬ (c 1) ∨ ¬ (c 4) ∨ ¬ (c 5)) (h269 : (c 13) ∨ (c 3) ∨ (c 5) ∨ (c 8)) (h127 : (c 3) ∨ (c 5) ∨ (c 8) ∨ (c 15)) (h16 : ¬ (c 1) ∨ ¬ (c 12) ∨ ¬ (c 13)) (h18 : ¬ (c 1) ∨ ¬ (c 14) ∨ ¬ (c 15)) (h283 : ¬ (c 4) ∨ (c 3) ∨ (c 8) ∨ (c 70) ∨ (c 140)) (h70 : ¬ (c 1) ∨ ¬ (c 69) ∨ ¬ (c 70)) (h262 : (c 24) ∨ (c 3) ∨ (c 8) ∨ (c 14) ∨ (c 140)) (h34 : ¬ (c 1) ∨ ¬ (c 23) ∨ ¬ (c 24)) (h153 : (c 3) ∨ (c 23) ∨ (c 26) ∨ (c 69)) (h338 : (c 8) ∨ (c 3) ∨ (c 5) ∨ (c 7) ∨ (c 140)) (h6 : ¬ (c 1) ∨ ¬ (c 6) ∨ ¬ (c 7)) (h213 : (c 6) ∨ (c 8) ∨ (c 14) ∨ (c 48)) (h95 : (c 2) ∨ (c 6) ∨ (c 8) ∨ (c 12)) (h118 : ¬ (c 2) ∨ ¬ (c 24) ∨ ¬ (c 26) ∨ ¬ (c 48)) : (c 8) ∨ (c 3) ∨ ¬ (c 4) ∨ (c 140) := by
  classical
  by_contra bad
  have n0 : ¬ (c 8) := by
    clear * - bad
    tauto
  have n1 : ¬ (c 3) := by
    clear * - bad
    tauto
  have n2 : (c 4) := by
    clear * - bad
    tauto
  have n3 : ¬ (c 140) := by
    clear * - bad
    tauto
  have u0 : (c 1) := by
    clear * - h253
    tauto
  have u1 : ¬ (c 5) := by
    clear * - h4 u0 n2
    tauto
  have u2 : (c 13) := by
    clear * - h269 n1 u1 n0
    tauto
  have u3 : (c 15) := by
    clear * - h127 n1 u1 n0
    tauto
  have u4 : ¬ (c 12) := by
    clear * - h16 u0 u2
    tauto
  have u5 : ¬ (c 14) := by
    clear * - h18 u0 u3
    tauto
  have u6 : (c 70) := by
    clear * - h283 n2 n1 n0 n3
    tauto
  have u7 : ¬ (c 69) := by
    clear * - h70 u0 u6
    tauto
  have u8 : (c 24) := by
    clear * - h262 n1 n0 u5 n3
    tauto
  have u9 : ¬ (c 23) := by
    clear * - h34 u0 u8
    tauto
  have u10 : (c 26) := by
    clear * - h153 n1 u9 u7
    tauto
  have u11 : (c 7) := by
    clear * - h338 n0 n1 u1 n3
    tauto
  have u12 : ¬ (c 6) := by
    clear * - h6 u0 u11
    tauto
  have u13 : (c 48) := by
    clear * - h213 u12 n0 u5
    tauto
  have u14 : (c 2) := by
    clear * - h95 u12 n0 u4
    tauto
  clear * - h118 u14 u8 u10 u13
  tauto
theorem res421 (c : ℕ → Prop) (h253 : (c 1)) (h4 : ¬ (c 1) ∨ ¬ (c 4) ∨ ¬ (c 5)) (h384 : ¬ (c 140) ∨ (c 3) ∨ ¬ (c 4) ∨ (c 246)) (h418 : (c 8) ∨ (c 3) ∨ ¬ (c 4) ∨ (c 140)) (h8 : ¬ (c 1) ∨ ¬ (c 7) ∨ ¬ (c 8)) (h10 : ¬ (c 1) ∨ ¬ (c 8) ∨ ¬ (c 9)) (h386 : (c 2) ∨ (c 3) ∨ ¬ (c 4) ∨ (c 7) ∨ (c 246)) (h92 : ¬ (c 2) ∨ ¬ (c 4) ∨ ¬ (c 6) ∨ ¬ (c 8)) (h129 : (c 3) ∨ (c 6) ∨ (c 9) ∨ (c 18)) (h24 : ¬ (c 1) ∨ ¬ (c 17) ∨ ¬ (c 18)) (h387 : ¬ (c 14) ∨ ¬ (c 2) ∨ (c 3) ∨ (c 5) ∨ (c 7) ∨ ¬ (c 8) ∨ (c 17)) (h389 : ¬ (c 10) ∨ ¬ (c 2) ∨ (c 3) ∨ ¬ (c 4) ∨ (c 6) ∨ (c 7) ∨ (c 14) ∨ (c 17)) (h131 : (c 3) ∨ (c 7) ∨ (c 10) ∨ (c 21)) (h28 : ¬ (c 1) ∨ ¬ (c 20) ∨ ¬ (c 21)) (h30 : ¬ (c 1) ∨ ¬ (c 21) ∨ ¬ (c 22)) (h217 : (c 6) ∨ (c 14) ∨ (c 20) ∨ (c 84)) (h207 : (c 5) ∨ (c 17) ∨ (c 22) ∨ (c 85)) (h76 : ¬ (c 1) ∨ ¬ (c 84) ∨ ¬ (c 85)) : ¬ (c 4) ∨ (c 3) ∨ (c 246) := by
  classical
  by_contra bad
  have n0 : (c 4) := by
    clear * - bad
    tauto
  have n1 : ¬ (c 3) := by
    clear * - bad
    tauto
  have n2 : ¬ (c 246) := by
    clear * - bad
    tauto
  have u0 : (c 1) := by
    clear * - h253
    tauto
  have u1 : ¬ (c 5) := by
    clear * - h4 u0 n0
    tauto
  have u2 : ¬ (c 140) := by
    clear * - h384 n1 n0 n2
    tauto
  have u3 : (c 8) := by
    clear * - h418 n1 n0 u2
    tauto
  have u4 : ¬ (c 7) := by
    clear * - h8 u0 u3
    tauto
  have u5 : ¬ (c 9) := by
    clear * - h10 u0 u3
    tauto
  have u6 : (c 2) := by
    clear * - h386 n1 n0 u4 n2
    tauto
  have u7 : ¬ (c 6) := by
    clear * - h92 u6 n0 u3
    tauto
  have u8 : (c 18) := by
    clear * - h129 n1 u7 u5
    tauto
  have u9 : ¬ (c 17) := by
    clear * - h24 u0 u8
    tauto
  have u10 : ¬ (c 14) := by
    clear * - h387 u6 n1 u1 u4 u3 u9
    tauto
  have u11 : ¬ (c 10) := by
    clear * - h389 u6 n1 n0 u7 u4 u10 u9
    tauto
  have u12 : (c 21) := by
    clear * - h131 n1 u4 u11
    tauto
  have u13 : ¬ (c 20) := by
    clear * - h28 u0 u12
    tauto
  have u14 : ¬ (c 22) := by
    clear * - h30 u0 u12
    tauto
  have u15 : (c 84) := by
    clear * - h217 u7 u10 u13
    tauto
  have u16 : (c 85) := by
    clear * - h207 u1 u9 u14
    tauto
  clear * - h76 u0 u15 u16
  tauto
theorem res424 (c : ℕ → Prop) (h253 : (c 1)) (h16 : ¬ (c 1) ∨ ¬ (c 12) ∨ ¬ (c 13)) (h6 : ¬ (c 1) ∨ ¬ (c 6) ∨ ¬ (c 7)) (h269 : (c 13) ∨ (c 3) ∨ (c 5) ∨ (c 8)) (h258 : (c 24) ∨ (c 3) ∨ (c 4) ∨ (c 6) ∨ (c 8)) (h91 : (c 2) ∨ (c 4) ∨ (c 6) ∨ (c 8)) (h34 : ¬ (c 1) ∨ ¬ (c 23) ∨ ¬ (c 24)) (h108 : ¬ (c 2) ∨ ¬ (c 12) ∨ ¬ (c 14) ∨ ¬ (c 24)) (h213 : (c 6) ∨ (c 8) ∨ (c 14) ∨ (c 48)) (h118 : ¬ (c 2) ∨ ¬ (c 24) ∨ ¬ (c 26) ∨ ¬ (c 48)) (h153 : (c 3) ∨ (c 23) ∨ (c 26) ∨ (c 69)) (h68 : ¬ (c 1) ∨ ¬ (c 68) ∨ ¬ (c 69)) (h94 : ¬ (c 2) ∨ ¬ (c 5) ∨ ¬ (c 7) ∨ ¬ (c 10)) (h177 : (c 4) ∨ (c 10) ∨ (c 14) ∨ (c 40)) (h52 : ¬ (c 1) ∨ ¬ (c 39) ∨ ¬ (c 40)) (h143 : (c 3) ∨ (c 13) ∨ (c 16) ∨ (c 39)) (h22 : ¬ (c 1) ∨ ¬ (c 16) ∨ ¬ (c 17)) (h393 : (c 17) ∨ (c 3) ∨ (c 4) ∨ (c 13) ∨ (c 20)) (h183 : (c 4) ∨ (c 17) ∨ (c 21) ∨ (c 68)) (h28 : ¬ (c 1) ∨ ¬ (c 20) ∨ ¬ (c 21)) : ¬ (c 12) ∨ (c 3) ∨ (c 4) ∨ ¬ (c 7) ∨ (c 8) := by
  classical
  by_contra bad
  have n0 : (c 12) := by
    clear * - bad
    tauto
  have n1 : ¬ (c 3) := by
    clear * - bad
    tauto
  have n2 : ¬ (c 4) := by
    clear * - bad
    tauto
  have n3 : (c 7) := by
    clear * - bad
    tauto
  have n4 : ¬ (c 8) := by
    clear * - bad
    tauto
  have u0 : (c 1) := by
    clear * - h253
    tauto
  have u1 : ¬ (c 13) := by
    clear * - h16 u0 n0
    tauto
  have u2 : ¬ (c 6) := by
    clear * - h6 u0 n3
    tauto
  have u3 : (c 5) := by
    clear * - h269 u1 n1 n4
    tauto
  have u4 : (c 24) := by
    clear * - h258 n1 n2 u2 n4
    tauto
  have u5 : (c 2) := by
    clear * - h91 n2 u2 n4
    tauto
  have u6 : ¬ (c 23) := by
    clear * - h34 u0 u4
    tauto
  have u7 : ¬ (c 14) := by
    clear * - h108 u5 n0 u4
    tauto
  have u8 : (c 48) := by
    clear * - h213 u2 n4 u7
    tauto
  have u9 : ¬ (c 26) := by
    clear * - h118 u5 u4 u8
    tauto
  have u10 : (c 69) := by
    clear * - h153 n1 u6 u9
    tauto
  have u11 : ¬ (c 68) := by
    clear * - h68 u0 u10
    tauto
  have u12 : ¬ (c 10) := by
    clear * - h94 u5 u3 n3
    tauto
  have u13 : (c 40) := by
    clear * - h177 n2 u12 u7
    tauto
  have u14 : ¬ (c 39) := by
    clear * - h52 u0 u13
    tauto
  have u15 : (c 16) := by
    clear * - h143 n1 u1 u14
    tauto
  have u16 : ¬ (c 17) := by
    clear * - h22 u0 u15
    tauto
  have u17 : (c 20) := by
    clear * - h393 u16 n1 n2 u1
    tauto
  have u18 : (c 21) := by
    clear * - h183 n2 u16 u11
    tauto
  clear * - h28 u0 u17 u18
  tauto
theorem res425 (c : ℕ → Prop) (h253 : (c 1)) (h91 : (c 2) ∨ (c 4) ∨ (c 6) ∨ (c 8)) (h258 : (c 24) ∨ (c 3) ∨ (c 4) ∨ (c 6) ∨ (c 8)) (h34 : ¬ (c 1) ∨ ¬ (c 23) ∨ ¬ (c 24)) (h36 : ¬ (c 1) ∨ ¬ (c 24) ∨ ¬ (c 25)) (h139 : (c 3) ∨ (c 11) ∨ (c 14) ∨ (c 33)) (h14 : ¬ (c 1) ∨ ¬ (c 10) ∨ ¬ (c 11)) (h177 : (c 4) ∨ (c 10) ∨ (c 14) ∨ (c 40)) (h52 : ¬ (c 1) ∨ ¬ (c 39) ∨ ¬ (c 40)) (h213 : (c 6) ∨ (c 8) ∨ (c 14) ∨ (c 48)) (h237 : (c 8) ∨ (c 25) ∨ (c 33) ∨ (c 200)) (h118 : ¬ (c 2) ∨ ¬ (c 24) ∨ ¬ (c 26) ∨ ¬ (c 48)) (h86 : ¬ (c 1) ∨ ¬ (c 200) ∨ ¬ (c 201)) (h153 : (c 3) ∨ (c 23) ∨ (c 26) ∨ (c 69)) (h68 : ¬ (c 1) ∨ ¬ (c 68) ∨ ¬ (c 69)) (h70 : ¬ (c 1) ∨ ¬ (c 69) ∨ ¬ (c 70)) (h167 : (c 3) ∨ (c 67) ∨ (c 70) ∨ (c 201)) (h66 : ¬ (c 1) ∨ ¬ (c 66) ∨ ¬ (c 67)) (h151 : (c 3) ∨ (c 22) ∨ (c 25) ∨ (c 66)) (h30 : ¬ (c 1) ∨ ¬ (c 21) ∨ ¬ (c 22)) (h106 : ¬ (c 2) ∨ ¬ (c 11) ∨ ¬ (c 13) ∨ ¬ (c 22)) (h143 : (c 3) ∨ (c 13) ∨ (c 16) ∨ (c 39)) (h22 : ¬ (c 1) ∨ ¬ (c 16) ∨ ¬ (c 17)) (h183 : (c 4) ∨ (c 17) ∨ (c 21) ∨ (c 68)) : (c 14) ∨ (c 3) ∨ (c 4) ∨ (c 6) ∨ (c 8) ∨ (c 33) := by
  classical
  by_contra bad
  have n0 : ¬ (c 14) := by
    clear * - bad
    tauto
  have n1 : ¬ (c 3) := by
    clear * - bad
    tauto
  have n2 : ¬ (c 4) := by
    clear * - bad
    tauto
  have n3 : ¬ (c 6) := by
    clear * - bad
    tauto
  have n4 : ¬ (c 8) := by
    clear * - bad
    tauto
  have n5 : ¬ (c 33) := by
    clear * - bad
    tauto
  have u0 : (c 1) := by
    clear * - h253
    tauto
  have u1 : (c 2) := by
    clear * - h91 n2 n3 n4
    tauto
  have u2 : (c 24) := by
    clear * - h258 n1 n2 n3 n4
    tauto
  have u3 : ¬ (c 23) := by
    clear * - h34 u0 u2
    tauto
  have u4 : ¬ (c 25) := by
    clear * - h36 u0 u2
    tauto
  have u5 : (c 11) := by
    clear * - h139 n1 n0 n5
    tauto
  have u6 : ¬ (c 10) := by
    clear * - h14 u0 u5
    tauto
  have u7 : (c 40) := by
    clear * - h177 n2 u6 n0
    tauto
  have u8 : ¬ (c 39) := by
    clear * - h52 u0 u7
    tauto
  have u9 : (c 48) := by
    clear * - h213 n3 n4 n0
    tauto
  have u10 : (c 200) := by
    clear * - h237 n4 u4 n5
    tauto
  have u11 : ¬ (c 26) := by
    clear * - h118 u1 u2 u9
    tauto
  have u12 : ¬ (c 201) := by
    clear * - h86 u0 u10
    tauto
  have u13 : (c 69) := by
    clear * - h153 n1 u3 u11
    tauto
  have u14 : ¬ (c 68) := by
    clear * - h68 u0 u13
    tauto
  have u15 : ¬ (c 70) := by
    clear * - h70 u0 u13
    tauto
  have u16 : (c 67) := by
    clear * - h167 n1 u15 u12
    tauto
  have u17 : ¬ (c 66) := by
    clear * - h66 u0 u16
    tauto
  have u18 : (c 22) := by
    clear * - h151 n1 u4 u17
    tauto
  have u19 : ¬ (c 21) := by
    clear * - h30 u0 u18
    tauto
  have u20 : ¬ (c 13) := by
    clear * - h106 u1 u5 u18
    tauto
  have u21 : (c 16) := by
    clear * - h143 n1 u20 u8
    tauto
  have u22 : ¬ (c 17) := by
    clear * - h22 u0 u21
    tauto
  clear * - h183 n2 u22 u19 u14
  tauto
theorem res427 (c : ℕ → Prop) (h253 : (c 1)) (h12 : ¬ (c 1) ∨ ¬ (c 9) ∨ ¬ (c 10)) (h355 : ¬ (c 10) ∨ ¬ (c 3) ∨ (c 9) ∨ ¬ (c 13)) : ¬ (c 10) ∨ ¬ (c 3) ∨ ¬ (c 13) := by
  classical
  by_contra bad
  have n0 : (c 10) := by
    clear * - bad
    tauto
  have n1 : (c 3) := by
    clear * - bad
    tauto
  have n2 : (c 13) := by
    clear * - bad
    tauto
  have u0 : (c 1) := by
    clear * - h253
    tauto
  have u1 : ¬ (c 9) := by
    clear * - h12 u0 n0
    tauto
  clear * - h355 n0 n1 u1 n2
  tauto
theorem res430 (c : ℕ → Prop) (h253 : (c 1)) (h14 : ¬ (c 1) ∨ ¬ (c 10) ∨ ¬ (c 11)) (h427 : ¬ (c 10) ∨ ¬ (c 3) ∨ ¬ (c 13)) (h2 : ¬ (c 1) ∨ ¬ (c 2) ∨ ¬ (c 3)) (h327 : ¬ (c 7) ∨ ¬ (c 3)) (h171 : (c 4) ∨ (c 7) ∨ (c 11) ∨ (c 28)) (h101 : (c 2) ∨ (c 9) ∨ (c 11) ∨ (c 18)) (h105 : (c 2) ∨ (c 11) ∨ (c 13) ∨ (c 22)) (h97 : (c 2) ∨ (c 7) ∨ (c 9) ∨ (c 14)) (h40 : ¬ (c 1) ∨ ¬ (c 27) ∨ ¬ (c 28)) (h246 : ¬ (c 10) ∨ ¬ (c 18) ∨ ¬ (c 28) ∨ ¬ (c 180)) (h32 : ¬ (c 1) ∨ ¬ (c 22) ∨ ¬ (c 23)) (h18 : ¬ (c 1) ∨ ¬ (c 14) ∨ ¬ (c 15)) (h109 : (c 2) ∨ (c 13) ∨ (c 15) ∨ (c 26)) (h38 : ¬ (c 1) ∨ ¬ (c 25) ∨ ¬ (c 26)) (h115 : (c 2) ∨ (c 23) ∨ (c 25) ∨ (c 46)) (h119 : (c 2) ∨ (c 25) ∨ (c 27) ∨ (c 50)) (h56 : ¬ (c 1) ∨ ¬ (c 45) ∨ ¬ (c 46)) (h62 : ¬ (c 1) ∨ ¬ (c 49) ∨ ¬ (c 50)) (h195 : (c 4) ∨ (c 45) ∨ (c 49) ∨ (c 180)) : ¬ (c 10) ∨ ¬ (c 3) ∨ (c 4) ∨ (c 9) := by
  classical
  by_contra bad
  have n0 : (c 10) := by
    clear * - bad
    tauto
  have n1 : (c 3) := by
    clear * - bad
    tauto
  have n2 : ¬ (c 4) := by
    clear * - bad
    tauto
  have n3 : ¬ (c 9) := by
    clear * - bad
    tauto
  have u0 : (c 1) := by
    clear * - h253
    tauto
  have u1 : ¬ (c 11) := by
    clear * - h14 u0 n0
    tauto
  have u2 : ¬ (c 13) := by
    clear * - h427 n0 n1
    tauto
  have u3 : ¬ (c 2) := by
    clear * - h2 u0 n1
    tauto
  have u4 : ¬ (c 7) := by
    clear * - h327 n1
    tauto
  have u5 : (c 28) := by
    clear * - h171 n2 u4 u1
    tauto
  have u6 : (c 18) := by
    clear * - h101 u3 n3 u1
    tauto
  have u7 : (c 22) := by
    clear * - h105 u3 u1 u2
    tauto
  have u8 : (c 14) := by
    clear * - h97 u3 u4 n3
    tauto
  have u9 : ¬ (c 27) := by
    clear * - h40 u0 u5
    tauto
  have u10 : ¬ (c 180) := by
    clear * - h246 n0 u6 u5
    tauto
  have u11 : ¬ (c 23) := by
    clear * - h32 u0 u7
    tauto
  have u12 : ¬ (c 15) := by
    clear * - h18 u0 u8
    tauto
  have u13 : (c 26) := by
    clear * - h109 u3 u2 u12
    tauto
  have u14 : ¬ (c 25) := by
    clear * - h38 u0 u13
    tauto
  have u15 : (c 46) := by
    clear * - h115 u3 u11 u14
    tauto
  have u16 : (c 50) := by
    clear * - h119 u3 u14 u9
    tauto
  have u17 : ¬ (c 45) := by
    clear * - h56 u0 u15
    tauto
  have u18 : ¬ (c 49) := by
    clear * - h62 u0 u16
    tauto
  clear * - h195 n2 u17 u18 u10
  tauto
theorem res432 (c : ℕ → Prop) (h253 : (c 1)) (h2 : ¬ (c 1) ∨ ¬ (c 2) ∨ ¬ (c 3)) (h327 : ¬ (c 7) ∨ ¬ (c 3)) (h412 : ¬ (c 4) ∨ ¬ (c 3) ∨ (c 246)) (h97 : (c 2) ∨ (c 7) ∨ (c 9) ∨ (c 14)) (h406 : ¬ (c 11) ∨ ¬ (c 3) ∨ (c 4) ∨ (c 13)) (h18 : ¬ (c 1) ∨ ¬ (c 14) ∨ ¬ (c 15)) (h171 : (c 4) ∨ (c 7) ∨ (c 11) ∨ (c 28)) (h105 : (c 2) ∨ (c 11) ∨ (c 13) ∨ (c 22)) (h109 : (c 2) ∨ (c 13) ∨ (c 15) ∨ (c 26)) (h40 : ¬ (c 1) ∨ ¬ (c 27) ∨ ¬ (c 28)) (h32 : ¬ (c 1) ∨ ¬ (c 22) ∨ ¬ (c 23)) (h38 : ¬ (c 1) ∨ ¬ (c 25) ∨ ¬ (c 26)) (h119 : (c 2) ∨ (c 25) ∨ (c 27) ∨ (c 50)) (h115 : (c 2) ∨ (c 23) ∨ (c 25) ∨ (c 46)) (h62 : ¬ (c 1) ∨ ¬ (c 49) ∨ ¬ (c 50)) (h56 : ¬ (c 1) ∨ ¬ (c 45) ∨ ¬ (c 46)) (h195 : (c 4) ∨ (c 45) ∨ (c 49) ∨ (c 180)) (h353 : (c 4) ∨ ¬ (c 3) ∨ (c 9) ∨ (c 13) ∨ ¬ (c 180) ∨ (c 246)) : (c 13) ∨ ¬ (c 3) ∨ (c 9) ∨ (c 246) := by
  classical
  by_contra bad
  have n0 : ¬ (c 13) := by
    clear * - bad
    tauto
  have n1 : (c 3) := by
    clear * - bad
    tauto
  have n2 : ¬ (c 9) := by
    clear * - bad
    tauto
  have n3 : ¬ (c 246) := by
    clear * - bad
    tauto
  have u0 : (c 1) := by
    clear * - h253
    tauto
  have u1 : ¬ (c 2) := by
    clear * - h2 u0 n1
    tauto
  have u2 : ¬ (c 7) := by
    clear * - h327 n1
    tauto
  have u3 : ¬ (c 4) := by
    clear * - h412 n1 n3
    tauto
  have u4 : (c 14) := by
    clear * - h97 u1 u2 n2
    tauto
  have u5 : ¬ (c 11) := by
    clear * - h406 n1 u3 n0
    tauto
  have u6 : ¬ (c 15) := by
    clear * - h18 u0 u4
    tauto
  have u7 : (c 28) := by
    clear * - h171 u3 u2 u5
    tauto
  have u8 : (c 22) := by
    clear * - h105 u1 u5 n0
    tauto
  have u9 : (c 26) := by
    clear * - h109 u1 n0 u6
    tauto
  have u10 : ¬ (c 27) := by
    clear * - h40 u0 u7
    tauto
  have u11 : ¬ (c 23) := by
    clear * - h32 u0 u8
    tauto
  have u12 : ¬ (c 25) := by
    clear * - h38 u0 u9
    tauto
  have u13 : (c 50) := by
    clear * - h119 u1 u12 u10
    tauto
  have u14 : (c 46) := by
    clear * - h115 u1 u11 u12
    tauto
  have u15 : ¬ (c 49) := by
    clear * - h62 u0 u13
    tauto
  have u16 : ¬ (c 45) := by
    clear * - h56 u0 u14
    tauto
  have u17 : (c 180) := by
    clear * - h195 u3 u16 u15
    tauto
  clear * - h353 u3 n1 n2 n0 u17 n3
  tauto
theorem res433 (c : ℕ → Prop) (h253 : (c 1)) (h8 : ¬ (c 1) ∨ ¬ (c 7) ∨ ¬ (c 8)) (h10 : ¬ (c 1) ∨ ¬ (c 8) ∨ ¬ (c 9)) (h2 : ¬ (c 1) ∨ ¬ (c 2) ∨ ¬ (c 3)) (h412 : ¬ (c 4) ∨ ¬ (c 3) ∨ (c 246)) (h97 : (c 2) ∨ (c 7) ∨ (c 9) ∨ (c 14)) (h430 : ¬ (c 10) ∨ ¬ (c 3) ∨ (c 4) ∨ (c 9)) (h18 : ¬ (c 1) ∨ ¬ (c 14) ∨ ¬ (c 15)) (h93 : (c 2) ∨ (c 5) ∨ (c 7) ∨ (c 10)) (h432 : (c 13) ∨ ¬ (c 3) ∨ (c 9) ∨ (c 246)) (h16 : ¬ (c 1) ∨ ¬ (c 12) ∨ ¬ (c 13)) (h204 : ¬ (c 5) ∨ ¬ (c 8) ∨ ¬ (c 13) ∨ ¬ (c 40)) (h103 : (c 2) ∨ (c 10) ∨ (c 12) ∨ (c 20)) (h26 : ¬ (c 1) ∨ ¬ (c 19) ∨ ¬ (c 20)) (h227 : (c 7) ∨ (c 12) ∨ (c 19) ∨ (c 84)) (h239 : (c 9) ∨ (c 10) ∨ (c 19) ∨ (c 90)) (h218 : ¬ (c 6) ∨ ¬ (c 14) ∨ ¬ (c 20) ∨ ¬ (c 84)) (h169 : (c 4) ∨ (c 6) ∨ (c 10) ∨ (c 24)) (h134 : ¬ (c 3) ∨ ¬ (c 8) ∨ ¬ (c 11) ∨ ¬ (c 24)) (h101 : (c 2) ∨ (c 9) ∨ (c 11) ∨ (c 18)) (h408 : (c 9) ∨ ¬ (c 3) ∨ (c 4) ∨ (c 11) ∨ ¬ (c 13) ∨ (c 230)) (h24 : ¬ (c 1) ∨ ¬ (c 17) ∨ ¬ (c 18)) (h88 : ¬ (c 1) ∨ ¬ (c 230) ∨ ¬ (c 231)) (h111 : (c 2) ∨ (c 15) ∨ (c 17) ∨ (c 30)) (h233 : (c 7) ∨ (c 33) ∨ (c 40) ∨ (c 231)) (h160 : ¬ (c 3) ∨ ¬ (c 30) ∨ ¬ (c 33) ∨ ¬ (c 90)) : ¬ (c 8) ∨ ¬ (c 3) ∨ (c 246) := by
  classical
  by_contra bad
  have n0 : (c 8) := by
    clear * - bad
    tauto
  have n1 : (c 3) := by
    clear * - bad
    tauto
  have n2 : ¬ (c 246) := by
    clear * - bad
    tauto
  have u0 : (c 1) := by
    clear * - h253
    tauto
  have u1 : ¬ (c 7) := by
    clear * - h8 u0 n0
    tauto
  have u2 : ¬ (c 9) := by
    clear * - h10 u0 n0
    tauto
  have u3 : ¬ (c 2) := by
    clear * - h2 u0 n1
    tauto
  have u4 : ¬ (c 4) := by
    clear * - h412 n1 n2
    tauto
  have u5 : (c 14) := by
    clear * - h97 u3 u1 u2
    tauto
  have u6 : ¬ (c 10) := by
    clear * - h430 n1 u4 u2
    tauto
  have u7 : ¬ (c 15) := by
    clear * - h18 u0 u5
    tauto
  have u8 : (c 5) := by
    clear * - h93 u3 u1 u6
    tauto
  have u9 : (c 13) := by
    clear * - h432 n1 u2 n2
    tauto
  have u10 : ¬ (c 12) := by
    clear * - h16 u0 u9
    tauto
  have u11 : ¬ (c 40) := by
    clear * - h204 u8 n0 u9
    tauto
  have u12 : (c 20) := by
    clear * - h103 u3 u6 u10
    tauto
  have u13 : ¬ (c 19) := by
    clear * - h26 u0 u12
    tauto
  have u14 : (c 84) := by
    clear * - h227 u1 u10 u13
    tauto
  have u15 : (c 90) := by
    clear * - h239 u2 u6 u13
    tauto
  have u16 : ¬ (c 6) := by
    clear * - h218 u5 u12 u14
    tauto
  have u17 : (c 24) := by
    clear * - h169 u4 u16 u6
    tauto
  have u18 : ¬ (c 11) := by
    clear * - h134 n1 n0 u17
    tauto
  have u19 : (c 18) := by
    clear * - h101 u3 u2 u18
    tauto
  have u20 : (c 230) := by
    clear * - h408 u2 n1 u4 u18 u9
    tauto
  have u21 : ¬ (c 17) := by
    clear * - h24 u0 u19
    tauto
  have u22 : ¬ (c 231) := by
    clear * - h88 u0 u20
    tauto
  have u23 : (c 30) := by
    clear * - h111 u3 u7 u21
    tauto
  have u24 : (c 33) := by
    clear * - h233 u1 u11 u22
    tauto
  clear * - h160 n1 u23 u24 u15
  tauto
theorem res434 (c : ℕ → Prop) (h253 : (c 1)) (h412 : ¬ (c 4) ∨ ¬ (c 3) ∨ (c 246)) (h2 : ¬ (c 1) ∨ ¬ (c 2) ∨ ¬ (c 3)) (h327 : ¬ (c 7) ∨ ¬ (c 3)) (h433 : ¬ (c 8) ∨ ¬ (c 3) ∨ (c 246)) (h405 : (c 8) ∨ ¬ (c 3) ∨ (c 4) ∨ (c 13)) (h91 : (c 2) ∨ (c 4) ∨ (c 6) ∨ (c 8)) (h16 : ¬ (c 1) ∨ ¬ (c 12) ∨ ¬ (c 13)) (h427 : ¬ (c 10) ∨ ¬ (c 3) ∨ ¬ (c 13)) (h103 : (c 2) ∨ (c 10) ∨ (c 12) ∨ (c 20)) (h26 : ¬ (c 1) ∨ ¬ (c 19) ∨ ¬ (c 20)) (h402 : ¬ (c 9) ∨ ¬ (c 3) ∨ (c 4) ∨ (c 8) ∨ ¬ (c 20)) (h227 : (c 7) ∨ (c 12) ∨ (c 19) ∨ (c 84)) (h97 : (c 2) ∨ (c 7) ∨ (c 9) ∨ (c 14)) (h218 : ¬ (c 6) ∨ ¬ (c 14) ∨ ¬ (c 20) ∨ ¬ (c 84)) : (c 246) ∨ ¬ (c 3) := by
  classical
  by_contra bad
  have n0 : ¬ (c 246) := by
    clear * - bad
    tauto
  have n1 : (c 3) := by
    clear * - bad
    tauto
  have u0 : (c 1) := by
    clear * - h253
    tauto
  have u1 : ¬ (c 4) := by
    clear * - h412 n1 n0
    tauto
  have u2 : ¬ (c 2) := by
    clear * - h2 u0 n1
    tauto
  have u3 : ¬ (c 7) := by
    clear * - h327 n1
    tauto
  have u4 : ¬ (c 8) := by
    clear * - h433 n1 n0
    tauto
  have u5 : (c 13) := by
    clear * - h405 u4 n1 u1
    tauto
  have u6 : (c 6) := by
    clear * - h91 u2 u1 u4
    tauto
  have u7 : ¬ (c 12) := by
    clear * - h16 u0 u5
    tauto
  have u8 : ¬ (c 10) := by
    clear * - h427 n1 u5
    tauto
  have u9 : (c 20) := by
    clear * - h103 u2 u8 u7
    tauto
  have u10 : ¬ (c 19) := by
    clear * - h26 u0 u9
    tauto
  have u11 : ¬ (c 9) := by
    clear * - h402 n1 u1 u4 u9
    tauto
  have u12 : (c 84) := by
    clear * - h227 u3 u7 u10
    tauto
  have u13 : (c 14) := by
    clear * - h97 u2 u3 u11
    tauto
  clear * - h218 u6 u13 u9 u12
  tauto
theorem res435 (c : ℕ → Prop) (h253 : (c 1)) (h2 : ¬ (c 1) ∨ ¬ (c 2) ∨ ¬ (c 3)) (h327 : ¬ (c 7) ∨ ¬ (c 3)) (h91 : (c 2) ∨ (c 4) ∨ (c 6) ∨ (c 8)) (h405 : (c 8) ∨ ¬ (c 3) ∨ (c 4) ∨ (c 13)) (h16 : ¬ (c 1) ∨ ¬ (c 12) ∨ ¬ (c 13)) (h427 : ¬ (c 10) ∨ ¬ (c 3) ∨ ¬ (c 13)) (h103 : (c 2) ∨ (c 10) ∨ (c 12) ∨ (c 20)) (h26 : ¬ (c 1) ∨ ¬ (c 19) ∨ ¬ (c 20)) (h227 : (c 7) ∨ (c 12) ∨ (c 19) ∨ (c 84)) (h218 : ¬ (c 6) ∨ ¬ (c 14) ∨ ¬ (c 20) ∨ ¬ (c 84)) (h97 : (c 2) ∨ (c 7) ∨ (c 9) ∨ (c 14)) (h402 : ¬ (c 9) ∨ ¬ (c 3) ∨ (c 4) ∨ (c 8) ∨ ¬ (c 20)) : (c 8) ∨ ¬ (c 3) ∨ (c 4) := by
  classical
  by_contra bad
  have n0 : ¬ (c 8) := by
    clear * - bad
    tauto
  have n1 : (c 3) := by
    clear * - bad
    tauto
  have n2 : ¬ (c 4) := by
    clear * - bad
    tauto
  have u0 : (c 1) := by
    clear * - h253
    tauto
  have u1 : ¬ (c 2) := by
    clear * - h2 u0 n1
    tauto
  have u2 : ¬ (c 7) := by
    clear * - h327 n1
    tauto
  have u3 : (c 6) := by
    clear * - h91 u1 n2 n0
    tauto
  have u4 : (c 13) := by
    clear * - h405 n0 n1 n2
    tauto
  have u5 : ¬ (c 12) := by
    clear * - h16 u0 u4
    tauto
  have u6 : ¬ (c 10) := by
    clear * - h427 n1 u4
    tauto
  have u7 : (c 20) := by
    clear * - h103 u1 u6 u5
    tauto
  have u8 : ¬ (c 19) := by
    clear * - h26 u0 u7
    tauto
  have u9 : (c 84) := by
    clear * - h227 u2 u5 u8
    tauto
  have u10 : ¬ (c 14) := by
    clear * - h218 u3 u7 u9
    tauto
  have u11 : (c 9) := by
    clear * - h97 u1 u2 u10
    tauto
  clear * - h402 u11 n1 n2 n0 u7
  tauto
theorem res436 (c : ℕ → Prop) (h253 : (c 1)) (h2 : ¬ (c 1) ∨ ¬ (c 2) ∨ ¬ (c 3)) (h327 : ¬ (c 7) ∨ ¬ (c 3)) (h434 : (c 246) ∨ ¬ (c 3)) (h435 : (c 8) ∨ ¬ (c 3) ∨ (c 4)) (h90 : ¬ (c 1) ∨ ¬ (c 246) ∨ ¬ (c 247)) (h10 : ¬ (c 1) ∨ ¬ (c 8) ∨ ¬ (c 9)) (h97 : (c 2) ∨ (c 7) ∨ (c 9) ∨ (c 14)) (h430 : ¬ (c 10) ∨ ¬ (c 3) ∨ (c 4) ∨ (c 9)) (h18 : ¬ (c 1) ∨ ¬ (c 14) ∨ ¬ (c 15)) (h93 : (c 2) ∨ (c 5) ∨ (c 7) ∨ (c 10)) (h103 : (c 2) ∨ (c 10) ∨ (c 12) ∨ (c 20)) (h26 : ¬ (c 1) ∨ ¬ (c 19) ∨ ¬ (c 20)) (h227 : (c 7) ∨ (c 12) ∨ (c 19) ∨ (c 84)) (h239 : (c 9) ∨ (c 10) ∨ (c 19) ∨ (c 90)) (h218 : ¬ (c 6) ∨ ¬ (c 14) ∨ ¬ (c 20) ∨ ¬ (c 84)) (h169 : (c 4) ∨ (c 6) ∨ (c 10) ∨ (c 24)) (h134 : ¬ (c 3) ∨ ¬ (c 8) ∨ ¬ (c 11) ∨ ¬ (c 24)) (h101 : (c 2) ∨ (c 9) ∨ (c 11) ∨ (c 18)) (h24 : ¬ (c 1) ∨ ¬ (c 17) ∨ ¬ (c 18)) (h252 : ¬ (c 14) ∨ ¬ (c 18) ∨ ¬ (c 32) ∨ ¬ (c 252)) (h111 : (c 2) ∨ (c 15) ∨ (c 17) ∨ (c 30)) (h249 : (c 13) ∨ (c 19) ∨ (c 32) ∨ (c 247)) (h160 : ¬ (c 3) ∨ ¬ (c 30) ∨ ¬ (c 33) ∨ ¬ (c 90)) (h408 : (c 9) ∨ ¬ (c 3) ∨ (c 4) ∨ (c 11) ∨ ¬ (c 13) ∨ (c 230)) (h204 : ¬ (c 5) ∨ ¬ (c 8) ∨ ¬ (c 13) ∨ ¬ (c 40)) (h233 : (c 7) ∨ (c 33) ∨ (c 40) ∨ (c 231)) (h88 : ¬ (c 1) ∨ ¬ (c 230) ∨ ¬ (c 231)) : (c 12) ∨ ¬ (c 3) ∨ (c 4) ∨ ¬ (c 252) := by
  classical
  by_contra bad
  have n0 : ¬ (c 12) := by
    clear * - bad
    tauto
  have n1 : (c 3) := by
    clear * - bad
    tauto
  have n2 : ¬ (c 4) := by
    clear * - bad
    tauto
  have n3 : (c 252) := by
    clear * - bad
    tauto
  have u0 : (c 1) := by
    clear * - h253
    tauto
  have u1 : ¬ (c 2) := by
    clear * - h2 u0 n1
    tauto
  have u2 : ¬ (c 7) := by
    clear * - h327 n1
    tauto
  have u3 : (c 246) := by
    clear * - h434 n1
    tauto
  have u4 : (c 8) := by
    clear * - h435 n1 n2
    tauto
  have u5 : ¬ (c 247) := by
    clear * - h90 u0 u3
    tauto
  have u6 : ¬ (c 9) := by
    clear * - h10 u0 u4
    tauto
  have u7 : (c 14) := by
    clear * - h97 u1 u2 u6
    tauto
  have u8 : ¬ (c 10) := by
    clear * - h430 n1 n2 u6
    tauto
  have u9 : ¬ (c 15) := by
    clear * - h18 u0 u7
    tauto
  have u10 : (c 5) := by
    clear * - h93 u1 u2 u8
    tauto
  have u11 : (c 20) := by
    clear * - h103 u1 u8 n0
    tauto
  have u12 : ¬ (c 19) := by
    clear * - h26 u0 u11
    tauto
  have u13 : (c 84) := by
    clear * - h227 u2 n0 u12
    tauto
  have u14 : (c 90) := by
    clear * - h239 u6 u8 u12
    tauto
  have u15 : ¬ (c 6) := by
    clear * - h218 u7 u11 u13
    tauto
  have u16 : (c 24) := by
    clear * - h169 n2 u15 u8
    tauto
  have u17 : ¬ (c 11) := by
    clear * - h134 n1 u4 u16
    tauto
  have u18 : (c 18) := by
    clear * - h101 u1 u6 u17
    tauto
  have u19 : ¬ (c 17) := by
    clear * - h24 u0 u18
    tauto
  have u20 : ¬ (c 32) := by
    clear * - h252 u7 u18 n3
    tauto
  have u21 : (c 30) := by
    clear * - h111 u1 u9 u19
    tauto
  have u22 : (c 13) := by
    clear * - h249 u12 u20 u5
    tauto
  have u23 : ¬ (c 33) := by
    clear * - h160 n1 u21 u14
    tauto
  have u24 : (c 230) := by
    clear * - h408 u6 n1 n2 u17 u22
    tauto
  have u25 : ¬ (c 40) := by
    clear * - h204 u10 u4 u22
    tauto
  have u26 : (c 231) := by
    clear * - h233 u2 u23 u25
    tauto
  clear * - h88 u0 u24 u26
  tauto
theorem res437 (c : ℕ → Prop) (h253 : (c 1)) (h435 : (c 8) ∨ ¬ (c 3) ∨ (c 4)) (h2 : ¬ (c 1) ∨ ¬ (c 2) ∨ ¬ (c 3)) (h327 : ¬ (c 7) ∨ ¬ (c 3)) (h434 : (c 246) ∨ ¬ (c 3)) (h10 : ¬ (c 1) ∨ ¬ (c 8) ∨ ¬ (c 9)) (h90 : ¬ (c 1) ∨ ¬ (c 246) ∨ ¬ (c 247)) (h97 : (c 2) ∨ (c 7) ∨ (c 9) ∨ (c 14)) (h430 : ¬ (c 10) ∨ ¬ (c 3) ∨ (c 4) ∨ (c 9)) (h93 : (c 2) ∨ (c 5) ∨ (c 7) ∨ (c 10)) (h436 : (c 12) ∨ ¬ (c 3) ∨ (c 4) ∨ ¬ (c 252)) (h16 : ¬ (c 1) ∨ ¬ (c 12) ∨ ¬ (c 13)) (h406 : ¬ (c 11) ∨ ¬ (c 3) ∨ (c 4) ∨ (c 13)) (h175 : (c 4) ∨ (c 9) ∨ (c 13) ∨ (c 36)) (h101 : (c 2) ∨ (c 9) ∨ (c 11) ∨ (c 18)) (h48 : ¬ (c 1) ∨ ¬ (c 35) ∨ ¬ (c 36)) (h50 : ¬ (c 1) ∨ ¬ (c 36) ∨ ¬ (c 37)) (h252 : ¬ (c 14) ∨ ¬ (c 18) ∨ ¬ (c 32) ∨ ¬ (c 252)) (h121 : (c 2) ∨ (c 35) ∨ (c 37) ∨ (c 70)) (h249 : (c 13) ∨ (c 19) ∨ (c 32) ∨ (c 247)) (h206 : ¬ (c 5) ∨ ¬ (c 14) ∨ ¬ (c 19) ∨ ¬ (c 70)) : (c 4) ∨ ¬ (c 3) ∨ ¬ (c 252) := by
  classical
  by_contra bad
  have n0 : ¬ (c 4) := by
    clear * - bad
    tauto
  have n1 : (c 3) := by
    clear * - bad
    tauto
  have n2 : (c 252) := by
    clear * - bad
    tauto
  have u0 : (c 1) := by
    clear * - h253
    tauto
  have u1 : (c 8) := by
    clear * - h435 n1 n0
    tauto
  have u2 : ¬ (c 2) := by
    clear * - h2 u0 n1
    tauto
  have u3 : ¬ (c 7) := by
    clear * - h327 n1
    tauto
  have u4 : (c 246) := by
    clear * - h434 n1
    tauto
  have u5 : ¬ (c 9) := by
    clear * - h10 u0 u1
    tauto
  have u6 : ¬ (c 247) := by
    clear * - h90 u0 u4
    tauto
  have u7 : (c 14) := by
    clear * - h97 u2 u3 u5
    tauto
  have u8 : ¬ (c 10) := by
    clear * - h430 n1 n0 u5
    tauto
  have u9 : (c 5) := by
    clear * - h93 u2 u3 u8
    tauto
  have u10 : (c 12) := by
    clear * - h436 n1 n0 n2
    tauto
  have u11 : ¬ (c 13) := by
    clear * - h16 u0 u10
    tauto
  have u12 : ¬ (c 11) := by
    clear * - h406 n1 n0 u11
    tauto
  have u13 : (c 36) := by
    clear * - h175 n0 u5 u11
    tauto
  have u14 : (c 18) := by
    clear * - h101 u2 u5 u12
    tauto
  have u15 : ¬ (c 35) := by
    clear * - h48 u0 u13
    tauto
  have u16 : ¬ (c 37) := by
    clear * - h50 u0 u13
    tauto
  have u17 : ¬ (c 32) := by
    clear * - h252 u7 u14 n2
    tauto
  have u18 : (c 70) := by
    clear * - h121 u2 u15 u16
    tauto
  have u19 : (c 19) := by
    clear * - h249 u11 u17 u6
    tauto
  clear * - h206 u9 u7 u19 u18
  tauto
theorem res438 (c : ℕ → Prop) (h253 : (c 1)) (h2 : ¬ (c 1) ∨ ¬ (c 2) ∨ ¬ (c 3)) (h327 : ¬ (c 7) ∨ ¬ (c 3)) (h434 : (c 246) ∨ ¬ (c 3)) (h90 : ¬ (c 1) ∨ ¬ (c 246) ∨ ¬ (c 247)) (h437 : (c 4) ∨ ¬ (c 3) ∨ ¬ (c 252)) (h4 : ¬ (c 1) ∨ ¬ (c 4) ∨ ¬ (c 5)) (h275 : (c 7) ∨ ¬ (c 3) ∨ ¬ (c 4) ∨ (c 8)) (h93 : (c 2) ∨ (c 5) ∨ (c 7) ∨ (c 10)) (h10 : ¬ (c 1) ∨ ¬ (c 8) ∨ ¬ (c 9)) (h14 : ¬ (c 1) ∨ ¬ (c 10) ∨ ¬ (c 11)) (h355 : ¬ (c 10) ∨ ¬ (c 3) ∨ (c 9) ∨ ¬ (c 13)) (h97 : (c 2) ∨ (c 7) ∨ (c 9) ∨ (c 14)) (h101 : (c 2) ∨ (c 9) ∨ (c 11) ∨ (c 18)) (h105 : (c 2) ∨ (c 11) ∨ (c 13) ∨ (c 22)) (h18 : ¬ (c 1) ∨ ¬ (c 14) ∨ ¬ (c 15)) (h252 : ¬ (c 14) ∨ ¬ (c 18) ∨ ¬ (c 32) ∨ ¬ (c 252)) (h24 : ¬ (c 1) ∨ ¬ (c 17) ∨ ¬ (c 18)) (h30 : ¬ (c 1) ∨ ¬ (c 21) ∨ ¬ (c 22)) (h249 : (c 13) ∨ (c 19) ∨ (c 32) ∨ (c 247)) (h111 : (c 2) ∨ (c 15) ∨ (c 17) ∨ (c 30)) (h26 : ¬ (c 1) ∨ ¬ (c 19) ∨ ¬ (c 20)) (h42 : ¬ (c 1) ∨ ¬ (c 29) ∨ ¬ (c 30)) (h229 : (c 7) ∨ (c 13) ∨ (c 20) ∨ (c 91)) (h78 : ¬ (c 1) ∨ ¬ (c 90) ∨ ¬ (c 91)) (h219 : (c 6) ∨ (c 15) ∨ (c 21) ∨ (c 90)) (h170 : ¬ (c 4) ∨ ¬ (c 6) ∨ ¬ (c 10) ∨ ¬ (c 24)) (h209 : (c 5) ∨ (c 24) ∨ (c 29) ∨ (c 120)) (h231 : (c 7) ∨ (c 17) ∨ (c 24) ∨ (c 119)) (h82 : ¬ (c 1) ∨ ¬ (c 119) ∨ ¬ (c 120)) : ¬ (c 3) ∨ ¬ (c 252) := by
  classical
  by_contra bad
  have n0 : (c 3) := by
    clear * - bad
    tauto
  have n1 : (c 252) := by
    clear * - bad
    tauto
  have u0 : (c 1) := by
    clear * - h253
    tauto
  have u1 : ¬ (c 2) := by
    clear * - h2 u0 n0
    tauto
  have u2 : ¬ (c 7) := by
    clear * - h327 n0
    tauto
  have u3 : (c 246) := by
    clear * - h434 n0
    tauto
  have u4 : ¬ (c 247) := by
    clear * - h90 u0 u3
    tauto
  have u5 : (c 4) := by
    clear * - h437 n0 n1
    tauto
  have u6 : ¬ (c 5) := by
    clear * - h4 u0 u5
    tauto
  have u7 : (c 8) := by
    clear * - h275 u2 n0 u5
    tauto
  have u8 : (c 10) := by
    clear * - h93 u1 u6 u2
    tauto
  have u9 : ¬ (c 9) := by
    clear * - h10 u0 u7
    tauto
  have u10 : ¬ (c 11) := by
    clear * - h14 u0 u8
    tauto
  have u11 : ¬ (c 13) := by
    clear * - h355 u8 n0 u9
    tauto
  have u12 : (c 14) := by
    clear * - h97 u1 u2 u9
    tauto
  have u13 : (c 18) := by
    clear * - h101 u1 u9 u10
    tauto
  have u14 : (c 22) := by
    clear * - h105 u1 u10 u11
    tauto
  have u15 : ¬ (c 15) := by
    clear * - h18 u0 u12
    tauto
  have u16 : ¬ (c 32) := by
    clear * - h252 u12 u13 n1
    tauto
  have u17 : ¬ (c 17) := by
    clear * - h24 u0 u13
    tauto
  have u18 : ¬ (c 21) := by
    clear * - h30 u0 u14
    tauto
  have u19 : (c 19) := by
    clear * - h249 u11 u16 u4
    tauto
  have u20 : (c 30) := by
    clear * - h111 u1 u15 u17
    tauto
  have u21 : ¬ (c 20) := by
    clear * - h26 u0 u19
    tauto
  have u22 : ¬ (c 29) := by
    clear * - h42 u0 u20
    tauto
  have u23 : (c 91) := by
    clear * - h229 u2 u11 u21
    tauto
  have u24 : ¬ (c 90) := by
    clear * - h78 u0 u23
    tauto
  have u25 : (c 6) := by
    clear * - h219 u15 u18 u24
    tauto
  have u26 : ¬ (c 24) := by
    clear * - h170 u5 u25 u8
    tauto
  have u27 : (c 120) := by
    clear * - h209 u6 u26 u22
    tauto
  have u28 : (c 119) := by
    clear * - h231 u2 u17 u26
    tauto
  clear * - h82 u0 u28 u27
  tauto
theorem res439 (c : ℕ → Prop) (h253 : (c 1)) (h438 : ¬ (c 3) ∨ ¬ (c 252)) (h8 : ¬ (c 1) ∨ ¬ (c 7) ∨ ¬ (c 8)) (h10 : ¬ (c 1) ∨ ¬ (c 8) ∨ ¬ (c 9)) (h4 : ¬ (c 1) ∨ ¬ (c 4) ∨ ¬ (c 5)) (h14 : ¬ (c 1) ∨ ¬ (c 10) ∨ ¬ (c 11)) (h421 : ¬ (c 4) ∨ (c 3) ∨ (c 246)) (h97 : (c 2) ∨ (c 7) ∨ (c 9) ∨ (c 14)) (h101 : (c 2) ∨ (c 9) ∨ (c 11) ∨ (c 18)) (h105 : (c 2) ∨ (c 11) ∨ (c 13) ∨ (c 22)) (h90 : ¬ (c 1) ∨ ¬ (c 246) ∨ ¬ (c 247)) (h18 : ¬ (c 1) ∨ ¬ (c 14) ∨ ¬ (c 15)) (h252 : ¬ (c 14) ∨ ¬ (c 18) ∨ ¬ (c 32) ∨ ¬ (c 252)) (h24 : ¬ (c 1) ∨ ¬ (c 17) ∨ ¬ (c 18)) (h30 : ¬ (c 1) ∨ ¬ (c 21) ∨ ¬ (c 22)) (h249 : (c 13) ∨ (c 19) ∨ (c 32) ∨ (c 247)) (h111 : (c 2) ∨ (c 15) ∨ (c 17) ∨ (c 30)) (h26 : ¬ (c 1) ∨ ¬ (c 19) ∨ ¬ (c 20)) (h42 : ¬ (c 1) ∨ ¬ (c 29) ∨ ¬ (c 30)) (h229 : (c 7) ∨ (c 13) ∨ (c 20) ∨ (c 91)) (h78 : ¬ (c 1) ∨ ¬ (c 90) ∨ ¬ (c 91)) (h219 : (c 6) ∨ (c 15) ∨ (c 21) ∨ (c 90)) (h170 : ¬ (c 4) ∨ ¬ (c 6) ∨ ¬ (c 10) ∨ ¬ (c 24)) (h209 : (c 5) ∨ (c 24) ∨ (c 29) ∨ (c 120)) (h231 : (c 7) ∨ (c 17) ∨ (c 24) ∨ (c 119)) (h82 : ¬ (c 1) ∨ ¬ (c 119) ∨ ¬ (c 120)) : (c 2) ∨ ¬ (c 4) ∨ ¬ (c 8) ∨ ¬ (c 10) ∨ (c 13) ∨ ¬ (c 252) := by
  classical
  by_contra bad
  have n0 : ¬ (c 2) := by
    clear * - bad
    tauto
  have n1 : (c 4) := by
    clear * - bad
    tauto
  have n2 : (c 8) := by
    clear * - bad
    tauto
  have n3 : (c 10) := by
    clear * - bad
    tauto
  have n4 : ¬ (c 13) := by
    clear * - bad
    tauto
  have n5 : (c 252) := by
    clear * - bad
    tauto
  have u0 : (c 1) := by
    clear * - h253
    tauto
  have u1 : ¬ (c 3) := by
    clear * - h438 n5
    tauto
  have u2 : ¬ (c 7) := by
    clear * - h8 u0 n2
    tauto
  have u3 : ¬ (c 9) := by
    clear * - h10 u0 n2
    tauto
  have u4 : ¬ (c 5) := by
    clear * - h4 u0 n1
    tauto
  have u5 : ¬ (c 11) := by
    clear * - h14 u0 n3
    tauto
  have u6 : (c 246) := by
    clear * - h421 n1 u1
    tauto
  have u7 : (c 14) := by
    clear * - h97 n0 u2 u3
    tauto
  have u8 : (c 18) := by
    clear * - h101 n0 u3 u5
    tauto
  have u9 : (c 22) := by
    clear * - h105 n0 u5 n4
    tauto
  have u10 : ¬ (c 247) := by
    clear * - h90 u0 u6
    tauto
  have u11 : ¬ (c 15) := by
    clear * - h18 u0 u7
    tauto
  have u12 : ¬ (c 32) := by
    clear * - h252 u7 u8 n5
    tauto
  have u13 : ¬ (c 17) := by
    clear * - h24 u0 u8
    tauto
  have u14 : ¬ (c 21) := by
    clear * - h30 u0 u9
    tauto
  have u15 : (c 19) := by
    clear * - h249 n4 u12 u10
    tauto
  have u16 : (c 30) := by
    clear * - h111 n0 u11 u13
    tauto
  have u17 : ¬ (c 20) := by
    clear * - h26 u0 u15
    tauto
  have u18 : ¬ (c 29) := by
    clear * - h42 u0 u16
    tauto
  have u19 : (c 91) := by
    clear * - h229 u2 n4 u17
    tauto
  have u20 : ¬ (c 90) := by
    clear * - h78 u0 u19
    tauto
  have u21 : (c 6) := by
    clear * - h219 u11 u14 u20
    tauto
  have u22 : ¬ (c 24) := by
    clear * - h170 n1 u21 n3
    tauto
  have u23 : (c 120) := by
    clear * - h209 u4 u22 u18
    tauto
  have u24 : (c 119) := by
    clear * - h231 u2 u13 u22
    tauto
  clear * - h82 u0 u24 u23
  tauto
theorem res440 (c : ℕ → Prop) (h253 : (c 1)) (h12 : ¬ (c 1) ∨ ¬ (c 9) ∨ ¬ (c 10)) (h438 : ¬ (c 3) ∨ ¬ (c 252)) (h8 : ¬ (c 1) ∨ ¬ (c 7) ∨ ¬ (c 8)) (h4 : ¬ (c 1) ∨ ¬ (c 4) ∨ ¬ (c 5)) (h439 : (c 2) ∨ ¬ (c 4) ∨ ¬ (c 8) ∨ ¬ (c 10) ∨ (c 13) ∨ ¬ (c 252)) (h92 : ¬ (c 2) ∨ ¬ (c 4) ∨ ¬ (c 6) ∨ ¬ (c 8)) (h129 : (c 3) ∨ (c 6) ∨ (c 9) ∨ (c 18)) (h24 : ¬ (c 1) ∨ ¬ (c 17) ∨ ¬ (c 18)) (h389 : ¬ (c 10) ∨ ¬ (c 2) ∨ (c 3) ∨ ¬ (c 4) ∨ (c 6) ∨ (c 7) ∨ (c 14) ∨ (c 17)) (h18 : ¬ (c 1) ∨ ¬ (c 14) ∨ ¬ (c 15)) (h365 : (c 12) ∨ (c 3) ∨ (c 5) ∨ (c 7) ∨ (c 15)) (h345 : ¬ (c 4) ∨ ¬ (c 2) ∨ (c 3) ∨ (c 6) ∨ (c 7) ∨ ¬ (c 12) ∨ (c 17) ∨ (c 120)) (h108 : ¬ (c 2) ∨ ¬ (c 12) ∨ ¬ (c 14) ∨ ¬ (c 24)) (h82 : ¬ (c 1) ∨ ¬ (c 119) ∨ ¬ (c 120)) (h231 : (c 7) ∨ (c 17) ∨ (c 24) ∨ (c 119)) : ¬ (c 10) ∨ ¬ (c 4) ∨ ¬ (c 8) ∨ (c 13) ∨ ¬ (c 252) := by
  classical
  by_contra bad
  have n0 : (c 10) := by
    clear * - bad
    tauto
  have n1 : (c 4) := by
    clear * - bad
    tauto
  have n2 : (c 8) := by
    clear * - bad
    tauto
  have n3 : ¬ (c 13) := by
    clear * - bad
    tauto
  have n4 : (c 252) := by
    clear * - bad
    tauto
  have u0 : (c 1) := by
    clear * - h253
    tauto
  have u1 : ¬ (c 9) := by
    clear * - h12 u0 n0
    tauto
  have u2 : ¬ (c 3) := by
    clear * - h438 n4
    tauto
  have u3 : ¬ (c 7) := by
    clear * - h8 u0 n2
    tauto
  have u4 : ¬ (c 5) := by
    clear * - h4 u0 n1
    tauto
  have u5 : (c 2) := by
    clear * - h439 n1 n2 n0 n3 n4
    tauto
  have u6 : ¬ (c 6) := by
    clear * - h92 u5 n1 n2
    tauto
  have u7 : (c 18) := by
    clear * - h129 u2 u6 u1
    tauto
  have u8 : ¬ (c 17) := by
    clear * - h24 u0 u7
    tauto
  have u9 : (c 14) := by
    clear * - h389 n0 u5 u2 n1 u6 u3 u8
    tauto
  have u10 : ¬ (c 15) := by
    clear * - h18 u0 u9
    tauto
  have u11 : (c 12) := by
    clear * - h365 u2 u4 u3 u10
    tauto
  have u12 : (c 120) := by
    clear * - h345 n1 u5 u2 u6 u3 u11 u8
    tauto
  have u13 : ¬ (c 24) := by
    clear * - h108 u5 u11 u9
    tauto
  have u14 : ¬ (c 119) := by
    clear * - h82 u0 u12
    tauto
  clear * - h231 u3 u8 u13 u14
  tauto
theorem res441 (c : ℕ → Prop) (h253 : (c 1)) (h438 : ¬ (c 3) ∨ ¬ (c 252)) (h4 : ¬ (c 1) ∨ ¬ (c 4) ∨ ¬ (c 5)) (h8 : ¬ (c 1) ∨ ¬ (c 7) ∨ ¬ (c 8)) (h10 : ¬ (c 1) ∨ ¬ (c 8) ∨ ¬ (c 9)) (h440 : ¬ (c 10) ∨ ¬ (c 4) ∨ ¬ (c 8) ∨ (c 13) ∨ ¬ (c 252)) (h131 : (c 3) ∨ (c 7) ∨ (c 10) ∨ (c 21)) (h93 : (c 2) ∨ (c 5) ∨ (c 7) ∨ (c 10)) (h28 : ¬ (c 1) ∨ ¬ (c 20) ∨ ¬ (c 21)) (h30 : ¬ (c 1) ∨ ¬ (c 21) ∨ ¬ (c 22)) (h92 : ¬ (c 2) ∨ ¬ (c 4) ∨ ¬ (c 6) ∨ ¬ (c 8)) (h129 : (c 3) ∨ (c 6) ∨ (c 9) ∨ (c 18)) (h24 : ¬ (c 1) ∨ ¬ (c 17) ∨ ¬ (c 18)) (h207 : (c 5) ∨ (c 17) ∨ (c 22) ∨ (c 85)) (h76 : ¬ (c 1) ∨ ¬ (c 84) ∨ ¬ (c 85)) (h217 : (c 6) ∨ (c 14) ∨ (c 20) ∨ (c 84)) (h18 : ¬ (c 1) ∨ ¬ (c 14) ∨ ¬ (c 15)) (h365 : (c 12) ∨ (c 3) ∨ (c 5) ∨ (c 7) ∨ (c 15)) (h345 : ¬ (c 4) ∨ ¬ (c 2) ∨ (c 3) ∨ (c 6) ∨ (c 7) ∨ ¬ (c 12) ∨ (c 17) ∨ (c 120)) (h108 : ¬ (c 2) ∨ ¬ (c 12) ∨ ¬ (c 14) ∨ ¬ (c 24)) (h82 : ¬ (c 1) ∨ ¬ (c 119) ∨ ¬ (c 120)) (h231 : (c 7) ∨ (c 17) ∨ (c 24) ∨ (c 119)) : (c 13) ∨ ¬ (c 4) ∨ ¬ (c 8) ∨ ¬ (c 252) := by
  classical
  by_contra bad
  have n0 : ¬ (c 13) := by
    clear * - bad
    tauto
  have n1 : (c 4) := by
    clear * - bad
    tauto
  have n2 : (c 8) := by
    clear * - bad
    tauto
  have n3 : (c 252) := by
    clear * - bad
    tauto
  have u0 : (c 1) := by
    clear * - h253
    tauto
  have u1 : ¬ (c 3) := by
    clear * - h438 n3
    tauto
  have u2 : ¬ (c 5) := by
    clear * - h4 u0 n1
    tauto
  have u3 : ¬ (c 7) := by
    clear * - h8 u0 n2
    tauto
  have u4 : ¬ (c 9) := by
    clear * - h10 u0 n2
    tauto
  have u5 : ¬ (c 10) := by
    clear * - h440 n1 n2 n0 n3
    tauto
  have u6 : (c 21) := by
    clear * - h131 u1 u3 u5
    tauto
  have u7 : (c 2) := by
    clear * - h93 u2 u3 u5
    tauto
  have u8 : ¬ (c 20) := by
    clear * - h28 u0 u6
    tauto
  have u9 : ¬ (c 22) := by
    clear * - h30 u0 u6
    tauto
  have u10 : ¬ (c 6) := by
    clear * - h92 u7 n1 n2
    tauto
  have u11 : (c 18) := by
    clear * - h129 u1 u10 u4
    tauto
  have u12 : ¬ (c 17) := by
    clear * - h24 u0 u11
    tauto
  have u13 : (c 85) := by
    clear * - h207 u2 u12 u9
    tauto
  have u14 : ¬ (c 84) := by
    clear * - h76 u0 u13
    tauto
  have u15 : (c 14) := by
    clear * - h217 u10 u8 u14
    tauto
  have u16 : ¬ (c 15) := by
    clear * - h18 u0 u15
    tauto
  have u17 : (c 12) := by
    clear * - h365 u1 u2 u3 u16
    tauto
  have u18 : (c 120) := by
    clear * - h345 n1 u7 u1 u10 u3 u17 u12
    tauto
  have u19 : ¬ (c 24) := by
    clear * - h108 u7 u17 u15
    tauto
  have u20 : ¬ (c 119) := by
    clear * - h82 u0 u18
    tauto
  clear * - h231 u3 u12 u19 u20
  tauto
theorem res442 (c : ℕ → Prop) (h253 : (c 1)) (h8 : ¬ (c 1) ∨ ¬ (c 7) ∨ ¬ (c 8)) (h10 : ¬ (c 1) ∨ ¬ (c 8) ∨ ¬ (c 9)) (h438 : ¬ (c 3) ∨ ¬ (c 252)) (h4 : ¬ (c 1) ∨ ¬ (c 4) ∨ ¬ (c 5)) (h441 : (c 13) ∨ ¬ (c 4) ∨ ¬ (c 8) ∨ ¬ (c 252)) (h16 : ¬ (c 1) ∨ ¬ (c 12) ∨ ¬ (c 13)) (h365 : (c 12) ∨ (c 3) ∨ (c 5) ∨ (c 7) ∨ (c 15)) (h18 : ¬ (c 1) ∨ ¬ (c 14) ∨ ¬ (c 15)) (h97 : (c 2) ∨ (c 7) ∨ (c 9) ∨ (c 14)) (h92 : ¬ (c 2) ∨ ¬ (c 4) ∨ ¬ (c 6) ∨ ¬ (c 8)) (h129 : (c 3) ∨ (c 6) ∨ (c 9) ∨ (c 18)) (h24 : ¬ (c 1) ∨ ¬ (c 17) ∨ ¬ (c 18)) (h389 : ¬ (c 10) ∨ ¬ (c 2) ∨ (c 3) ∨ ¬ (c 4) ∨ (c 6) ∨ (c 7) ∨ (c 14) ∨ (c 17)) (h131 : (c 3) ∨ (c 7) ∨ (c 10) ∨ (c 21)) (h28 : ¬ (c 1) ∨ ¬ (c 20) ∨ ¬ (c 21)) (h30 : ¬ (c 1) ∨ ¬ (c 21) ∨ ¬ (c 22)) (h217 : (c 6) ∨ (c 14) ∨ (c 20) ∨ (c 84)) (h207 : (c 5) ∨ (c 17) ∨ (c 22) ∨ (c 85)) (h76 : ¬ (c 1) ∨ ¬ (c 84) ∨ ¬ (c 85)) : ¬ (c 8) ∨ ¬ (c 4) ∨ ¬ (c 252) := by
  classical
  by_contra bad
  have n0 : (c 8) := by
    clear * - bad
    tauto
  have n1 : (c 4) := by
    clear * - bad
    tauto
  have n2 : (c 252) := by
    clear * - bad
    tauto
  have u0 : (c 1) := by
    clear * - h253
    tauto
  have u1 : ¬ (c 7) := by
    clear * - h8 u0 n0
    tauto
  have u2 : ¬ (c 9) := by
    clear * - h10 u0 n0
    tauto
  have u3 : ¬ (c 3) := by
    clear * - h438 n2
    tauto
  have u4 : ¬ (c 5) := by
    clear * - h4 u0 n1
    tauto
  have u5 : (c 13) := by
    clear * - h441 n1 n0 n2
    tauto
  have u6 : ¬ (c 12) := by
    clear * - h16 u0 u5
    tauto
  have u7 : (c 15) := by
    clear * - h365 u6 u3 u4 u1
    tauto
  have u8 : ¬ (c 14) := by
    clear * - h18 u0 u7
    tauto
  have u9 : (c 2) := by
    clear * - h97 u1 u2 u8
    tauto
  have u10 : ¬ (c 6) := by
    clear * - h92 u9 n1 n0
    tauto
  have u11 : (c 18) := by
    clear * - h129 u3 u10 u2
    tauto
  have u12 : ¬ (c 17) := by
    clear * - h24 u0 u11
    tauto
  have u13 : ¬ (c 10) := by
    clear * - h389 u9 u3 n1 u10 u1 u8 u12
    tauto
  have u14 : (c 21) := by
    clear * - h131 u3 u1 u13
    tauto
  have u15 : ¬ (c 20) := by
    clear * - h28 u0 u14
    tauto
  have u16 : ¬ (c 22) := by
    clear * - h30 u0 u14
    tauto
  have u17 : (c 84) := by
    clear * - h217 u10 u8 u15
    tauto
  have u18 : (c 85) := by
    clear * - h207 u4 u12 u16
    tauto
  clear * - h76 u0 u17 u18
  tauto
theorem res443 (c : ℕ → Prop) (h253 : (c 1)) (h4 : ¬ (c 1) ∨ ¬ (c 4) ∨ ¬ (c 5)) (h438 : ¬ (c 3) ∨ ¬ (c 252)) (h442 : ¬ (c 8) ∨ ¬ (c 4) ∨ ¬ (c 252)) (h418 : (c 8) ∨ (c 3) ∨ ¬ (c 4) ∨ (c 140)) (h127 : (c 3) ∨ (c 5) ∨ (c 8) ∨ (c 15)) (h84 : ¬ (c 1) ∨ ¬ (c 140) ∨ ¬ (c 141)) (h18 : ¬ (c 1) ∨ ¬ (c 14) ∨ ¬ (c 15)) (h379 : (c 8) ∨ (c 3) ∨ ¬ (c 4) ∨ (c 6) ∨ (c 141)) (h6 : ¬ (c 1) ∨ ¬ (c 6) ∨ ¬ (c 7)) (h375 : ¬ (c 4) ∨ ¬ (c 2) ∨ (c 3) ∨ (c 7) ∨ (c 8) ∨ ¬ (c 140)) (h93 : (c 2) ∨ (c 5) ∨ (c 7) ∨ (c 10)) (h97 : (c 2) ∨ (c 7) ∨ (c 9) ∨ (c 14)) (h12 : ¬ (c 1) ∨ ¬ (c 9) ∨ ¬ (c 10)) : ¬ (c 4) ∨ ¬ (c 252) := by
  classical
  by_contra bad
  have n0 : (c 4) := by
    clear * - bad
    tauto
  have n1 : (c 252) := by
    clear * - bad
    tauto
  have u0 : (c 1) := by
    clear * - h253
    tauto
  have u1 : ¬ (c 5) := by
    clear * - h4 u0 n0
    tauto
  have u2 : ¬ (c 3) := by
    clear * - h438 n1
    tauto
  have u3 : ¬ (c 8) := by
    clear * - h442 n0 n1
    tauto
  have u4 : (c 140) := by
    clear * - h418 u3 u2 n0
    tauto
  have u5 : (c 15) := by
    clear * - h127 u2 u1 u3
    tauto
  have u6 : ¬ (c 141) := by
    clear * - h84 u0 u4
    tauto
  have u7 : ¬ (c 14) := by
    clear * - h18 u0 u5
    tauto
  have u8 : (c 6) := by
    clear * - h379 u3 u2 n0 u6
    tauto
  have u9 : ¬ (c 7) := by
    clear * - h6 u0 u8
    tauto
  have u10 : ¬ (c 2) := by
    clear * - h375 n0 u2 u9 u3 u4
    tauto
  have u11 : (c 10) := by
    clear * - h93 u10 u1 u9
    tauto
  have u12 : (c 9) := by
    clear * - h97 u10 u9 u7
    tauto
  clear * - h12 u0 u12 u11
  tauto
theorem res444 (c : ℕ → Prop) (h253 : (c 1)) (h438 : ¬ (c 3) ∨ ¬ (c 252)) (h443 : ¬ (c 4) ∨ ¬ (c 252)) (h133 : (c 3) ∨ (c 8) ∨ (c 11) ∨ (c 24)) (h91 : (c 2) ∨ (c 4) ∨ (c 6) ∨ (c 8)) (h34 : ¬ (c 1) ∨ ¬ (c 23) ∨ ¬ (c 24)) (h36 : ¬ (c 1) ∨ ¬ (c 24) ∨ ¬ (c 25)) (h6 : ¬ (c 1) ∨ ¬ (c 6) ∨ ¬ (c 7)) (h115 : (c 2) ∨ (c 23) ∨ (c 25) ∨ (c 46)) (h125 : (c 3) ∨ (c 4) ∨ (c 7) ∨ (c 12)) (h171 : (c 4) ∨ (c 7) ∨ (c 11) ∨ (c 28)) (h56 : ¬ (c 1) ∨ ¬ (c 45) ∨ ¬ (c 46)) (h16 : ¬ (c 1) ∨ ¬ (c 12) ∨ ¬ (c 13)) (h40 : ¬ (c 1) ∨ ¬ (c 27) ∨ ¬ (c 28)) (h105 : (c 2) ∨ (c 11) ∨ (c 13) ∨ (c 22)) (h119 : (c 2) ∨ (c 25) ∨ (c 27) ∨ (c 50)) (h30 : ¬ (c 1) ∨ ¬ (c 21) ∨ ¬ (c 22)) (h62 : ¬ (c 1) ∨ ¬ (c 49) ∨ ¬ (c 50)) (h131 : (c 3) ∨ (c 7) ∨ (c 10) ∨ (c 21)) (h195 : (c 4) ∨ (c 45) ∨ (c 49) ∨ (c 180)) (h12 : ¬ (c 1) ∨ ¬ (c 9) ∨ ¬ (c 10)) (h246 : ¬ (c 10) ∨ ¬ (c 18) ∨ ¬ (c 28) ∨ ¬ (c 180)) (h101 : (c 2) ∨ (c 9) ∨ (c 11) ∨ (c 18)) : (c 2) ∨ (c 8) ∨ (c 11) ∨ ¬ (c 252) := by
  classical
  by_contra bad
  have n0 : ¬ (c 2) := by
    clear * - bad
    tauto
  have n1 : ¬ (c 8) := by
    clear * - bad
    tauto
  have n2 : ¬ (c 11) := by
    clear * - bad
    tauto
  have n3 : (c 252) := by
    clear * - bad
    tauto
  have u0 : (c 1) := by
    clear * - h253
    tauto
  have u1 : ¬ (c 3) := by
    clear * - h438 n3
    tauto
  have u2 : ¬ (c 4) := by
    clear * - h443 n3
    tauto
  have u3 : (c 24) := by
    clear * - h133 u1 n1 n2
    tauto
  have u4 : (c 6) := by
    clear * - h91 n0 u2 n1
    tauto
  have u5 : ¬ (c 23) := by
    clear * - h34 u0 u3
    tauto
  have u6 : ¬ (c 25) := by
    clear * - h36 u0 u3
    tauto
  have u7 : ¬ (c 7) := by
    clear * - h6 u0 u4
    tauto
  have u8 : (c 46) := by
    clear * - h115 n0 u5 u6
    tauto
  have u9 : (c 12) := by
    clear * - h125 u1 u2 u7
    tauto
  have u10 : (c 28) := by
    clear * - h171 u2 u7 n2
    tauto
  have u11 : ¬ (c 45) := by
    clear * - h56 u0 u8
    tauto
  have u12 : ¬ (c 13) := by
    clear * - h16 u0 u9
    tauto
  have u13 : ¬ (c 27) := by
    clear * - h40 u0 u10
    tauto
  have u14 : (c 22) := by
    clear * - h105 n0 n2 u12
    tauto
  have u15 : (c 50) := by
    clear * - h119 n0 u6 u13
    tauto
  have u16 : ¬ (c 21) := by
    clear * - h30 u0 u14
    tauto
  have u17 : ¬ (c 49) := by
    clear * - h62 u0 u15
    tauto
  have u18 : (c 10) := by
    clear * - h131 u1 u7 u16
    tauto
  have u19 : (c 180) := by
    clear * - h195 u2 u11 u17
    tauto
  have u20 : ¬ (c 9) := by
    clear * - h12 u0 u18
    tauto
  have u21 : ¬ (c 18) := by
    clear * - h246 u18 u10 u19
    tauto
  clear * - h101 n0 u20 n2 u21
  tauto
theorem res445 (c : ℕ → Prop) (h253 : (c 1)) (h438 : ¬ (c 3) ∨ ¬ (c 252)) (h443 : ¬ (c 4) ∨ ¬ (c 252)) (h125 : (c 3) ∨ (c 4) ∨ (c 7) ∨ (c 12)) (h171 : (c 4) ∨ (c 7) ∨ (c 11) ∨ (c 28)) (h16 : ¬ (c 1) ∨ ¬ (c 12) ∨ ¬ (c 13)) (h40 : ¬ (c 1) ∨ ¬ (c 27) ∨ ¬ (c 28)) (h189 : (c 4) ∨ (c 23) ∨ (c 27) ∨ (c 92)) (h80 : ¬ (c 1) ∨ ¬ (c 91) ∨ ¬ (c 92)) (h229 : (c 7) ∨ (c 13) ∨ (c 20) ∨ (c 91)) (h28 : ¬ (c 1) ∨ ¬ (c 20) ∨ ¬ (c 21)) (h104 : ¬ (c 2) ∨ ¬ (c 10) ∨ ¬ (c 12) ∨ ¬ (c 20)) (h131 : (c 3) ∨ (c 7) ∨ (c 10) ∨ (c 21)) : (c 7) ∨ ¬ (c 2) ∨ (c 11) ∨ (c 23) ∨ ¬ (c 252) := by
  classical
  by_contra bad
  have n0 : ¬ (c 7) := by
    clear * - bad
    tauto
  have n1 : (c 2) := by
    clear * - bad
    tauto
  have n2 : ¬ (c 11) := by
    clear * - bad
    tauto
  have n3 : ¬ (c 23) := by
    clear * - bad
    tauto
  have n4 : (c 252) := by
    clear * - bad
    tauto
  have u0 : (c 1) := by
    clear * - h253
    tauto
  have u1 : ¬ (c 3) := by
    clear * - h438 n4
    tauto
  have u2 : ¬ (c 4) := by
    clear * - h443 n4
    tauto
  have u3 : (c 12) := by
    clear * - h125 u1 u2 n0
    tauto
  have u4 : (c 28) := by
    clear * - h171 u2 n0 n2
    tauto
  have u5 : ¬ (c 13) := by
    clear * - h16 u0 u3
    tauto
  have u6 : ¬ (c 27) := by
    clear * - h40 u0 u4
    tauto
  have u7 : (c 92) := by
    clear * - h189 u2 n3 u6
    tauto
  have u8 : ¬ (c 91) := by
    clear * - h80 u0 u7
    tauto
  have u9 : (c 20) := by
    clear * - h229 n0 u5 u8
    tauto
  have u10 : ¬ (c 21) := by
    clear * - h28 u0 u9
    tauto
  have u11 : ¬ (c 10) := by
    clear * - h104 n1 u3 u9
    tauto
  clear * - h131 u1 n0 u11 u10
  tauto
theorem res446 (c : ℕ → Prop) (h253 : (c 1)) (h12 : ¬ (c 1) ∨ ¬ (c 9) ∨ ¬ (c 10)) (h14 : ¬ (c 1) ∨ ¬ (c 10) ∨ ¬ (c 11)) (h438 : ¬ (c 3) ∨ ¬ (c 252)) (h443 : ¬ (c 4) ∨ ¬ (c 252)) (h133 : (c 3) ∨ (c 8) ∨ (c 11) ∨ (c 24)) (h34 : ¬ (c 1) ∨ ¬ (c 23) ∨ ¬ (c 24)) (h444 : (c 2) ∨ (c 8) ∨ (c 11) ∨ ¬ (c 252)) (h445 : (c 7) ∨ ¬ (c 2) ∨ (c 11) ∨ (c 23) ∨ ¬ (c 252)) (h6 : ¬ (c 1) ∨ ¬ (c 6) ∨ ¬ (c 7)) (h424 : ¬ (c 12) ∨ (c 3) ∨ (c 4) ∨ ¬ (c 7) ∨ (c 8)) (h129 : (c 3) ∨ (c 6) ∨ (c 9) ∨ (c 18)) (h173 : (c 4) ∨ (c 8) ∨ (c 12) ∨ (c 32)) (h44 : ¬ (c 1) ∨ ¬ (c 32) ∨ ¬ (c 33)) (h252 : ¬ (c 14) ∨ ¬ (c 18) ∨ ¬ (c 32) ∨ ¬ (c 252)) (h425 : (c 14) ∨ (c 3) ∨ (c 4) ∨ (c 6) ∨ (c 8) ∨ (c 33)) : ¬ (c 10) ∨ (c 8) ∨ ¬ (c 252) := by
  classical
  by_contra bad
  have n0 : (c 10) := by
    clear * - bad
    tauto
  have n1 : ¬ (c 8) := by
    clear * - bad
    tauto
  have n2 : (c 252) := by
    clear * - bad
    tauto
  have u0 : (c 1) := by
    clear * - h253
    tauto
  have u1 : ¬ (c 9) := by
    clear * - h12 u0 n0
    tauto
  have u2 : ¬ (c 11) := by
    clear * - h14 u0 n0
    tauto
  have u3 : ¬ (c 3) := by
    clear * - h438 n2
    tauto
  have u4 : ¬ (c 4) := by
    clear * - h443 n2
    tauto
  have u5 : (c 24) := by
    clear * - h133 u3 n1 u2
    tauto
  have u6 : ¬ (c 23) := by
    clear * - h34 u0 u5
    tauto
  have u7 : (c 2) := by
    clear * - h444 n1 u2 n2
    tauto
  have u8 : (c 7) := by
    clear * - h445 u7 u2 u6 n2
    tauto
  have u9 : ¬ (c 6) := by
    clear * - h6 u0 u8
    tauto
  have u10 : ¬ (c 12) := by
    clear * - h424 u3 u4 u8 n1
    tauto
  have u11 : (c 18) := by
    clear * - h129 u3 u9 u1
    tauto
  have u12 : (c 32) := by
    clear * - h173 u4 n1 u10
    tauto
  have u13 : ¬ (c 33) := by
    clear * - h44 u0 u12
    tauto
  have u14 : ¬ (c 14) := by
    clear * - h252 u11 u12 n2
    tauto
  clear * - h425 u14 u3 u4 u9 n1 u13
  tauto
theorem res447 (c : ℕ → Prop) (h253 : (c 1)) (h6 : ¬ (c 1) ∨ ¬ (c 6) ∨ ¬ (c 7)) (h327 : ¬ (c 7) ∨ ¬ (c 3)) (h443 : ¬ (c 4) ∨ ¬ (c 252)) (h424 : ¬ (c 12) ∨ (c 3) ∨ (c 4) ∨ ¬ (c 7) ∨ (c 8)) (h173 : (c 4) ∨ (c 8) ∨ (c 12) ∨ (c 32)) (h44 : ¬ (c 1) ∨ ¬ (c 32) ∨ ¬ (c 33)) (h425 : (c 14) ∨ (c 3) ∨ (c 4) ∨ (c 6) ∨ (c 8) ∨ (c 33)) (h98 : ¬ (c 2) ∨ ¬ (c 7) ∨ ¬ (c 9) ∨ ¬ (c 14)) (h129 : (c 3) ∨ (c 6) ∨ (c 9) ∨ (c 18)) (h252 : ¬ (c 14) ∨ ¬ (c 18) ∨ ¬ (c 32) ∨ ¬ (c 252)) : ¬ (c 7) ∨ ¬ (c 2) ∨ (c 8) ∨ ¬ (c 252) := by
  classical
  by_contra bad
  have n0 : (c 7) := by
    clear * - bad
    tauto
  have n1 : (c 2) := by
    clear * - bad
    tauto
  have n2 : ¬ (c 8) := by
    clear * - bad
    tauto
  have n3 : (c 252) := by
    clear * - bad
    tauto
  have u0 : (c 1) := by
    clear * - h253
    tauto
  have u1 : ¬ (c 6) := by
    clear * - h6 u0 n0
    tauto
  have u2 : ¬ (c 3) := by
    clear * - h327 n0
    tauto
  have u3 : ¬ (c 4) := by
    clear * - h443 n3
    tauto
  have u4 : ¬ (c 12) := by
    clear * - h424 u2 u3 n0 n2
    tauto
  have u5 : (c 32) := by
    clear * - h173 u3 n2 u4
    tauto
  have u6 : ¬ (c 33) := by
    clear * - h44 u0 u5
    tauto
  have u7 : (c 14) := by
    clear * - h425 u2 u3 u1 n2 u6
    tauto
  have u8 : ¬ (c 9) := by
    clear * - h98 n1 n0 u7
    tauto
  have u9 : (c 18) := by
    clear * - h129 u2 u1 u8
    tauto
  clear * - h252 u7 u9 u5 n3
  tauto
theorem res448 (c : ℕ → Prop) (h253 : (c 1)) (h2 : ¬ (c 1) ∨ ¬ (c 2) ∨ ¬ (c 3)) (h443 : ¬ (c 4) ∨ ¬ (c 252)) (h446 : ¬ (c 10) ∨ (c 8) ∨ ¬ (c 252)) (h447 : ¬ (c 7) ∨ ¬ (c 2) ∨ (c 8) ∨ ¬ (c 252)) (h125 : (c 3) ∨ (c 4) ∨ (c 7) ∨ (c 12)) (h131 : (c 3) ∨ (c 7) ∨ (c 10) ∨ (c 21)) (h16 : ¬ (c 1) ∨ ¬ (c 12) ∨ ¬ (c 13)) (h28 : ¬ (c 1) ∨ ¬ (c 20) ∨ ¬ (c 21)) (h269 : (c 13) ∨ (c 3) ∨ (c 5) ∨ (c 8)) (h137 : (c 3) ∨ (c 10) ∨ (c 13) ∨ (c 30)) (h393 : (c 17) ∨ (c 3) ∨ (c 4) ∨ (c 13) ∨ (c 20)) (h22 : ¬ (c 1) ∨ ¬ (c 16) ∨ ¬ (c 17)) (h143 : (c 3) ∨ (c 13) ∨ (c 16) ∨ (c 39)) (h52 : ¬ (c 1) ∨ ¬ (c 39) ∨ ¬ (c 40)) (h177 : (c 4) ∨ (c 10) ∨ (c 14) ∨ (c 40)) (h108 : ¬ (c 2) ∨ ¬ (c 12) ∨ ¬ (c 14) ∨ ¬ (c 24)) (h133 : (c 3) ∨ (c 8) ∨ (c 11) ∨ (c 24)) (h169 : (c 4) ∨ (c 6) ∨ (c 10) ∨ (c 24)) (h200 : ¬ (c 5) ∨ ¬ (c 6) ∨ ¬ (c 11) ∨ ¬ (c 30)) : ¬ (c 2) ∨ (c 8) ∨ ¬ (c 252) := by
  classical
  by_contra bad
  have n0 : (c 2) := by
    clear * - bad
    tauto
  have n1 : ¬ (c 8) := by
    clear * - bad
    tauto
  have n2 : (c 252) := by
    clear * - bad
    tauto
  have u0 : (c 1) := by
    clear * - h253
    tauto
  have u1 : ¬ (c 3) := by
    clear * - h2 u0 n0
    tauto
  have u2 : ¬ (c 4) := by
    clear * - h443 n2
    tauto
  have u3 : ¬ (c 10) := by
    clear * - h446 n1 n2
    tauto
  have u4 : ¬ (c 7) := by
    clear * - h447 n0 n1 n2
    tauto
  have u5 : (c 12) := by
    clear * - h125 u1 u2 u4
    tauto
  have u6 : (c 21) := by
    clear * - h131 u1 u4 u3
    tauto
  have u7 : ¬ (c 13) := by
    clear * - h16 u0 u5
    tauto
  have u8 : ¬ (c 20) := by
    clear * - h28 u0 u6
    tauto
  have u9 : (c 5) := by
    clear * - h269 u7 u1 n1
    tauto
  have u10 : (c 30) := by
    clear * - h137 u1 u3 u7
    tauto
  have u11 : (c 17) := by
    clear * - h393 u1 u2 u7 u8
    tauto
  have u12 : ¬ (c 16) := by
    clear * - h22 u0 u11
    tauto
  have u13 : (c 39) := by
    clear * - h143 u1 u7 u12
    tauto
  have u14 : ¬ (c 40) := by
    clear * - h52 u0 u13
    tauto
  have u15 : (c 14) := by
    clear * - h177 u2 u3 u14
    tauto
  have u16 : ¬ (c 24) := by
    clear * - h108 n0 u5 u15
    tauto
  have u17 : (c 11) := by
    clear * - h133 u1 n1 u16
    tauto
  have u18 : (c 6) := by
    clear * - h169 u2 u3 u16
    tauto
  clear * - h200 u9 u18 u17 u10
  tauto
theorem res449 (c : ℕ → Prop) (h253 : (c 1)) (h443 : ¬ (c 4) ∨ ¬ (c 252)) (h438 : ¬ (c 3) ∨ ¬ (c 252)) (h448 : ¬ (c 2) ∨ (c 8) ∨ ¬ (c 252)) (h91 : (c 2) ∨ (c 4) ∨ (c 6) ∨ (c 8)) (h6 : ¬ (c 1) ∨ ¬ (c 6) ∨ ¬ (c 7)) (h125 : (c 3) ∨ (c 4) ∨ (c 7) ∨ (c 12)) (h16 : ¬ (c 1) ∨ ¬ (c 12) ∨ ¬ (c 13)) (h269 : (c 13) ∨ (c 3) ∨ (c 5) ∨ (c 8)) (h446 : ¬ (c 10) ∨ (c 8) ∨ ¬ (c 252)) (h137 : (c 3) ∨ (c 10) ∨ (c 13) ∨ (c 30)) (h131 : (c 3) ∨ (c 7) ∨ (c 10) ∨ (c 21)) (h200 : ¬ (c 5) ∨ ¬ (c 6) ∨ ¬ (c 11) ∨ ¬ (c 30)) (h30 : ¬ (c 1) ∨ ¬ (c 21) ∨ ¬ (c 22)) (h105 : (c 2) ∨ (c 11) ∨ (c 13) ∨ (c 22)) : (c 8) ∨ ¬ (c 252) := by
  classical
  by_contra bad
  have n0 : ¬ (c 8) := by
    clear * - bad
    tauto
  have n1 : (c 252) := by
    clear * - bad
    tauto
  have u0 : (c 1) := by
    clear * - h253
    tauto
  have u1 : ¬ (c 4) := by
    clear * - h443 n1
    tauto
  have u2 : ¬ (c 3) := by
    clear * - h438 n1
    tauto
  have u3 : ¬ (c 2) := by
    clear * - h448 n0 n1
    tauto
  have u4 : (c 6) := by
    clear * - h91 u3 u1 n0
    tauto
  have u5 : ¬ (c 7) := by
    clear * - h6 u0 u4
    tauto
  have u6 : (c 12) := by
    clear * - h125 u2 u1 u5
    tauto
  have u7 : ¬ (c 13) := by
    clear * - h16 u0 u6
    tauto
  have u8 : (c 5) := by
    clear * - h269 u7 u2 n0
    tauto
  have u9 : ¬ (c 10) := by
    clear * - h446 n0 n1
    tauto
  have u10 : (c 30) := by
    clear * - h137 u2 u9 u7
    tauto
  have u11 : (c 21) := by
    clear * - h131 u2 u5 u9
    tauto
  have u12 : ¬ (c 11) := by
    clear * - h200 u8 u4 u10
    tauto
  have u13 : ¬ (c 22) := by
    clear * - h30 u0 u11
    tauto
  clear * - h105 u3 u12 u7 u13
  tauto
theorem res450 (c : ℕ → Prop) (h253 : (c 1)) (h8 : ¬ (c 1) ∨ ¬ (c 7) ∨ ¬ (c 8)) (h10 : ¬ (c 1) ∨ ¬ (c 8) ∨ ¬ (c 9)) (h93 : (c 2) ∨ (c 5) ∨ (c 7) ∨ (c 10)) (h97 : (c 2) ∨ (c 7) ∨ (c 9) ∨ (c 14)) (h239 : (c 9) ∨ (c 10) ∨ (c 19) ∨ (c 90)) (h206 : ¬ (c 5) ∨ ¬ (c 14) ∨ ¬ (c 19) ∨ ¬ (c 70)) : (c 10) ∨ (c 2) ∨ ¬ (c 8) ∨ ¬ (c 70) ∨ (c 90) := by
  classical
  by_contra bad
  have n0 : ¬ (c 10) := by
    clear * - bad
    tauto
  have n1 : ¬ (c 2) := by
    clear * - bad
    tauto
  have n2 : (c 8) := by
    clear * - bad
    tauto
  have n3 : (c 70) := by
    clear * - bad
    tauto
  have n4 : ¬ (c 90) := by
    clear * - bad
    tauto
  have u0 : (c 1) := by
    clear * - h253
    tauto
  have u1 : ¬ (c 7) := by
    clear * - h8 u0 n2
    tauto
  have u2 : ¬ (c 9) := by
    clear * - h10 u0 n2
    tauto
  have u3 : (c 5) := by
    clear * - h93 n1 u1 n0
    tauto
  have u4 : (c 14) := by
    clear * - h97 n1 u1 u2
    tauto
  have u5 : (c 19) := by
    clear * - h239 u2 n0 n4
    tauto
  clear * - h206 u3 u4 u5 n3
  tauto
theorem res451 (c : ℕ → Prop) (h253 : (c 1)) (h78 : ¬ (c 1) ∨ ¬ (c 90) ∨ ¬ (c 91)) (h80 : ¬ (c 1) ∨ ¬ (c 91) ∨ ¬ (c 92)) (h449 : (c 8) ∨ ¬ (c 252)) (h443 : ¬ (c 4) ∨ ¬ (c 252)) (h438 : ¬ (c 3) ∨ ¬ (c 252)) (h8 : ¬ (c 1) ∨ ¬ (c 7) ∨ ¬ (c 8)) (h10 : ¬ (c 1) ∨ ¬ (c 8) ∨ ¬ (c 9)) (h125 : (c 3) ∨ (c 4) ∨ (c 7) ∨ (c 12)) (h16 : ¬ (c 1) ∨ ¬ (c 12) ∨ ¬ (c 13)) (h175 : (c 4) ∨ (c 9) ∨ (c 13) ∨ (c 36)) (h50 : ¬ (c 1) ∨ ¬ (c 36) ∨ ¬ (c 37)) (h48 : ¬ (c 1) ∨ ¬ (c 35) ∨ ¬ (c 36)) (h121 : (c 2) ∨ (c 35) ∨ (c 37) ∨ (c 70)) (h450 : (c 10) ∨ (c 2) ∨ ¬ (c 8) ∨ ¬ (c 70) ∨ (c 90)) (h14 : ¬ (c 1) ∨ ¬ (c 10) ∨ ¬ (c 11)) (h171 : (c 4) ∨ (c 7) ∨ (c 11) ∨ (c 28)) (h105 : (c 2) ∨ (c 11) ∨ (c 13) ∨ (c 22)) (h40 : ¬ (c 1) ∨ ¬ (c 27) ∨ ¬ (c 28)) (h32 : ¬ (c 1) ∨ ¬ (c 22) ∨ ¬ (c 23)) (h189 : (c 4) ∨ (c 23) ∨ (c 27) ∨ (c 92)) : ¬ (c 91) ∨ (c 2) ∨ ¬ (c 252) := by
  classical
  by_contra bad
  have n0 : (c 91) := by
    clear * - bad
    tauto
  have n1 : ¬ (c 2) := by
    clear * - bad
    tauto
  have n2 : (c 252) := by
    clear * - bad
    tauto
  have u0 : (c 1) := by
    clear * - h253
    tauto
  have u1 : ¬ (c 90) := by
    clear * - h78 u0 n0
    tauto
  have u2 : ¬ (c 92) := by
    clear * - h80 u0 n0
    tauto
  have u3 : (c 8) := by
    clear * - h449 n2
    tauto
  have u4 : ¬ (c 4) := by
    clear * - h443 n2
    tauto
  have u5 : ¬ (c 3) := by
    clear * - h438 n2
    tauto
  have u6 : ¬ (c 7) := by
    clear * - h8 u0 u3
    tauto
  have u7 : ¬ (c 9) := by
    clear * - h10 u0 u3
    tauto
  have u8 : (c 12) := by
    clear * - h125 u5 u4 u6
    tauto
  have u9 : ¬ (c 13) := by
    clear * - h16 u0 u8
    tauto
  have u10 : (c 36) := by
    clear * - h175 u4 u7 u9
    tauto
  have u11 : ¬ (c 37) := by
    clear * - h50 u0 u10
    tauto
  have u12 : ¬ (c 35) := by
    clear * - h48 u0 u10
    tauto
  have u13 : (c 70) := by
    clear * - h121 n1 u12 u11
    tauto
  have u14 : (c 10) := by
    clear * - h450 n1 u3 u13 u1
    tauto
  have u15 : ¬ (c 11) := by
    clear * - h14 u0 u14
    tauto
  have u16 : (c 28) := by
    clear * - h171 u4 u6 u15
    tauto
  have u17 : (c 22) := by
    clear * - h105 n1 u15 u9
    tauto
  have u18 : ¬ (c 27) := by
    clear * - h40 u0 u16
    tauto
  have u19 : ¬ (c 23) := by
    clear * - h32 u0 u17
    tauto
  clear * - h189 u4 u19 u18 u2
  tauto
theorem res452 (c : ℕ → Prop) (h253 : (c 1)) (h449 : (c 8) ∨ ¬ (c 252)) (h443 : ¬ (c 4) ∨ ¬ (c 252)) (h8 : ¬ (c 1) ∨ ¬ (c 7) ∨ ¬ (c 8)) (h10 : ¬ (c 1) ∨ ¬ (c 8) ∨ ¬ (c 9)) (h97 : (c 2) ∨ (c 7) ∨ (c 9) ∨ (c 14)) (h18 : ¬ (c 1) ∨ ¬ (c 14) ∨ ¬ (c 15)) (h451 : ¬ (c 91) ∨ (c 2) ∨ ¬ (c 252)) (h438 : ¬ (c 3) ∨ ¬ (c 252)) (h125 : (c 3) ∨ (c 4) ∨ (c 7) ∨ (c 12)) (h16 : ¬ (c 1) ∨ ¬ (c 12) ∨ ¬ (c 13)) (h109 : (c 2) ∨ (c 13) ∨ (c 15) ∨ (c 26)) (h280 : (c 13) ∨ (c 2) ∨ (c 4) ∨ (c 7) ∨ (c 15) ∨ (c 84) ∨ (c 91)) (h229 : (c 7) ∨ (c 13) ∨ (c 20) ∨ (c 91)) (h38 : ¬ (c 1) ∨ ¬ (c 25) ∨ ¬ (c 26)) (h28 : ¬ (c 1) ∨ ¬ (c 20) ∨ ¬ (c 21)) (h218 : ¬ (c 6) ∨ ¬ (c 14) ∨ ¬ (c 20) ∨ ¬ (c 84)) (h131 : (c 3) ∨ (c 7) ∨ (c 10) ∨ (c 21)) (h129 : (c 3) ∨ (c 6) ∨ (c 9) ∨ (c 18)) (h14 : ¬ (c 1) ∨ ¬ (c 10) ∨ ¬ (c 11)) (h171 : (c 4) ∨ (c 7) ∨ (c 11) ∨ (c 28)) (h105 : (c 2) ∨ (c 11) ∨ (c 13) ∨ (c 22)) (h40 : ¬ (c 1) ∨ ¬ (c 27) ∨ ¬ (c 28)) (h246 : ¬ (c 10) ∨ ¬ (c 18) ∨ ¬ (c 28) ∨ ¬ (c 180)) (h32 : ¬ (c 1) ∨ ¬ (c 22) ∨ ¬ (c 23)) (h119 : (c 2) ∨ (c 25) ∨ (c 27) ∨ (c 50)) (h115 : (c 2) ∨ (c 23) ∨ (c 25) ∨ (c 46)) (h62 : ¬ (c 1) ∨ ¬ (c 49) ∨ ¬ (c 50)) (h56 : ¬ (c 1) ∨ ¬ (c 45) ∨ ¬ (c 46)) (h195 : (c 4) ∨ (c 45) ∨ (c 49) ∨ (c 180)) : (c 2) ∨ ¬ (c 252) := by
  classical
  by_contra bad
  have n0 : ¬ (c 2) := by
    clear * - bad
    tauto
  have n1 : (c 252) := by
    clear * - bad
    tauto
  have u0 : (c 1) := by
    clear * - h253
    tauto
  have u1 : (c 8) := by
    clear * - h449 n1
    tauto
  have u2 : ¬ (c 4) := by
    clear * - h443 n1
    tauto
  have u3 : ¬ (c 7) := by
    clear * - h8 u0 u1
    tauto
  have u4 : ¬ (c 9) := by
    clear * - h10 u0 u1
    tauto
  have u5 : (c 14) := by
    clear * - h97 n0 u3 u4
    tauto
  have u6 : ¬ (c 15) := by
    clear * - h18 u0 u5
    tauto
  have u7 : ¬ (c 91) := by
    clear * - h451 n0 n1
    tauto
  have u8 : ¬ (c 3) := by
    clear * - h438 n1
    tauto
  have u9 : (c 12) := by
    clear * - h125 u8 u2 u3
    tauto
  have u10 : ¬ (c 13) := by
    clear * - h16 u0 u9
    tauto
  have u11 : (c 26) := by
    clear * - h109 n0 u10 u6
    tauto
  have u12 : (c 84) := by
    clear * - h280 u10 n0 u2 u3 u6 u7
    tauto
  have u13 : (c 20) := by
    clear * - h229 u3 u10 u7
    tauto
  have u14 : ¬ (c 25) := by
    clear * - h38 u0 u11
    tauto
  have u15 : ¬ (c 21) := by
    clear * - h28 u0 u13
    tauto
  have u16 : ¬ (c 6) := by
    clear * - h218 u5 u13 u12
    tauto
  have u17 : (c 10) := by
    clear * - h131 u8 u3 u15
    tauto
  have u18 : (c 18) := by
    clear * - h129 u8 u16 u4
    tauto
  have u19 : ¬ (c 11) := by
    clear * - h14 u0 u17
    tauto
  have u20 : (c 28) := by
    clear * - h171 u2 u3 u19
    tauto
  have u21 : (c 22) := by
    clear * - h105 n0 u19 u10
    tauto
  have u22 : ¬ (c 27) := by
    clear * - h40 u0 u20
    tauto
  have u23 : ¬ (c 180) := by
    clear * - h246 u17 u18 u20
    tauto
  have u24 : ¬ (c 23) := by
    clear * - h32 u0 u21
    tauto
  have u25 : (c 50) := by
    clear * - h119 n0 u14 u22
    tauto
  have u26 : (c 46) := by
    clear * - h115 n0 u24 u14
    tauto
  have u27 : ¬ (c 49) := by
    clear * - h62 u0 u25
    tauto
  have u28 : ¬ (c 45) := by
    clear * - h56 u0 u26
    tauto
  clear * - h195 u2 u28 u27 u23
  tauto
theorem res453 (c : ℕ → Prop) (h253 : (c 1)) (h452 : (c 2) ∨ ¬ (c 252)) (h2 : ¬ (c 1) ∨ ¬ (c 2) ∨ ¬ (c 3)) (h449 : (c 8) ∨ ¬ (c 252)) (h8 : ¬ (c 1) ∨ ¬ (c 7) ∨ ¬ (c 8)) (h443 : ¬ (c 4) ∨ ¬ (c 252)) (h125 : (c 3) ∨ (c 4) ∨ (c 7) ∨ (c 12)) (h391 : ¬ (c 2) ∨ (c 3) ∨ (c 4) ∨ (c 7) ∨ ¬ (c 8) ∨ (c 40)) (h16 : ¬ (c 1) ∨ ¬ (c 12) ∨ ¬ (c 13)) (h52 : ¬ (c 1) ∨ ¬ (c 39) ∨ ¬ (c 40)) (h143 : (c 3) ∨ (c 13) ∨ (c 16) ∨ (c 39)) (h22 : ¬ (c 1) ∨ ¬ (c 16) ∨ ¬ (c 17)) (h393 : (c 17) ∨ (c 3) ∨ (c 4) ∨ (c 13) ∨ (c 20)) (h28 : ¬ (c 1) ∨ ¬ (c 20) ∨ ¬ (c 21)) (h104 : ¬ (c 2) ∨ ¬ (c 10) ∨ ¬ (c 12) ∨ ¬ (c 20)) (h131 : (c 3) ∨ (c 7) ∨ (c 10) ∨ (c 21)) : ¬ (c 252) := by
  classical
  by_contra bad
  have n0 : (c 252) := by
    clear * - bad
    tauto
  have u0 : (c 1) := by
    clear * - h253
    tauto
  have u1 : (c 2) := by
    clear * - h452 n0
    tauto
  have u2 : ¬ (c 3) := by
    clear * - h2 u0 u1
    tauto
  have u3 : (c 8) := by
    clear * - h449 n0
    tauto
  have u4 : ¬ (c 7) := by
    clear * - h8 u0 u3
    tauto
  have u5 : ¬ (c 4) := by
    clear * - h443 n0
    tauto
  have u6 : (c 12) := by
    clear * - h125 u2 u5 u4
    tauto
  have u7 : (c 40) := by
    clear * - h391 u1 u2 u5 u4 u3
    tauto
  have u8 : ¬ (c 13) := by
    clear * - h16 u0 u6
    tauto
  have u9 : ¬ (c 39) := by
    clear * - h52 u0 u7
    tauto
  have u10 : (c 16) := by
    clear * - h143 u2 u8 u9
    tauto
  have u11 : ¬ (c 17) := by
    clear * - h22 u0 u10
    tauto
  have u12 : (c 20) := by
    clear * - h393 u11 u2 u5 u8
    tauto
  have u13 : ¬ (c 21) := by
    clear * - h28 u0 u12
    tauto
  have u14 : ¬ (c 10) := by
    clear * - h104 u1 u6 u12
    tauto
  clear * - h131 u2 u4 u14 u13
  tauto
theorem res455 (c : ℕ → Prop) (h253 : (c 1)) (h28 : ¬ (c 1) ∨ ¬ (c 20) ∨ ¬ (c 21)) (h2 : ¬ (c 1) ∨ ¬ (c 2) ∨ ¬ (c 3)) (h131 : (c 3) ∨ (c 7) ∨ (c 10) ∨ (c 21)) (h104 : ¬ (c 2) ∨ ¬ (c 10) ∨ ¬ (c 12) ∨ ¬ (c 20)) : ¬ (c 20) ∨ ¬ (c 2) ∨ (c 7) ∨ ¬ (c 12) := by
  classical
  by_contra bad
  have n0 : (c 20) := by
    clear * - bad
    tauto
  have n1 : (c 2) := by
    clear * - bad
    tauto
  have n2 : ¬ (c 7) := by
    clear * - bad
    tauto
  have n3 : (c 12) := by
    clear * - bad
    tauto
  have u0 : (c 1) := by
    clear * - h253
    tauto
  have u1 : ¬ (c 21) := by
    clear * - h28 u0 n0
    tauto
  have u2 : ¬ (c 3) := by
    clear * - h2 u0 n1
    tauto
  have u3 : (c 10) := by
    clear * - h131 u2 n2 u1
    tauto
  clear * - h104 n1 u3 n3 n0
  tauto
theorem res456 (c : ℕ → Prop) (h253 : (c 1)) (h2 : ¬ (c 1) ∨ ¬ (c 2) ∨ ¬ (c 3)) (h125 : (c 3) ∨ (c 4) ∨ (c 7) ∨ (c 12)) (h16 : ¬ (c 1) ∨ ¬ (c 12) ∨ ¬ (c 13)) (h455 : ¬ (c 20) ∨ ¬ (c 2) ∨ (c 7) ∨ ¬ (c 12)) (h229 : (c 7) ∨ (c 13) ∨ (c 20) ∨ (c 91)) (h393 : (c 17) ∨ (c 3) ∨ (c 4) ∨ (c 13) ∨ (c 20)) (h80 : ¬ (c 1) ∨ ¬ (c 91) ∨ ¬ (c 92)) (h22 : ¬ (c 1) ∨ ¬ (c 16) ∨ ¬ (c 17)) (h143 : (c 3) ∨ (c 13) ∨ (c 16) ∨ (c 39)) (h52 : ¬ (c 1) ∨ ¬ (c 39) ∨ ¬ (c 40)) (h391 : ¬ (c 2) ∨ (c 3) ∨ (c 4) ∨ (c 7) ∨ ¬ (c 8) ∨ (c 40)) (h177 : (c 4) ∨ (c 10) ∨ (c 14) ∨ (c 40)) (h14 : ¬ (c 1) ∨ ¬ (c 10) ∨ ¬ (c 11)) (h171 : (c 4) ∨ (c 7) ∨ (c 11) ∨ (c 28)) (h133 : (c 3) ∨ (c 8) ∨ (c 11) ∨ (c 24)) (h40 : ¬ (c 1) ∨ ¬ (c 27) ∨ ¬ (c 28)) (h34 : ¬ (c 1) ∨ ¬ (c 23) ∨ ¬ (c 24)) (h189 : (c 4) ∨ (c 23) ∨ (c 27) ∨ (c 92)) : (c 4) ∨ ¬ (c 2) ∨ (c 7) ∨ (c 14) := by
  classical
  by_contra bad
  have n0 : ¬ (c 4) := by
    clear * - bad
    tauto
  have n1 : (c 2) := by
    clear * - bad
    tauto
  have n2 : ¬ (c 7) := by
    clear * - bad
    tauto
  have n3 : ¬ (c 14) := by
    clear * - bad
    tauto
  have u0 : (c 1) := by
    clear * - h253
    tauto
  have u1 : ¬ (c 3) := by
    clear * - h2 u0 n1
    tauto
  have u2 : (c 12) := by
    clear * - h125 u1 n0 n2
    tauto
  have u3 : ¬ (c 13) := by
    clear * - h16 u0 u2
    tauto
  have u4 : ¬ (c 20) := by
    clear * - h455 n1 n2 u2
    tauto
  have u5 : (c 91) := by
    clear * - h229 n2 u3 u4
    tauto
  have u6 : (c 17) := by
    clear * - h393 u1 n0 u3 u4
    tauto
  have u7 : ¬ (c 92) := by
    clear * - h80 u0 u5
    tauto
  have u8 : ¬ (c 16) := by
    clear * - h22 u0 u6
    tauto
  have u9 : (c 39) := by
    clear * - h143 u1 u3 u8
    tauto
  have u10 : ¬ (c 40) := by
    clear * - h52 u0 u9
    tauto
  have u11 : ¬ (c 8) := by
    clear * - h391 n1 u1 n0 n2 u10
    tauto
  have u12 : (c 10) := by
    clear * - h177 n0 n3 u10
    tauto
  have u13 : ¬ (c 11) := by
    clear * - h14 u0 u12
    tauto
  have u14 : (c 28) := by
    clear * - h171 n0 n2 u13
    tauto
  have u15 : (c 24) := by
    clear * - h133 u1 u11 u13
    tauto
  have u16 : ¬ (c 27) := by
    clear * - h40 u0 u14
    tauto
  have u17 : ¬ (c 23) := by
    clear * - h34 u0 u15
    tauto
  clear * - h189 n0 u17 u16 u7
  tauto
theorem res460 (c : ℕ → Prop) (h275 : (c 7) ∨ ¬ (c 3) ∨ ¬ (c 4) ∨ (c 8)) (h418 : (c 8) ∨ (c 3) ∨ ¬ (c 4) ∨ (c 140)) (h375 : ¬ (c 4) ∨ ¬ (c 2) ∨ (c 3) ∨ (c 7) ∨ (c 8) ∨ ¬ (c 140)) : (c 8) ∨ ¬ (c 2) ∨ ¬ (c 4) ∨ (c 7) := by
  classical
  by_contra bad
  have n0 : ¬ (c 8) := by
    clear * - bad
    tauto
  have n1 : (c 2) := by
    clear * - bad
    tauto
  have n2 : (c 4) := by
    clear * - bad
    tauto
  have n3 : ¬ (c 7) := by
    clear * - bad
    tauto
  have u0 : ¬ (c 3) := by
    clear * - h275 n3 n2 n0
    tauto
  have u1 : (c 140) := by
    clear * - h418 n0 u0 n2
    tauto
  clear * - h375 n2 n1 u0 n3 n0 u1
  tauto
theorem res461 (c : ℕ → Prop) (h253 : (c 1)) (h2 : ¬ (c 1) ∨ ¬ (c 2) ∨ ¬ (c 3)) (h456 : (c 4) ∨ ¬ (c 2) ∨ (c 7) ∨ (c 14)) (h4 : ¬ (c 1) ∨ ¬ (c 4) ∨ ¬ (c 5)) (h460 : (c 8) ∨ ¬ (c 2) ∨ ¬ (c 4) ∨ (c 7)) (h10 : ¬ (c 1) ∨ ¬ (c 8) ∨ ¬ (c 9)) (h92 : ¬ (c 2) ∨ ¬ (c 4) ∨ ¬ (c 6) ∨ ¬ (c 8)) (h129 : (c 3) ∨ (c 6) ∨ (c 9) ∨ (c 18)) (h24 : ¬ (c 1) ∨ ¬ (c 17) ∨ ¬ (c 18)) (h389 : ¬ (c 10) ∨ ¬ (c 2) ∨ (c 3) ∨ ¬ (c 4) ∨ (c 6) ∨ (c 7) ∨ (c 14) ∨ (c 17)) (h131 : (c 3) ∨ (c 7) ∨ (c 10) ∨ (c 21)) (h28 : ¬ (c 1) ∨ ¬ (c 20) ∨ ¬ (c 21)) (h30 : ¬ (c 1) ∨ ¬ (c 21) ∨ ¬ (c 22)) (h217 : (c 6) ∨ (c 14) ∨ (c 20) ∨ (c 84)) (h207 : (c 5) ∨ (c 17) ∨ (c 22) ∨ (c 85)) (h76 : ¬ (c 1) ∨ ¬ (c 84) ∨ ¬ (c 85)) : (c 14) ∨ ¬ (c 2) ∨ (c 7) := by
  classical
  by_contra bad
  have n0 : ¬ (c 14) := by
    clear * - bad
    tauto
  have n1 : (c 2) := by
    clear * - bad
    tauto
  have n2 : ¬ (c 7) := by
    clear * - bad
    tauto
  have u0 : (c 1) := by
    clear * - h253
    tauto
  have u1 : ¬ (c 3) := by
    clear * - h2 u0 n1
    tauto
  have u2 : (c 4) := by
    clear * - h456 n1 n2 n0
    tauto
  have u3 : ¬ (c 5) := by
    clear * - h4 u0 u2
    tauto
  have u4 : (c 8) := by
    clear * - h460 n1 u2 n2
    tauto
  have u5 : ¬ (c 9) := by
    clear * - h10 u0 u4
    tauto
  have u6 : ¬ (c 6) := by
    clear * - h92 n1 u2 u4
    tauto
  have u7 : (c 18) := by
    clear * - h129 u1 u6 u5
    tauto
  have u8 : ¬ (c 17) := by
    clear * - h24 u0 u7
    tauto
  have u9 : ¬ (c 10) := by
    clear * - h389 n1 u1 u2 u6 n2 n0 u8
    tauto
  have u10 : (c 21) := by
    clear * - h131 u1 n2 u9
    tauto
  have u11 : ¬ (c 20) := by
    clear * - h28 u0 u10
    tauto
  have u12 : ¬ (c 22) := by
    clear * - h30 u0 u10
    tauto
  have u13 : (c 84) := by
    clear * - h217 u6 n0 u11
    tauto
  have u14 : (c 85) := by
    clear * - h207 u3 u8 u12
    tauto
  clear * - h76 u0 u13 u14
  tauto
theorem res462 (c : ℕ → Prop) (h253 : (c 1)) (h4 : ¬ (c 1) ∨ ¬ (c 4) ∨ ¬ (c 5)) (h2 : ¬ (c 1) ∨ ¬ (c 2) ∨ ¬ (c 3)) (h461 : (c 14) ∨ ¬ (c 2) ∨ (c 7)) (h18 : ¬ (c 1) ∨ ¬ (c 14) ∨ ¬ (c 15)) (h127 : (c 3) ∨ (c 5) ∨ (c 8) ∨ (c 15)) (h365 : (c 12) ∨ (c 3) ∨ (c 5) ∨ (c 7) ∨ (c 15)) (h10 : ¬ (c 1) ∨ ¬ (c 8) ∨ ¬ (c 9)) (h108 : ¬ (c 2) ∨ ¬ (c 12) ∨ ¬ (c 14) ∨ ¬ (c 24)) (h92 : ¬ (c 2) ∨ ¬ (c 4) ∨ ¬ (c 6) ∨ ¬ (c 8)) (h129 : (c 3) ∨ (c 6) ∨ (c 9) ∨ (c 18)) (h24 : ¬ (c 1) ∨ ¬ (c 17) ∨ ¬ (c 18)) (h231 : (c 7) ∨ (c 17) ∨ (c 24) ∨ (c 119)) (h82 : ¬ (c 1) ∨ ¬ (c 119) ∨ ¬ (c 120)) (h345 : ¬ (c 4) ∨ ¬ (c 2) ∨ (c 3) ∨ (c 6) ∨ (c 7) ∨ ¬ (c 12) ∨ (c 17) ∨ (c 120)) : ¬ (c 4) ∨ ¬ (c 2) ∨ (c 7) := by
  classical
  by_contra bad
  have n0 : (c 4) := by
    clear * - bad
    tauto
  have n1 : (c 2) := by
    clear * - bad
    tauto
  have n2 : ¬ (c 7) := by
    clear * - bad
    tauto
  have u0 : (c 1) := by
    clear * - h253
    tauto
  have u1 : ¬ (c 5) := by
    clear * - h4 u0 n0
    tauto
  have u2 : ¬ (c 3) := by
    clear * - h2 u0 n1
    tauto
  have u3 : (c 14) := by
    clear * - h461 n1 n2
    tauto
  have u4 : ¬ (c 15) := by
    clear * - h18 u0 u3
    tauto
  have u5 : (c 8) := by
    clear * - h127 u2 u1 u4
    tauto
  have u6 : (c 12) := by
    clear * - h365 u2 u1 n2 u4
    tauto
  have u7 : ¬ (c 9) := by
    clear * - h10 u0 u5
    tauto
  have u8 : ¬ (c 24) := by
    clear * - h108 n1 u6 u3
    tauto
  have u9 : ¬ (c 6) := by
    clear * - h92 n1 n0 u5
    tauto
  have u10 : (c 18) := by
    clear * - h129 u2 u9 u7
    tauto
  have u11 : ¬ (c 17) := by
    clear * - h24 u0 u10
    tauto
  have u12 : (c 119) := by
    clear * - h231 n2 u11 u8
    tauto
  have u13 : ¬ (c 120) := by
    clear * - h82 u0 u12
    tauto
  clear * - h345 n0 n1 u2 u9 n2 u6 u11 u13
  tauto
theorem res463 (c : ℕ → Prop) (h253 : (c 1)) (h2 : ¬ (c 1) ∨ ¬ (c 2) ∨ ¬ (c 3)) (h461 : (c 14) ∨ ¬ (c 2) ∨ (c 7)) (h18 : ¬ (c 1) ∨ ¬ (c 14) ∨ ¬ (c 15)) (h462 : ¬ (c 4) ∨ ¬ (c 2) ∨ (c 7)) (h125 : (c 3) ∨ (c 4) ∨ (c 7) ∨ (c 12)) (h16 : ¬ (c 1) ∨ ¬ (c 12) ∨ ¬ (c 13)) (h455 : ¬ (c 20) ∨ ¬ (c 2) ∨ (c 7) ∨ ¬ (c 12)) (h393 : (c 17) ∨ (c 3) ∨ (c 4) ∨ (c 13) ∨ (c 20)) (h108 : ¬ (c 2) ∨ ¬ (c 12) ∨ ¬ (c 14) ∨ ¬ (c 24)) (h22 : ¬ (c 1) ∨ ¬ (c 16) ∨ ¬ (c 17)) (h143 : (c 3) ∨ (c 13) ∨ (c 16) ∨ (c 39)) (h52 : ¬ (c 1) ∨ ¬ (c 39) ∨ ¬ (c 40)) (h391 : ¬ (c 2) ∨ (c 3) ∨ (c 4) ∨ (c 7) ∨ ¬ (c 8) ∨ (c 40)) (h127 : (c 3) ∨ (c 5) ∨ (c 8) ∨ (c 15)) (h133 : (c 3) ∨ (c 8) ∨ (c 11) ∨ (c 24)) (h14 : ¬ (c 1) ∨ ¬ (c 10) ∨ ¬ (c 11)) (h169 : (c 4) ∨ (c 6) ∨ (c 10) ∨ (c 24)) (h137 : (c 3) ∨ (c 10) ∨ (c 13) ∨ (c 30)) (h200 : ¬ (c 5) ∨ ¬ (c 6) ∨ ¬ (c 11) ∨ ¬ (c 30)) : (c 7) ∨ ¬ (c 2) := by
  classical
  by_contra bad
  have n0 : ¬ (c 7) := by
    clear * - bad
    tauto
  have n1 : (c 2) := by
    clear * - bad
    tauto
  have u0 : (c 1) := by
    clear * - h253
    tauto
  have u1 : ¬ (c 3) := by
    clear * - h2 u0 n1
    tauto
  have u2 : (c 14) := by
    clear * - h461 n1 n0
    tauto
  have u3 : ¬ (c 15) := by
    clear * - h18 u0 u2
    tauto
  have u4 : ¬ (c 4) := by
    clear * - h462 n1 n0
    tauto
  have u5 : (c 12) := by
    clear * - h125 u1 u4 n0
    tauto
  have u6 : ¬ (c 13) := by
    clear * - h16 u0 u5
    tauto
  have u7 : ¬ (c 20) := by
    clear * - h455 n1 n0 u5
    tauto
  have u8 : (c 17) := by
    clear * - h393 u1 u4 u6 u7
    tauto
  have u9 : ¬ (c 24) := by
    clear * - h108 n1 u5 u2
    tauto
  have u10 : ¬ (c 16) := by
    clear * - h22 u0 u8
    tauto
  have u11 : (c 39) := by
    clear * - h143 u1 u6 u10
    tauto
  have u12 : ¬ (c 40) := by
    clear * - h52 u0 u11
    tauto
  have u13 : ¬ (c 8) := by
    clear * - h391 n1 u1 u4 n0 u12
    tauto
  have u14 : (c 5) := by
    clear * - h127 u1 u13 u3
    tauto
  have u15 : (c 11) := by
    clear * - h133 u1 u13 u9
    tauto
  have u16 : ¬ (c 10) := by
    clear * - h14 u0 u15
    tauto
  have u17 : (c 6) := by
    clear * - h169 u4 u16 u9
    tauto
  have u18 : (c 30) := by
    clear * - h137 u1 u16 u6
    tauto
  clear * - h200 u14 u17 u15 u18
  tauto
theorem res464 (c : ℕ → Prop) (h253 : (c 1)) (h453 : ¬ (c 252)) (h2 : ¬ (c 1) ∨ ¬ (c 2) ∨ ¬ (c 3)) (h463 : (c 7) ∨ ¬ (c 2)) (h6 : ¬ (c 1) ∨ ¬ (c 6) ∨ ¬ (c 7)) (h8 : ¬ (c 1) ∨ ¬ (c 7) ∨ ¬ (c 8)) (h424 : ¬ (c 12) ∨ (c 3) ∨ (c 4) ∨ ¬ (c 7) ∨ (c 8)) (h173 : (c 4) ∨ (c 8) ∨ (c 12) ∨ (c 32)) (h44 : ¬ (c 1) ∨ ¬ (c 32) ∨ ¬ (c 33)) (h425 : (c 14) ∨ (c 3) ∨ (c 4) ∨ (c 6) ∨ (c 8) ∨ (c 33)) (h18 : ¬ (c 1) ∨ ¬ (c 14) ∨ ¬ (c 15)) (h98 : ¬ (c 2) ∨ ¬ (c 7) ∨ ¬ (c 9) ∨ ¬ (c 14)) (h141 : (c 3) ∨ (c 12) ∨ (c 15) ∨ (c 36)) (h135 : (c 3) ∨ (c 9) ∨ (c 12) ∨ (c 27)) (h40 : ¬ (c 1) ∨ ¬ (c 27) ∨ ¬ (c 28)) (h50 : ¬ (c 1) ∨ ¬ (c 36) ∨ ¬ (c 37)) (h241 : (c 9) ∨ (c 28) ∨ (c 37) ∨ (c 252)) : (c 4) ∨ ¬ (c 2) := by
  classical
  by_contra bad
  have n0 : ¬ (c 4) := by
    clear * - bad
    tauto
  have n1 : (c 2) := by
    clear * - bad
    tauto
  have u0 : (c 1) := by
    clear * - h253
    tauto
  have u1 : ¬ (c 252) := by
    clear * - h453
    tauto
  have u2 : ¬ (c 3) := by
    clear * - h2 u0 n1
    tauto
  have u3 : (c 7) := by
    clear * - h463 n1
    tauto
  have u4 : ¬ (c 6) := by
    clear * - h6 u0 u3
    tauto
  have u5 : ¬ (c 8) := by
    clear * - h8 u0 u3
    tauto
  have u6 : ¬ (c 12) := by
    clear * - h424 u2 n0 u3 u5
    tauto
  have u7 : (c 32) := by
    clear * - h173 n0 u5 u6
    tauto
  have u8 : ¬ (c 33) := by
    clear * - h44 u0 u7
    tauto
  have u9 : (c 14) := by
    clear * - h425 u2 n0 u4 u5 u8
    tauto
  have u10 : ¬ (c 15) := by
    clear * - h18 u0 u9
    tauto
  have u11 : ¬ (c 9) := by
    clear * - h98 n1 u3 u9
    tauto
  have u12 : (c 36) := by
    clear * - h141 u2 u6 u10
    tauto
  have u13 : (c 27) := by
    clear * - h135 u2 u11 u6
    tauto
  have u14 : ¬ (c 28) := by
    clear * - h40 u0 u13
    tauto
  have u15 : ¬ (c 37) := by
    clear * - h50 u0 u12
    tauto
  clear * - h241 u11 u14 u15 u1
  tauto
theorem res465 (c : ℕ → Prop) (h253 : (c 1)) (h2 : ¬ (c 1) ∨ ¬ (c 2) ∨ ¬ (c 3)) (h464 : (c 4) ∨ ¬ (c 2)) (h463 : (c 7) ∨ ¬ (c 2)) (h6 : ¬ (c 1) ∨ ¬ (c 6) ∨ ¬ (c 7)) (h8 : ¬ (c 1) ∨ ¬ (c 7) ∨ ¬ (c 8)) (h379 : (c 8) ∨ (c 3) ∨ ¬ (c 4) ∨ (c 6) ∨ (c 141)) (h418 : (c 8) ∨ (c 3) ∨ ¬ (c 4) ∨ (c 140)) (h84 : ¬ (c 1) ∨ ¬ (c 140) ∨ ¬ (c 141)) : ¬ (c 2) := by
  classical
  by_contra bad
  have n0 : (c 2) := by
    clear * - bad
    tauto
  have u0 : (c 1) := by
    clear * - h253
    tauto
  have u1 : ¬ (c 3) := by
    clear * - h2 u0 n0
    tauto
  have u2 : (c 4) := by
    clear * - h464 n0
    tauto
  have u3 : (c 7) := by
    clear * - h463 n0
    tauto
  have u4 : ¬ (c 6) := by
    clear * - h6 u0 u3
    tauto
  have u5 : ¬ (c 8) := by
    clear * - h8 u0 u3
    tauto
  have u6 : (c 141) := by
    clear * - h379 u5 u1 u2 u4
    tauto
  have u7 : (c 140) := by
    clear * - h418 u5 u1 u2
    tauto
  clear * - h84 u0 u7 u6
  tauto
theorem res466 (c : ℕ → Prop) (h253 : (c 1)) (h465 : ¬ (c 2)) (h6 : ¬ (c 1) ∨ ¬ (c 6) ∨ ¬ (c 7)) (h8 : ¬ (c 1) ∨ ¬ (c 7) ∨ ¬ (c 8)) (h4 : ¬ (c 1) ∨ ¬ (c 4) ∨ ¬ (c 5)) (h269 : (c 13) ∨ (c 3) ∨ (c 5) ∨ (c 8)) (h16 : ¬ (c 1) ∨ ¬ (c 12) ∨ ¬ (c 13)) (h95 : (c 2) ∨ (c 6) ∨ (c 8) ∨ (c 12)) : ¬ (c 7) ∨ (c 3) ∨ ¬ (c 4) := by
  classical
  by_contra bad
  have n0 : (c 7) := by
    clear * - bad
    tauto
  have n1 : ¬ (c 3) := by
    clear * - bad
    tauto
  have n2 : (c 4) := by
    clear * - bad
    tauto
  have u0 : (c 1) := by
    clear * - h253
    tauto
  have u1 : ¬ (c 2) := by
    clear * - h465
    tauto
  have u2 : ¬ (c 6) := by
    clear * - h6 u0 n0
    tauto
  have u3 : ¬ (c 8) := by
    clear * - h8 u0 n0
    tauto
  have u4 : ¬ (c 5) := by
    clear * - h4 u0 n2
    tauto
  have u5 : (c 13) := by
    clear * - h269 n1 u4 u3
    tauto
  have u6 : ¬ (c 12) := by
    clear * - h16 u0 u5
    tauto
  clear * - h95 u1 u2 u3 u6
  tauto
theorem res467 (c : ℕ → Prop) (h253 : (c 1)) (h465 : ¬ (c 2)) (h4 : ¬ (c 1) ∨ ¬ (c 4) ∨ ¬ (c 5)) (h421 : ¬ (c 4) ∨ (c 3) ∨ (c 246)) (h90 : ¬ (c 1) ∨ ¬ (c 246) ∨ ¬ (c 247)) (h466 : ¬ (c 7) ∨ (c 3) ∨ ¬ (c 4)) (h93 : (c 2) ∨ (c 5) ∨ (c 7) ∨ (c 10)) (h12 : ¬ (c 1) ∨ ¬ (c 9) ∨ ¬ (c 10)) (h14 : ¬ (c 1) ∨ ¬ (c 10) ∨ ¬ (c 11)) (h97 : (c 2) ∨ (c 7) ∨ (c 9) ∨ (c 14)) (h101 : (c 2) ∨ (c 9) ∨ (c 11) ∨ (c 18)) (h18 : ¬ (c 1) ∨ ¬ (c 14) ∨ ¬ (c 15)) (h24 : ¬ (c 1) ∨ ¬ (c 17) ∨ ¬ (c 18)) (h111 : (c 2) ∨ (c 15) ∨ (c 17) ∨ (c 30)) (h42 : ¬ (c 1) ∨ ¬ (c 29) ∨ ¬ (c 30)) (h365 : (c 12) ∨ (c 3) ∨ (c 5) ∨ (c 7) ∨ (c 15)) (h16 : ¬ (c 1) ∨ ¬ (c 12) ∨ ¬ (c 13)) (h105 : (c 2) ∨ (c 11) ∨ (c 13) ∨ (c 22)) (h30 : ¬ (c 1) ∨ ¬ (c 21) ∨ ¬ (c 22)) (h127 : (c 3) ∨ (c 5) ∨ (c 8) ∨ (c 15)) (h174 : ¬ (c 4) ∨ ¬ (c 8) ∨ ¬ (c 12) ∨ ¬ (c 32)) (h249 : (c 13) ∨ (c 19) ∨ (c 32) ∨ (c 247)) (h26 : ¬ (c 1) ∨ ¬ (c 19) ∨ ¬ (c 20)) (h229 : (c 7) ∨ (c 13) ∨ (c 20) ∨ (c 91)) (h78 : ¬ (c 1) ∨ ¬ (c 90) ∨ ¬ (c 91)) (h219 : (c 6) ∨ (c 15) ∨ (c 21) ∨ (c 90)) (h170 : ¬ (c 4) ∨ ¬ (c 6) ∨ ¬ (c 10) ∨ ¬ (c 24)) (h231 : (c 7) ∨ (c 17) ∨ (c 24) ∨ (c 119)) (h209 : (c 5) ∨ (c 24) ∨ (c 29) ∨ (c 120)) (h82 : ¬ (c 1) ∨ ¬ (c 119) ∨ ¬ (c 120)) : (c 3) ∨ ¬ (c 4) := by
  classical
  by_contra bad
  have n0 : ¬ (c 3) := by
    clear * - bad
    tauto
  have n1 : (c 4) := by
    clear * - bad
    tauto
  have u0 : (c 1) := by
    clear * - h253
    tauto
  have u1 : ¬ (c 2) := by
    clear * - h465
    tauto
  have u2 : ¬ (c 5) := by
    clear * - h4 u0 n1
    tauto
  have u3 : (c 246) := by
    clear * - h421 n1 n0
    tauto
  have u4 : ¬ (c 247) := by
    clear * - h90 u0 u3
    tauto
  have u5 : ¬ (c 7) := by
    clear * - h466 n0 n1
    tauto
  have u6 : (c 10) := by
    clear * - h93 u1 u2 u5
    tauto
  have u7 : ¬ (c 9) := by
    clear * - h12 u0 u6
    tauto
  have u8 : ¬ (c 11) := by
    clear * - h14 u0 u6
    tauto
  have u9 : (c 14) := by
    clear * - h97 u1 u5 u7
    tauto
  have u10 : (c 18) := by
    clear * - h101 u1 u7 u8
    tauto
  have u11 : ¬ (c 15) := by
    clear * - h18 u0 u9
    tauto
  have u12 : ¬ (c 17) := by
    clear * - h24 u0 u10
    tauto
  have u13 : (c 30) := by
    clear * - h111 u1 u11 u12
    tauto
  have u14 : ¬ (c 29) := by
    clear * - h42 u0 u13
    tauto
  have u15 : (c 12) := by
    clear * - h365 n0 u2 u5 u11
    tauto
  have u16 : ¬ (c 13) := by
    clear * - h16 u0 u15
    tauto
  have u17 : (c 22) := by
    clear * - h105 u1 u8 u16
    tauto
  have u18 : ¬ (c 21) := by
    clear * - h30 u0 u17
    tauto
  have u19 : (c 8) := by
    clear * - h127 n0 u2 u11
    tauto
  have u20 : ¬ (c 32) := by
    clear * - h174 n1 u19 u15
    tauto
  have u21 : (c 19) := by
    clear * - h249 u16 u20 u4
    tauto
  have u22 : ¬ (c 20) := by
    clear * - h26 u0 u21
    tauto
  have u23 : (c 91) := by
    clear * - h229 u5 u16 u22
    tauto
  have u24 : ¬ (c 90) := by
    clear * - h78 u0 u23
    tauto
  have u25 : (c 6) := by
    clear * - h219 u11 u18 u24
    tauto
  have u26 : ¬ (c 24) := by
    clear * - h170 n1 u25 u6
    tauto
  have u27 : (c 119) := by
    clear * - h231 u5 u12 u26
    tauto
  have u28 : (c 120) := by
    clear * - h209 u2 u26 u14
    tauto
  clear * - h82 u0 u27 u28
  tauto
theorem res468 (c : ℕ → Prop) (h253 : (c 1)) (h465 : ¬ (c 2)) (h4 : ¬ (c 1) ∨ ¬ (c 4) ∨ ¬ (c 5)) (h467 : (c 3) ∨ ¬ (c 4)) (h327 : ¬ (c 7) ∨ ¬ (c 3)) (h93 : (c 2) ∨ (c 5) ∨ (c 7) ∨ (c 10)) (h12 : ¬ (c 1) ∨ ¬ (c 9) ∨ ¬ (c 10)) (h14 : ¬ (c 1) ∨ ¬ (c 10) ∨ ¬ (c 11)) (h97 : (c 2) ∨ (c 7) ∨ (c 9) ∨ (c 14)) (h101 : (c 2) ∨ (c 9) ∨ (c 11) ∨ (c 18)) (h18 : ¬ (c 1) ∨ ¬ (c 14) ∨ ¬ (c 15)) (h24 : ¬ (c 1) ∨ ¬ (c 17) ∨ ¬ (c 18)) (h231 : (c 7) ∨ (c 17) ∨ (c 24) ∨ (c 119)) (h111 : (c 2) ∨ (c 15) ∨ (c 17) ∨ (c 30)) (h82 : ¬ (c 1) ∨ ¬ (c 119) ∨ ¬ (c 120)) (h42 : ¬ (c 1) ∨ ¬ (c 29) ∨ ¬ (c 30)) (h209 : (c 5) ∨ (c 24) ∨ (c 29) ∨ (c 120)) : (c 24) ∨ ¬ (c 4) := by
  classical
  by_contra bad
  have n0 : ¬ (c 24) := by
    clear * - bad
    tauto
  have n1 : (c 4) := by
    clear * - bad
    tauto
  have u0 : (c 1) := by
    clear * - h253
    tauto
  have u1 : ¬ (c 2) := by
    clear * - h465
    tauto
  have u2 : ¬ (c 5) := by
    clear * - h4 u0 n1
    tauto
  have u3 : (c 3) := by
    clear * - h467 n1
    tauto
  have u4 : ¬ (c 7) := by
    clear * - h327 u3
    tauto
  have u5 : (c 10) := by
    clear * - h93 u1 u2 u4
    tauto
  have u6 : ¬ (c 9) := by
    clear * - h12 u0 u5
    tauto
  have u7 : ¬ (c 11) := by
    clear * - h14 u0 u5
    tauto
  have u8 : (c 14) := by
    clear * - h97 u1 u4 u6
    tauto
  have u9 : (c 18) := by
    clear * - h101 u1 u6 u7
    tauto
  have u10 : ¬ (c 15) := by
    clear * - h18 u0 u8
    tauto
  have u11 : ¬ (c 17) := by
    clear * - h24 u0 u9
    tauto
  have u12 : (c 119) := by
    clear * - h231 u4 u11 n0
    tauto
  have u13 : (c 30) := by
    clear * - h111 u1 u10 u11
    tauto
  have u14 : ¬ (c 120) := by
    clear * - h82 u0 u12
    tauto
  have u15 : ¬ (c 29) := by
    clear * - h42 u0 u13
    tauto
  clear * - h209 u2 n0 u15 u14
  tauto
theorem res469 (c : ℕ → Prop) (h253 : (c 1)) (h465 : ¬ (c 2)) (h4 : ¬ (c 1) ∨ ¬ (c 4) ∨ ¬ (c 5)) (h468 : (c 24) ∨ ¬ (c 4)) (h467 : (c 3) ∨ ¬ (c 4)) (h412 : ¬ (c 4) ∨ ¬ (c 3) ∨ (c 246)) (h327 : ¬ (c 7) ∨ ¬ (c 3)) (h93 : (c 2) ∨ (c 5) ∨ (c 7) ∨ (c 10)) (h12 : ¬ (c 1) ∨ ¬ (c 9) ∨ ¬ (c 10)) (h14 : ¬ (c 1) ∨ ¬ (c 10) ∨ ¬ (c 11)) (h97 : (c 2) ∨ (c 7) ∨ (c 9) ∨ (c 14)) (h101 : (c 2) ∨ (c 9) ∨ (c 11) ∨ (c 18)) (h18 : ¬ (c 1) ∨ ¬ (c 14) ∨ ¬ (c 15)) (h24 : ¬ (c 1) ∨ ¬ (c 17) ∨ ¬ (c 18)) (h90 : ¬ (c 1) ∨ ¬ (c 246) ∨ ¬ (c 247)) (h275 : (c 7) ∨ ¬ (c 3) ∨ ¬ (c 4) ∨ (c 8)) (h170 : ¬ (c 4) ∨ ¬ (c 6) ∨ ¬ (c 10) ∨ ¬ (c 24)) (h355 : ¬ (c 10) ∨ ¬ (c 3) ∨ (c 9) ∨ ¬ (c 13)) (h105 : (c 2) ∨ (c 11) ∨ (c 13) ∨ (c 22)) (h30 : ¬ (c 1) ∨ ¬ (c 21) ∨ ¬ (c 22)) (h219 : (c 6) ∨ (c 15) ∨ (c 21) ∨ (c 90)) (h78 : ¬ (c 1) ∨ ¬ (c 90) ∨ ¬ (c 91)) (h229 : (c 7) ∨ (c 13) ∨ (c 20) ∨ (c 91)) (h26 : ¬ (c 1) ∨ ¬ (c 19) ∨ ¬ (c 20)) (h249 : (c 13) ∨ (c 19) ∨ (c 32) ∨ (c 247)) (h113 : (c 2) ∨ (c 17) ∨ (c 19) ∨ (c 34)) (h174 : ¬ (c 4) ∨ ¬ (c 8) ∨ ¬ (c 12) ∨ ¬ (c 32)) (h46 : ¬ (c 1) ∨ ¬ (c 34) ∨ ¬ (c 35)) (h201 : (c 5) ∨ (c 7) ∨ (c 12) ∨ (c 35)) : ¬ (c 4) := by
  classical
  by_contra bad
  have n0 : (c 4) := by
    clear * - bad
    tauto
  have u0 : (c 1) := by
    clear * - h253
    tauto
  have u1 : ¬ (c 2) := by
    clear * - h465
    tauto
  have u2 : ¬ (c 5) := by
    clear * - h4 u0 n0
    tauto
  have u3 : (c 24) := by
    clear * - h468 n0
    tauto
  have u4 : (c 3) := by
    clear * - h467 n0
    tauto
  have u5 : (c 246) := by
    clear * - h412 n0 u4
    tauto
  have u6 : ¬ (c 7) := by
    clear * - h327 u4
    tauto
  have u7 : (c 10) := by
    clear * - h93 u1 u2 u6
    tauto
  have u8 : ¬ (c 9) := by
    clear * - h12 u0 u7
    tauto
  have u9 : ¬ (c 11) := by
    clear * - h14 u0 u7
    tauto
  have u10 : (c 14) := by
    clear * - h97 u1 u6 u8
    tauto
  have u11 : (c 18) := by
    clear * - h101 u1 u8 u9
    tauto
  have u12 : ¬ (c 15) := by
    clear * - h18 u0 u10
    tauto
  have u13 : ¬ (c 17) := by
    clear * - h24 u0 u11
    tauto
  have u14 : ¬ (c 247) := by
    clear * - h90 u0 u5
    tauto
  have u15 : (c 8) := by
    clear * - h275 u6 u4 n0
    tauto
  have u16 : ¬ (c 6) := by
    clear * - h170 n0 u7 u3
    tauto
  have u17 : ¬ (c 13) := by
    clear * - h355 u7 u4 u8
    tauto
  have u18 : (c 22) := by
    clear * - h105 u1 u9 u17
    tauto
  have u19 : ¬ (c 21) := by
    clear * - h30 u0 u18
    tauto
  have u20 : (c 90) := by
    clear * - h219 u16 u12 u19
    tauto
  have u21 : ¬ (c 91) := by
    clear * - h78 u0 u20
    tauto
  have u22 : (c 20) := by
    clear * - h229 u6 u17 u21
    tauto
  have u23 : ¬ (c 19) := by
    clear * - h26 u0 u22
    tauto
  have u24 : (c 32) := by
    clear * - h249 u17 u23 u14
    tauto
  have u25 : (c 34) := by
    clear * - h113 u1 u13 u23
    tauto
  have u26 : ¬ (c 12) := by
    clear * - h174 n0 u15 u24
    tauto
  have u27 : ¬ (c 35) := by
    clear * - h46 u0 u25
    tauto
  clear * - h201 u2 u6 u26 u27
  tauto
theorem res470 (c : ℕ → Prop) (h253 : (c 1)) (h465 : ¬ (c 2)) (h469 : ¬ (c 4)) (h97 : (c 2) ∨ (c 7) ∨ (c 9) ∨ (c 14)) (h14 : ¬ (c 1) ∨ ¬ (c 10) ∨ ¬ (c 11)) (h171 : (c 4) ∨ (c 7) ∨ (c 11) ∨ (c 28)) (h101 : (c 2) ∨ (c 9) ∨ (c 11) ∨ (c 18)) (h40 : ¬ (c 1) ∨ ¬ (c 27) ∨ ¬ (c 28)) (h246 : ¬ (c 10) ∨ ¬ (c 18) ∨ ¬ (c 28) ∨ ¬ (c 180)) (h430 : ¬ (c 10) ∨ ¬ (c 3) ∨ (c 4) ∨ (c 9)) (h125 : (c 3) ∨ (c 4) ∨ (c 7) ∨ (c 12)) (h16 : ¬ (c 1) ∨ ¬ (c 12) ∨ ¬ (c 13)) (h105 : (c 2) ∨ (c 11) ∨ (c 13) ∨ (c 22)) (h18 : ¬ (c 1) ∨ ¬ (c 14) ∨ ¬ (c 15)) (h32 : ¬ (c 1) ∨ ¬ (c 22) ∨ ¬ (c 23)) (h109 : (c 2) ∨ (c 13) ∨ (c 15) ∨ (c 26)) (h38 : ¬ (c 1) ∨ ¬ (c 25) ∨ ¬ (c 26)) (h115 : (c 2) ∨ (c 23) ∨ (c 25) ∨ (c 46)) (h119 : (c 2) ∨ (c 25) ∨ (c 27) ∨ (c 50)) (h56 : ¬ (c 1) ∨ ¬ (c 45) ∨ ¬ (c 46)) (h62 : ¬ (c 1) ∨ ¬ (c 49) ∨ ¬ (c 50)) (h195 : (c 4) ∨ (c 45) ∨ (c 49) ∨ (c 180)) : ¬ (c 10) ∨ (c 7) ∨ (c 9) := by
  classical
  by_contra bad
  have n0 : (c 10) := by
    clear * - bad
    tauto
  have n1 : ¬ (c 7) := by
    clear * - bad
    tauto
  have n2 : ¬ (c 9) := by
    clear * - bad
    tauto
  have u0 : (c 1) := by
    clear * - h253
    tauto
  have u1 : ¬ (c 2) := by
    clear * - h465
    tauto
  have u2 : ¬ (c 4) := by
    clear * - h469
    tauto
  have u3 : (c 14) := by
    clear * - h97 u1 n1 n2
    tauto
  have u4 : ¬ (c 11) := by
    clear * - h14 u0 n0
    tauto
  have u5 : (c 28) := by
    clear * - h171 u2 n1 u4
    tauto
  have u6 : (c 18) := by
    clear * - h101 u1 n2 u4
    tauto
  have u7 : ¬ (c 27) := by
    clear * - h40 u0 u5
    tauto
  have u8 : ¬ (c 180) := by
    clear * - h246 n0 u6 u5
    tauto
  have u9 : ¬ (c 3) := by
    clear * - h430 n0 u2 n2
    tauto
  have u10 : (c 12) := by
    clear * - h125 u9 u2 n1
    tauto
  have u11 : ¬ (c 13) := by
    clear * - h16 u0 u10
    tauto
  have u12 : (c 22) := by
    clear * - h105 u1 u4 u11
    tauto
  have u13 : ¬ (c 15) := by
    clear * - h18 u0 u3
    tauto
  have u14 : ¬ (c 23) := by
    clear * - h32 u0 u12
    tauto
  have u15 : (c 26) := by
    clear * - h109 u1 u11 u13
    tauto
  have u16 : ¬ (c 25) := by
    clear * - h38 u0 u15
    tauto
  have u17 : (c 46) := by
    clear * - h115 u1 u14 u16
    tauto
  have u18 : (c 50) := by
    clear * - h119 u1 u16 u7
    tauto
  have u19 : ¬ (c 45) := by
    clear * - h56 u0 u17
    tauto
  have u20 : ¬ (c 49) := by
    clear * - h62 u0 u18
    tauto
  clear * - h195 u2 u19 u20 u8
  tauto
theorem res471 (c : ℕ → Prop) (h253 : (c 1)) (h469 : ¬ (c 4)) (h125 : (c 3) ∨ (c 4) ∨ (c 7) ∨ (c 12)) (h131 : (c 3) ∨ (c 7) ∨ (c 10) ∨ (c 21)) (h16 : ¬ (c 1) ∨ ¬ (c 12) ∨ ¬ (c 13)) (h28 : ¬ (c 1) ∨ ¬ (c 20) ∨ ¬ (c 21)) (h393 : (c 17) ∨ (c 3) ∨ (c 4) ∨ (c 13) ∨ (c 20)) : (c 3) ∨ (c 7) ∨ (c 10) ∨ (c 17) := by
  classical
  by_contra bad
  have n0 : ¬ (c 3) := by
    clear * - bad
    tauto
  have n1 : ¬ (c 7) := by
    clear * - bad
    tauto
  have n2 : ¬ (c 10) := by
    clear * - bad
    tauto
  have n3 : ¬ (c 17) := by
    clear * - bad
    tauto
  have u0 : (c 1) := by
    clear * - h253
    tauto
  have u1 : ¬ (c 4) := by
    clear * - h469
    tauto
  have u2 : (c 12) := by
    clear * - h125 n0 u1 n1
    tauto
  have u3 : (c 21) := by
    clear * - h131 n0 n1 n2
    tauto
  have u4 : ¬ (c 13) := by
    clear * - h16 u0 u2
    tauto
  have u5 : ¬ (c 20) := by
    clear * - h28 u0 u3
    tauto
  clear * - h393 n3 n0 u1 u4 u5
  tauto
theorem res472 (c : ℕ → Prop) (h253 : (c 1)) (h453 : ¬ (c 252)) (h465 : ¬ (c 2)) (h469 : ¬ (c 4)) (h91 : (c 2) ∨ (c 4) ∨ (c 6) ∨ (c 8)) (h10 : ¬ (c 1) ∨ ¬ (c 8) ∨ ¬ (c 9)) (h470 : ¬ (c 10) ∨ (c 7) ∨ (c 9)) (h93 : (c 2) ∨ (c 5) ∨ (c 7) ∨ (c 10)) (h169 : (c 4) ∨ (c 6) ∨ (c 10) ∨ (c 24)) (h471 : (c 3) ∨ (c 7) ∨ (c 10) ∨ (c 17)) (h128 : ¬ (c 3) ∨ ¬ (c 5) ∨ ¬ (c 8) ∨ ¬ (c 15)) (h134 : ¬ (c 3) ∨ ¬ (c 8) ∨ ¬ (c 11) ∨ ¬ (c 24)) (h34 : ¬ (c 1) ∨ ¬ (c 23) ∨ ¬ (c 24)) (h36 : ¬ (c 1) ∨ ¬ (c 24) ∨ ¬ (c 25)) (h171 : (c 4) ∨ (c 7) ∨ (c 11) ∨ (c 28)) (h215 : (c 6) ∨ (c 11) ∨ (c 17) ∨ (c 66)) (h115 : (c 2) ∨ (c 23) ∨ (c 25) ∨ (c 46)) (h40 : ¬ (c 1) ∨ ¬ (c 27) ∨ ¬ (c 28)) (h66 : ¬ (c 1) ∨ ¬ (c 66) ∨ ¬ (c 67)) (h56 : ¬ (c 1) ∨ ¬ (c 45) ∨ ¬ (c 46)) (h189 : (c 4) ∨ (c 23) ∨ (c 27) ∨ (c 92)) (h80 : ¬ (c 1) ∨ ¬ (c 91) ∨ ¬ (c 92)) (h119 : (c 2) ∨ (c 25) ∨ (c 27) ∨ (c 50)) (h197 : (c 4) ∨ (c 63) ∨ (c 67) ∨ (c 252)) (h62 : ¬ (c 1) ∨ ¬ (c 49) ∨ ¬ (c 50)) (h195 : (c 4) ∨ (c 45) ∨ (c 49) ∨ (c 180)) (h166 : ¬ (c 3) ∨ ¬ (c 60) ∨ ¬ (c 63) ∨ ¬ (c 180)) (h181 : (c 4) ∨ (c 15) ∨ (c 19) ∨ (c 60)) (h26 : ¬ (c 1) ∨ ¬ (c 19) ∨ ¬ (c 20)) (h103 : (c 2) ∨ (c 10) ∨ (c 12) ∨ (c 20)) (h229 : (c 7) ∨ (c 13) ∨ (c 20) ∨ (c 91)) (h16 : ¬ (c 1) ∨ ¬ (c 12) ∨ ¬ (c 13)) : (c 17) ∨ (c 6) ∨ (c 7) := by
  classical
  by_contra bad
  have n0 : ¬ (c 17) := by
    clear * - bad
    tauto
  have n1 : ¬ (c 6) := by
    clear * - bad
    tauto
  have n2 : ¬ (c 7) := by
    clear * - bad
    tauto
  have u0 : (c 1) := by
    clear * - h253
    tauto
  have u1 : ¬ (c 252) := by
    clear * - h453
    tauto
  have u2 : ¬ (c 2) := by
    clear * - h465
    tauto
  have u3 : ¬ (c 4) := by
    clear * - h469
    tauto
  have u4 : (c 8) := by
    clear * - h91 u2 u3 n1
    tauto
  have u5 : ¬ (c 9) := by
    clear * - h10 u0 u4
    tauto
  have u6 : ¬ (c 10) := by
    clear * - h470 n2 u5
    tauto
  have u7 : (c 5) := by
    clear * - h93 u2 n2 u6
    tauto
  have u8 : (c 24) := by
    clear * - h169 u3 n1 u6
    tauto
  have u9 : (c 3) := by
    clear * - h471 n2 u6 n0
    tauto
  have u10 : ¬ (c 15) := by
    clear * - h128 u9 u7 u4
    tauto
  have u11 : ¬ (c 11) := by
    clear * - h134 u9 u4 u8
    tauto
  have u12 : ¬ (c 23) := by
    clear * - h34 u0 u8
    tauto
  have u13 : ¬ (c 25) := by
    clear * - h36 u0 u8
    tauto
  have u14 : (c 28) := by
    clear * - h171 u3 n2 u11
    tauto
  have u15 : (c 66) := by
    clear * - h215 n1 u11 n0
    tauto
  have u16 : (c 46) := by
    clear * - h115 u2 u12 u13
    tauto
  have u17 : ¬ (c 27) := by
    clear * - h40 u0 u14
    tauto
  have u18 : ¬ (c 67) := by
    clear * - h66 u0 u15
    tauto
  have u19 : ¬ (c 45) := by
    clear * - h56 u0 u16
    tauto
  have u20 : (c 92) := by
    clear * - h189 u3 u12 u17
    tauto
  have u21 : ¬ (c 91) := by
    clear * - h80 u0 u20
    tauto
  have u22 : (c 50) := by
    clear * - h119 u2 u13 u17
    tauto
  have u23 : (c 63) := by
    clear * - h197 u3 u18 u1
    tauto
  have u24 : ¬ (c 49) := by
    clear * - h62 u0 u22
    tauto
  have u25 : (c 180) := by
    clear * - h195 u3 u19 u24
    tauto
  have u26 : ¬ (c 60) := by
    clear * - h166 u9 u23 u25
    tauto
  have u27 : (c 19) := by
    clear * - h181 u3 u10 u26
    tauto
  have u28 : ¬ (c 20) := by
    clear * - h26 u0 u27
    tauto
  have u29 : (c 12) := by
    clear * - h103 u2 u6 u28
    tauto
  have u30 : (c 13) := by
    clear * - h229 n2 u28 u21
    tauto
  clear * - h16 u0 u29 u30
  tauto
theorem res473 (c : ℕ → Prop) (h253 : (c 1)) (h465 : ¬ (c 2)) (h469 : ¬ (c 4)) (h91 : (c 2) ∨ (c 4) ∨ (c 6) ∨ (c 8)) (h10 : ¬ (c 1) ∨ ¬ (c 8) ∨ ¬ (c 9)) (h470 : ¬ (c 10) ∨ (c 7) ∨ (c 9)) (h169 : (c 4) ∨ (c 6) ∨ (c 10) ∨ (c 24)) (h472 : (c 17) ∨ (c 6) ∨ (c 7)) (h24 : ¬ (c 1) ∨ ¬ (c 17) ∨ ¬ (c 18)) (h129 : (c 3) ∨ (c 6) ∨ (c 9) ∨ (c 18)) (h101 : (c 2) ∨ (c 9) ∨ (c 11) ∨ (c 18)) (h134 : ¬ (c 3) ∨ ¬ (c 8) ∨ ¬ (c 11) ∨ ¬ (c 24)) : (c 6) ∨ (c 7) := by
  classical
  by_contra bad
  have n0 : ¬ (c 6) := by
    clear * - bad
    tauto
  have n1 : ¬ (c 7) := by
    clear * - bad
    tauto
  have u0 : (c 1) := by
    clear * - h253
    tauto
  have u1 : ¬ (c 2) := by
    clear * - h465
    tauto
  have u2 : ¬ (c 4) := by
    clear * - h469
    tauto
  have u3 : (c 8) := by
    clear * - h91 u1 u2 n0
    tauto
  have u4 : ¬ (c 9) := by
    clear * - h10 u0 u3
    tauto
  have u5 : ¬ (c 10) := by
    clear * - h470 n1 u4
    tauto
  have u6 : (c 24) := by
    clear * - h169 u2 n0 u5
    tauto
  have u7 : (c 17) := by
    clear * - h472 n0 n1
    tauto
  have u8 : ¬ (c 18) := by
    clear * - h24 u0 u7
    tauto
  have u9 : (c 3) := by
    clear * - h129 n0 u4 u8
    tauto
  have u10 : (c 11) := by
    clear * - h101 u1 u4 u8
    tauto
  clear * - h134 u9 u3 u10 u6
  tauto
theorem res474 (c : ℕ → Prop) (h253 : (c 1)) (h465 : ¬ (c 2)) (h469 : ¬ (c 4)) (h6 : ¬ (c 1) ∨ ¬ (c 6) ∨ ¬ (c 7)) (h406 : ¬ (c 11) ∨ ¬ (c 3) ∨ (c 4) ∨ (c 13)) (h16 : ¬ (c 1) ∨ ¬ (c 12) ∨ ¬ (c 13)) (h103 : (c 2) ∨ (c 10) ∨ (c 12) ∨ (c 20)) (h26 : ¬ (c 1) ∨ ¬ (c 19) ∨ ¬ (c 20)) (h218 : ¬ (c 6) ∨ ¬ (c 14) ∨ ¬ (c 20) ∨ ¬ (c 84)) (h227 : (c 7) ∨ (c 12) ∨ (c 19) ∨ (c 84)) : ¬ (c 11) ∨ ¬ (c 3) ∨ ¬ (c 6) ∨ (c 10) ∨ ¬ (c 14) := by
  classical
  by_contra bad
  have n0 : (c 11) := by
    clear * - bad
    tauto
  have n1 : (c 3) := by
    clear * - bad
    tauto
  have n2 : (c 6) := by
    clear * - bad
    tauto
  have n3 : ¬ (c 10) := by
    clear * - bad
    tauto
  have n4 : (c 14) := by
    clear * - bad
    tauto
  have u0 : (c 1) := by
    clear * - h253
    tauto
  have u1 : ¬ (c 2) := by
    clear * - h465
    tauto
  have u2 : ¬ (c 4) := by
    clear * - h469
    tauto
  have u3 : ¬ (c 7) := by
    clear * - h6 u0 n2
    tauto
  have u4 : (c 13) := by
    clear * - h406 n0 n1 u2
    tauto
  have u5 : ¬ (c 12) := by
    clear * - h16 u0 u4
    tauto
  have u6 : (c 20) := by
    clear * - h103 u1 n3 u5
    tauto
  have u7 : ¬ (c 19) := by
    clear * - h26 u0 u6
    tauto
  have u8 : ¬ (c 84) := by
    clear * - h218 n2 n4 u6
    tauto
  clear * - h227 u3 u5 u7 u8
  tauto
theorem res476 (c : ℕ → Prop) (h253 : (c 1)) (h465 : ¬ (c 2)) (h469 : ¬ (c 4)) (h473 : (c 6) ∨ (c 7)) (h435 : (c 8) ∨ ¬ (c 3) ∨ (c 4)) (h10 : ¬ (c 1) ∨ ¬ (c 8) ∨ ¬ (c 9)) (h97 : (c 2) ∨ (c 7) ∨ (c 9) ∨ (c 14)) (h103 : (c 2) ∨ (c 10) ∨ (c 12) ∨ (c 20)) (h16 : ¬ (c 1) ∨ ¬ (c 12) ∨ ¬ (c 13)) (h229 : (c 7) ∨ (c 13) ∨ (c 20) ∨ (c 91)) (h474 : ¬ (c 11) ∨ ¬ (c 3) ∨ ¬ (c 6) ∨ (c 10) ∨ ¬ (c 14)) (h80 : ¬ (c 1) ∨ ¬ (c 91) ∨ ¬ (c 92)) (h404 : (c 11) ∨ ¬ (c 3) ∨ (c 4) ∨ (c 13) ∨ (c 92)) : (c 20) ∨ ¬ (c 3) ∨ (c 7) ∨ (c 10) := by
  classical
  by_contra bad
  have n0 : ¬ (c 20) := by
    clear * - bad
    tauto
  have n1 : (c 3) := by
    clear * - bad
    tauto
  have n2 : ¬ (c 7) := by
    clear * - bad
    tauto
  have n3 : ¬ (c 10) := by
    clear * - bad
    tauto
  have u0 : (c 1) := by
    clear * - h253
    tauto
  have u1 : ¬ (c 2) := by
    clear * - h465
    tauto
  have u2 : ¬ (c 4) := by
    clear * - h469
    tauto
  have u3 : (c 6) := by
    clear * - h473 n2
    tauto
  have u4 : (c 8) := by
    clear * - h435 n1 u2
    tauto
  have u5 : ¬ (c 9) := by
    clear * - h10 u0 u4
    tauto
  have u6 : (c 14) := by
    clear * - h97 u1 n2 u5
    tauto
  have u7 : (c 12) := by
    clear * - h103 u1 n3 n0
    tauto
  have u8 : ¬ (c 13) := by
    clear * - h16 u0 u7
    tauto
  have u9 : (c 91) := by
    clear * - h229 n2 u8 n0
    tauto
  have u10 : ¬ (c 11) := by
    clear * - h474 n1 u3 n3 u6
    tauto
  have u11 : ¬ (c 92) := by
    clear * - h80 u0 u9
    tauto
  clear * - h404 u10 n1 u2 u8 u11
  tauto
theorem res477 (c : ℕ → Prop) (h253 : (c 1)) (h465 : ¬ (c 2)) (h469 : ¬ (c 4)) (h473 : (c 6) ∨ (c 7)) (h93 : (c 2) ∨ (c 5) ∨ (c 7) ∨ (c 10)) (h435 : (c 8) ∨ ¬ (c 3) ∨ (c 4)) (h476 : (c 20) ∨ ¬ (c 3) ∨ (c 7) ∨ (c 10)) (h10 : ¬ (c 1) ∨ ¬ (c 8) ∨ ¬ (c 9)) (h128 : ¬ (c 3) ∨ ¬ (c 5) ∨ ¬ (c 8) ∨ ¬ (c 15)) (h26 : ¬ (c 1) ∨ ¬ (c 19) ∨ ¬ (c 20)) (h97 : (c 2) ∨ (c 7) ∨ (c 9) ∨ (c 14)) (h239 : (c 9) ∨ (c 10) ∨ (c 19) ∨ (c 90)) (h218 : ¬ (c 6) ∨ ¬ (c 14) ∨ ¬ (c 20) ∨ ¬ (c 84)) (h78 : ¬ (c 1) ∨ ¬ (c 90) ∨ ¬ (c 91)) (h280 : (c 13) ∨ (c 2) ∨ (c 4) ∨ (c 7) ∨ (c 15) ∨ (c 84) ∨ (c 91)) (h16 : ¬ (c 1) ∨ ¬ (c 12) ∨ ¬ (c 13)) (h227 : (c 7) ∨ (c 12) ∨ (c 19) ∨ (c 84)) : ¬ (c 3) ∨ (c 7) ∨ (c 10) := by
  classical
  by_contra bad
  have n0 : (c 3) := by
    clear * - bad
    tauto
  have n1 : ¬ (c 7) := by
    clear * - bad
    tauto
  have n2 : ¬ (c 10) := by
    clear * - bad
    tauto
  have u0 : (c 1) := by
    clear * - h253
    tauto
  have u1 : ¬ (c 2) := by
    clear * - h465
    tauto
  have u2 : ¬ (c 4) := by
    clear * - h469
    tauto
  have u3 : (c 6) := by
    clear * - h473 n1
    tauto
  have u4 : (c 5) := by
    clear * - h93 u1 n1 n2
    tauto
  have u5 : (c 8) := by
    clear * - h435 n0 u2
    tauto
  have u6 : (c 20) := by
    clear * - h476 n0 n1 n2
    tauto
  have u7 : ¬ (c 9) := by
    clear * - h10 u0 u5
    tauto
  have u8 : ¬ (c 15) := by
    clear * - h128 n0 u4 u5
    tauto
  have u9 : ¬ (c 19) := by
    clear * - h26 u0 u6
    tauto
  have u10 : (c 14) := by
    clear * - h97 u1 n1 u7
    tauto
  have u11 : (c 90) := by
    clear * - h239 u7 n2 u9
    tauto
  have u12 : ¬ (c 84) := by
    clear * - h218 u3 u10 u6
    tauto
  have u13 : ¬ (c 91) := by
    clear * - h78 u0 u11
    tauto
  have u14 : (c 13) := by
    clear * - h280 u1 u2 n1 u8 u12 u13
    tauto
  have u15 : ¬ (c 12) := by
    clear * - h16 u0 u14
    tauto
  clear * - h227 n1 u15 u9 u12
  tauto
theorem res478 (c : ℕ → Prop) (h253 : (c 1)) (h465 : ¬ (c 2)) (h469 : ¬ (c 4)) (h93 : (c 2) ∨ (c 5) ∨ (c 7) ∨ (c 10)) (h473 : (c 6) ∨ (c 7)) (h477 : ¬ (c 3) ∨ (c 7) ∨ (c 10)) (h125 : (c 3) ∨ (c 4) ∨ (c 7) ∨ (c 12)) (h131 : (c 3) ∨ (c 7) ∨ (c 10) ∨ (c 21)) (h16 : ¬ (c 1) ∨ ¬ (c 12) ∨ ¬ (c 13)) (h30 : ¬ (c 1) ∨ ¬ (c 21) ∨ ¬ (c 22)) (h137 : (c 3) ∨ (c 10) ∨ (c 13) ∨ (c 30)) (h105 : (c 2) ∨ (c 11) ∨ (c 13) ∨ (c 22)) (h200 : ¬ (c 5) ∨ ¬ (c 6) ∨ ¬ (c 11) ∨ ¬ (c 30)) : (c 10) ∨ (c 7) := by
  classical
  by_contra bad
  have n0 : ¬ (c 10) := by
    clear * - bad
    tauto
  have n1 : ¬ (c 7) := by
    clear * - bad
    tauto
  have u0 : (c 1) := by
    clear * - h253
    tauto
  have u1 : ¬ (c 2) := by
    clear * - h465
    tauto
  have u2 : ¬ (c 4) := by
    clear * - h469
    tauto
  have u3 : (c 5) := by
    clear * - h93 u1 n1 n0
    tauto
  have u4 : (c 6) := by
    clear * - h473 n1
    tauto
  have u5 : ¬ (c 3) := by
    clear * - h477 n1 n0
    tauto
  have u6 : (c 12) := by
    clear * - h125 u5 u2 n1
    tauto
  have u7 : (c 21) := by
    clear * - h131 u5 n1 n0
    tauto
  have u8 : ¬ (c 13) := by
    clear * - h16 u0 u6
    tauto
  have u9 : ¬ (c 22) := by
    clear * - h30 u0 u7
    tauto
  have u10 : (c 30) := by
    clear * - h137 u5 n0 u8
    tauto
  have u11 : (c 11) := by
    clear * - h105 u1 u8 u9
    tauto
  clear * - h200 u3 u4 u11 u10
  tauto
theorem res479 (c : ℕ → Prop) (h253 : (c 1)) (h478 : (c 10) ∨ (c 7)) (h12 : ¬ (c 1) ∨ ¬ (c 9) ∨ ¬ (c 10)) (h470 : ¬ (c 10) ∨ (c 7) ∨ (c 9)) : (c 7) := by
  classical
  by_contra bad
  have n0 : ¬ (c 7) := by
    clear * - bad
    tauto
  have u0 : (c 1) := by
    clear * - h253
    tauto
  have u1 : (c 10) := by
    clear * - h478 n0
    tauto
  have u2 : ¬ (c 9) := by
    clear * - h12 u0 u1
    tauto
  clear * - h470 u1 n0 u2
  tauto
theorem res485 (c : ℕ → Prop) (h253 : (c 1)) (h465 : ¬ (c 2)) (h469 : ¬ (c 4)) (h479 : (c 7)) (h6 : ¬ (c 1) ∨ ¬ (c 6) ∨ ¬ (c 7)) (h8 : ¬ (c 1) ∨ ¬ (c 7) ∨ ¬ (c 8)) (h91 : (c 2) ∨ (c 4) ∨ (c 6) ∨ (c 8)) : False := by
  classical
  have u0 : (c 1) := by
    clear * - h253
    tauto
  have u1 : ¬ (c 2) := by
    clear * - h465
    tauto
  have u2 : ¬ (c 4) := by
    clear * - h469
    tauto
  have u3 : (c 7) := by
    clear * - h479
    tauto
  have u4 : ¬ (c 6) := by
    clear * - h6 u0 u3
    tauto
  have u5 : ¬ (c 8) := by
    clear * - h8 u0 u3
    tauto
  clear * - h91 u1 u2 u4 u5
  tauto

theorem no_avoid_wlog (c : ℕ → Prop)
    (h : ∀ a b : ℕ, 0 < a → a < b → a + b ≤ 252 → a * b ≤ 252 → Edge c a b)
    (h253 : c 1) : False := by
  classical
  have e0 := h 1 2 (by decide) (by decide) (by decide) (by decide)
  have h1 : (c 1) ∨ (c 2) ∨ (c 3) := by
    have hh := e0.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h2 : ¬ (c 1) ∨ ¬ (c 2) ∨ ¬ (c 3) := by
    have hh := e0.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e1 := h 1 4 (by decide) (by decide) (by decide) (by decide)
  have h3 : (c 1) ∨ (c 4) ∨ (c 5) := by
    have hh := e1.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h4 : ¬ (c 1) ∨ ¬ (c 4) ∨ ¬ (c 5) := by
    have hh := e1.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e2 := h 1 6 (by decide) (by decide) (by decide) (by decide)
  have h5 : (c 1) ∨ (c 6) ∨ (c 7) := by
    have hh := e2.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h6 : ¬ (c 1) ∨ ¬ (c 6) ∨ ¬ (c 7) := by
    have hh := e2.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e3 := h 1 7 (by decide) (by decide) (by decide) (by decide)
  have h7 : (c 1) ∨ (c 7) ∨ (c 8) := by
    have hh := e3.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h8 : ¬ (c 1) ∨ ¬ (c 7) ∨ ¬ (c 8) := by
    have hh := e3.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e4 := h 1 8 (by decide) (by decide) (by decide) (by decide)
  have h9 : (c 1) ∨ (c 8) ∨ (c 9) := by
    have hh := e4.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h10 : ¬ (c 1) ∨ ¬ (c 8) ∨ ¬ (c 9) := by
    have hh := e4.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e5 := h 1 9 (by decide) (by decide) (by decide) (by decide)
  have h11 : (c 1) ∨ (c 9) ∨ (c 10) := by
    have hh := e5.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h12 : ¬ (c 1) ∨ ¬ (c 9) ∨ ¬ (c 10) := by
    have hh := e5.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e6 := h 1 10 (by decide) (by decide) (by decide) (by decide)
  have h13 : (c 1) ∨ (c 10) ∨ (c 11) := by
    have hh := e6.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h14 : ¬ (c 1) ∨ ¬ (c 10) ∨ ¬ (c 11) := by
    have hh := e6.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e7 := h 1 12 (by decide) (by decide) (by decide) (by decide)
  have h15 : (c 1) ∨ (c 12) ∨ (c 13) := by
    have hh := e7.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h16 : ¬ (c 1) ∨ ¬ (c 12) ∨ ¬ (c 13) := by
    have hh := e7.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e8 := h 1 14 (by decide) (by decide) (by decide) (by decide)
  have h17 : (c 1) ∨ (c 14) ∨ (c 15) := by
    have hh := e8.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h18 : ¬ (c 1) ∨ ¬ (c 14) ∨ ¬ (c 15) := by
    have hh := e8.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e9 := h 1 15 (by decide) (by decide) (by decide) (by decide)
  have h19 : (c 1) ∨ (c 15) ∨ (c 16) := by
    have hh := e9.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h20 : ¬ (c 1) ∨ ¬ (c 15) ∨ ¬ (c 16) := by
    have hh := e9.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e10 := h 1 16 (by decide) (by decide) (by decide) (by decide)
  have h21 : (c 1) ∨ (c 16) ∨ (c 17) := by
    have hh := e10.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h22 : ¬ (c 1) ∨ ¬ (c 16) ∨ ¬ (c 17) := by
    have hh := e10.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e11 := h 1 17 (by decide) (by decide) (by decide) (by decide)
  have h23 : (c 1) ∨ (c 17) ∨ (c 18) := by
    have hh := e11.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h24 : ¬ (c 1) ∨ ¬ (c 17) ∨ ¬ (c 18) := by
    have hh := e11.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e12 := h 1 19 (by decide) (by decide) (by decide) (by decide)
  have h25 : (c 1) ∨ (c 19) ∨ (c 20) := by
    have hh := e12.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h26 : ¬ (c 1) ∨ ¬ (c 19) ∨ ¬ (c 20) := by
    have hh := e12.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e13 := h 1 20 (by decide) (by decide) (by decide) (by decide)
  have h27 : (c 1) ∨ (c 20) ∨ (c 21) := by
    have hh := e13.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h28 : ¬ (c 1) ∨ ¬ (c 20) ∨ ¬ (c 21) := by
    have hh := e13.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e14 := h 1 21 (by decide) (by decide) (by decide) (by decide)
  have h29 : (c 1) ∨ (c 21) ∨ (c 22) := by
    have hh := e14.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h30 : ¬ (c 1) ∨ ¬ (c 21) ∨ ¬ (c 22) := by
    have hh := e14.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e15 := h 1 22 (by decide) (by decide) (by decide) (by decide)
  have h31 : (c 1) ∨ (c 22) ∨ (c 23) := by
    have hh := e15.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h32 : ¬ (c 1) ∨ ¬ (c 22) ∨ ¬ (c 23) := by
    have hh := e15.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e16 := h 1 23 (by decide) (by decide) (by decide) (by decide)
  have h33 : (c 1) ∨ (c 23) ∨ (c 24) := by
    have hh := e16.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h34 : ¬ (c 1) ∨ ¬ (c 23) ∨ ¬ (c 24) := by
    have hh := e16.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e17 := h 1 24 (by decide) (by decide) (by decide) (by decide)
  have h35 : (c 1) ∨ (c 24) ∨ (c 25) := by
    have hh := e17.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h36 : ¬ (c 1) ∨ ¬ (c 24) ∨ ¬ (c 25) := by
    have hh := e17.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e18 := h 1 25 (by decide) (by decide) (by decide) (by decide)
  have h37 : (c 1) ∨ (c 25) ∨ (c 26) := by
    have hh := e18.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h38 : ¬ (c 1) ∨ ¬ (c 25) ∨ ¬ (c 26) := by
    have hh := e18.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e19 := h 1 27 (by decide) (by decide) (by decide) (by decide)
  have h39 : (c 1) ∨ (c 27) ∨ (c 28) := by
    have hh := e19.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h40 : ¬ (c 1) ∨ ¬ (c 27) ∨ ¬ (c 28) := by
    have hh := e19.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e20 := h 1 29 (by decide) (by decide) (by decide) (by decide)
  have h41 : (c 1) ∨ (c 29) ∨ (c 30) := by
    have hh := e20.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h42 : ¬ (c 1) ∨ ¬ (c 29) ∨ ¬ (c 30) := by
    have hh := e20.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e21 := h 1 32 (by decide) (by decide) (by decide) (by decide)
  have h43 : (c 1) ∨ (c 32) ∨ (c 33) := by
    have hh := e21.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h44 : ¬ (c 1) ∨ ¬ (c 32) ∨ ¬ (c 33) := by
    have hh := e21.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e22 := h 1 34 (by decide) (by decide) (by decide) (by decide)
  have h45 : (c 1) ∨ (c 34) ∨ (c 35) := by
    have hh := e22.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h46 : ¬ (c 1) ∨ ¬ (c 34) ∨ ¬ (c 35) := by
    have hh := e22.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e23 := h 1 35 (by decide) (by decide) (by decide) (by decide)
  have h47 : (c 1) ∨ (c 35) ∨ (c 36) := by
    have hh := e23.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h48 : ¬ (c 1) ∨ ¬ (c 35) ∨ ¬ (c 36) := by
    have hh := e23.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e24 := h 1 36 (by decide) (by decide) (by decide) (by decide)
  have h49 : (c 1) ∨ (c 36) ∨ (c 37) := by
    have hh := e24.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h50 : ¬ (c 1) ∨ ¬ (c 36) ∨ ¬ (c 37) := by
    have hh := e24.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e25 := h 1 39 (by decide) (by decide) (by decide) (by decide)
  have h51 : (c 1) ∨ (c 39) ∨ (c 40) := by
    have hh := e25.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h52 : ¬ (c 1) ∨ ¬ (c 39) ∨ ¬ (c 40) := by
    have hh := e25.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e26 := h 1 41 (by decide) (by decide) (by decide) (by decide)
  have h53 : (c 1) ∨ (c 41) ∨ (c 42) := by
    have hh := e26.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h54 : ¬ (c 1) ∨ ¬ (c 41) ∨ ¬ (c 42) := by
    have hh := e26.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e27 := h 1 45 (by decide) (by decide) (by decide) (by decide)
  have h55 : (c 1) ∨ (c 45) ∨ (c 46) := by
    have hh := e27.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h56 : ¬ (c 1) ∨ ¬ (c 45) ∨ ¬ (c 46) := by
    have hh := e27.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e28 := h 1 46 (by decide) (by decide) (by decide) (by decide)
  have h57 : (c 1) ∨ (c 46) ∨ (c 47) := by
    have hh := e28.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h58 : ¬ (c 1) ∨ ¬ (c 46) ∨ ¬ (c 47) := by
    have hh := e28.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e29 := h 1 47 (by decide) (by decide) (by decide) (by decide)
  have h59 : (c 1) ∨ (c 47) ∨ (c 48) := by
    have hh := e29.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h60 : ¬ (c 1) ∨ ¬ (c 47) ∨ ¬ (c 48) := by
    have hh := e29.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e30 := h 1 49 (by decide) (by decide) (by decide) (by decide)
  have h61 : (c 1) ∨ (c 49) ∨ (c 50) := by
    have hh := e30.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h62 : ¬ (c 1) ∨ ¬ (c 49) ∨ ¬ (c 50) := by
    have hh := e30.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e31 := h 1 51 (by decide) (by decide) (by decide) (by decide)
  have h63 : (c 1) ∨ (c 51) ∨ (c 52) := by
    have hh := e31.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h64 : ¬ (c 1) ∨ ¬ (c 51) ∨ ¬ (c 52) := by
    have hh := e31.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e32 := h 1 66 (by decide) (by decide) (by decide) (by decide)
  have h65 : (c 1) ∨ (c 66) ∨ (c 67) := by
    have hh := e32.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h66 : ¬ (c 1) ∨ ¬ (c 66) ∨ ¬ (c 67) := by
    have hh := e32.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e33 := h 1 68 (by decide) (by decide) (by decide) (by decide)
  have h67 : (c 1) ∨ (c 68) ∨ (c 69) := by
    have hh := e33.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h68 : ¬ (c 1) ∨ ¬ (c 68) ∨ ¬ (c 69) := by
    have hh := e33.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e34 := h 1 69 (by decide) (by decide) (by decide) (by decide)
  have h69 : (c 1) ∨ (c 69) ∨ (c 70) := by
    have hh := e34.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h70 : ¬ (c 1) ∨ ¬ (c 69) ∨ ¬ (c 70) := by
    have hh := e34.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e35 := h 1 76 (by decide) (by decide) (by decide) (by decide)
  have h71 : (c 1) ∨ (c 76) ∨ (c 77) := by
    have hh := e35.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h72 : ¬ (c 1) ∨ ¬ (c 76) ∨ ¬ (c 77) := by
    have hh := e35.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e36 := h 1 80 (by decide) (by decide) (by decide) (by decide)
  have h73 : (c 1) ∨ (c 80) ∨ (c 81) := by
    have hh := e36.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h74 : ¬ (c 1) ∨ ¬ (c 80) ∨ ¬ (c 81) := by
    have hh := e36.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e37 := h 1 84 (by decide) (by decide) (by decide) (by decide)
  have h75 : (c 1) ∨ (c 84) ∨ (c 85) := by
    have hh := e37.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h76 : ¬ (c 1) ∨ ¬ (c 84) ∨ ¬ (c 85) := by
    have hh := e37.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e38 := h 1 90 (by decide) (by decide) (by decide) (by decide)
  have h77 : (c 1) ∨ (c 90) ∨ (c 91) := by
    have hh := e38.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h78 : ¬ (c 1) ∨ ¬ (c 90) ∨ ¬ (c 91) := by
    have hh := e38.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e39 := h 1 91 (by decide) (by decide) (by decide) (by decide)
  have h79 : (c 1) ∨ (c 91) ∨ (c 92) := by
    have hh := e39.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h80 : ¬ (c 1) ∨ ¬ (c 91) ∨ ¬ (c 92) := by
    have hh := e39.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e40 := h 1 119 (by decide) (by decide) (by decide) (by decide)
  have h81 : (c 1) ∨ (c 119) ∨ (c 120) := by
    have hh := e40.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h82 : ¬ (c 1) ∨ ¬ (c 119) ∨ ¬ (c 120) := by
    have hh := e40.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e41 := h 1 140 (by decide) (by decide) (by decide) (by decide)
  have h83 : (c 1) ∨ (c 140) ∨ (c 141) := by
    have hh := e41.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h84 : ¬ (c 1) ∨ ¬ (c 140) ∨ ¬ (c 141) := by
    have hh := e41.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e42 := h 1 200 (by decide) (by decide) (by decide) (by decide)
  have h85 : (c 1) ∨ (c 200) ∨ (c 201) := by
    have hh := e42.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h86 : ¬ (c 1) ∨ ¬ (c 200) ∨ ¬ (c 201) := by
    have hh := e42.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e43 := h 1 230 (by decide) (by decide) (by decide) (by decide)
  have h87 : (c 1) ∨ (c 230) ∨ (c 231) := by
    have hh := e43.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h88 : ¬ (c 1) ∨ ¬ (c 230) ∨ ¬ (c 231) := by
    have hh := e43.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e44 := h 1 246 (by decide) (by decide) (by decide) (by decide)
  have h89 : (c 1) ∨ (c 246) ∨ (c 247) := by
    have hh := e44.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h90 : ¬ (c 1) ∨ ¬ (c 246) ∨ ¬ (c 247) := by
    have hh := e44.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e45 := h 2 4 (by decide) (by decide) (by decide) (by decide)
  have h91 : (c 2) ∨ (c 4) ∨ (c 6) ∨ (c 8) := by
    have hh := e45.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h92 : ¬ (c 2) ∨ ¬ (c 4) ∨ ¬ (c 6) ∨ ¬ (c 8) := by
    have hh := e45.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e46 := h 2 5 (by decide) (by decide) (by decide) (by decide)
  have h93 : (c 2) ∨ (c 5) ∨ (c 7) ∨ (c 10) := by
    have hh := e46.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h94 : ¬ (c 2) ∨ ¬ (c 5) ∨ ¬ (c 7) ∨ ¬ (c 10) := by
    have hh := e46.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e47 := h 2 6 (by decide) (by decide) (by decide) (by decide)
  have h95 : (c 2) ∨ (c 6) ∨ (c 8) ∨ (c 12) := by
    have hh := e47.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h96 : ¬ (c 2) ∨ ¬ (c 6) ∨ ¬ (c 8) ∨ ¬ (c 12) := by
    have hh := e47.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e48 := h 2 7 (by decide) (by decide) (by decide) (by decide)
  have h97 : (c 2) ∨ (c 7) ∨ (c 9) ∨ (c 14) := by
    have hh := e48.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h98 : ¬ (c 2) ∨ ¬ (c 7) ∨ ¬ (c 9) ∨ ¬ (c 14) := by
    have hh := e48.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e49 := h 2 8 (by decide) (by decide) (by decide) (by decide)
  have h99 : (c 2) ∨ (c 8) ∨ (c 10) ∨ (c 16) := by
    have hh := e49.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h100 : ¬ (c 2) ∨ ¬ (c 8) ∨ ¬ (c 10) ∨ ¬ (c 16) := by
    have hh := e49.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e50 := h 2 9 (by decide) (by decide) (by decide) (by decide)
  have h101 : (c 2) ∨ (c 9) ∨ (c 11) ∨ (c 18) := by
    have hh := e50.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h102 : ¬ (c 2) ∨ ¬ (c 9) ∨ ¬ (c 11) ∨ ¬ (c 18) := by
    have hh := e50.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e51 := h 2 10 (by decide) (by decide) (by decide) (by decide)
  have h103 : (c 2) ∨ (c 10) ∨ (c 12) ∨ (c 20) := by
    have hh := e51.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h104 : ¬ (c 2) ∨ ¬ (c 10) ∨ ¬ (c 12) ∨ ¬ (c 20) := by
    have hh := e51.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e52 := h 2 11 (by decide) (by decide) (by decide) (by decide)
  have h105 : (c 2) ∨ (c 11) ∨ (c 13) ∨ (c 22) := by
    have hh := e52.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h106 : ¬ (c 2) ∨ ¬ (c 11) ∨ ¬ (c 13) ∨ ¬ (c 22) := by
    have hh := e52.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e53 := h 2 12 (by decide) (by decide) (by decide) (by decide)
  have h107 : (c 2) ∨ (c 12) ∨ (c 14) ∨ (c 24) := by
    have hh := e53.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h108 : ¬ (c 2) ∨ ¬ (c 12) ∨ ¬ (c 14) ∨ ¬ (c 24) := by
    have hh := e53.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e54 := h 2 13 (by decide) (by decide) (by decide) (by decide)
  have h109 : (c 2) ∨ (c 13) ∨ (c 15) ∨ (c 26) := by
    have hh := e54.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h110 : ¬ (c 2) ∨ ¬ (c 13) ∨ ¬ (c 15) ∨ ¬ (c 26) := by
    have hh := e54.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e55 := h 2 15 (by decide) (by decide) (by decide) (by decide)
  have h111 : (c 2) ∨ (c 15) ∨ (c 17) ∨ (c 30) := by
    have hh := e55.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h112 : ¬ (c 2) ∨ ¬ (c 15) ∨ ¬ (c 17) ∨ ¬ (c 30) := by
    have hh := e55.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e56 := h 2 17 (by decide) (by decide) (by decide) (by decide)
  have h113 : (c 2) ∨ (c 17) ∨ (c 19) ∨ (c 34) := by
    have hh := e56.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h114 : ¬ (c 2) ∨ ¬ (c 17) ∨ ¬ (c 19) ∨ ¬ (c 34) := by
    have hh := e56.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e57 := h 2 23 (by decide) (by decide) (by decide) (by decide)
  have h115 : (c 2) ∨ (c 23) ∨ (c 25) ∨ (c 46) := by
    have hh := e57.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h116 : ¬ (c 2) ∨ ¬ (c 23) ∨ ¬ (c 25) ∨ ¬ (c 46) := by
    have hh := e57.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e58 := h 2 24 (by decide) (by decide) (by decide) (by decide)
  have h117 : (c 2) ∨ (c 24) ∨ (c 26) ∨ (c 48) := by
    have hh := e58.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h118 : ¬ (c 2) ∨ ¬ (c 24) ∨ ¬ (c 26) ∨ ¬ (c 48) := by
    have hh := e58.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e59 := h 2 25 (by decide) (by decide) (by decide) (by decide)
  have h119 : (c 2) ∨ (c 25) ∨ (c 27) ∨ (c 50) := by
    have hh := e59.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h120 : ¬ (c 2) ∨ ¬ (c 25) ∨ ¬ (c 27) ∨ ¬ (c 50) := by
    have hh := e59.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e60 := h 2 35 (by decide) (by decide) (by decide) (by decide)
  have h121 : (c 2) ∨ (c 35) ∨ (c 37) ∨ (c 70) := by
    have hh := e60.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h122 : ¬ (c 2) ∨ ¬ (c 35) ∨ ¬ (c 37) ∨ ¬ (c 70) := by
    have hh := e60.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e61 := h 2 48 (by decide) (by decide) (by decide) (by decide)
  have h123 : (c 2) ∨ (c 48) ∨ (c 50) ∨ (c 96) := by
    have hh := e61.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h124 : ¬ (c 2) ∨ ¬ (c 48) ∨ ¬ (c 50) ∨ ¬ (c 96) := by
    have hh := e61.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e62 := h 3 4 (by decide) (by decide) (by decide) (by decide)
  have h125 : (c 3) ∨ (c 4) ∨ (c 7) ∨ (c 12) := by
    have hh := e62.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h126 : ¬ (c 3) ∨ ¬ (c 4) ∨ ¬ (c 7) ∨ ¬ (c 12) := by
    have hh := e62.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e63 := h 3 5 (by decide) (by decide) (by decide) (by decide)
  have h127 : (c 3) ∨ (c 5) ∨ (c 8) ∨ (c 15) := by
    have hh := e63.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h128 : ¬ (c 3) ∨ ¬ (c 5) ∨ ¬ (c 8) ∨ ¬ (c 15) := by
    have hh := e63.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e64 := h 3 6 (by decide) (by decide) (by decide) (by decide)
  have h129 : (c 3) ∨ (c 6) ∨ (c 9) ∨ (c 18) := by
    have hh := e64.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h130 : ¬ (c 3) ∨ ¬ (c 6) ∨ ¬ (c 9) ∨ ¬ (c 18) := by
    have hh := e64.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e65 := h 3 7 (by decide) (by decide) (by decide) (by decide)
  have h131 : (c 3) ∨ (c 7) ∨ (c 10) ∨ (c 21) := by
    have hh := e65.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h132 : ¬ (c 3) ∨ ¬ (c 7) ∨ ¬ (c 10) ∨ ¬ (c 21) := by
    have hh := e65.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e66 := h 3 8 (by decide) (by decide) (by decide) (by decide)
  have h133 : (c 3) ∨ (c 8) ∨ (c 11) ∨ (c 24) := by
    have hh := e66.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h134 : ¬ (c 3) ∨ ¬ (c 8) ∨ ¬ (c 11) ∨ ¬ (c 24) := by
    have hh := e66.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e67 := h 3 9 (by decide) (by decide) (by decide) (by decide)
  have h135 : (c 3) ∨ (c 9) ∨ (c 12) ∨ (c 27) := by
    have hh := e67.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h136 : ¬ (c 3) ∨ ¬ (c 9) ∨ ¬ (c 12) ∨ ¬ (c 27) := by
    have hh := e67.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e68 := h 3 10 (by decide) (by decide) (by decide) (by decide)
  have h137 : (c 3) ∨ (c 10) ∨ (c 13) ∨ (c 30) := by
    have hh := e68.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h138 : ¬ (c 3) ∨ ¬ (c 10) ∨ ¬ (c 13) ∨ ¬ (c 30) := by
    have hh := e68.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e69 := h 3 11 (by decide) (by decide) (by decide) (by decide)
  have h139 : (c 3) ∨ (c 11) ∨ (c 14) ∨ (c 33) := by
    have hh := e69.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h140 : ¬ (c 3) ∨ ¬ (c 11) ∨ ¬ (c 14) ∨ ¬ (c 33) := by
    have hh := e69.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e70 := h 3 12 (by decide) (by decide) (by decide) (by decide)
  have h141 : (c 3) ∨ (c 12) ∨ (c 15) ∨ (c 36) := by
    have hh := e70.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h142 : ¬ (c 3) ∨ ¬ (c 12) ∨ ¬ (c 15) ∨ ¬ (c 36) := by
    have hh := e70.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e71 := h 3 13 (by decide) (by decide) (by decide) (by decide)
  have h143 : (c 3) ∨ (c 13) ∨ (c 16) ∨ (c 39) := by
    have hh := e71.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h144 : ¬ (c 3) ∨ ¬ (c 13) ∨ ¬ (c 16) ∨ ¬ (c 39) := by
    have hh := e71.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e72 := h 3 16 (by decide) (by decide) (by decide) (by decide)
  have h145 : (c 3) ∨ (c 16) ∨ (c 19) ∨ (c 48) := by
    have hh := e72.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h146 : ¬ (c 3) ∨ ¬ (c 16) ∨ ¬ (c 19) ∨ ¬ (c 48) := by
    have hh := e72.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e73 := h 3 17 (by decide) (by decide) (by decide) (by decide)
  have h147 : (c 3) ∨ (c 17) ∨ (c 20) ∨ (c 51) := by
    have hh := e73.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h148 : ¬ (c 3) ∨ ¬ (c 17) ∨ ¬ (c 20) ∨ ¬ (c 51) := by
    have hh := e73.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e74 := h 3 20 (by decide) (by decide) (by decide) (by decide)
  have h149 : (c 3) ∨ (c 20) ∨ (c 23) ∨ (c 60) := by
    have hh := e74.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h150 : ¬ (c 3) ∨ ¬ (c 20) ∨ ¬ (c 23) ∨ ¬ (c 60) := by
    have hh := e74.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e75 := h 3 22 (by decide) (by decide) (by decide) (by decide)
  have h151 : (c 3) ∨ (c 22) ∨ (c 25) ∨ (c 66) := by
    have hh := e75.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h152 : ¬ (c 3) ∨ ¬ (c 22) ∨ ¬ (c 25) ∨ ¬ (c 66) := by
    have hh := e75.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e76 := h 3 23 (by decide) (by decide) (by decide) (by decide)
  have h153 : (c 3) ∨ (c 23) ∨ (c 26) ∨ (c 69) := by
    have hh := e76.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h154 : ¬ (c 3) ∨ ¬ (c 23) ∨ ¬ (c 26) ∨ ¬ (c 69) := by
    have hh := e76.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e77 := h 3 27 (by decide) (by decide) (by decide) (by decide)
  have h155 : (c 3) ∨ (c 27) ∨ (c 30) ∨ (c 81) := by
    have hh := e77.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h156 : ¬ (c 3) ∨ ¬ (c 27) ∨ ¬ (c 30) ∨ ¬ (c 81) := by
    have hh := e77.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e78 := h 3 28 (by decide) (by decide) (by decide) (by decide)
  have h157 : (c 3) ∨ (c 28) ∨ (c 31) ∨ (c 84) := by
    have hh := e78.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h158 : ¬ (c 3) ∨ ¬ (c 28) ∨ ¬ (c 31) ∨ ¬ (c 84) := by
    have hh := e78.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e79 := h 3 30 (by decide) (by decide) (by decide) (by decide)
  have h159 : (c 3) ∨ (c 30) ∨ (c 33) ∨ (c 90) := by
    have hh := e79.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h160 : ¬ (c 3) ∨ ¬ (c 30) ∨ ¬ (c 33) ∨ ¬ (c 90) := by
    have hh := e79.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e80 := h 3 36 (by decide) (by decide) (by decide) (by decide)
  have h161 : (c 3) ∨ (c 36) ∨ (c 39) ∨ (c 108) := by
    have hh := e80.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h162 : ¬ (c 3) ∨ ¬ (c 36) ∨ ¬ (c 39) ∨ ¬ (c 108) := by
    have hh := e80.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e81 := h 3 47 (by decide) (by decide) (by decide) (by decide)
  have h163 : (c 3) ∨ (c 47) ∨ (c 50) ∨ (c 141) := by
    have hh := e81.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h164 : ¬ (c 3) ∨ ¬ (c 47) ∨ ¬ (c 50) ∨ ¬ (c 141) := by
    have hh := e81.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e82 := h 3 60 (by decide) (by decide) (by decide) (by decide)
  have h165 : (c 3) ∨ (c 60) ∨ (c 63) ∨ (c 180) := by
    have hh := e82.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h166 : ¬ (c 3) ∨ ¬ (c 60) ∨ ¬ (c 63) ∨ ¬ (c 180) := by
    have hh := e82.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e83 := h 3 67 (by decide) (by decide) (by decide) (by decide)
  have h167 : (c 3) ∨ (c 67) ∨ (c 70) ∨ (c 201) := by
    have hh := e83.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h168 : ¬ (c 3) ∨ ¬ (c 67) ∨ ¬ (c 70) ∨ ¬ (c 201) := by
    have hh := e83.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e84 := h 4 6 (by decide) (by decide) (by decide) (by decide)
  have h169 : (c 4) ∨ (c 6) ∨ (c 10) ∨ (c 24) := by
    have hh := e84.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h170 : ¬ (c 4) ∨ ¬ (c 6) ∨ ¬ (c 10) ∨ ¬ (c 24) := by
    have hh := e84.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e85 := h 4 7 (by decide) (by decide) (by decide) (by decide)
  have h171 : (c 4) ∨ (c 7) ∨ (c 11) ∨ (c 28) := by
    have hh := e85.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h172 : ¬ (c 4) ∨ ¬ (c 7) ∨ ¬ (c 11) ∨ ¬ (c 28) := by
    have hh := e85.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e86 := h 4 8 (by decide) (by decide) (by decide) (by decide)
  have h173 : (c 4) ∨ (c 8) ∨ (c 12) ∨ (c 32) := by
    have hh := e86.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h174 : ¬ (c 4) ∨ ¬ (c 8) ∨ ¬ (c 12) ∨ ¬ (c 32) := by
    have hh := e86.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e87 := h 4 9 (by decide) (by decide) (by decide) (by decide)
  have h175 : (c 4) ∨ (c 9) ∨ (c 13) ∨ (c 36) := by
    have hh := e87.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h176 : ¬ (c 4) ∨ ¬ (c 9) ∨ ¬ (c 13) ∨ ¬ (c 36) := by
    have hh := e87.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e88 := h 4 10 (by decide) (by decide) (by decide) (by decide)
  have h177 : (c 4) ∨ (c 10) ∨ (c 14) ∨ (c 40) := by
    have hh := e88.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h178 : ¬ (c 4) ∨ ¬ (c 10) ∨ ¬ (c 14) ∨ ¬ (c 40) := by
    have hh := e88.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e89 := h 4 13 (by decide) (by decide) (by decide) (by decide)
  have h179 : (c 4) ∨ (c 13) ∨ (c 17) ∨ (c 52) := by
    have hh := e89.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h180 : ¬ (c 4) ∨ ¬ (c 13) ∨ ¬ (c 17) ∨ ¬ (c 52) := by
    have hh := e89.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e90 := h 4 15 (by decide) (by decide) (by decide) (by decide)
  have h181 : (c 4) ∨ (c 15) ∨ (c 19) ∨ (c 60) := by
    have hh := e90.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h182 : ¬ (c 4) ∨ ¬ (c 15) ∨ ¬ (c 19) ∨ ¬ (c 60) := by
    have hh := e90.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e91 := h 4 17 (by decide) (by decide) (by decide) (by decide)
  have h183 : (c 4) ∨ (c 17) ∨ (c 21) ∨ (c 68) := by
    have hh := e91.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h184 : ¬ (c 4) ∨ ¬ (c 17) ∨ ¬ (c 21) ∨ ¬ (c 68) := by
    have hh := e91.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e92 := h 4 19 (by decide) (by decide) (by decide) (by decide)
  have h185 : (c 4) ∨ (c 19) ∨ (c 23) ∨ (c 76) := by
    have hh := e92.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h186 : ¬ (c 4) ∨ ¬ (c 19) ∨ ¬ (c 23) ∨ ¬ (c 76) := by
    have hh := e92.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e93 := h 4 21 (by decide) (by decide) (by decide) (by decide)
  have h187 : (c 4) ∨ (c 21) ∨ (c 25) ∨ (c 84) := by
    have hh := e93.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h188 : ¬ (c 4) ∨ ¬ (c 21) ∨ ¬ (c 25) ∨ ¬ (c 84) := by
    have hh := e93.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e94 := h 4 23 (by decide) (by decide) (by decide) (by decide)
  have h189 : (c 4) ∨ (c 23) ∨ (c 27) ∨ (c 92) := by
    have hh := e94.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h190 : ¬ (c 4) ∨ ¬ (c 23) ∨ ¬ (c 27) ∨ ¬ (c 92) := by
    have hh := e94.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e95 := h 4 27 (by decide) (by decide) (by decide) (by decide)
  have h191 : (c 4) ∨ (c 27) ∨ (c 31) ∨ (c 108) := by
    have hh := e95.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h192 : ¬ (c 4) ∨ ¬ (c 27) ∨ ¬ (c 31) ∨ ¬ (c 108) := by
    have hh := e95.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e96 := h 4 35 (by decide) (by decide) (by decide) (by decide)
  have h193 : (c 4) ∨ (c 35) ∨ (c 39) ∨ (c 140) := by
    have hh := e96.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h194 : ¬ (c 4) ∨ ¬ (c 35) ∨ ¬ (c 39) ∨ ¬ (c 140) := by
    have hh := e96.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e97 := h 4 45 (by decide) (by decide) (by decide) (by decide)
  have h195 : (c 4) ∨ (c 45) ∨ (c 49) ∨ (c 180) := by
    have hh := e97.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h196 : ¬ (c 4) ∨ ¬ (c 45) ∨ ¬ (c 49) ∨ ¬ (c 180) := by
    have hh := e97.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e98 := h 4 63 (by decide) (by decide) (by decide) (by decide)
  have h197 : (c 4) ∨ (c 63) ∨ (c 67) ∨ (c 252) := by
    have hh := e98.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h198 : ¬ (c 4) ∨ ¬ (c 63) ∨ ¬ (c 67) ∨ ¬ (c 252) := by
    have hh := e98.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e99 := h 5 6 (by decide) (by decide) (by decide) (by decide)
  have h199 : (c 5) ∨ (c 6) ∨ (c 11) ∨ (c 30) := by
    have hh := e99.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h200 : ¬ (c 5) ∨ ¬ (c 6) ∨ ¬ (c 11) ∨ ¬ (c 30) := by
    have hh := e99.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e100 := h 5 7 (by decide) (by decide) (by decide) (by decide)
  have h201 : (c 5) ∨ (c 7) ∨ (c 12) ∨ (c 35) := by
    have hh := e100.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h202 : ¬ (c 5) ∨ ¬ (c 7) ∨ ¬ (c 12) ∨ ¬ (c 35) := by
    have hh := e100.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e101 := h 5 8 (by decide) (by decide) (by decide) (by decide)
  have h203 : (c 5) ∨ (c 8) ∨ (c 13) ∨ (c 40) := by
    have hh := e101.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h204 : ¬ (c 5) ∨ ¬ (c 8) ∨ ¬ (c 13) ∨ ¬ (c 40) := by
    have hh := e101.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e102 := h 5 14 (by decide) (by decide) (by decide) (by decide)
  have h205 : (c 5) ∨ (c 14) ∨ (c 19) ∨ (c 70) := by
    have hh := e102.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h206 : ¬ (c 5) ∨ ¬ (c 14) ∨ ¬ (c 19) ∨ ¬ (c 70) := by
    have hh := e102.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e103 := h 5 17 (by decide) (by decide) (by decide) (by decide)
  have h207 : (c 5) ∨ (c 17) ∨ (c 22) ∨ (c 85) := by
    have hh := e103.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h208 : ¬ (c 5) ∨ ¬ (c 17) ∨ ¬ (c 22) ∨ ¬ (c 85) := by
    have hh := e103.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e104 := h 5 24 (by decide) (by decide) (by decide) (by decide)
  have h209 : (c 5) ∨ (c 24) ∨ (c 29) ∨ (c 120) := by
    have hh := e104.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h210 : ¬ (c 5) ∨ ¬ (c 24) ∨ ¬ (c 29) ∨ ¬ (c 120) := by
    have hh := e104.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e105 := h 6 7 (by decide) (by decide) (by decide) (by decide)
  have h211 : (c 6) ∨ (c 7) ∨ (c 13) ∨ (c 42) := by
    have hh := e105.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h212 : ¬ (c 6) ∨ ¬ (c 7) ∨ ¬ (c 13) ∨ ¬ (c 42) := by
    have hh := e105.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e106 := h 6 8 (by decide) (by decide) (by decide) (by decide)
  have h213 : (c 6) ∨ (c 8) ∨ (c 14) ∨ (c 48) := by
    have hh := e106.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h214 : ¬ (c 6) ∨ ¬ (c 8) ∨ ¬ (c 14) ∨ ¬ (c 48) := by
    have hh := e106.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e107 := h 6 11 (by decide) (by decide) (by decide) (by decide)
  have h215 : (c 6) ∨ (c 11) ∨ (c 17) ∨ (c 66) := by
    have hh := e107.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h216 : ¬ (c 6) ∨ ¬ (c 11) ∨ ¬ (c 17) ∨ ¬ (c 66) := by
    have hh := e107.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e108 := h 6 14 (by decide) (by decide) (by decide) (by decide)
  have h217 : (c 6) ∨ (c 14) ∨ (c 20) ∨ (c 84) := by
    have hh := e108.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h218 : ¬ (c 6) ∨ ¬ (c 14) ∨ ¬ (c 20) ∨ ¬ (c 84) := by
    have hh := e108.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e109 := h 6 15 (by decide) (by decide) (by decide) (by decide)
  have h219 : (c 6) ∨ (c 15) ∨ (c 21) ∨ (c 90) := by
    have hh := e109.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h220 : ¬ (c 6) ∨ ¬ (c 15) ∨ ¬ (c 21) ∨ ¬ (c 90) := by
    have hh := e109.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e110 := h 6 16 (by decide) (by decide) (by decide) (by decide)
  have h221 : (c 6) ∨ (c 16) ∨ (c 22) ∨ (c 96) := by
    have hh := e110.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h222 : ¬ (c 6) ∨ ¬ (c 16) ∨ ¬ (c 22) ∨ ¬ (c 96) := by
    have hh := e110.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e111 := h 6 41 (by decide) (by decide) (by decide) (by decide)
  have h223 : (c 6) ∨ (c 41) ∨ (c 47) ∨ (c 246) := by
    have hh := e111.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h224 : ¬ (c 6) ∨ ¬ (c 41) ∨ ¬ (c 47) ∨ ¬ (c 246) := by
    have hh := e111.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e112 := h 7 11 (by decide) (by decide) (by decide) (by decide)
  have h225 : (c 7) ∨ (c 11) ∨ (c 18) ∨ (c 77) := by
    have hh := e112.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h226 : ¬ (c 7) ∨ ¬ (c 11) ∨ ¬ (c 18) ∨ ¬ (c 77) := by
    have hh := e112.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e113 := h 7 12 (by decide) (by decide) (by decide) (by decide)
  have h227 : (c 7) ∨ (c 12) ∨ (c 19) ∨ (c 84) := by
    have hh := e113.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h228 : ¬ (c 7) ∨ ¬ (c 12) ∨ ¬ (c 19) ∨ ¬ (c 84) := by
    have hh := e113.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e114 := h 7 13 (by decide) (by decide) (by decide) (by decide)
  have h229 : (c 7) ∨ (c 13) ∨ (c 20) ∨ (c 91) := by
    have hh := e114.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h230 : ¬ (c 7) ∨ ¬ (c 13) ∨ ¬ (c 20) ∨ ¬ (c 91) := by
    have hh := e114.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e115 := h 7 17 (by decide) (by decide) (by decide) (by decide)
  have h231 : (c 7) ∨ (c 17) ∨ (c 24) ∨ (c 119) := by
    have hh := e115.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h232 : ¬ (c 7) ∨ ¬ (c 17) ∨ ¬ (c 24) ∨ ¬ (c 119) := by
    have hh := e115.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e116 := h 7 33 (by decide) (by decide) (by decide) (by decide)
  have h233 : (c 7) ∨ (c 33) ∨ (c 40) ∨ (c 231) := by
    have hh := e116.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h234 : ¬ (c 7) ∨ ¬ (c 33) ∨ ¬ (c 40) ∨ ¬ (c 231) := by
    have hh := e116.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e117 := h 8 10 (by decide) (by decide) (by decide) (by decide)
  have h235 : (c 8) ∨ (c 10) ∨ (c 18) ∨ (c 80) := by
    have hh := e117.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h236 : ¬ (c 8) ∨ ¬ (c 10) ∨ ¬ (c 18) ∨ ¬ (c 80) := by
    have hh := e117.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e118 := h 8 25 (by decide) (by decide) (by decide) (by decide)
  have h237 : (c 8) ∨ (c 25) ∨ (c 33) ∨ (c 200) := by
    have hh := e118.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h238 : ¬ (c 8) ∨ ¬ (c 25) ∨ ¬ (c 33) ∨ ¬ (c 200) := by
    have hh := e118.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e119 := h 9 10 (by decide) (by decide) (by decide) (by decide)
  have h239 : (c 9) ∨ (c 10) ∨ (c 19) ∨ (c 90) := by
    have hh := e119.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h240 : ¬ (c 9) ∨ ¬ (c 10) ∨ ¬ (c 19) ∨ ¬ (c 90) := by
    have hh := e119.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e120 := h 9 28 (by decide) (by decide) (by decide) (by decide)
  have h241 : (c 9) ∨ (c 28) ∨ (c 37) ∨ (c 252) := by
    have hh := e120.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h242 : ¬ (c 9) ∨ ¬ (c 28) ∨ ¬ (c 37) ∨ ¬ (c 252) := by
    have hh := e120.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e121 := h 10 14 (by decide) (by decide) (by decide) (by decide)
  have h243 : (c 10) ∨ (c 14) ∨ (c 24) ∨ (c 140) := by
    have hh := e121.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h244 : ¬ (c 10) ∨ ¬ (c 14) ∨ ¬ (c 24) ∨ ¬ (c 140) := by
    have hh := e121.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e122 := h 10 18 (by decide) (by decide) (by decide) (by decide)
  have h245 : (c 10) ∨ (c 18) ∨ (c 28) ∨ (c 180) := by
    have hh := e122.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h246 : ¬ (c 10) ∨ ¬ (c 18) ∨ ¬ (c 28) ∨ ¬ (c 180) := by
    have hh := e122.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e123 := h 10 23 (by decide) (by decide) (by decide) (by decide)
  have h247 : (c 10) ∨ (c 23) ∨ (c 33) ∨ (c 230) := by
    have hh := e123.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h248 : ¬ (c 10) ∨ ¬ (c 23) ∨ ¬ (c 33) ∨ ¬ (c 230) := by
    have hh := e123.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e124 := h 13 19 (by decide) (by decide) (by decide) (by decide)
  have h249 : (c 13) ∨ (c 19) ∨ (c 32) ∨ (c 247) := by
    have hh := e124.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h250 : ¬ (c 13) ∨ ¬ (c 19) ∨ ¬ (c 32) ∨ ¬ (c 247) := by
    have hh := e124.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have e125 := h 14 18 (by decide) (by decide) (by decide) (by decide)
  have h251 : (c 14) ∨ (c 18) ∨ (c 32) ∨ (c 252) := by
    have hh := e125.1
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h252 : ¬ (c 14) ∨ ¬ (c 18) ∨ ¬ (c 32) ∨ ¬ (c 252) := by
    have hh := e125.2
    simp only [Nat.reduceAdd, Nat.reduceMul] at hh
    clear * - hh
    tauto
  have h258 := res258 c h253 h169 h133 h14
  have h262 := res262 c h253 h133 h14 h243
  have h269 := res269 c h253 h127 h203 h20 h52 h143
  have h275 := res275 c h253 h2 h4 h93 h12 h14 h97 h101 h18 h24 h111 h138 h178 h203
  have h278 := res278 c h253 h14 h101 h171 h246
  have h280 := res280 c h253 h229 h109 h28 h38 h187
  have h283 := res283 c h253 h4 h127 h18 h205 h262 h26 h182 h34 h149
  have h291 := res291 c h253 h8 h10 h4 h93 h97 h14 h18 h101 h24 h231 h34 h36 h170 h115 h58 h223 h54 h211 h16 h201 h141 h48
  have h304 := res304 c h253 h2 h4 h275 h93 h10 h14 h97 h101 h18 h24 h111 h231 h138 h34 h36 h170 h211 h115 h54 h58 h223
  have h314 := res314 c h253 h26 h182 h149
  have h327 := res327 c h253 h6 h8 h2 h91 h95 h126
  have h338 := res338 c h253 h127 h269 h18 h20 h16 h262 h125 h34 h283 h314 h70 h145 h153 h118 h97 h99 h12
  have h341 := res341 c h253 h18 h20 h34 h4 h314 h145 h118 h153 h70 h205
  have h343 := res343 c h253 h137 h199 h14
  have h344 := res344 c h253 h104 h16 h217 h229 h147 h76 h78 h64 h219 h179 h30 h4 h207
  have h345 := res345 c h253 h16 h4 h343 h42 h209 h341 h108 h344 h131 h28 h30 h217 h207 h76
  have h353 := res353 c h253 h175 h2 h327 h48 h50 h97 h121 h18 h109 h38 h278 h93 h206 h239 h181 h78 h229 h280 h150 h218 h115 h211 h58 h54 h223
  have h355 := res355 c h253 h2 h327 h14 h97 h101 h18 h24 h111 h138
  have h365 := res365 c h253 h141 h201 h48
  have h371 := res371 c h253 h4 h127 h269 h18 h20 h341 h213 h133 h106 h221 h60 h124 h163
  have h372 := res372 c h253 h76 h4 h207 h188 h151 h216
  have h374 := res374 c h253 h40 h192 h157
  have h375 := res375 c h253 h84 h4 h371 h127 h269 h341 h16 h133 h201 h14 h106 h48 h131 h194 h161 h372 h374 h135 h102 h235 h74 h155 h42 h209 h82 h231 h112
  have h379 := res379 c h253 h4 h269 h16 h95 h371
  have h380 := res380 c h253 h84 h4 h379 h8 h10 h291 h93 h97 h82 h14 h18 h199 h365 h42 h16 h209 h211 h34 h36 h54 h115 h223 h58
  have h381 := res381 c h253 h84 h4 h379 h8 h10 h129 h24 h231 h82 h345 h209 h365 h42 h18 h199 h14 h137 h131 h106 h28 h207 h217 h76
  have h382 := res382 c h253 h4 h84 h379 h8 h10 h129 h24 h380 h381 h341 h365 h108 h344 h131 h28 h30 h217 h207 h76
  have h383 := res383 c h253 h8 h10 h4 h382 h92 h291 h93 h97 h82 h14 h170 h18 h101 h209 h24 h42 h111
  have h384 := res384 c h253 h84 h4 h383 h127 h379 h18 h20 h6 h375 h99 h97 h12
  have h386 := res386 c h253 h384 h4 h338 h93 h10 h14 h97 h101 h18 h24 h365 h111 h16 h42 h105 h109 h32 h38 h115 h58 h291 h82 h209 h170 h223 h211 h54
  have h387 := res387 c h253 h18 h365 h96 h108 h231 h82 h209 h345 h42 h169 h199 h14
  have h388 := res388 c h253 h365 h16 h104 h229 h217 h78 h76 h219 h207 h30
  have h389 := res389 c h253 h4 h14 h388 h199 h42 h341 h231 h209 h82
  have h391 := res391 c h253 h10 h125 h16 h96 h129 h24 h179 h64 h147 h28 h104 h131
  have h393 := res393 c h253 h147 h179 h64
  have h402 := res402 c h253 h12 h26 h2 h327 h99 h93 h91 h20 h22 h181 h111 h200 h130 h150 h225 h185 h72
  have h403 := res403 c h253 h26 h402 h2 h327 h97 h91 h18 h218 h280 h78 h80 h239 h14 h171 h105 h40 h32 h189
  have h404 := res404 c h253 h2 h327 h105 h171 h32 h40 h189
  have h405 := res405 c h253 h2 h327 h91 h403 h229 h80 h404 h14 h93 h200 h99 h22 h111 h20
  have h406 := res406 c h253 h14 h2 h327 h405 h93 h10 h134 h128 h97 h175 h169 h48 h50 h121 h206 h239 h78 h229 h280 h218
  have h408 := res408 c h253 h16 h2 h327 h101 h355 h97 h24 h103 h18 h111 h26 h239 h227 h160 h218 h169 h34 h247
  have h412 := res412 c h253 h4 h2 h327 h275 h93 h10 h14 h355 h97 h101 h105 h18 h24 h32 h109 h111 h38 h42 h115 h304 h82 h209 h170 h211 h58 h223 h54
  have h418 := res418 c h253 h4 h269 h127 h16 h18 h283 h70 h262 h34 h153 h338 h6 h213 h95 h118
  have h421 := res421 c h253 h4 h384 h418 h8 h10 h386 h92 h129 h24 h387 h389 h131 h28 h30 h217 h207 h76
  have h424 := res424 c h253 h16 h6 h269 h258 h91 h34 h108 h213 h118 h153 h68 h94 h177 h52 h143 h22 h393 h183 h28
  have h425 := res425 c h253 h91 h258 h34 h36 h139 h14 h177 h52 h213 h237 h118 h86 h153 h68 h70 h167 h66 h151 h30 h106 h143 h22 h183
  have h427 := res427 c h253 h12 h355
  have h430 := res430 c h253 h14 h427 h2 h327 h171 h101 h105 h97 h40 h246 h32 h18 h109 h38 h115 h119 h56 h62 h195
  have h432 := res432 c h253 h2 h327 h412 h97 h406 h18 h171 h105 h109 h40 h32 h38 h119 h115 h62 h56 h195 h353
  have h433 := res433 c h253 h8 h10 h2 h412 h97 h430 h18 h93 h432 h16 h204 h103 h26 h227 h239 h218 h169 h134 h101 h408 h24 h88 h111 h233 h160
  have h434 := res434 c h253 h412 h2 h327 h433 h405 h91 h16 h427 h103 h26 h402 h227 h97 h218
  have h435 := res435 c h253 h2 h327 h91 h405 h16 h427 h103 h26 h227 h218 h97 h402
  have h436 := res436 c h253 h2 h327 h434 h435 h90 h10 h97 h430 h18 h93 h103 h26 h227 h239 h218 h169 h134 h101 h24 h252 h111 h249 h160 h408 h204 h233 h88
  have h437 := res437 c h253 h435 h2 h327 h434 h10 h90 h97 h430 h93 h436 h16 h406 h175 h101 h48 h50 h252 h121 h249 h206
  have h438 := res438 c h253 h2 h327 h434 h90 h437 h4 h275 h93 h10 h14 h355 h97 h101 h105 h18 h252 h24 h30 h249 h111 h26 h42 h229 h78 h219 h170 h209 h231 h82
  have h439 := res439 c h253 h438 h8 h10 h4 h14 h421 h97 h101 h105 h90 h18 h252 h24 h30 h249 h111 h26 h42 h229 h78 h219 h170 h209 h231 h82
  have h440 := res440 c h253 h12 h438 h8 h4 h439 h92 h129 h24 h389 h18 h365 h345 h108 h82 h231
  have h441 := res441 c h253 h438 h4 h8 h10 h440 h131 h93 h28 h30 h92 h129 h24 h207 h76 h217 h18 h365 h345 h108 h82 h231
  have h442 := res442 c h253 h8 h10 h438 h4 h441 h16 h365 h18 h97 h92 h129 h24 h389 h131 h28 h30 h217 h207 h76
  have h443 := res443 c h253 h4 h438 h442 h418 h127 h84 h18 h379 h6 h375 h93 h97 h12
  have h444 := res444 c h253 h438 h443 h133 h91 h34 h36 h6 h115 h125 h171 h56 h16 h40 h105 h119 h30 h62 h131 h195 h12 h246 h101
  have h445 := res445 c h253 h438 h443 h125 h171 h16 h40 h189 h80 h229 h28 h104 h131
  have h446 := res446 c h253 h12 h14 h438 h443 h133 h34 h444 h445 h6 h424 h129 h173 h44 h252 h425
  have h447 := res447 c h253 h6 h327 h443 h424 h173 h44 h425 h98 h129 h252
  have h448 := res448 c h253 h2 h443 h446 h447 h125 h131 h16 h28 h269 h137 h393 h22 h143 h52 h177 h108 h133 h169 h200
  have h449 := res449 c h253 h443 h438 h448 h91 h6 h125 h16 h269 h446 h137 h131 h200 h30 h105
  have h450 := res450 c h253 h8 h10 h93 h97 h239 h206
  have h451 := res451 c h253 h78 h80 h449 h443 h438 h8 h10 h125 h16 h175 h50 h48 h121 h450 h14 h171 h105 h40 h32 h189
  have h452 := res452 c h253 h449 h443 h8 h10 h97 h18 h451 h438 h125 h16 h109 h280 h229 h38 h28 h218 h131 h129 h14 h171 h105 h40 h246 h32 h119 h115 h62 h56 h195
  have h453 := res453 c h253 h452 h2 h449 h8 h443 h125 h391 h16 h52 h143 h22 h393 h28 h104 h131
  have h455 := res455 c h253 h28 h2 h131 h104
  have h456 := res456 c h253 h2 h125 h16 h455 h229 h393 h80 h22 h143 h52 h391 h177 h14 h171 h133 h40 h34 h189
  have h460 := res460 c h275 h418 h375
  have h461 := res461 c h253 h2 h456 h4 h460 h10 h92 h129 h24 h389 h131 h28 h30 h217 h207 h76
  have h462 := res462 c h253 h4 h2 h461 h18 h127 h365 h10 h108 h92 h129 h24 h231 h82 h345
  have h463 := res463 c h253 h2 h461 h18 h462 h125 h16 h455 h393 h108 h22 h143 h52 h391 h127 h133 h14 h169 h137 h200
  have h464 := res464 c h253 h453 h2 h463 h6 h8 h424 h173 h44 h425 h18 h98 h141 h135 h40 h50 h241
  have h465 := res465 c h253 h2 h464 h463 h6 h8 h379 h418 h84
  have h466 := res466 c h253 h465 h6 h8 h4 h269 h16 h95
  have h467 := res467 c h253 h465 h4 h421 h90 h466 h93 h12 h14 h97 h101 h18 h24 h111 h42 h365 h16 h105 h30 h127 h174 h249 h26 h229 h78 h219 h170 h231 h209 h82
  have h468 := res468 c h253 h465 h4 h467 h327 h93 h12 h14 h97 h101 h18 h24 h231 h111 h82 h42 h209
  have h469 := res469 c h253 h465 h4 h468 h467 h412 h327 h93 h12 h14 h97 h101 h18 h24 h90 h275 h170 h355 h105 h30 h219 h78 h229 h26 h249 h113 h174 h46 h201
  have h470 := res470 c h253 h465 h469 h97 h14 h171 h101 h40 h246 h430 h125 h16 h105 h18 h32 h109 h38 h115 h119 h56 h62 h195
  have h471 := res471 c h253 h469 h125 h131 h16 h28 h393
  have h472 := res472 c h253 h453 h465 h469 h91 h10 h470 h93 h169 h471 h128 h134 h34 h36 h171 h215 h115 h40 h66 h56 h189 h80 h119 h197 h62 h195 h166 h181 h26 h103 h229 h16
  have h473 := res473 c h253 h465 h469 h91 h10 h470 h169 h472 h24 h129 h101 h134
  have h474 := res474 c h253 h465 h469 h6 h406 h16 h103 h26 h218 h227
  have h476 := res476 c h253 h465 h469 h473 h435 h10 h97 h103 h16 h229 h474 h80 h404
  have h477 := res477 c h253 h465 h469 h473 h93 h435 h476 h10 h128 h26 h97 h239 h218 h78 h280 h16 h227
  have h478 := res478 c h253 h465 h469 h93 h473 h477 h125 h131 h16 h30 h137 h105 h200
  have h479 := res479 c h253 h478 h12 h470
  exact res485 c h253 h465 h469 h479 h6 h8 h91

theorem no_avoid (c : ℕ → Prop)
    (h : ∀ a b : ℕ, 0 < a → a < b → a + b ≤ 252 → a * b ≤ 252 → Edge c a b) : False := by
  classical
  by_cases hc : c 1
  · exact no_avoid_wlog c h hc
  · apply no_avoid_wlog (fun n => ¬ c n) _ hc
    intro a b ha hb hs hp
    obtain ⟨h₁, h₂⟩ := h a b ha hb hs hp
    constructor
    · simpa using h₂
    · simpa using h₁

theorem edge_of_no_mono (a b c d : Bool)
    (h : ¬ (a = b ∧ a = c ∧ a = d)) :
    (a = true ∨ b = true ∨ c = true ∨ d = true) ∧
    (¬ a = true ∨ ¬ b = true ∨ ¬ c = true ∨ ¬ d = true) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

theorem mono_pair_bool (color : ℕ → Bool) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b ≤ 252 ∧ a * b ≤ 252 ∧
      color a = color b ∧ color a = color (a + b) ∧ color a = color (a * b) := by
  classical
  by_contra hbad
  apply no_avoid (fun i => color i = true)
  intro a b ha hb hs hp
  apply edge_of_no_mono
  intro hc
  apply hbad
  exact ⟨a, b, ha, hb, hs, hp, hc⟩

theorem mono_pair_fin2 (color : ℕ → Fin 2) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b ≤ 252 ∧ a * b ≤ 252 ∧
      color a = color b ∧ color a = color (a + b) ∧ color a = color (a * b) := by
  let g : Fin 2 → Bool := fun x => decide (x = 0)
  have hg : Function.Injective g := by
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp_all [g]
  obtain ⟨a, b, ha, hb, hs, hp, h₁, h₂, h₃⟩ := mono_pair_bool (g ∘ color)
  exact ⟨a, b, ha, hb, hs, hp, hg h₁, hg h₂, hg h₃⟩

#print axioms mono_pair_bool
#print axioms mono_pair_fin2
#print axioms no_avoid_wlog
#print axioms no_avoid
end Partial172.Graham

