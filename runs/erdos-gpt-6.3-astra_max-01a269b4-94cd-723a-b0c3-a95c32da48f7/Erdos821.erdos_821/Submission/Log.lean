import Submission.Basic
/-! A helper for multiplying inequalities for size parameters. -/
open Lean Elab Tactic Meta
namespace E821

/-- `grow [h₁,...]` proves monomial inequalities on positive quantities by applying log
also to the given hypotheses and using `linarith`. After `using` one can add linear relations
already in logarithmic form. -/
elab "loglin" "[" h:term,* "]" " using " "[" extras:term,* "]" : tactic => withMainContext do
  let mut fs : Array (TSyntax `term) := #[]

  
  for ht in h.getElems do
    let nm ← mkFreshUserName `hl
    let hi := mkIdent nm
    evalTactic (← `(tactic| first | have $hi := Real.log_le_log (by positivity) $ht
                                   | have $hi := Real.log_lt_log (by positivity) $ht))
    let uu : TSyntax [`Lean.Parser.Tactic.locationWildcard, `Lean.Parser.Tactic.locationHyp] := ⟨mkNode ``Lean.Parser.Tactic.locationHyp #[mkNullNode #[hi.raw]]⟩
    evalTactic (← `(tactic| (
      try simp (disch := positivity) only [Real.log_mul, Real.log_div, Real.log_pow,
           Real.log_inv, Real.log_rpow, Real.log_sqrt, Real.log_one, Real.log_exp] at $uu
      try push_cast at $uu)))
    fs := fs.push (← `(term| $hi))
  for e in extras.getElems do fs := fs.push e
  evalTactic (← `(tactic| (
    first | apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
          | apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
    try simp (disch := positivity) only [Real.log_mul, Real.log_div, Real.log_pow,
           Real.log_inv, Real.log_rpow, Real.log_sqrt, Real.log_one, Real.log_exp]
    try push_cast
    linarith only [Real.log_pos (by norm_num : (1:ℝ)<2), $fs,*])))
end E821
macro "grow" "[" h:term,* "]" : tactic => `(tactic| loglin [$h,*] using [])
