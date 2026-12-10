import FormalConjecturesUtil

/-! The signed residue kernel, indexed by valuation and extra congruence depth. -/
namespace Erdos126

def akey (p k a : ℕ) : ℕ × ℤ := (a.factorization p, (a:ℤ) % ((p:ℤ)^(a.factorization p+k)))

def nkey (p k a : ℕ) : ℕ × ℤ := (a.factorization p, (-(a:ℤ)) % ((p:ℤ)^(a.factorization p+k)))

noncomputable def ker (p k a b : ℕ) : ℝ :=
  (if akey p k a = akey p k b then 1 else 0) - (if akey p k a = nkey p k b then 1 else 0)

end Erdos126
