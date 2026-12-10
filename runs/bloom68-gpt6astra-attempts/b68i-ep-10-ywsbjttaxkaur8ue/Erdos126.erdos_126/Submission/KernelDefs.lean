import FormalConjecturesUtil

/-! Signed ultrametric similarities used for the prime-support estimate. -/

namespace Erdos126Kernel

/-- The diagonal is set to zero; the ultrametric inequality is required only
when its two endpoints differ. Finite positive-semidefinite truncations supply
an auxiliary diagonal when needed. -/
structure SignedUltrametric (ι : Type*) where
  sign : ι → Bool
  h : ι → ι → ℝ
  nonneg : ∀ i j, 0 ≤ h i j
  diag : ∀ i, h i i = 0
  symm : ∀ i j, h i j = h j i
  ultra : ∀ i j k, i ≠ k → min (h i j) (h j k) ≤ h i k

namespace SignedUltrametric

variable {ι : Type*}

noncomputable def op (K : SignedUltrametric ι) (i j : ι) : ℝ :=
  if K.sign i ≠ K.sign j then K.h i j else 0

noncomputable def same (K : SignedUltrametric ι) (i j : ι) : ℝ :=
  if K.sign i = K.sign j then K.h i j else 0

@[simp] theorem op_self (K : SignedUltrametric ι) (i : ι) : K.op i i = 0 := by
  simp [op]

@[simp] theorem same_self (K : SignedUltrametric ι) (i : ι) : K.same i i = 0 := by
  simp [same, K.diag]

theorem op_nonneg (K : SignedUltrametric ι) (i j : ι) : 0 ≤ K.op i j := by
  unfold op
  split_ifs <;> first | exact K.nonneg _ _ | rfl

theorem same_nonneg (K : SignedUltrametric ι) (i j : ι) : 0 ≤ K.same i j := by
  unfold same
  split_ifs <;> first | exact K.nonneg _ _ | rfl

theorem op_symm (K : SignedUltrametric ι) (i j : ι) : K.op i j = K.op j i := by
  simp only [op, ne_comm, K.symm]

theorem same_symm (K : SignedUltrametric ι) (i j : ι) : K.same i j = K.same j i := by
  simp only [same, eq_comm, K.symm]

noncomputable def comap {κ : Type*} (K : SignedUltrametric ι)
    (f : κ → ι) (hf : Function.Injective f) : SignedUltrametric κ where
  sign := K.sign ∘ f
  h i j := K.h (f i) (f j)
  nonneg _ _ := K.nonneg _ _
  diag _ := K.diag _
  symm _ _ := K.symm _ _
  ultra i j k hik := K.ultra _ _ _ (fun h => hik (hf h))

end SignedUltrametric

noncomputable def sumOp {ι κ : Type*} (P : Finset κ)
    (K : κ → SignedUltrametric ι) (i j : ι) : ℝ :=
  ∑ p ∈ P, (K p).op i j

noncomputable def sumSame {ι κ : Type*} (P : Finset κ)
    (K : κ → SignedUltrametric ι) (i j : ι) : ℝ :=
  ∑ p ∈ P, (K p).same i j

end Erdos126Kernel
