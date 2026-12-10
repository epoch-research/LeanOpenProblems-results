import Submission.FieldLimit

/-! Uniform multiplicity transfer for configurations cut out by polynomial equations and
indexed edge-separation conditions. -/

open Filter Function MvPolynomial

noncomputable section

namespace Erdos571

/-- A polynomial template for packed configurations: coefficients `C` describe a common
ambient, parameters `R` are fixed across a packing, and the free coordinates for each copy
are indexed by `V`. The values of the `E` tags in `D`-dimensional space must be distinct
amongst all copies of the configuration. -/
structure PolynomialPattern (k C R V E D : Type) [Field k] where
  eqns : Set (MvPolynomial (C ⊕ (R ⊕ V)) k)
  tag : E → D → MvPolynomial (C ⊕ (R ⊕ V)) k

namespace PolynomialPattern

variable {k C R V E D : Type} [Field k] (P : PolynomialPattern k C R V E D)

abbrev assignment {T : Type} (c : C → T) (r : R → T) (v : V → T) : C ⊕ (R ⊕ V) → T :=
  Sum.elim c (Sum.elim r v)

/-- Simultaneous solutions of all template equations with pairwise disjoint tags. -/
structure Packing {T : Type} [Field T] [Algebra k T] (I : Type) (c : C → T) where
  root : R → T
  placement : I → V → T
  equations : ∀ i, ∀ p ∈ P.eqns, aeval (assignment c root (placement i)) p = 0
  separate : Injective (fun ie : I × E ↦ fun d ↦ aeval
    (assignment c root (placement ie.1)) (P.tag ie.2 d))

variable {P}

/-- Relabel a subpacking. -/
def Packing.trim {T : Type} [Field T] [Algebra k T] {I J : Type} {c : C → T}
    (S : P.Packing I c) (f : J ↪ I) : P.Packing J c where
  root := S.root
  placement j := S.placement (f j)
  equations j := S.equations (f j)
  separate := by
    intro je ke he
    have h := @S.separate (f je.1, je.2) (f ke.1, ke.2) he
    exact Prod.ext (f.injective (congrArg Prod.fst h)) (congrArg (fun a : I × E ↦ a.2) h)

/-- Use distinct paths in the binary tree as a limit of distinct configurations. -/
def limitPacking [Finite D] (F : ℕ → Type) [∀ n, Field (F n)] [∀ n, Algebra k (F n)]
    (L : FieldLimit k F) {c : C → ∀ n, F n}
    (hs : ∀ᶠ n in hyperfilter ℕ, Nonempty (P.Packing (Prefix n) (fun i ↦ c i n))) :
    P.Packing Branch (fun i ↦ L.proj (c i)) := by
  classical
  let S (n) := P.Packing (Prefix n) (fun i ↦ c i n)
  let r : R → ∀ n, F n := fun i n ↦ if h : Nonempty (S n) then h.some.root i else 0
  let v : Branch → V → ∀ n, F n := fun s i n ↦
    if h : Nonempty (S n) then h.some.placement (truncate n s) i else 0
  let ass (s : Branch) := assignment c r (v s)
  have hL (s : Branch) : assignment (fun i ↦ L.proj (c i)) (fun i ↦ L.proj (r i))
      (fun i ↦ L.proj (v s i)) = fun i ↦ L.proj (ass s i) := by
    ext i; cases i with | inl i => rfl | inr i => cases i <;> rfl
  have hF (s : Branch) (n : ℕ) (h : Nonempty (S n)) : (fun i ↦ ass s i n) =
      assignment (fun i ↦ c i n) h.some.root (h.some.placement (truncate n s)) := by
    ext i; cases i with
    | inl i => rfl
    | inr i => cases i <;> simp [ass, assignment, r, v, h]
  refine ⟨fun i ↦ L.proj (r i), fun s i ↦ L.proj (v s i), ?_, ?_⟩
  · intro s p hp
    rw [hL, ← L.proj_aeval]
    apply L.kills
    exact hs.mono fun n h ↦ hF s n h ▸ h.some.equations (truncate n s) p hp
  · intro se te
    contrapose!
    intro hst
    simp only [hL, ← L.proj_aeval]
    apply L.proj_ne_tuple
    have hh : ∀ᶠ n in atTop, (truncate n se.1, se.2) ≠ (truncate n te.1, te.2) := by
      by_cases ha : se.1 = te.1
      · exact Eventually.of_forall fun n he ↦ hst (Prod.ext ha (congrArg (fun a : Prefix n × E ↦ a.2) he))
      · exact (eventually_truncate_ne ha).mono fun n hn he ↦ hn (congrArg (fun a : Prefix n × E ↦ a.1) he)
    filter_upwards [hh.filter_mono Nat.hyperfilter_le_atTop, hs] with n hn hpack
    rw [hF _ n hpack, hF _ n hpack]
    exact fun he ↦ hn (@hpack.some.separate (truncate n se.1, se.2) (truncate n te.1, te.2) he)

/-- If a generic model of the polynomial pattern forbids an uncountable packing, a single
finite packing size is uniformly forbidden by suitable coefficients over all sufficiently
large fields in any growing sequence. -/
theorem exists_finite_obstruction {O : Type} [Finite O] (P : O → PolynomialPattern k C R V E D)
    [Countable k] [Countable C] [Finite D]
    (noInf : ∀ (T : Type) [Field T] [Algebra k T] (c : C → T),
      AlgebraicIndependent k c → ∀ o, IsEmpty ((P o).Packing Branch c))
    (F : ℕ → Type) [∀ n, Field (F n)] [∀ n, Algebra k (F n)]
    (grow : ∀ j, ∀ᶠ n in atTop, Nonempty (Prefix j ↪ F n)) :
    ∃ j : ℕ, ∀ᶠ n in atTop, ∃ c : C → F n, ∀ o, IsEmpty ((P o).Packing (Prefix j) c) := by
  by_contra! hf
  have hchoose (j : ℕ) : ∃ n, Nonempty (Prefix j ↪ F n) ∧
      ∀ c : C → F n, ∃ o, Nonempty ((P o).Packing (Prefix j) c) := by
    apply ((hf j).and_eventually (grow j)).exists.imp
    intro n hn
    exact ⟨hn.2, hn.1⟩
  choose ns embs bad using hchoose
  let Fs (j : ℕ) := F (ns j)
  let L : FieldLimit k Fs := (FieldLimit.nonempty k Fs).some
  have : Uncountable L.K := L.uncountable fun j ↦ (embs j).some
  obtain ⟨c, hc⟩ := exists_generic_family (k := k) (C := C) (L := L.K)
  choose v hv using fun i ↦ L.onto (c i)
  have hall : ∀ᶠ j in hyperfilter ℕ, ∃ o, Nonempty ((P o).Packing (Prefix j) (fun i ↦ v i j)) :=
    Eventually.of_forall fun j ↦ bad j _
  obtain ⟨o, ho⟩ := Ultrafilter.eventually_exists_iff.mp hall
  have ht := limitPacking Fs L (c := v) ho
  simp only [hv] at ht
  exact (noInf L.K c hc o).false ht

/-- Specialize the transfer to finite fields of size `2^(m+1)`. -/
theorem exists_packing_free_binary_fields {O : Type} [Finite O] (P : O → PolynomialPattern (ZMod 2) C R V E D)
    [Countable C] [Finite D]
    (noInf : ∀ (T : Type) [Field T] [Algebra (ZMod 2) T] (c : C → T),
      AlgebraicIndependent (ZMod 2) c → ∀ o, IsEmpty ((P o).Packing Branch c)) :
    ∃ j : ℕ, ∀ᶠ m : ℕ in atTop, ∃ c : C → GaloisField 2 (m+1),
      ∀ o, IsEmpty ((P o).Packing (Prefix j) c) := by
  apply exists_finite_obstruction P noInf
  intro j
  filter_upwards [eventually_ge_atTop j] with n hn
  letI : Fintype (GaloisField 2 (n+1)) := Fintype.ofFinite _
  apply Embedding.nonempty_of_card_le
  rw [Fintype.card_eq_nat_card (α := GaloisField 2 (n+1)), GaloisField.card _ _ (by omega)]
  simpa [Prefix] using (Nat.pow_le_pow_right (n := 2) (by decide) (show j ≤ n+1 by omega))

end PolynomialPattern

end Erdos571
