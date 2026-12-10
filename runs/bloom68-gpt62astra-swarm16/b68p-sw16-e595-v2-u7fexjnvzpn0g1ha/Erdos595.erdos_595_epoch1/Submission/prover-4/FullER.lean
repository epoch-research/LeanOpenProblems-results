import FormalConjecturesUtil

/-! # Finite-arity multicolor Erdős–Rado partition relation

We use the usual end-homogeneous sequence argument. For each target `z` the next
probe is the least point indistinguishable from `z` as last entry after all
earlier `r`-tuples. Cantor supplies two targets giving the same transcript,
so a strictly increasing probe sequence is built without hitting either.
-/
namespace Erdos595Aux.FiniteER
open Set Function
universe u
private structure Box (α : Type u) where
  val : α

private def Good {r : ℕ} {I B D : Type u} [LT I] (C : (Fin r → B) → B → D)
    (z : B) (i : I) (p : ∀ j, j < i → B) : Set B :=
  { x | (∀ j (h : j < i), (p j h = x ↔ p j h = z)) ∧
        ∀ (s : Fin r → I) (hs : ∀ k, s k < i),
          C (fun k ↦ p (s k) (hs k)) x = C (fun k ↦ p (s k) (hs k)) z }
private theorem good_nonempty {r : ℕ} {I B D : Type u} [LT I]
    (C : (Fin r → B) → B → D) (z : B) (i : I) (p : ∀ j, j < i → B) :
    (Good C z i p).Nonempty := ⟨z, (fun _ _ ↦ Iff.rfl), (fun _ _ ↦ rfl)⟩
private noncomputable def probe {r : ℕ} {I B D : Type u} [LinearOrder I] [WellFoundedLT I]
    [LinearOrder B] [WellFoundedLT B] (C : (Fin r → B) → B → D) (z : B) : I → B :=
  wellFounded_lt.fix (C := fun _ : I ↦ B) (fun i p ↦ wellFounded_lt.min _ (good_nonempty C z i p))
private theorem probe_eq {r : ℕ} {I B D : Type u} [LinearOrder I] [WellFoundedLT I]
    [LinearOrder B] [WellFoundedLT B] (C : (Fin r → B) → B → D) (z : B) (i : I) :
    probe C z i = wellFounded_lt.min _ (good_nonempty C z i (fun j _ ↦ probe C z j)) := by
  rw [probe, WellFounded.fix_eq]
private theorem probe_mem {r : ℕ} {I B D : Type u} [LinearOrder I] [WellFoundedLT I]
    [LinearOrder B] [WellFoundedLT B] (C : (Fin r → B) → B → D) (z : B) (i : I) :
    probe C z i ∈ Good C z i (fun j _ ↦ probe C z j) := by
  nth_rw 1 [probe_eq]
  exact wellFounded_lt.min_mem _ _

/-- End-homogeneous thinning in arbitrary finite arity, retaining a final end point. -/
theorem exists_end_sequence (r : ℕ) (I D : Type u) [LinearOrder I] [WellFoundedLT I] :
    ∃ (B : Type u) (_ : LinearOrder B) (_ : WellFoundedLT B),
      ∀ C : (Fin r → B) → B → D,
        ∃ (p : I ↪o B) (z : B), (∀ i, p i < z) ∧
          ∀ (s : Fin r → I) (i : I), (∀ k, s k < i) →
            C (fun k ↦ p (s k)) (p i) = C (fun k ↦ p (s k)) z := by
  classical
  let Transcript := Set I × ((Fin r → I) → D)
  let B := Box (Set Transcript)
  obtain ⟨o,wo⟩ := exists_wellFoundedLT B
  let _ : LinearOrder B := o
  let _ : WellFoundedLT B := wo
  refine ⟨B,o,wo,?_⟩
  intro C
  let P (z : B) (i : I) := probe C z i
  let code (z : B) : Transcript := ({i | P z i = z}, fun s ↦ C (fun k ↦ P z (s k)) z)
  have hnot := Function.cantor_injective (fun z ↦ code ⟨z⟩)
  simp only [Function.Injective] at hnot
  push Not at hnot
  obtain ⟨z₀,w₀,hcode,hne₀⟩ := hnot
  let z : B := ⟨z₀⟩
  let w : B := ⟨w₀⟩
  have hne : z ≠ w := fun h ↦ hne₀ (congrArg Box.val h)
  change code z = code w at hcode
  have hits : ∀ i, P z i = z ↔ P w i = w := fun i ↦ by
    have hh := congrArg Prod.fst hcode
    exact Set.ext_iff.mp hh i
  have ans (s : Fin r → I) : C (fun k ↦ P z (s k)) z = C (fun k ↦ P w (s k)) w :=
    congrFun (congrArg Prod.snd hcode) s
  have hP (i : I) : P z i = P w i := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      have hG : Good C z i (fun j _ ↦ P z j) = Good C w i (fun j _ ↦ P w j) := by
        ext x
        have hcong (s : Fin r → I) (hs : ∀ k, s k < i) :
            (fun k ↦ P z (s k)) = (fun k ↦ P w (s k)) := funext fun k ↦ ih (s k) (hs k)
        constructor
        · rintro ⟨hh,ha⟩
          constructor
          · intro j hj
            exact (iff_of_eq (congrArg (· = x) (ih j hj).symm)).trans ((hh j hj).trans (hits j))
          · intro s hs
            exact ((congrArg (C · x) (hcong s hs)).symm.trans (ha s hs)).trans (ans s)
        · rintro ⟨hh,ha⟩
          constructor
          · intro j hj
            exact (iff_of_eq (congrArg (· = x) (ih j hj))).trans ((hh j hj).trans (hits j).symm)
          · intro s hs
            exact ((congrArg (C · x) (hcong s hs)).trans (ha s hs)).trans (ans s).symm
      apply le_antisymm
      · rw [show P z i = _ from probe_eq C z i]
        apply wellFounded_lt.min_le
        rw [show Good C z i (fun j _ ↦ probe C z j) = _ from hG]
        exact probe_mem C w i
      · rw [show P w i = _ from probe_eq C w i]
        apply wellFounded_lt.min_le
        rw [show Good C w i (fun j _ ↦ probe C w j) = _ from hG.symm]
        exact probe_mem C z i
  have hmiss (i : I) : P z i ≠ z := fun h ↦ hne (h.symm.trans ((hP i).trans ((hits i).mp h)))
  have hmono : StrictMono (P z) := by
    intro i j hij
    have hj := probe_mem C z j
    have hne' : P z i ≠ P z j := fun h ↦ hmiss i ((hj.1 i hij).mp h)
    refine lt_of_le_of_ne ?_ hne'
    rw [show P z i = _ from probe_eq C z i]
    apply wellFounded_lt.min_le
    exact ⟨fun k hk ↦ hj.1 k (hk.trans hij), fun s hs ↦ hj.2 s (fun k ↦ (hs k).trans hij)⟩
  refine ⟨OrderEmbedding.ofStrictMono _ hmono,z,?_,?_⟩
  · intro i
    change P z i < z
    refine lt_of_le_of_ne ?_ (hmiss i)
    rw [show P z i = _ from probe_eq C z i]
    apply wellFounded_lt.min_le
    exact ⟨fun _ _ ↦ Iff.rfl, fun _ _ ↦ rfl⟩
  · intro s i hs
    exact (probe_mem C z i).2 s hs

/-- An order-preserving monochromatic copy for an arbitrary target well-order, an
arbitrary set of colors, and any fixed finite arity. -/
theorem exists_fin_ramsey_ordered (r : ℕ) (W D : Type u) [LinearOrder W] [WellFoundedLT W] :
    ∃ (B : Type u) (_ : LinearOrder B) (_ : WellFoundedLT B),
      ∀ c : (Fin r → B) → D, ∃ (p : W ↪o B) (n : D),
        ∀ s : Fin r → W, StrictMono s → c (fun k ↦ p (s k)) = n := by
  classical
  induction r with
  | zero =>
    refine ⟨W, inferInstance, inferInstance, fun c ↦ ⟨(OrderIso.refl W).toOrderEmbedding, c Fin.elim0,?_⟩⟩
    intro s _
    congr 1
    exact Subsingleton.elim _ _
  | succ r ih =>
    obtain ⟨I,o,wo,hI⟩ := ih
    let _ : LinearOrder I := o
    let _ : WellFoundedLT I := wo
    obtain ⟨B,b,wb,hB⟩ := exists_end_sequence r I D
    let _ : LinearOrder B := b
    let _ : WellFoundedLT B := wb
    refine ⟨B,b,wb,?_⟩
    intro c
    let C (s : Fin r → B) (x : B) := c (Fin.snoc s x)
    obtain ⟨e,z,_,he⟩ := hB C
    obtain ⟨f,n,hf⟩ := hI (fun s ↦ C (fun k ↦ e (s k)) z)
    refine ⟨f.trans e,n,?_⟩
    intro s hs
    let u : Fin r → W := fun k ↦ s k.castSucc
    have hlt (k : Fin r) : f (u k) < f (s (Fin.last r)) :=
      f.strictMono (hs (Fin.castSucc_lt_last k))
    have ha := (he (fun k ↦ f (u k)) (f (s (Fin.last r))) hlt).trans
                   (hf u (hs.comp Fin.strictMono_castSucc))
    convert ha using 1
    change c _ = c _
    congr 1
    exact (Fin.snoc_init_self (q := fun k ↦ e (f (s k)))).symm

end Erdos595Aux.FiniteER
