import Submission.Lower.RootedPower.Family

/-! Connected copies have a global bipartition orientation; good coefficients forbid a power. -/
noncomputable section
namespace Erdos571Proof.RootedPowerLower
open Classical SimpleGraph Erdos571LowerAudit

variable {V : Type*} {G : SimpleGraph V}

/-- The other global orientation of a proper two-colouring. -/
def flipColoring (k : G.Coloring (Fin 2)) : G.Coloring (Fin 2) :=
  Coloring.mk (fun v => (k v).rev) (fun {u v} h he => k.valid h (Fin.rev_injective he))

@[simp] theorem flipColoring_apply (k : G.Coloring (Fin 2)) (v : V) :
    flipColoring k v = (k v).rev := rfl

private theorem coloring_agreement_step (k l : G.Coloring (Fin 2))
    {u v : V} (h : G.Adj u v) (hu : k u = l u) : k v = l v := by
  have hk := k.valid h
  have hl := l.valid h
  omega

theorem colorings_agree_of_connected (hconn : G.Connected) (k l : G.Coloring (Fin 2))
    {r : V} (hr : k r = l r) (v : V) : k v = l v := by
  have hw {u v : V} (p : G.Walk u v) : k u = l u → k v = l v := by
    induction p with
    | nil => exact id
    | cons h p ih => exact fun hu => ih (coloring_agreement_step k l h hu)
  obtain ⟨p⟩ := hconn r v
  exact hw p hr

/-- This is a global alternative, not a choice of orientation separately at each vertex. -/
theorem colorings_eq_or_flip (hconn : G.Connected) (k l : G.Coloring (Fin 2)) :
    (∀ v, l v = k v) ∨ (∀ v, l v = flipColoring k v) := by
  let r : V := Classical.choice hconn.nonempty
  by_cases hr : l r = k r
  · exact Or.inl (colorings_agree_of_connected hconn l k hr)
  · have hr' : l r = flipColoring k r := by
      simp only [flipColoring_apply]
      have hkr := (k r).isLt
      have hlr := (l r).isLt
      apply Fin.ext
      simp only [Fin.val_rev]
      omega
    exact Or.inr (colorings_agree_of_connected hconn l (flipColoring k) hr')

variable {V : Type} [Fintype V] {G : SimpleGraph V} {R : Finset V}
variable {a b d C : ℕ} {K : Type*} [Field K]

/-- All the copies inside a power give distinct labelled nonroot-coordinate tuples.
Only equality within a tagged side is used; coordinates on opposite sides may coincide. -/
theorem bad_of_power_copy (k : G.Coloring (Fin 2))
    (ha : 0 < Fintype.card V-R.card) (t : CoeffIndex a b d → K)
    (f : (rootedPower G R (C+1)).Copy (polynomialHost t))
    (hside : ∀ (i : Fin (C+1)) v, (f (powerCopy R i v)).1 = k v) :
    (badCoefficients k R a b d C).Holds (Int.castRingHom K) t := by
  let w : RootCoord R b → K := fun rj => (f (Sum.inl rj.1)).2 rj.2
  let z : Fin (C+1) → FreeCoord R b → K := fun i vj => (f (Sum.inr (i,vj.1))).2 vj.2
  have hmap (i : Fin (C+1)) (v : V) : embeddingMap k w (z i) v = f (powerCopy R i v) := by
    apply Prod.ext
    · exact (hside i v).symm
    · funext j
      by_cases hv : v ∈ R <;> simp [embeddingMap,vertexCoord,powerCopy,hv,w,z]
  have hz (i : Fin (C+1)) : ValidEmbedding k t w (z i) := by
    constructor
    · intro u v huv
      apply powerCopy_injective R i
      apply f.injective
      change f (powerCopy R i u) = f (powerCopy R i v)
      simpa only [hmap] using huv
    · intro e
      have hAdj := f.toHom.map_rel ((powerCopyHom G R i).map_rel e.property.1)
      change (polynomialHost t).Adj (f (powerCopy R i e.val.1))
        (f (powerCopy R i e.val.2)) at hAdj
      rw [← hmap i e.val.1,← hmap i e.val.2,polynomialHost_adj] at hAdj
      rcases hAdj with ⟨_,_,h⟩ | ⟨h,_,_⟩
      · exact h
      · have : (0 : Fin 2) = 1 := e.property.2.1.symm.trans h
        exact (Fin.zero_ne_one this).elim
  have hN : Nonempty {v : V // v ∉ R} := by
    apply Fintype.card_pos_iff.mp
    simpa [Fintype.card_subtype_compl] using ha
  let v : {v : V // v ∉ R} := Classical.choice hN
  have hinj : Function.Injective z := by
    intro i j hij
    have hs : (f (Sum.inr (i,v))).1 = (f (Sum.inr (j,v))).1 := by
      simpa only [powerCopy_of_not_mem _ v.property] using
        (hside i v).trans (hside j v).symm
    have hc : (f (Sum.inr (i,v))).2 = (f (Sum.inr (j,v))).2 := by
      funext l
      exact congrFun hij (v,l)
    have h := Sum.inr.inj (f.injective (Prod.ext hs hc))
    exact congrArg Prod.fst h
  exact badCoefficients_of_witness k t w z hz hinj

/-- A host with good coefficients in both orientations is free of the ordinary rooted power. -/
theorem free_of_not_bad (k : G.Coloring (Fin 2)) (hconn : G.Connected) (hR : R.Nonempty)
    (ha : 0 < Fintype.card V-R.card) (t : CoeffIndex a b d → K)
    (hgood : ¬ (badCoefficients k R a b d C).Holds (Int.castRingHom K) t)
    (hgood' : ¬ (badCoefficients (flipColoring k) R a b d C).Holds (Int.castRingHom K) t) :
    (rootedPower G R (C+1)).Free (polynomialHost t) := by
  rintro ⟨f⟩
  let l : (rootedPower G R (C+1)).Coloring (Fin 2) := (hostColoring t).comp f.toHom
  have hconn' := rootedPower_connected hconn hR (Nat.succ_pos C)
  rcases colorings_eq_or_flip hconn' (rootedPowerColoring k R (C+1)) l with h | h
  · apply hgood
    apply bad_of_power_copy k ha t f
    intro i v
    simpa [l,rootedPowerColoring,powerProjectionHom] using h (powerCopy R i v)
  · apply hgood'
    apply bad_of_power_copy (flipColoring k) ha t f
    intro i v
    simpa [l,rootedPowerColoring,powerProjectionHom] using h (powerCopy R i v)

end Erdos571Proof.RootedPowerLower
