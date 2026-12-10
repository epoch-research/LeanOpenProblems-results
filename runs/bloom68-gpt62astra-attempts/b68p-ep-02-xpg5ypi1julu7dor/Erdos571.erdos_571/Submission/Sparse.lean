import Submission.SparseGraph

/-! # The sparse case of the two-hub transfer

Lift the auxiliary copy edge by edge. Each original edge may independently
traverse its private path forwards or backwards; this is separate from the
single global choice of which hub serves each side. -/

namespace E571

namespace Sparse

private theorem ofFn_rev {V : Type} {n : ℕ} (f : Fin n → V) :
    List.ofFn (fun i ↦ f i.rev) = (List.ofFn f).reverse := by
  apply List.ext_getElem (by simp)
  intro i hl hr
  rw [List.getElem_reverse hr, List.getElem_ofFn, List.getElem_ofFn]
  apply congrArg f
  apply Fin.ext
  simp only [Fin.val_rev, List.length_ofFn]
  omega

variable {F : Pattern} {V P : Type} {G : SimpleGraph V} {k : ℕ} {B : Packed G k P}

/-- Orient the interior indices of each path and glue them to the embedded
branches and hubs. The chosen index permutation is either identity or reversal. -/
theorem Selection.model (s : Selection B F) : HubModel F k G := by
  have orient (e : F.E) : ∃ π : Equiv.Perm (Fin (k-1)),
      (s.old (.inr (F.src e)) :: (List.ofFn (fun i ↦ B.mid (s.rep e) (π i)) ++
        [s.old (.inr (F.dst e))])).IsChain G.Adj := by
    rcases Sym2.eq_iff.mp (s.ends e) with ⟨hs,hd⟩ | ⟨hs,hd⟩
    · refine ⟨Equiv.refl _,?_⟩
      rw [hs,hd]; exact B.chain (s.rep e)
    · refine ⟨Fin.revPerm,?_⟩
      rw [hs,hd]
      simp only [Fin.revPerm_apply, ofFn_rev]
      have h := (List.isChain_reverse (R := G.Adj)).mpr ((B.chain (s.rep e)).imp fun _ _ ha ↦ ha.symm)
      simpa using h
  choose π chain using orient
  let mid (z : F.E × Fin (k-1)) := B.mid (s.rep z.1) (π z.1 z.2)
  have hi : Function.Injective mid := by
    rintro ⟨e,i⟩ ⟨e',j⟩ he
    have hpair : (s.rep e, π e i) = (s.rep e', π e' j) := B.privateMid he
    obtain rfl : e = e' := s.rep.injective (congrArg Prod.fst hpair)
    exact congrArg (Prod.mk e) ((π e).injective (congrArg Prod.snd hpair))
  let g : ((Bool ⊕ F.V) ⊕ (F.E × Fin (k-1))) ↪ V :=
    ⟨Sum.elim s.old mid, Sum.elim_injective.mpr ⟨s.old.injective,hi,fun w z ↦ s.avoid w _ _⟩⟩
  let f : HubV F k ↪ V := (Equiv.sumAssoc ..).symm.toEmbedding.trans g
  exact ⟨f,s.spoke,chain⟩

end Sparse

/-- A large enough degree at the transfer exponent turns any tidy family into
a two-hub model. No positivity hypotheses on the constants `K`, `A`, `L`
are necessary. -/
theorem tidy_forces (F : Pattern) {k K A L : ℕ} (hk : 0 < k) (x : ℝ) (hx : 0 ≤ x) (hx' : x < 1)
    (hu : Upper F x) (hr : Rigid F) :
    ∃ U : ℝ, 0 < U ∧ ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (d : ℕ), 0 < Fintype.card V → 1 ≤ d → U*(Fintype.card V : ℝ)^(1/((k : ℝ)+1-x)) ≤ d →
      (∀ v, G.degree v ≤ K*d) → Tidy G k d A L → HubModel F k G := by
  obtain ⟨U,hU,hselect⟩ := Sparse.packed_threshold F k K (A*k*L) hk x hx hx' hu hr
  refine ⟨U,hU,?_⟩
  intro V _ G _ d hn hd hscale hdeg tidy
  obtain ⟨T,⟨B⟩,hcount⟩ := Sparse.pack_tidy hk hd tidy
  obtain ⟨s⟩ := hselect G d hn hd hscale hdeg B (by simpa only [Fintype.card_coe] using hcount)
  exact s.model

end E571
