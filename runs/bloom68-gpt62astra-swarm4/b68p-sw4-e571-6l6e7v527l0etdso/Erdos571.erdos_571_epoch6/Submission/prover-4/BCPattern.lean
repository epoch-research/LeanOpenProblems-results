import Submission.BCFunction

/-! # Polynomial relations for edge patterns in a function graph -/

namespace Erdos571.Lower

open MvPolynomial

/-- After choosing a direction, an edge has endpoints `a` and `(t, g a t)`
in the left and right parts, respectively. -/
private theorem orient_funGraph_edge {V U T Y : Type*} {g : U → T → Y}
    (f : V → U ⊕ (T × Y)) {u v : V} (h : (funGraph g).Adj (f u) (f v)) :
    ∃ (b : Bool) (a : U) (t : T), f (bif b then u else v) = Sum.inl a ∧
      f (bif b then v else u) = Sum.inr (t, g a t) := by
  cases hu : f u with
  | inl a =>
    cases hv : f v with
    | inl a' => simp [hu, hv] at h
    | inr z =>
      have hz : g a z.1 = z.2 := by simpa [hu, hv] using h
      exact ⟨true, a, z.1, hu, by simpa [hz] using hv⟩
  | inr z =>
    cases hv : f v with
    | inl a =>
      have hz : g a z.1 = z.2 := by simpa [hu, hv] using h
      exact ⟨false, a, z.1, hv, by simpa [hz] using hu⟩
    | inr z' => simp [hu, hv] at h

/-- Applying a function coordinatewise commutes with concatenating the edge input. -/
private theorem map_edgeInput {A J R S : Type*} [Fintype A] [Fintype J] (g : R → S)
    (a : VecIdx A J → R) (t : J → R) (i : Fin (inputDim A J)) :
    g (edgeInput a t i) = edgeInput (fun k => g (a k)) (fun j => g (t j)) i := by
  unfold edgeInput Function.comp
  cases (Fintype.equivFin (InputIdx A J)).symm i <;> rfl

/-- A relation for each polynomial input/output pattern gives a single relation
for every realization of the abstract edges and every observed coordinate. -/
theorem exists_pattern_relation {K A J V : Type} [Field K] [Fintype K] [Fintype A]
    [Fintype J] [Fintype V] {m p : ℕ} (l r : Fin m → V)
    (hedges : Function.Injective (fun e => s(l e, r e))) (obs : Fin p → V)
    (hrel : ∀ (xi : Fin m → Fin (inputDim A J) → MvPolynomial (V × VecIdx A J) K)
      (eta : Fin m → A → MvPolynomial (V × VecIdx A J) K)
      (w : Fin p → MvPolynomial (V × VecIdx A J) K),
      ∃ P : MvPolynomial (CoeffIdx A K m ⊕ Fin p) K, P ≠ 0 ∧
        ∀ (L : Type) [Field L] [Algebra K L] (x : V × VecIdx A J → L)
          (c : CoeffIdx A K m → L), Function.Injective (fun e i => aeval x (xi e i)) →
          (∀ e i, polyOut c (fun k => aeval x (xi e k)) i = aeval x (eta e i)) →
          aeval (Sum.elim c (fun j => aeval x (w j))) P = 0) :
    ∃ P : MvPolynomial (CoeffIdx A K m ⊕ Fin p) K, P ≠ 0 ∧
      ∀ (L : Type) [Field L] [Algebra K L] (c : CoeffIdx A K m → L)
        (f : V → HostVert A J L), Function.Injective f →
        (∀ e, (polyHost c).Adj (f (l e)) (f (r e))) → ∀ k : VecIdx A J,
        aeval (Sum.elim c (fun t => flat (f (obs t)) k)) P = 0 := by
  classical
  let left (o : Fin m → Bool) (e : Fin m) := bif o e then l e else r e
  let right (o : Fin m → Bool) (e : Fin m) := bif o e then r e else l e
  let xi (o : Fin m → Bool) (e : Fin m) : Fin (inputDim A J) → MvPolynomial (V × VecIdx A J) K :=
    edgeInput (fun k => X (left o e, k)) (fun j => X (right o e, Sum.inl j))
  let eta (o : Fin m → Bool) (e : Fin m) (i : A) : MvPolynomial (V × VecIdx A J) K :=
    X (right o e, Sum.inr i)
  let w (k : VecIdx A J) (j : Fin p) : MvPolynomial (V × VecIdx A J) K := X (obs j, k)
  choose Q hQ hvanish using fun b : (Fin m → Bool) × VecIdx A J =>
    hrel (xi b.1) (eta b.1) (w b.2)
  refine ⟨∏ b, Q b, Finset.prod_ne_zero_iff.mpr (fun b _ => hQ b), ?_⟩
  intro L _ _ c f hf hadj k
  choose ω a t ha ht using fun e : Fin m =>
    orient_funGraph_edge (g := fun a t => polyOut c (edgeInput a t)) f (hadj e)
  let x : V × VecIdx A J → L := fun z => flat (f z.1) z.2
  have hxi (e : Fin m) : (fun i => aeval x (xi ω e i)) = edgeInput (a e) (t e) := by
    funext i
    dsimp only [xi]
    rw [map_edgeInput (aeval x : MvPolynomial (V × VecIdx A J) K →ₐ[K] L)]
    simp [x, left, right, ha e, ht e, flat]
  have hinj : Function.Injective (fun e i => aeval x (xi ω e i)) := by
    intro e e' h
    obtain ⟨heq, teq⟩ := edgeInput_inj ((hxi e).symm.trans (h.trans (hxi e')))
    -- The right output is determined by the input, so both host vertices agree.
    have hl : left ω e = left ω e' := hf (by simp only [left, ha, heq])
    have hr : right ω e = right ω e' := hf (by simp only [right, ht, heq, teq])
    have hs (j : Fin m) : s(left ω j, right ω j) = s(l j, r j) := by
      dsimp only [left, right]
      cases ω j
      · exact Sym2.eq_swap
      · rfl
    apply hedges
    change s(l e, r e) = s(l e', r e')
    rw [← hs e, ← hs e', hl, hr]
  have hout (e : Fin m) (i : A) :
      polyOut c (fun j => aeval x (xi ω e j)) i = aeval x (eta ω e i) := by
    rw [hxi e]
    simp [eta, x, right, ht e, flat]
  -- The factor indexed by the realized orientation and this coordinate vanishes.
  rw [map_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ (ω, k))
  simpa [w, x] using hvanish (ω, k) L x c hinj hout

end Erdos571.Lower
