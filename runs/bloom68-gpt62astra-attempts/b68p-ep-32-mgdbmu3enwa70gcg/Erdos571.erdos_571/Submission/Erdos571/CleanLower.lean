import Submission.Erdos571.Charts
import Submission.Erdos571.HostGrowth
import Submission.Erdos571.Tile

/-! # Lower bound for clean tile powers

On a selection of `k` petals, one variable per slot and vector coordinate suffices
for all the interpolation rows. The chart choice records which endpoint of each
row is on the false side of the host, and which scalar coordinate is observed.
-/

namespace E571Work.Tile

open MvPolynomial

noncomputable section

variable {a c r k t n : ℕ}

private abbrev Rows (k a c : ℕ) := Fin k × Fin (a + c)
private abbrev Vars (k a c r : ℕ) := Slots k a r × Coord a c
private abbrev Choice (k a c : ℕ) := (Rows k a c → Bool) × Fin (a + c)

/-- A true bit reverses the tile's ordering of this edge. -/
private def ends (P : Tile a c r) (d : Rows k a c → Bool) (e : Rows k a c) :
    Slots k a r × Slots k a r :=
  if d e then (slot e.1 (P.right e.2), slot e.1 (P.left e.2))
  else (slot e.1 (P.left e.2), slot e.1 (P.right e.2))

private lemma unordered_ends (P : Tile a c r) (d : Rows k a c → Bool) (e : Rows k a c) :
    s((ends P d e).1, (ends P d e).2) = s(slot e.1 (P.left e.2), slot e.1 (P.right e.2)) := by
  cases hb : d e with
  | false => simp [ends, hb]
  | true => unfold ends; rw [hb]; exact Sym2.eq_swap

/-- Reversal does not affect distinctness of unordered edges in the selected copy. -/
private lemma edgeImage_injective {V : Type} (P : Tile a c r) (d : Rows k a c → Bool)
    (g : Slots k a r → V) (hg : Function.Injective g) :
    Function.Injective (fun e : Rows k a c ↦ s(g (ends P d e).1, g (ends P d e).2)) := by
  intro e e' h
  have h' : s((ends P d e).1, (ends P d e).2) = s((ends P d e').1, (ends P d e').2) :=
    Sym2.map.injective hg h
  apply P.power_edge_injective (t := k)
  simpa only [unordered_ends] using h'

private def chartZ (P : Tile a c r) (i : Choice k a c) (e : Rows k a c) :
    Input a c → MvPolynomial (Vars k a c r) (ZMod 2) :=
  inputOf (fun j ↦ X ((ends P i.1 e).1, j)) (fun j ↦ X ((ends P i.1 e).2, j))

private def chartR (P : Tile a c r) (i : Choice k a c) (e : Rows k a c) (l : Fin a) :
    MvPolynomial (Vars k a c r) (ZMod 2) := X ((ends P i.1 e).2, .inl l)

private def chartY (x : Fin a) (i : Choice k a c) (h : Fin k) :
    MvPolynomial (Vars k a c r) (ZMod 2) := X (.inr (h, x), finSumFinEquiv.symm i.2)

/-- Shared slots are unchanged; a private slot moves with its petal. -/
private def selectSlots (u : Fin k ↪ Fin t) : Slots k a r ↪ Slots t a r :=
  (Function.Embedding.refl _).sumMap (u.prodMap (.refl _))

private lemma selectSlots_slot (u : Fin k ↪ Fin t) (h : Fin k) (q : Role a r) :
    selectSlots u (slot h q) = slot (u h) q := by cases q <;> rfl

/-- Observe the same private role on each petal and reindex its coordinates for packing. -/
private def point {K : Type} (x : Fin a) (F : Slots t a r → HostVertex K a c) (h : Fin t) :
    Bool × (Fin (a + c) → K) :=
  let p := F (.inr (h, x))
  (p.1, fun j ↦ p.2 (finSumFinEquiv.symm j))

private lemma point_injective {K : Type} (x : Fin a) (F : Slots t a r → HostVertex K a c)
    (hf : Function.Injective F) : Function.Injective (point x F) := by
  intro i j h
  have hp : F (.inr (i, x)) = F (.inr (j, x)) := by
    refine Prod.ext (congrArg (fun p : Bool × (Fin (a + c) → K) ↦ p.1) h) (funext fun s ↦ ?_)
    simpa only [point, Equiv.symm_apply_apply] using
      congrArg (fun p : Bool × (Fin (a + c) → K) ↦ p.2 (finSumFinEquiv s)) h
  exact congrArg Prod.fst (Sum.inr.inj (hf hp))

private def Directed {K : Type} [Field K] (v : Coeff a c n → K) (p q : HostVertex K a c) : Prop :=
  p.1 = false ∧ q.1 = true ∧ ∀ l, q.2 (.inl l) = polynomialValue v (inputOf p.2 q.2) l

/-- For a false-to-true edge, the input gives the left vector and the free part of
    the right vector. The forced part agrees as well, by the edge equations. -/
private lemma ends_eq_of_input_eq {K : Type} [Field K] {v : Coeff a c n → K}
    {p q p' q' : HostVertex K a c} (h : Directed v p q) (h' : Directed v p' q')
    (he : inputOf p.2 q.2 = inputOf p'.2 q'.2) : p = p' ∧ q = q' := by
  refine ⟨Prod.ext (h.1.trans h'.1.symm) (funext fun j ↦ congrFun he (.inl j)),
    Prod.ext (h.2.1.trans h'.2.1.symm) (funext ?_)⟩
  rintro (l | j)
  · rw [h.2.2 l, h'.2.2 l, he]
  · exact congrFun he (.inr j)

/-- Every injection of selected petals yields one chart assignment, with distinct
    interpolation inputs even if different edges need different orientations. -/
private lemma copy_chart {K : Type} [Field K] [Algebra (ZMod 2) K] (v : Coeff a c n → K)
    (P : Tile a c r) (x : Fin a) (f : SimpleGraph.Copy (P.power t) (algHost v))
    (j : Fin (a + c)) (u : Fin k ↪ Fin t) :
    ∃ (i : Choice k a c) (w : Vars k a c r → K),
      (∀ l : Fin k, (point x f (u l)).2 j = aeval w (chartY x i l)) ∧
      Function.Injective (fun e : Rows k a c ↦ fun s ↦ aeval w (chartZ P i e s)) ∧
      ∀ (e : Rows k a c) (l : Fin a), aeval w (chartR P i e l) =
        polynomialValue v (fun s ↦ aeval w (chartZ P i e s)) l := by
  let g (s : Slots k a r) := f (selectSlots u s)
  have hg : Function.Injective g := f.injective.comp (selectSlots (a := a) (r := r) u).injective
  let d (e : Rows k a c) := (g (slot e.1 (P.left e.2))).1
  let L (e : Rows k a c) := g (ends P d e).1
  let R (e : Rows k a c) := g (ends P d e).2
  have hor (e : Rows k a c) : Directed v (L e) (R e) := by
    have h : (algHost v).Adj (g (slot e.1 (P.left e.2))) (g (slot e.1 (P.right e.2))) := by
      simpa only [g, selectSlots_slot, SimpleGraph.Copy.toHom_apply] using
        f.toHom.map_adj (P.power_adj (u e.1) e.2)
    rcases h.2 with h | h
    · have hb : d e = false := h.1
      simpa [L, R, ends, hb, Directed] using h
    · have hb : d e = true := h.2.1
      simpa [L, R, ends, hb, Directed] using h
  let w (s : Vars k a c r) := (g s.1).2 s.2
  have hZ (e : Rows k a c) : (fun s ↦ aeval w (chartZ P (d, j) e s)) =
      inputOf (L e).2 (R e).2 := by
    funext s
    cases s <;> exact aeval_X w _
  refine ⟨(d, j), w, fun l ↦ ?_, ?_, fun e l ↦ ?_⟩
  · exact (aeval_X (R := ZMod 2) w (.inr (l, x), finSumFinEquiv.symm j)).symm
  · intro e e' he
    obtain ⟨hL, hR⟩ := ends_eq_of_input_eq (hor e) (hor e') ((hZ e).symm.trans (he.trans (hZ e')))
    exact edgeImage_injective P d g hg (congrArg₂ Sym2.mk hL hR)
  · rw [hZ e]
    exact (aeval_X w _).trans ((hor e).2.2 l)

/-- Sufficiently large clean powers of the tile have extremal exponent at least
    `2 - a / (a + c)`. The petal threshold is independent of the field size. -/
theorem clean_lower {a c r : ℕ} (P : Tile a c r) (ha : 0 < a) :
    ∃ t₀ : ℕ, 0 < t₀ ∧ ∀ t : ℕ, t₀ ≤ t →
      Asymptotics.IsBigO Filter.atTop (fun n : ℕ ↦ (n : ℝ) ^ (2 - (a : ℝ) / (a + c : ℝ)))
        (fun n : ℕ ↦ (SimpleGraph.extremalNumber n (P.power t) : ℝ)) := by
  classical
  let x : Fin a := ⟨0, ha⟩
  let k := r * (a + c) + 2
  let n := Fintype.card (Rows k a c) - 1
  have hcod : Fintype.card (Vars k a c r) + 1 < k + a * Fintype.card (Rows k a c) := by
    simp only [Vars, Slots, Coord, Rows, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
    rw [Nat.add_mul, Nat.mul_comm k a, Nat.mul_assoc a k]
    dsimp only [k]
    omega
  obtain ⟨good, D, hgood, bound⟩ := interpolationPacking a c n k (Choice k a c) (Rows k a c)
    (Vars k a c r) le_rfl hcod (chartZ P) (chartR P) (chartY x)
  refine ⟨2 * D ^ (a + c) + 1, Nat.succ_pos _, ?_⟩
  intro t ht
  apply host_growth a c ha (P.power t) (P.power_no_isolates (by omega)) n good.totalDegree
  intro m hm hdeg
  obtain ⟨v, hv⟩ := CleanPowerAudit.binaryWitness hgood m hm hdeg
  refine ⟨v, ?_⟩
  rintro ⟨f⟩
  have hsmall := bound (GaloisField 2 m) v hv (Fin t) (point x f) (point_injective x f f.injective)
    (fun j u ↦ copy_chart v P x f j u)
  rw [Fintype.card_fin] at hsmall
  omega

end

end E571Work.Tile
