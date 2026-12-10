import Submission.Ultra
import Submission.Interp
import Submission.Power

/-! # Lifting monochromatic pasted copies to the ultraproduct -/

namespace E571

open Filter

/-- Evaluate a system of polynomials in the coordinates of an ordered pair of points. -/
def paint {K A B : Type} [Field K] [Fintype B] [DecidableEq B] {D : ℕ}
    (c : A × Mons D (B ⊕ B) → K) (x y : B → K) : A → K :=
  fun i => ∑ m, c (i, m) * mon (Sum.elim x y) m

variable {K : ℕ → Type}

/-- Passing a monomial evaluation through the projection to the ultraproduct. -/
theorem UF.ofSeq_mon [∀ n, Field (K n)] {V : Type} [Fintype V] {D : ℕ}
    (x : ∀ n, V → K n) (m : Mons D V) :
    UF.ofSeq (fun n => mon (x n) m) = mon (fun j => UF.ofSeq (fun n => x n j)) m := by
  simp only [mon, UF.ofSeq_prod, UF.ofSeq_pow]

/-- Polynomial coloring commutes with taking the ultraproduct, coordinate by coordinate. -/
theorem UF.ofSeq_paint [∀ n, Field (K n)] {A B : Type} [Fintype B] [DecidableEq B] {D : ℕ}
    (c : ∀ n, A × Mons D (B ⊕ B) → K n) (x y : ∀ n, B → K n) (i : A) :
    UF.ofSeq (fun n => paint (c n) (x n) (y n) i) =
      paint (fun p => UF.ofSeq (fun n => c n p))
        (fun j => UF.ofSeq (fun n => x n j)) (fun j => UF.ofSeq (fun n => y n j)) i := by
  have hxy : (fun j => UF.ofSeq (fun n => Sum.elim (x n) (y n) j)) =
      Sum.elim (fun j => UF.ofSeq (fun n => x n j)) (fun j => UF.ofSeq (fun n => y n j)) := by
    funext j
    cases j <;> rfl
  simp only [paint, UF.ofSeq_sum, UF.ofSeq_mul, UF.ofSeq_mon, hxy]

/-- At stage `n`, retain only the first `n` bits of the tag, leaving roots unchanged. -/
private def prefixVertex {R A : Type} (n : ℕ) : R ⊕ (ℕ → Bool) × A → R ⊕ Fin (2 ^ n) × A :=
  Sum.map id (Prod.map (fun s => UF.prefixIndex s n) id)

private theorem prefixVertex_ne {R A : Type} {u v : R ⊕ (ℕ → Bool) × A} (huv : u ≠ v) :
    ∀ᶠ n in UF.U, prefixVertex n u ≠ prefixVertex n v := by
  rcases u with r | ⟨s, a⟩ <;> rcases v with r' | ⟨t, b⟩
  · exact Eventually.of_forall fun _ he => huv (congrArg Sum.inl (Sum.inl.inj he))
  · exact Eventually.of_forall fun _ he => nomatch he
  · exact Eventually.of_forall fun _ he => nomatch he
  · by_cases hst : s = t
    · subst t
      exact Eventually.of_forall fun _ he =>
        huv (congrArg (fun b => Sum.inr (s, b)) (congrArg Prod.snd (Sum.inr.inj he)))
    · exact (UF.prefixIndex_eventually_ne hst).mono fun _ hn he =>
        hn (congrArg Prod.fst (Sum.inr.inj he))

/-- Prefixes in the finite copies determine an embedding over the entire binary tag space. -/
private noncomputable def prefixLift {R A B : Type} [Finite B]
    (h : ∀ n, (R ⊕ Fin (2 ^ n) × A) ↪ (B → K n)) :
    (R ⊕ (ℕ → Bool) × A) ↪ (B → UF.QFld K) where
  toFun v j := UF.ofSeq fun n => h n (prefixVertex n v) j
  inj' := by
    intro u v he
    have hcoord (j : B) : ∀ᶠ n in UF.U, h n (prefixVertex n u) j = h n (prefixVertex n v) j :=
      UF.seq_eq.mp (congrFun he j)
    by_contra huv
    obtain ⟨n, heq, hne⟩ := ((eventually_all.mpr hcoord).and (prefixVertex_ne huv)).exists
    exact hne ((h n).injective (funext heq))

/-- If the edges of each tagged copy have a common color in at least one orientation,
then this holds simultaneously for continuum many copies in the ultraproduct. The orientation
may depend on the copy and the edge. -/
theorem lift_paint [∀ n, Field (K n)] {R A B : Type} [Fintype B] [DecidableEq B] {D : ℕ}
    (G : SimpleGraph (R ⊕ A)) (c : ∀ n, A × Mons D (B ⊕ B) → K n) (yf : ∀ n, A → K n)
    (h : ∀ n, (R ⊕ Fin (2 ^ n) × A) ↪ (B → K n))
    (hc : ∀ n (t : Fin (2 ^ n)) (u v : R ⊕ A), G.Adj u v →
      paint (c n) (h n (pasteEmb t u)) (h n (pasteEmb t v)) = yf n ∨
      paint (c n) (h n (pasteEmb t v)) (h n (pasteEmb t u)) = yf n) :
    ∃ g : (R ⊕ (ℕ → Bool) × A) ↪ (B → UF.QFld K),
      ∀ (t : ℕ → Bool) (u v : R ⊕ A), G.Adj u v →
        paint (fun i => UF.ofSeq (fun n => c n i)) (g (pasteEmb t u)) (g (pasteEmb t v)) =
          (fun i => UF.ofSeq (fun n => yf n i)) ∨
        paint (fun i => UF.ofSeq (fun n => c n i)) (g (pasteEmb t v)) (g (pasteEmb t u)) =
          (fun i => UF.ofSeq (fun n => yf n i)) := by
  refine ⟨prefixLift h, ?_⟩
  intro t u v huv
  let pt (w : R ⊕ A) (n : ℕ) := h n (pasteEmb (UF.prefixIndex t n) w)
  have hpt (w : R ⊕ A) : prefixLift h (pasteEmb t w) = fun j => UF.ofSeq (fun n => pt w n j) := by
    cases w <;> rfl
  have transfer (a b : R ⊕ A) (he : ∀ᶠ n in UF.U, paint (c n) (pt a n) (pt b n) = yf n) :
      paint (fun i => UF.ofSeq (fun n => c n i))
        (prefixLift h (pasteEmb t a)) (prefixLift h (pasteEmb t b)) =
        (fun i => UF.ofSeq (fun n => yf n i)) := by
    funext i
    rw [hpt a, hpt b, ← UF.ofSeq_paint]
    exact UF.seq_eq.mpr (he.mono fun _ e => congrFun e i)
  have hor : ∀ᶠ n in UF.U, paint (c n) (pt u n) (pt v n) = yf n ∨
      paint (c n) (pt v n) (pt u n) = yf n :=
    Eventually.of_forall fun n => hc n (UF.prefixIndex t n) u v huv
  exact (Ultrafilter.eventually_or.mp hor).imp (transfer u v) (transfer v u)

end E571
