import Submission.Defs

/-! Greedy counting of simple labelled paths, and the family to be retained. -/

namespace Erdos571.LightPathCount

open scoped Classical

variable {X : Type} {G : SimpleGraph X}

abbrev SimpleSeq (G : SimpleGraph X) (m : ℕ) :=
  {w : WalkSeq G m // Function.Injective w.val}

/-- Every subsegment in the tested range has light endpoints. -/
def IsLight [Fintype X] (G : SimpleGraph X) (k M : ℕ) (w : WalkSeq G (k+3)) : Prop :=
  ∀ (i j : Fin (k+4)), i < j → j.val-i.val ≤ k+1 →
    numWalk G (j.val-i.val) (w.val i) (w.val j) ≤ M

abbrev Survivor [Fintype X] (G : SimpleGraph X) (k M : ℕ) :=
  {w : WalkSeq G (k+3) // Function.Injective w.val ∧ IsLight G k M w}

private def prepend {n : ℕ} (w : SimpleSeq G n) (x : X) (h : G.Adj x (w.val.val 0))
    (hx : x ∉ Set.range w.val.val) : SimpleSeq G (n+1) :=
  ⟨⟨Fin.cons x w.val.val, by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact h
    · exact w.val.property j⟩, Fin.cons_injective_of_injective hx w.property⟩

/-- Each simple path can be extended at its beginning in at least `b` ways. -/
private theorem simple_step [Fintype X] [DecidableRel G.Adj] {n b : ℕ}
    (hd : ∀ v, b + (n+1) ≤ G.degree v) :
    Fintype.card (SimpleSeq G n) * b ≤ Fintype.card (SimpleSeq G (n+1)) := by
  let used (w : SimpleSeq G n) := Finset.univ.image w.val.val
  let opt (w : SimpleSeq G n) := G.neighborFinset (w.val.val 0) \ used w
  have hopt (w : SimpleSeq G n) : Fintype.card (Fin b) ≤ Fintype.card ↥(opt w) := by
    have hu : (used w).card ≤ n+1 := by
      simpa only [Finset.card_univ, Fintype.card_fin] using
        (Finset.card_image_le (f := w.val.val) (s := Finset.univ))
    have hsd := Finset.le_card_sdiff (used w) (G.neighborFinset (w.val.val 0))
    rw [G.card_neighborFinset_eq_degree] at hsd
    rw [Fintype.card_fin, Fintype.card_coe]; dsimp only [opt]
    have := hd (w.val.val 0)
    omega
  let pick (w : SimpleSeq G n) : Fin b ↪ ↥(opt w) :=
    Classical.choice (Function.Embedding.nonempty_of_card_le (hopt w))
  let add (p : SimpleSeq G n × Fin b) : SimpleSeq G (n+1) :=
    prepend p.1 (pick p.1 p.2).val
      (by
        have h := (Finset.mem_sdiff.mp (pick p.1 p.2).property).1
        exact (G.mem_neighborFinset _ _ |>.mp h).symm)
      (by
        have h := (Finset.mem_sdiff.mp (pick p.1 p.2).property).2
        rintro ⟨i, hi⟩
        exact h (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩))
  have hinj : Function.Injective add := by
    rintro ⟨p,i⟩ ⟨q,j⟩ h
    have e : p = q := by
      apply Subtype.ext; apply Subtype.ext; funext t
      exact congrArg (fun z : SimpleSeq G (n+1) => z.val.val t.succ) h
    subst q
    have e' : i = j := (pick p).injective
      (Subtype.ext (congrArg (fun z : SimpleSeq G (n+1) => z.val.val 0) h))
    subst j; rfl
  simpa only [Fintype.card_prod, Fintype.card_fin] using Fintype.card_le_of_injective add hinj

/-- Greedy lower bound at lengths for which at least half the minimum degree is still usable. -/
theorem simple_count [Fintype X] [DecidableRel G.Adj] (m d : ℕ)
    (hd : 2*(m+1) ≤ d) (hdeg : ∀ v, d ≤ G.degree v) :
    Fintype.card X * d^m ≤ 2^m * Fintype.card (SimpleSeq G m) := by
  let b := d - (m+1)
  have aux : ∀ n, n ≤ m → Fintype.card X * b^n ≤ Fintype.card (SimpleSeq G n) := by
    intro n
    induction n with
    | zero =>
      intro _
      let start (x : X) : SimpleSeq G 0 :=
        ⟨⟨fun _ => x, fun i => Fin.elim0 i⟩, fun i j _ => Fin.ext (by omega)⟩
      simpa only [pow_zero, mul_one] using
        Fintype.card_le_of_injective start (fun x y h => congrArg (fun w : SimpleSeq G 0 => w.val.val 0) h)
    | succ n ih =>
      intro hn
      rw [pow_succ, ← mul_assoc]
      apply (Nat.mul_le_mul_right b (ih (by omega))).trans
      apply simple_step
      intro v
      have := hdeg v
      dsimp only [b]; omega
  have hpow := Nat.pow_le_pow_left (show d ≤ 2*b by dsimp only [b]; omega) m
  calc
    Fintype.card X * d^m ≤ Fintype.card X * (2*b)^m := Nat.mul_le_mul_left _ hpow
    _ = 2^m * (Fintype.card X * b^m) := by rw [mul_pow]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (aux m le_rfl)

end Erdos571.LightPathCount
