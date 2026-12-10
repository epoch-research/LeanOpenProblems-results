import FormalConjecturesUtil
open Equiv.Perm Function
namespace Erdos184.Tools
theorem twoInvolutionsColor {D : Type*} [Finite D] (f g : Equiv.Perm D)
    (hf : Function.Involutive f) (hg : Function.Involutive g) (hfn : ∀ x, f x ≠ x) (hgn : ∀ x, g x ≠ x) :
    ∃ sign : D → Bool, (∀ x, sign (f x) ≠ sign x) ∧ (∀ x, sign (g x) ≠ sign x) := by
  classical
  let r := f * g
  have hn : ∀ (n : ℕ) (x : D), (r ^ n) x ≠ f x := by
    intro n
    induction n using Nat.twoStepInduction with
    | zero => simpa [eq_comm] using hfn
    | one => simpa [r, Equiv.Perm.mul_apply] using hgn
    | more n ih _ =>
      intro x h
      apply ih (r x)
      apply r.injective
      calc
        r ((r ^ n) (r x)) = (r ^ (n + 2)) x := by rw [pow_succ', pow_succ]; rfl
        _ = f x := h
        _ = r (f (r x)) := by simp [r, mul_apply, hf _, hg _]
  let orbit (x : D) : Quotient (SameCycle.setoid r) := Quotient.mk _ x
  have hone (x : D) : orbit (r x) = orbit x := Quotient.sound (SameCycle.rfl.apply_left)
  have hd (x : D) : orbit x ≠ orbit (f x) := by
    intro h
    have hsame : r.SameCycle x (f x) := Quotient.exact h
    obtain ⟨i, hi⟩ := hsame.exists_nat_pow_eq
    exact hn i x hi
  let : LinearOrder (Quotient (SameCycle.setoid r)) := (exists_wellFoundedLT _).choose
  let sign (x : D) := decide (orbit x < orbit (f x))
  have hflip (x : D) : sign (f x) ≠ sign x := by
    by_cases hh : orbit x < orbit (f x)
    · simp [sign, hf _, hh, not_lt.mpr hh.le]
    · simp [sign, hf _, hh, lt_of_le_of_ne (le_of_not_gt hh) (hd x).symm]
  refine ⟨sign, hflip, fun x ↦ ?_⟩
  have h1 : orbit (f (g x)) = orbit x := hone x
  have h2 : orbit (f x) = orbit (g x) := by simpa [r, mul_apply, hg _] using hone (g x)
  convert hflip x using 1
  simp [sign, hf _, h1, h2]
open SimpleGraph
noncomputable def orientedEdgeEquiv {V : Type*} (G : SimpleGraph V) (sign : G.Dart → Bool)
    (hrev : ∀ x, sign x.symm ≠ sign x) : {x : G.Dart // sign x = true} ≃ G.edgeSet :=
  Equiv.ofBijective (fun x ↦ ⟨x.1.edge, x.1.edge_mem⟩) <| by
    constructor
    · intro x y h
      have hxy := (dart_edge_eq_iff x.1 y.1).mp (congrArg Subtype.val h)
      rcases hxy with heq|heq
      · exact Subtype.ext heq
      · exact (hrev y.1 (Eq.trans (heq ▸ x.2) y.2.symm)).elim
    · rintro ⟨e, he⟩
      obtain ⟨v,w⟩ := e
      let x : G.Dart := ⟨(v,w), he⟩
      by_cases hx : sign x = true
      · exact ⟨⟨x, hx⟩, rfl⟩
      · have h := hrev x
        have h : sign x.symm = true := by cases ha : sign x.symm <;> cases hb : sign x <;> simp_all
        refine ⟨⟨x.symm, h⟩, Subtype.ext ?_⟩
        exact x.edge_symm
@[simp] theorem orientedEdgeEquiv_apply {V : Type*} (G : SimpleGraph V) (sign : G.Dart → Bool)
    (hrev : ∀ x, sign x.symm ≠ sign x) (x : {x : G.Dart // sign x = true}) :
    (orientedEdgeEquiv G sign hrev x).val = s(x.val.fst, x.val.snd) := rfl
end Erdos184.Tools
