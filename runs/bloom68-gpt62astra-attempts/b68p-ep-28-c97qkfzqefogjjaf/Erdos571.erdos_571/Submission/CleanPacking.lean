import Submission.CleanCount

namespace E571.Cleaning
open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {W : Type} {l : ℕ}

def Apart (p q : Vec W l) : Prop :=
  ∀ i j, i ≠ 0 → i ≠ Fin.last l → p i ≠ q j

/-- For simple paths with common endpoints, the one-sided condition in `Rich` is symmetric. -/
theorem apart_flip {p q : Vec W l} (e₀ : p 0 = q 0) (e₁ : p (Fin.last l) = q (Fin.last l))
    (hq : Function.Injective q) (h : Apart p q) : Apart q p := by
  intro i j hi hi' he
  by_cases hj : j = 0
  · subst j; exact hi (hq (he.trans e₀))
  by_cases hj' : j = Fin.last l
  · subst j; exact hi' (hq (he.trans e₁))
  exact h j i hj hj' he.symm

/-- Greedy packing. Each previously chosen vertex and each internal position
of the new path rule out at most `C` candidates. -/
theorem rich_of_many (G : SimpleGraph W) {M C : ℕ} (x y : W) (s : Finset (Vec W l))
    (hs : ∀ p ∈ s, IsPath G p ∧ p 0 = x ∧ p (Fin.last l) = y)
    (hb : ∀ (i : Fin (l+1)), i ≠ 0 → i ≠ Fin.last l → ∀ z, (s.filter (fun p => p i = z)).card ≤ C)
    (hm : M * ((l+1)*(l+1)) * C < s.card) : Rich G l M x y := by
  have next (m : ℕ) (hle : m ≤ M) (f : Fin m → Vec W l) :
      ∃ p ∈ s, ∀ a, Apart p (f a) := by
    let cover (u : Fin m × Fin (l+1) × Fin (l+1)) :=
      if u.2.1 ≠ 0 ∧ u.2.1 ≠ Fin.last l then s.filter (fun p => p u.2.1 = f u.1 u.2.2) else ∅
    by_contra hn
    have he : ∀ p ∈ s, ∃ u, p ∈ cover u := by
      intro p hp; by_contra! h
      apply hn; refine ⟨p,hp,?_⟩
      intro a i j hi hi' e
      exact h ⟨a,i,j⟩ (by simp [cover,hi,hi',hp,e])
    have hc (u) : (cover u).card ≤ C := by
      dsimp only [cover]; split_ifs with h
      · exact hb u.2.1 h.1 h.2 _
      · simp
    have bound := card_cover s cover C he hc
    simp only [Fintype.card_prod,Fintype.card_fin] at bound
    exact hm.not_ge (bound.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hle)))
  have pack (m : ℕ) (hle : m ≤ M) : ∃ f : Fin m → Vec W l,
      (∀ a, f a ∈ s) ∧ ∀ a b, a ≠ b → Apart (f a) (f b) := by
    induction m with
    | zero => exact ⟨Fin.elim0, fun a => a.elim0, fun a => a.elim0⟩
    | succ m ih =>
      obtain ⟨f,hf,hsep⟩ := ih (by omega)
      obtain ⟨p,hp,hnew⟩ := next m (by omega) f
      refine ⟨Fin.cons p f, Fin.forall_fin_succ.mpr ⟨by simpa using hp,fun a => by simpa using hf a⟩,?_⟩
      intro a; induction a using Fin.cases with
      | zero =>
        intro b; induction b using Fin.cases with
        | zero => simp
        | succ b => intro _; simpa using hnew b
      | succ a =>
        intro b; induction b using Fin.cases with
        | zero =>
          intro _
          have hp' := hs p hp
          have ha' := hs (f a) (hf a)
          simpa using apart_flip (hp'.2.1.trans ha'.2.1.symm) (hp'.2.2.trans ha'.2.2.symm) ha'.1.1 (hnew a)
        | succ b => intro hab; simpa using hsep a b (fun he => hab (congrArg Fin.succ he))
  obtain ⟨f,hf,hsep⟩ := pack M le_rfl
  exact ⟨f, fun a => hs (f a) (hf a), hsep⟩

end
end E571.Cleaning
