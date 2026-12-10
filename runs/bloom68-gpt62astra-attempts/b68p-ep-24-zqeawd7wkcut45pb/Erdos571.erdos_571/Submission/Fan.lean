import Submission.Interfaces
import Submission.FanRouting

/-! # The fan lemma for anchored path replacements

The base slots remember both anchors, all wing vertices, and a separate center for each
right vertex. Only the left part of the wing appears in the final copy.
-/

namespace E571
noncomputable section
namespace Fan
open Fintype
open scoped Classical

variable {V E W : Type}

private abbrev Right (P : Pat V E) := {v : V // P.side v = true}
private abbrev Base (P : Pat V E) := (Bool ⊕ V) ⊕ Right P

private def branch (P : Pat V E) (v : V) : Base P :=
  if h : P.side v = true then .inr ⟨v,h⟩ else .inl (.inr v)

private def slots (P : Pat V E) (k : ℕ) : JV V E k ↪ Base P ⊕ E × Fin k where
  toFun
    | .inl b => .inl (.inl (.inl b))
    | .inr (.inl v) => .inl (branch P v)
    | .inr (.inr u) => .inr u
  inj' := by
    let undo : Base P ⊕ E × Fin k → JV V E k
      | .inl (.inl (.inl b)) => .inl b
      | .inl (.inl (.inr v)) => .inr (.inl v)
      | .inl (.inr v) => .inr (.inl v.1)
      | .inr u => .inr (.inr u)
    apply Function.LeftInverse.injective (g := undo)
    rintro (b | (v | u))
    · rfl
    · change undo (.inl (branch P v)) = _
      unfold branch; split <;> rfl
    · rfl

private theorem comp_chain {X Y : Type} {k : ℕ} (f : X → Y) (x y : X) (m : Fin k → X) :
    f ∘ chain x y m = chain (f x) (f y) (f ∘ m) := by rw [chain, Fin.comp_cons, Fin.comp_snoc, chain]

private theorem build [Fintype V] [Fintype E] [Fintype W] (P : Pat V E) (n b T : ℕ)
    (G : SimpleGraph W) (D : Core G (T+1)) (w : W) (wing : V ↪ W)
    (hw : ∀ v, G.Adj w (wing v)) (plugs : ∀ v y, y ∈ D.A → Plug G (n+1) T (wing v) y)
    (budget : card (Base P) + card E * (n+b) ≤ T) : P.JFound (n+b) G := by
  classical
  have hcard : card (Base P) = card (Bool ⊕ V) + card (Right P) := card_sum ..
  obtain ⟨f,hfalse,hwing,hcenter⟩ := seed (I := Right P) D b w wing hw (by omega)
  let l : E → Base P := fun e => .inl (.inr (P.l e))
  let r : E → Base P := fun e => .inr ⟨P.r e,P.sr e⟩
  obtain ⟨g,hg,hsteps⟩ := route D n b f l r (by
    intro e y hy; dsimp only [l]; rw [hwing]; exact plugs _ y hy)
    (fun e => (hcenter ⟨P.r e,P.sr e⟩).1) budget
  let out := (slots P (n+b)).trans g
  refine ⟨out, ?_, ?_⟩
  · intro v
    change G.Adj (g (.inl (.inl (.inl (P.side v))))) (g (.inl (branch P v)))
    simp only [hg]
    cases h : P.side v with
    | false => simpa [branch, h, hfalse, hwing] using hw v
    | true => simpa [branch, h] using (hcenter ⟨v,h⟩).2
  · intro e i
    have he : out ∘ P.jPath (n+b) e =
        chain (f (l e)) (f (r e)) (fun t => g (.inr (e,t))) := by
      unfold Pat.jPath; rw [comp_chain]
      change chain (g (.inl (branch P (P.l e)))) (g (.inl (branch P (P.r e))))
        (fun t => g (.inr (e,t))) = _
      simp [hg, branch, P.sl, P.sr, l, r]
    change G.Adj ((out ∘ P.jPath (n+b) e) i.castSucc) ((out ∘ P.jPath (n+b) e) i.succ)
    rw [he]; exact hsteps e i

end Fan

/-- Every rich wing over a sufficiently dense two-sided core contains the prescribed
anchored pattern, with `k` private internal vertices on each edge. -/
theorem fanLemma {V E : Type} [Fintype V] [Fintype E] (P : Pat V E) (k : ℕ) : FanLemma P k := by
  classical
  intro j hj hk
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le (show n ≤ k by omega)
  let T := Fintype.card (Fan.Base P) + Fintype.card E * (n+b)
  refine ⟨T+1, T, ?_⟩
  intro W inst G w wing D hw plugs
  exact Fan.build P n b T G D w wing hw plugs (Nat.le_refl T)

end
end E571
