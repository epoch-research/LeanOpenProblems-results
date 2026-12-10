import Submission.LiftSelection

/-! Realize a clean path family as the anchored replacement of its own
branch-pair graph. The auxiliary vertices are just the used branch columns. -/

namespace E571.Lift
noncomputable section
open Finset SimpleGraph
open scoped Classical

variable {W : Type} {k : ℕ}

def col (T : Finset (Seq W (k+3))) (i : Fin ((k+3)+1)) : Finset W :=
  T.image fun p => p i

abbrev Vertices (T : Finset (Seq W (k+3))) := ↥(col T 1) ⊕ ↥(col T (penIdx k))

private def entry {T : Finset (Seq W (k+3))} (p : T) (i : Fin ((k+3)+1)) : col T i :=
  ⟨p.val i, mem_image_of_mem _ p.property⟩

private theorem col_spec {T : Finset (Seq W (k+3))} {i} (x : col T i) :
    ∃ p ∈ T, p i = x.val := mem_image.mp x.property

private def branchPat {T : Finset (Seq W (k+3))} {g} (h : Clean k T g) : Pat (Vertices T) T where
  l p := Sum.inl (entry p 1)
  r p := Sum.inr (entry p (penIdx k))
  side := Sum.elim (fun _ => false) (fun _ => true)
  sl _ := rfl
  sr _ := rfl
  uniq := by
    intro p q he
    have hl := Sum.inl.inj (congrArg Prod.fst he)
    have hr := Sum.inr.inj (congrArg Prod.snd he)
    exact Subtype.ext (h.pair_eq p.property q.property (congrArg Subtype.val hl) (congrArg Subtype.val hr))

/-- Read off the original host vertex of any slot in the auxiliary replacement. -/
private def read {T : Finset (Seq W (k+3))} (u v : W) : JV (Vertices T) T k → W
  | .inl false => u
  | .inl true => v
  | .inr (.inl (.inl x)) => x.val
  | .inr (.inl (.inr y)) => y.val
  | .inr (.inr (p,i)) => p.val (innerIdx i)

private def position {T : Finset (Seq W (k+3))} : JV (Vertices T) T k → ℕ
  | .inl false => 0
  | .inl true => k+3
  | .inr (.inl (.inl _)) => 1
  | .inr (.inl (.inr _)) => k+2
  | .inr (.inr (_,i)) => i.val+2

private theorem read_inj {T : Finset (Seq W (k+3))} {g} (h : Clean k T g) (u v : W)
    (hu : g u = 0) (hv : g v = Fin.last (k+3)) : Function.Injective (read (T := T) u v) := by
  have hcol {i} (x : col T i) : g x.val = i := by
    obtain ⟨p,hp,he⟩ := col_spec x
    rw [← he]; exact h.color p hp i
  have code (s : JV (Vertices T) T k) : (g (read u v s)).val = position s := by
    rcases s with ((_ | _) | ((x | y) | ⟨p,i⟩))
    · simp [read,position,hu]
    · simp [read,position,hv]
    · change (g x.val).val = 1
      rw [hcol]; exact Fin.val_one _
    · change (g y.val).val = k+2
      rw [hcol]; rfl
    · exact congrArg Fin.val (h.color _ p.property (innerIdx i))
  intro a b he
  have hij := (code a).symm.trans ((congrArg (fun w => (g w).val) he).trans (code b))
  rcases a with ((_ | _) | ((x | y) | ⟨p,i⟩)) <;> rcases b with ((_ | _) | ((x' | y') | ⟨q,j⟩)) <;>
    dsimp only [position] at hij
  case inr.inl.inl.inr.inl.inl => obtain rfl : x = x' := Subtype.ext he; rfl
  case inr.inl.inr.inr.inl.inr => obtain rfl : y = y' := Subtype.ext he; rfl
  case inr.inr.inr.inr =>
    obtain rfl : i = j := Fin.ext (by omega)
    obtain rfl : p = q := Subtype.ext (h.inner_eq p.property q.property _ he)
    rfl
  all_goals first | rfl | (exfalso; omega)

private theorem middle (p : Seq W (k+3)) :
    chain (p 1) (p (penIdx k)) (fun i => p (innerIdx i)) =
      (fun t : Fin (k+2) => p t.succ.castSucc) := by
  funext i
  cases i using Fin.cases with
  | zero => simp only [chain, Fin.cons_zero]; apply congrArg p; ext; simp
  | succ i =>
    cases i using Fin.lastCases with
    | last => simp only [chain, Fin.cons_succ, Fin.snoc_last]; rfl
    | cast i => simp only [chain, Fin.cons_succ, Fin.snoc_castSucc]; rfl

/-- Each selected path gives one edge of `Q`, and all of `J_k(Q)` is realized
simultaneously. Isolated unused vertices need not be added to either column. -/
theorem auxiliary [Fintype W] {T : Finset (Seq W (k+3))} {g} (hT : Clean k T g)
    {G : SimpleGraph W} {u v : W} {K d : ℕ} (hne : T.Nonempty)
    (hp : ∀ p ∈ T, Path G p ∧ p 0 = u ∧ p (Fin.last _) = v) (hd : bounds G K d) :
    ∃ Q : Pat (Vertices T) T, Q.JFound k G ∧ Fintype.card (Vertices T) ≤ (2*K)*d := by
  classical
  obtain ⟨p₀,h₀⟩ := hne
  have hu : g u = 0 := (hp p₀ h₀).2.1 ▸ hT.color p₀ h₀ 0
  have hv : g v = Fin.last (k+3) := (hp p₀ h₀).2.2 ▸ hT.color p₀ h₀ _
  have left (x : col T 1) : G.Adj u x.val := by
    obtain ⟨p,hpT,hx⟩ := col_spec x
    rw [← (hp p hpT).2.1, ← hx]
    have he := (hp p hpT).1.2 0
    have hi : (0 : Fin (k+3)).succ = 1 := by ext; simp
    simpa only [hi, Fin.castSucc_zero] using he
  have right (y : col T (penIdx k)) : G.Adj v y.val := by
    obtain ⟨p,hpT,hy⟩ := col_spec y
    rw [← (hp p hpT).2.2, ← hy]
    exact ((hp p hpT).1.2 (Fin.last (k+2))).symm
  let Q := branchPat hT
  refine ⟨Q,⟨⟨read u v,read_inj hT u v hu hv⟩,?_,?_⟩,?_⟩
  · rintro (x | y)
    · exact left x
    · exact right y
  · intro e i
    have he : (read u v ∘ Q.jPath k e) = (fun t : Fin (k+2) => e.val t.succ.castSucc) := by
      unfold Pat.jPath chain
      rw [Fin.comp_cons, Fin.comp_snoc]
      exact middle e.val
    change G.Adj ((read u v ∘ Q.jPath k e) i.castSucc) ((read u v ∘ Q.jPath k e) i.succ)
    rw [he]; exact (hp _ e.property).1.2 i.succ.castSucc
  · have bound {a : W} {i} (hall : ∀ x : col T i, G.Adj a x.val) : (col T i).card ≤ K*d := by
      refine (card_le_card (t := G.neighborFinset a) ?_).trans (hd a).2
      intro x hx; exact (G.mem_neighborFinset ..).mpr (hall ⟨x,hx⟩)
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe, two_mul, Nat.add_mul]
    exact Nat.add_le_add (bound left) (bound right)

end
end E571.Lift
