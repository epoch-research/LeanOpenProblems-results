import Submission.E713.PTFWalk

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! A canonical test: the distinguished outgoing arc is the reverse of arc 63.
Arcs 0 through 31 form the tested path; arcs 32 through 62 form the return path. -/
namespace Erdos713Partial.Prism.PTF

variable {X E : Type} (g : SymArcs X E)

def lo (i : Fin 32) : Ix := ⟨i.val, by omega⟩
def mid (i : Fin 31) : Ix := ⟨32 + i.val, by omega⟩

private theorem lo_step : ∀ i : Fin 31, lo i.castSucc + 1 = lo i.succ := by decide
private theorem mid_step : ∀ i : Fin 30, mid i.castSucc + 1 = mid i.succ := by decide

private theorem cut_positions (i : Ix) : (∃ j, i = lo j) ∨ (∃ j, i = mid j) ∨ i = 63 := by
  by_cases h : i.val < 32
  · exact Or.inl ⟨⟨i.val, h⟩, rfl⟩
  by_cases h' : i.val < 63
  · refine Or.inr (Or.inl ⟨⟨i.val - 32, by omega⟩, Fin.ext ?_⟩)
    dsimp [mid]; omega
  · exact Or.inr (Or.inr (Fin.ext (by change i.val = 63; omega)))

def firstW (f : Cycles g) : W g 31 (g.src (g.rev (f.1 63))) (g.src (f.1 32)) := by
  refine ⟨fun i ↦ f.1 (lo i), ?_, f.2 31, ?_⟩
  · exact (f.2 63).symm.trans (g.src_rev _).symm
  · intro i; simpa only [lo_step] using f.2 (lo i.castSucc)

def secondW (f : Cycles g) : W g 30 (g.src (f.1 32)) (g.dst (g.rev (f.1 63))) := by
  refine ⟨fun i ↦ f.1 (mid i), rfl, ?_, ?_⟩
  · exact (f.2 62).trans (g.dst_rev _).symm
  · intro i; simpa only [mid_step] using f.2 (mid i.castSucc)

variable (T : E → E → Prop) (k : Fin 32)

def Bad (f : Cycles g) : Prop := T (g.rev (f.1 63)) (f.1 (lo k))

noncomputable def U (x y : X) (e : E) := num (fun p : W g 31 x y ↦ T e (p.1 k))

private abbrev Pieces := Σ z : E × X,
  {p : W g 31 (g.src z.1) z.2 // T z.1 (p.1 k)} × W g 30 z.2 (g.dst z.1)

private def cut (a : {f : Cycles g // Bad g T k f}) : Pieces g T k :=
  ⟨(g.rev (a.1.1 63), g.src (a.1.1 32)), ⟨firstW g a.1, a.2⟩, secondW g a.1⟩

private theorem cut_injective : Function.Injective (cut g T k) := by
  intro a b h
  have he := congrArg (fun z : Pieces g T k ↦ z.1.1) h
  have hp := congrArg (fun z : Pieces g T k ↦ z.2.1.1.1) h
  have hq := congrArg (fun z : Pieces g T k ↦ z.2.2.1) h
  apply Subtype.ext; apply Subtype.ext; funext i
  rcases cut_positions i with ⟨j, rfl⟩ | ⟨j, rfl⟩ | rfl
  · exact congrFun hp j
  · exact congrFun hq j
  · exact g.rev.injective he

theorem cut_bound [Fintype X] [Fintype E] : num (Bad g T k) ≤
    ∑ z : E × X, U g T k (g.src z.1) z.2 z.1 * count g 30 z.2 (g.dst z.1) := by
  classical
  calc
    _ ≤ Nat.card (Pieces g T k) := Nat.card_le_card_of_injective _ (cut_injective g T k)
    _ = _ := by rw [Nat.card_sigma]; simp only [Nat.card_prod]; rfl

end Erdos713Partial.Prism.PTF
