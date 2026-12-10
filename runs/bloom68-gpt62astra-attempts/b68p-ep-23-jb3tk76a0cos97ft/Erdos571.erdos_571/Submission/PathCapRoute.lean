import Submission.PathCapPath

/-! # Internally avoiding simple paths and addition of fresh exterior edges -/
namespace E571.PathCap
open Finset SimpleGraph
variable {n j : ℕ} {H : Host n} {x y z : Fin n} {X X' : Finset (Fin n)}

/-- Endpoints themselves are allowed to be in `X`. -/
def Route (H : Host n) (j : ℕ) (x z : Fin n) (X : Finset (Fin n)) : Prop :=
  ∃ p : Path H j, p.pt 0 = x ∧ p.pt j = z ∧ ∀ i, 0 < i → i < j → p.pt i ∉ X

/-- The path can be chosen *after* the forbidden set is specified. -/
def Ample (H : Host n) (j budget : ℕ) (x z : Fin n) : Prop :=
  ∀ X : Finset (Fin n), #X ≤ budget → Route H j x z X

namespace Route
/-- The same API directly on the vertices of Mathlib's `pathGraph`. -/
theorem copy_iff : Route H j x z X ↔ ∃ p : (pathGraph (j+1)).Copy H.G,
    p 0 = x ∧ p (Fin.last j) = z ∧ ∀ i : Fin (j+1), i ≠ 0 → i ≠ Fin.last j → p i ∉ X := by
  constructor
  · rintro ⟨p,first,last,avoid⟩
    refine ⟨p,(p.pt_fin 0).symm.trans first,(p.pt_fin (Fin.last j)).symm.trans last,?_⟩
    intro i h₀ hj
    rw [← p.pt_fin i]; apply avoid
    · by_contra! hz; exact h₀ (Fin.ext (by change i.val = 0; omega))
    · by_contra! hz; exact hj (Fin.ext (by change i.val = j; omega))
  · rintro ⟨p,first,last,avoid⟩
    let q : Path H j := p
    refine ⟨q,(q.pt_fin 0).trans first,(q.pt_fin (Fin.last j)).trans last,?_⟩
    intro i h₀ hj
    let k : Fin (j+1) := ⟨i,by omega⟩
    change q.pt k.val ∉ X; rw [q.pt_fin]
    apply avoid k
    · intro he; exact h₀.ne' (congrArg Fin.val he)
    · intro he; exact hj.ne (congrArg Fin.val he)

lemma mono (h : Route H j x z X) (sub : X' ⊆ X) : Route H j x z X' := by
  obtain ⟨p,h₁,h₂,h₃⟩ := h; exact ⟨p,h₁,h₂,fun i hi hi' hx => h₃ i hi hi' (sub hx)⟩

lemma reverse (h : Route H j x z X) : Route H j z x X := by
  obtain ⟨p,h₁,h₂,h₃⟩ := h
  refine ⟨p.reverse,by simpa only [Path.reverse_pt _ (Nat.zero_le _),Nat.sub_zero] using h₂,
    by simpa only [Path.reverse_pt _ le_rfl,Nat.sub_self] using h₁,?_⟩
  intro i hi hi'; rw [Path.reverse_pt _ hi'.le]; apply h₃ <;> omega

/-- Retain a real first edge `y x`. `x` is now internal; `y` was forbidden
in the old interior and is different from its other end. -/
lemma cons (edge : H.G.Adj y x) (sep : y ≠ z) (hx : x ∉ X) (h : Route H j x z (insert y X)) :
    Route H (j+1) y z X := by
  obtain ⟨p,first,last,avoid⟩ := h
  have fresh (i : ℕ) (hi : i ≤ j) : y ≠ p.pt i := by
    by_cases h₀ : i = 0
    · simpa only [h₀,first] using edge.ne
    by_cases hj : i = j
    · simpa only [hj,last] using sep
    · intro e; apply avoid i (by omega) (by omega); exact mem_insert.mpr (Or.inl e.symm)
  let f : ℕ → Fin n | 0 => y | i+1 => p.pt i
  have inj : ∀ i ≤ j+1, ∀ k ≤ j+1, f i = f k → i = k := by
    rintro (_|i) hi (_|k) hk he
    · rfl
    · exact (fresh k (by omega) he).elim
    · exact (fresh i (by omega) he.symm).elim
    · exact congrArg Nat.succ (p.pt_inj (by omega) (by omega) he)
  have adj : ∀ i < j+1, H.G.Adj (f i) (f (i+1)) := by
    rintro (_|i) hi
    · simpa only [f,first] using edge
    · exact p.next i (by omega)
  refine ⟨Path.ofCoords f inj adj,Path.pt_ofCoords _ _ _ (Nat.zero_le _),
    (Path.pt_ofCoords _ _ _ le_rfl).trans last,?_⟩
  rintro (_|i) hi hi'
  · omega
  rw [Path.pt_ofCoords _ _ _ hi'.le]; change p.pt i ∉ X
  by_cases he : i = 0
  · simpa only [he,first] using hx
  · intro h; exact avoid i (by omega) (by omega) (mem_insert_of_mem h)

lemma snoc (edge : H.G.Adj z y) (sep : y ≠ x) (hz : z ∉ X) (h : Route H j x z (insert y X)) :
    Route H (j+1) x y X := (h.reverse.cons edge.symm sep hz).reverse

end Route
end E571.PathCap
