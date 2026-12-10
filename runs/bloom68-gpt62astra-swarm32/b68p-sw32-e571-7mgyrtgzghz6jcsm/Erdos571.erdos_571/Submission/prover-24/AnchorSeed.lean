import Submission.SeedTree
import Submission.LowerGraph

/-! # Seed template for the anchored subdivision recursion -/

open SimpleGraph Filter Asymptotics
namespace Erdos571

/-- A length-two path whose first endpoint (`.inl ()`) is rooted. Its free
vertices are indexed by `Bool`, with `false` the interior vertex. -/
def anchorSeed : SimpleGraph (Unit ⊕ Bool) := starGraph (.inr false)

instance : DecidableRel anchorSeed.Adj := inferInstanceAs (DecidableRel (starGraph _).Adj)

def seedColor : Unit ⊕ Bool → Bool := Sum.elim (fun _ ↦ true) id

theorem seedColor_ne {x y : Unit ⊕ Bool} (h : anchorSeed.Adj x y) : seedColor x ≠ seedColor y := by
  rcases x with ⟨⟩|(_|_) <;> rcases y with ⟨⟩|(_|_) <;> simp_all [anchorSeed,seedColor]

theorem seed_connected : anchorSeed.Connected := connected_starGraph _

theorem seed_root_indep (r s : Unit) : ¬ anchorSeed.Adj (.inl r) (.inl s) := by simp [anchorSeed]

theorem seed_internal_edge : ∃ u v : Bool, anchorSeed.Adj (.inr u) (.inr v) := by
  exact ⟨false, true, by simp [anchorSeed]⟩

theorem seed_card_edge : Nat.card anchorSeed.edgeSet = 2 := by
  rw [Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet]
  decide

def seedLevel {I : Type*} : PowV Unit Bool I → ℕ
  | .inl _ => 0
  | .inr (_,false) => 1
  | .inr (_,true) => 2

def powerSeedParentOrder (I : Type*) : ParentOrder (rootedPower anchorSeed I) where
  level := seedLevel
  ne_level := by
    rintro (⟨⟩ | ⟨i,(_|_)⟩) (⟨⟩ | ⟨j,(_|_)⟩) h <;>
      simp_all [seedLevel, rootedPower, forgetPetal, anchorSeed]
  parent_unique := by
    rintro (⟨⟩|⟨i,(_|_)⟩) (⟨⟩|⟨j,(_|_)⟩) (⟨⟩|⟨k,(_|_)⟩) hx hy lx ly <;>
      simp_all [seedLevel, rootedPower, forgetPetal, anchorSeed]

theorem seed_uniform_upper (t : ℕ) : ∃ A : ℝ, ∀ n : ℕ,
    (extremalNumber n (rootedPower anchorSeed (Fin t)) : ℝ) ≤ A*(n:ℝ)^(1 + ((0:ℚ):ℝ)) := by
  refine ⟨Fintype.card (PowV Unit Bool (Fin t)), fun n ↦ ?_⟩
  simp only [Rat.cast_zero, add_zero, Real.rpow_one]
  exact_mod_cast (powerSeedParentOrder (Fin t)).extremalNumber_le n

end Erdos571
