import Submission.FlagFresh713
import Submission.FlagTrim
import Submission.InvTrimCoarse

/-! Interface between the flag embedding, the spanning trim and the structural inverse.
In particular, `good` counts a union of partners (not their sum), and the clique
condition tests subsets of exactly five labels. -/

noncomputable section
namespace FlagInverse
open SimpleGraph Finset FlagGraph713 Inv713
open scoped Classical

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

theorem co_eq_freshPool (x y : V) : co G x y = freshPool G x y := by
  ext z; rw [mem_co, mem_freshPool]

theorem mates_eq_partners (L : ℕ) (x v : V) : mates G L x v = partners G L x v := by
  ext z; simp only [mates, mem_filter, mem_nb, hi, cd, co_eq_freshPool, mem_partners, ne_comm (a := x)]

theorem good_eq_goodRoots (k L s : ℕ) :
    good G L (cap k) s = goodRoots G L (pages k) s := by
  have eq (x : V) : (nb G x).filter (strong G L (cap k) x) = strongSpines G L (pages k) x := by
    ext v
    simp only [mem_filter, mem_nb, strong, mates_eq_partners, mem_strongSpines, pages, opposed]
  ext x; simp only [good, mem_filter, mem_univ, true_and, eq, mem_goodRoots]

theorem rich_iff_richClique (U : Finset V) (b : ℕ) (S : Finset V) :
    rich G U b 5 S ↔ RichClique G U b S := by
  unfold rich RichClique
  simp only [mem_powersetCard, and_imp, commonRoots]
  congr!

/-- The two clique hypotheses needed by the inverse, with no extra assumptions on
codegrees or intersections: they are consequences of freeness and the two trim caps. -/
theorem clique_obstructions {k L K D s b : ℕ} (th : FreshThresholds k L K D s b)
    (deg : G.maxDegree ≤ D) (lists : ∀ x v, G.Adj x v → h G L x v ≤ K) (free : (H k).Free G) :
    let U := good G L (cap k) s
    (∀ S : Finset V, S.card = cap k + 1 → ¬rich G U b 5 S) ∧
    (∀ Q R : Finset V, Q.card = cap k → R.card = cap k → rich G U b 5 Q → rich G U b 5 R →
      Q ≠ R → Disjoint Q R) := by
  have d (x : V) := (G.degree_le_maxDegree x).trans deg
  have p (x v : V) (hx : G.Adj x v) : (partners G L x v).card ≤ K := by
    simpa only [h, mates_eq_partners] using lists x v hx
  dsimp only
  simp only [rich_iff_richClique, good_eq_goodRoots]
  exact ⟨fun _ hs => not_rich_succ G th d p free hs,
    fun _ _ hQ hR hq hr ne => disjoint_rich_cap G th d p free hQ hR hq hr ne⟩

theorem mass_eq_trim : mass G = FlagTrim.mass G := rfl
theorem h_eq_trim (L : ℕ) (x v : V) : h G L x v = FlagTrim.h G L x v := rfl
theorem heavySum_eq_trim (L : ℕ) : heavySum G L = FlagTrim.heavySum G L := by
  rw [trim_heavySum_eq, FlagTrim.heavySum_eq_sum_h]; rfl

theorem lowSquares_eq_trim (L : ℕ) : lowSquares G L = FlagTrim.lowSquares G L := by
  unfold lowSquares FlagTrim.lowSquares
  congr 1

/-- The ordered count hypothesis has the same normalization in both modules. -/
theorem trimMoments_iff_counts (C : ℝ) :
    TrimMoments G (trimL (Fintype.card V)) C ↔ FlagTrim.Counts G C := by
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;>
    first
    | simpa only [heavySum_eq_trim, mass_eq_trim, trimL, FlagTrim.cutoff] using h₁
    | simpa only [lowSquares_eq_trim, mass_eq_trim, trimL, FlagTrim.cutoff] using h₂

end FlagInverse
