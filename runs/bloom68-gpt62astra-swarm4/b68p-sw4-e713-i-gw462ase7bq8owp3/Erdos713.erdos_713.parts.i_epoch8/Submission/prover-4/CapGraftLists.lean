import Submission.CapGraftCore

/-! Disjoint private lists for a screen. Principal labels are explicitly removed
from hot lists: they need not have been screened out of the hot halos. -/
namespace Cap713.Sample
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {n : ℕ} {G : Graph n} {R : Fin n → Fin n → Prop} {τ : ℝ} {assist : Fin n → Finset (Fin n)}

def Screen.privateList (cfg : Screen G R τ assist) : Piece → Finset (Fin n)
  | .points => univ.image cfg.pos
  | .stars => univ.image cfg.star
  | .cross k => crossHot (G:=G) cfg.pos τ k \ univ.image cfg.pos

lemma Screen.point_private (cfg : Screen G R τ assist) (p : Pos) : cfg.pos p ∈ cfg.privateList .points :=
  mem_image_of_mem _ (mem_univ _)
lemma Screen.star_private (cfg : Screen G R τ assist) (j : Fin 6) : cfg.star j ∈ cfg.privateList .stars :=
  mem_image_of_mem _ (mem_univ _)

lemma Screen.not_point_of_adj (cfg : Screen G R τ assist) {i : Pos} {v : Fin n}
    (h : G.Adj (cfg.pos i) v) : v ∉ cfg.privateList .points := by
  rintro hv
  obtain ⟨j,_,rfl⟩ := mem_image.mp hv
  exact cfg.badAdj i j h

lemma Screen.pool_private (cfg : Screen G R τ assist) {k : Pair ⊕ Tie} {v : Fin n}
    (h : v ∈ crossPool (G:=G) cfg.pos k) : v ∈ cfg.privateList (.cross k) :=
  mem_sdiff.mpr ⟨pool_sub_hot _ _ τ h,cfg.not_point_of_adj (mem_pool_iff.mp h).1⟩

lemma Screen.private_sep (cfg : Screen G R τ assist) (a b : Piece) (h : a ≠ b) :
    Disjoint (cfg.privateList a) (cfg.privateList b) := by
  have ps : Disjoint (cfg.privateList .points) (cfg.privateList .stars) := by
    apply Finset.disjoint_left.mpr
    intro v hp hs
    obtain ⟨p,_,rfl⟩ := mem_image.mp hp
    obtain ⟨j,_,he⟩ := mem_image.mp hs
    exact cfg.star_ne j p he
  have pc (k) : Disjoint (cfg.privateList .points) (cfg.privateList (.cross k)) :=
    Finset.disjoint_left.mpr (fun _ hp hc => (mem_sdiff.mp hc).2 hp)
  have sc (k) : Disjoint (cfg.privateList .stars) (cfg.privateList (.cross k)) := by
    apply Finset.disjoint_left.mpr; intro v hs hc
    obtain ⟨j,_,rfl⟩ := mem_image.mp hs
    exact cfg.outside _ _ j (mem_sdiff.mp hc).1
  rcases a with _|_|a <;> rcases b with _|_|b <;> try contradiction
  · exact ps
  · exact pc _
  · exact ps.symm
  · exact sc _
  · exact (pc _).symm
  · exact (sc _).symm
  · exact (cfg.crossSep (fun he => h (congrArg Piece.cross he))).mono sdiff_subset sdiff_subset

lemma Screen.helper_not_pool (cfg : Screen G R τ assist) {i : Ev} {z : Fin n}
    (hz : z ∈ assist (cfg.pos i.val)) (k : Pair ⊕ Tie) : z ∉ crossPool (G:=G) cfg.pos k :=
  fun hp => cfg.helper_nbr _ _ _ hz (mem_pool_iff.mp hp).2

end
end Cap713.Sample
