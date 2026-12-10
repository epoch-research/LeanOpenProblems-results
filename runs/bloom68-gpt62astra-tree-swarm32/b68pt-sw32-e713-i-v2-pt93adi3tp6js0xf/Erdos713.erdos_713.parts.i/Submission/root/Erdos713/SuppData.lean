import Submission.Erdos713.SuppHeat
import Submission.Erdos713.RegularInputs
import Submission.Erdos713.HubTemplate

/-! Constructing the bounded cover, port sample, and normalized adjacency for the fine test. -/
namespace Erdos713.BoolNet
open SimpleGraph E713 Wedge E713.Pattern Finset
open scoped Classical
noncomputable section
variable {V W : Type*} [Fintype V] [Fintype W]

lemma bounded_of_free {D : SimpleGraph V} {G : SimpleGraph W} (ι : V ↪ W)
    (h : ∀ ⦃x y⦄, D.Adj x y → G.Adj (ι x) (ι y)) {s r : ℕ} (hs : LinkFree G s) (hr : 4*s ≤ r) :
    HasBoundedCovers D r := by
  intro a u hau
  obtain ⟨C,hC,hcover⟩ := link_cover D (fun x y hxy b => hs _ _ (h hxy) (imp_link_map ι h b)) hau
  refine ⟨C,C,by omega,?_⟩
  rintro b v ⟨hba,hvu,hub,hbv,hva⟩
  exact (hcover v b hva.symm hbv.symm hub hvu hba).symm

lemma heat_eq (D : SimpleGraph V) (Δ : ℝ) : adjM D Δ = Kernel.S D Δ := by
  ext x y
  rw [Kernel.S_apply]
  simp [adjM,adjWeight,ind]; split <;> simp_all

lemma scaled_support_heat {D : SimpleGraph V} {G : SimpleGraph W} (ι : V ↪ W)
    (h : ∀ ⦃x y⦄, D.Adj x y → G.Adj (ι x) (ι y)) {s} (hs : LinkFree G s) {Δ C : ℝ}
    (hΔ : 0 < Δ) (hD : ∀ x, (D.degree x:ℝ) ≤ Δ) (hscale : (Fintype.card V:ℝ)*(4*(s:ℝ)+2)/Δ^2 ≤ C) :
    ∀ (L : ℕ), 4 ≤ L → ∀ x y, Fintype.card V*(adjM D Δ ^ L) x y ≤ C := by
  intro L hL x y
  rw [heat_eq]
  calc _ ≤ Fintype.card V * ((4*(s:ℝ)+2)/Δ^2) := by gcongr; exact support_heat ι h hs hΔ hD L hL x y
       _ = _ := (mul_div_assoc ..).symm
       _ ≤ _ := hscale

/-- Threshold for the samples of edges used in the equality and role books. -/
def certLen (F : Pattern) (k t : ℕ) := 2*(t+1)+1+Fintype.card (Core F k)

def richCert {D : SimpleGraph V} {G : SimpleGraph W} (ι : V ↪ W) {q} (h : ∀ x y, D.Adj x y → HasLink G q (ι x) (ι y))
    (x y : V) (hxy : D.Adj x y) : LinkConfig G q (ι x) (ι y) := Classical.choice (h x y hxy)

def pool (D : SimpleGraph V) (ι : V ↪ W) (x : V) : Finset W := (D.neighborFinset x).map ι

lemma pool_subset {D : SimpleGraph V} {G : SimpleGraph W} (ι : V ↪ W)
    (h : ∀ ⦃x y⦄, D.Adj x y → G.Adj (ι x) (ι y)) (x) : pool D ι x ⊆ G.neighborFinset (ι x) := by
  intro y hy
  obtain ⟨a,ha,rfl⟩ := mem_map.mp hy
  exact (G.mem_neighborFinset ..).mpr (h ((D.mem_neighborFinset ..).mp ha))

lemma pool_card (D : SimpleGraph V) (ι : V ↪ W) (x) : (pool D ι x).card = D.degree x := by simp [pool]
end
end Erdos713.BoolNet
