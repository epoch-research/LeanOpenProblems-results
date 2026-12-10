import Submission.Erdos713.KernelCap
import Submission.Erdos713.CompareLinks

/-! # Pointwise estimates on the rich-edge support -/
namespace Erdos713.BoolNet
open SimpleGraph E713 E713.Kernel Finset
open scoped Classical
variable {V W : Type*} [Fintype V]

/-- A link in a subgraph embeds in the ambient link. -/
lemma imp_link_map {D : SimpleGraph V} {G : SimpleGraph W} (ι : V ↪ W)
    (h : ∀ ⦃x y⦄, D.Adj x y → G.Adj (ι x) (ι y)) {n x y} :
    HasLink D n x y → HasLink G n (ι x) (ι y) := by
  rintro ⟨b⟩
  refine ⟨⟨_,_,ι.injective.comp b.injLeft,ι.injective.comp b.injRight,
    fun i j => ι.injective.ne (b.disj i j),fun i => h (b.ax i),fun i => h (b.edge i),
    fun i => h (b.ay i),fun i => ι.injective.ne (b.notY i),fun i => ι.injective.ne (b.notX i)⟩⟩

lemma support_heat {D : SimpleGraph V} {G : SimpleGraph W} (ι : V ↪ W)
    (h : ∀ ⦃x y⦄, D.Adj x y → G.Adj (ι x) (ι y)) {s} (hs : LinkFree G s) {Δ : ℝ}
    (hΔ : 0 < Δ) (hD : ∀ x, (D.degree x:ℝ) ≤ Δ) :
    ∀ (L : ℕ), 4 ≤ L → ∀ x y, (S D Δ ^ L) x y ≤ (4*(s:ℝ)+2)/Δ^2 := by
  apply bound D hΔ (Nat.cast_nonneg s) hD
  intro x y hxy
  obtain ⟨c,hlen,hcov⟩ := link_cover D (fun x y hab b => hs _ _ (h hab) (imp_link_map ι h b)) hxy
  have hb := card_earFinset_le_of_cover D x y c fun p hp => by
    obtain ⟨⟨h1,h2⟩,ne1,ne2,h3⟩ := mem_earF'.mp hp
    exact hcov _ _ h1 h3 h2 ne1 ne2
  have he : (earFinset D x y).card ≤ (2*s)*(D.degree x + D.degree y) :=
    hb.trans (Nat.mul_le_mul_right _ hlen)
  change ((earFinset D x y).card:ℝ) ≤ _
  exact_mod_cast he
end Erdos713.BoolNet
