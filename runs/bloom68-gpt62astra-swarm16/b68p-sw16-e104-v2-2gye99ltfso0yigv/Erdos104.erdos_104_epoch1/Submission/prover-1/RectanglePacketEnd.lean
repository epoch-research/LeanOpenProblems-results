import Submission.PacketReference
import Submission.FoldMatcherPacketTest
import Submission.FoldLimitSeries
noncomputable section
open Polynomial IntermediateField
open scoped IntermediateField PowerSeries
namespace Erdos104.RectanglePacketEnd
variable {k Ω R ι : Type*} [Field k] [Field Ω] [Algebra k Ω]
theorem positive_middle_swapBC {H : k[X][X][X]} (hp : 0 < H.natDegree) :
    ∃ l, 0 < ((FoldMatcher.swapBC k H).coeff l).natDegree := by
  classical
  let G := Bivariate.swap H
  change ∃ l, 0 < (G.coeff l).natDegree
  by_contra! hn
  have he : G = (G.map constantCoeff).map C := by
    apply Polynomial.ext
    intro l
    rw [coeff_map, coeff_map]
    exact eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero (hn l))
  have h := congrArg (Bivariate.swap (R := k[X])) he
  rw [Bivariate.swap_map_C, show Bivariate.swap G = H from Bivariate.swap_swap_apply H] at h
  exact hp.ne' (h ▸ natDegree_C _)
private abbrev packetField (k) [Field k] [Algebra k Ω] (w : Ω) (x : ι → Ω) :=
  adjoin k (insert w (Set.range x))
private def slot (w : Ω) (x : ι → Ω) (i : ι) : packetField k w x :=
  ⟨x i, subset_adjoin k _ (Set.mem_insert_of_mem _ (Set.mem_range_self i))⟩
private theorem unary_of_column {H : k[X][X][X]} (hir : Irreducible H)
    (hB : ∃ l, 0 < (H.coeff l).natDegree) (w : Ω) (x : ι → Ω) (t : ι → k)
    (hw : Transcendental k w) (hx : ∀ i, Transcendental k (x i))
    (hon : ∀ i, PacketProlong.eval3 (algebraMap k Ω) w (x i) (algebraMap k Ω (t i)) H = 0) :
    ∀ i (v : packetField k w x), IsAlgebraic k⟮slot (k := k) w x i⟯ v := by
  let V := packetField k w x
  let u : V := ⟨w, subset_adjoin k _ (Set.mem_insert _ _)⟩
  let z : ι → V := slot w x
  have gen : adjoin k (insert u (Set.range z)) = ⊤ := by
    apply lift_injective V
    rw [lift_adjoin, lift_top, Set.image_insert_eq, ← Set.range_comp]
    rfl
  refine PacketReference.unary_of_scalar_column H hir (.inr hB) u z t
    (fun h => hw (h.algHom V.val)) (fun i h => hx i (h.algHom V.val)) gen ?_
  intro i
  apply V.val.injective
  change V.val (FoldMatcher.eval3 _ u (z i) _ H) = V.val 0
  rw [FoldMatcher.map_eval3, AlgHom.commutes, map_zero]
  exact hon i
theorem packet_bound [CharZero k] [Field R] [Algebra k R] [IsAlgClosed R] [Fintype ι]
    {H : k[X][X][X]} (hir : Irreducible H) (d : ℕ) (hC : 0 < H.natDegree)
    (hB : ∃ l, 0 < (H.coeff l).natDegree) (hd : FoldLimit.Bounded d H)
    (a r s : Ω) (b c : ι → Ω) (b₀ c₀ : ι → k)
    (hon : ∀ i, PacketProlong.eval3 (algebraMap k Ω) a (b i) (c i) H = 0)
    (hrow : ∀ i, PacketProlong.eval3 (algebraMap k Ω) r (b i) (algebraMap k Ω (c₀ i)) H = 0)
    (hcol : ∀ i, PacketProlong.eval3 (algebraMap k Ω) s (algebraMap k Ω (b₀ i)) (c i) H = 0)
    (hr : Transcendental k r) (hs : Transcendental k s)
    (hb : ∀ i, Transcendental k (b i)) (hc : ∀ i, Transcendental k (c i))
    (binj : Function.Injective b) (j : ι) (hind : FoldMatcher.PairIndependent k (b j) (c j))
    (A B C : R⟦X⟧) (flags : FoldLimit.FoldFlags H A B C) : Fintype.card ι ≤ 2*d*d := by
  have hV := unary_of_column hir hB r b c₀ hr hb hrow
  have hW := unary_of_column (hir.map (FoldMatcher.swapBC k)) (positive_middle_swapBC hC)
    s c b₀ hs hc (fun i => (RingHom.congr_fun
      (FoldMatcher.eval3_swapBC (algebraMap k Ω) s (algebraMap k Ω (b₀ i)) (c i)) H).trans (hcol i))
  exact FoldMatcherPacketTest.packet_bound hir d hC hd.1 hd.2.1
    (insert r (Set.range b)) (insert s (Set.range c)) (slot r b) (slot s c) j a hon hind
    (hV j) (hW j) (fun _ _ h => binj (congrArg Subtype.val h)) (fun i => hW i (slot s c j))
    A B C flags.onSurface flags.transA flags.transB flags.transC flags.velA flags.velB flags.velC
end Erdos104.RectanglePacketEnd
