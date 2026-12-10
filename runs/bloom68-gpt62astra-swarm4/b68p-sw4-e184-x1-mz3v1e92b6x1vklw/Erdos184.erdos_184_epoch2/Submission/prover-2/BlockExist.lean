import Submission.BlockPartition
import Submission.BlockPorts
import Submission.BlockHit
import Submission.BlockLayers
import Submission.BlockRouter

/-! Assembly of disjoint robust blocks and a common protected router reservoir. -/
open SimpleGraph Finset
namespace Erdos184.Blocks
set_option exponentiation.threshold 40000
open scoped Classical

variable {V : Type*} [Fintype V]

/-- At integer scale `L`, all but few vertices of an almost-linearly dense graph admit
short-path routers in disjoint blocks, with one common small buffer. -/
theorem exists_robustData (G : SimpleGraph V) (L : ℕ) (hL : 10 ≤ L)
    (hn : Fintype.card V ≤ L^10001) (hdeg : ∀ v, L^9999 ≤ G.degree v) :
    Nonempty (RobustData G L) := by
  classical
  have htwo : 2 ≤ L := by omega
  have hpos : 0 < L := by omega
  obtain ⟨parts, hdisj, hcount, hmissing, hparts⟩ := exists_cutDense_blocks G L htwo hn hdeg
  obtain ⟨W,hW,hports⟩ := exists_ports_classical G L htwo hn parts hcount
  let lay (D : parts) (x : (D.val : Finset V)) : Layers G L D.val x :=
    Classical.choice <| exists_layers G htwo hn (hparts D D.prop).1 (hparts D D.prop).2 x x.prop
  let I := (D : parts) × (D.val × D.val)
  let raw : I → Finset V := fun ⟨D,x,y⟩ ↦ if 1 < (lay D x).dep y then
    layerSet G D.val (lay D x).dep y else D.val.filter (G.Adj y)
  let req : I → Finset V := fun i ↦ raw i \ W
  let S := univ.image req
  have hsize (i : I) : L^9890 ≤ (raw i).card := by
    rcases i with ⟨D,x,y⟩
    dsimp only [raw]
    split_ifs with h
    · exact (lay D x).descent y y.prop h
    · exact cutDense_neighbors G htwo (hparts D.val D.prop).1 (hparts D.val D.prop).2 y y.prop
  have hsc : S.card ≤ L^30010 := by
    calc S.card ≤ Fintype.card I := (Finset.card_image_le).trans Finset.card_univ.le
         _ = ∑ D : parts, D.val.card * D.val.card := by simp [I, Fintype.card_sigma, Fintype.card_prod]
         _ ≤ ∑ _D : parts, L^10001 * L^10001 := by
           apply Finset.sum_le_sum; intro D _
           exact Nat.mul_le_mul ((card_le_univ _).trans hn) ((card_le_univ _).trans hn)
         _ = parts.card * L^(10001+10001) := by
           rw [pow_add]
           simp
         _ ≤ L^4 * L^(10001+10001) := Nat.mul_le_mul_right _ hcount
         _ = L^(4+(10001+10001)) := (pow_add L _ _).symm
         _ ≤ L^30010 := Nat.pow_le_pow_right hpos (by decide : 4+(10001+10001) ≤ 30010)
  have hdiff : L^9889 + L^9720 ≤ L^9890 := calc
    _ ≤ L^9889 + L^9889 := Nat.add_le_add_left (Nat.pow_le_pow_right hpos (by decide)) _
    _ = L^9889 * 2 := (Nat.mul_two _).symm
    _ ≤ L^9889 * L := Nat.mul_le_mul_left _ htwo
    _ = L^9890 := (pow_succ L 9889).symm
  have hsize' : ∀ A ∈ S, L^9889 ≤ A.card := by
    intro A hA; obtain ⟨i, _, rfl⟩ := mem_image.mp hA
    have ha : (raw i).card ≤ (req i).card + W.card := card_le_card_sdiff_add_card
    have := hsize i; omega
  have hdis : ∀ A ∈ S, Disjoint W A := by
    intro A hA; obtain ⟨i, _, rfl⟩ := mem_image.mp hA
    exact disjoint_sdiff_self_right
  obtain ⟨R,hRW,hR,hgood⟩ := exists_hit_buffer L htwo hn S hsc hsize' W hdis
  have hit (i : I) : L^9700 ≤ (raw i ∩ R).card :=
    (hgood _ <| mem_image_of_mem req (mem_univ i)).trans (card_le_card
      (inter_subset_inter_right (sdiff_subset : req i ⊆ raw i)))
  refine ⟨⟨parts,hdisj,hcount,hmissing,R,W,hRW,hR,hW,?_,hports⟩⟩
  intro D hD
  let d : parts := ⟨D,hD⟩
  apply router_of_layers G hL (fun x hx ↦ lay d ⟨x,hx⟩)
  · intro y hy
    let y' : d.val := ⟨y,hy⟩
    have h := hit ⟨d,y',y'⟩
    dsimp only [raw] at h
    rw [if_neg (by rw [(lay d y').root]; decide)] at h
    exact h
  · intro x hx y hy hh
    let x' : d.val := ⟨x,hx⟩
    let y' : d.val := ⟨y,hy⟩
    have h := hit ⟨d,x',y'⟩
    dsimp only [raw] at h
    rwa [if_pos hh] at h

end Erdos184.Blocks
