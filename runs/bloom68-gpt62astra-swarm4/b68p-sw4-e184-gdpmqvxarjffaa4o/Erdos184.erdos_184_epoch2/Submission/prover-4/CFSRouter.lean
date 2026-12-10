import Submission.CFSTypes
import Submission.CFSRFamily

/-! # Routing in a robust graph using a small vertex sample -/

namespace EG.CFS

namespace RoutingProof

variable {V : Type*} [DecidableEq V]

/-- From a sufficiently well-sampled neighborhood of `v`, choose a vertex
outside `Z`, excluding used edges at both `v` and the root of the layers. -/
private theorem choose_free {E F : Finset (Sym2 V)} {X B T Z : Finset V} {r : ℕ}
    (hr : 4 ≤ r) (hF : ∀ z : V, deg F z ≤ r^70) (hZ : Z.card ≤ r^70)
    (root v : V) (hT : T ⊆ X) (hhit : r^81 ≤ (nbr E v T ∩ B).card) :
    ∃ w ∈ T, w ∈ B \ Z ∧ s(v,w) ∈ E \ F ∧ s(root,w) ∉ F := by
  classical
  let D := (Z ∪ nbr F root X) ∪ nbr F v X
  have hD : D.card ≤ 3 * r^70 := by
    have h₁ := Finset.card_union_le Z (nbr F root X)
    have h₂ := Finset.card_union_le (Z ∪ nbr F root X) (nbr F v X)
    have h₃ := (nbr_card_le_deg F root X).trans (hF root)
    have h₄ := (nbr_card_le_deg F v X).trans (hF v)
    dsimp [D]
    omega
  have hrpos : 0 < r := by omega
  have hgap : 3 * r^70 < r^81 := calc
    3 * r^70 < r * r^70 := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos hrpos)
    _ = r^71 := (pow_succ' r 70).symm
    _ ≤ _ := Nat.pow_le_pow_right hrpos (by decide)
  obtain ⟨w, hw, hwD⟩ := Finset.exists_mem_notMem_of_card_lt_card (hD.trans_lt (hgap.trans_le hhit))
  obtain ⟨hwN, hwB⟩ := Finset.mem_inter.mp hw
  obtain ⟨hwT, hE⟩ := mem_nbr.mp hwN
  have hn : (w ∉ Z ∧ w ∉ nbr F root X) ∧ w ∉ nbr F v X := by simpa [D, not_or, and_assoc] using hwD
  exact ⟨w, hwT, Finset.mem_sdiff.mpr ⟨hwB, hn.1.1⟩,
    Finset.mem_sdiff.mpr ⟨hE, fun hf ↦ hn.2 (mem_nbr.mpr ⟨hT hwT, hf⟩)⟩,
    fun hf ↦ hn.1.2 (mem_nbr.mpr ⟨hT hwT, hf⟩)⟩

private theorem prepend_line {a b t : V} {i : List V} {G : Finset (Sym2 V)}
    (hab : a ≠ b) (hat : a ≠ t) (hai : a ∉ i) (hN : (line b t i).Nodup)
    (he : s(a,b) ∈ G) (hE : pathEdges (line b t i) ⊆ G) :
    (line a t (b :: i)).Nodup ∧ pathEdges (line a t (b :: i)) ⊆ G := by
  change (a :: line b t i).Nodup ∧ insert s(a,b) (pathEdges (line b t i)) ⊆ G
  exact ⟨List.nodup_cons.mpr ⟨by simp [line, hab, hat, hai], hN⟩, Finset.insert_subset he hE⟩

/-- Descend to `root` from a safe sampled vertex. When `z` is already in the
preceding layer we recurse without taking an edge. Otherwise all subsequent
internal vertices are in that preceding layer, so none of them can repeat `z`. -/
private theorem descend {E F : Finset (Sym2 V)} {X B Z : Finset V} {root : V} {q K : ℕ}
    (hroot : root ∉ B)
    (hstep : ∀ k < K, ∀ z ∈ X, q ≤ (nbr E z (layer E X q root k)).card →
      ∃ w ∈ layer E X q root k, w ∈ B \ Z ∧ s(z,w) ∈ E \ F ∧ s(root,w) ∉ F)
    (k : ℕ) (hk : k ≤ K) (z : V) (hz : z ∈ layer E X q root k) (hzB : z ∈ B \ Z)
    (hzF : s(root,z) ∉ F) :
    ∃ i : List V, (∀ a ∈ i, a ∈ B \ Z ∧ a ∈ layer E X q root k) ∧ i.length ≤ k ∧
      (line z root i).Nodup ∧ pathEdges (line z root i) ⊆ E \ F := by
  induction k generalizing z with
  | zero =>
    have hne : z ≠ root := fun h ↦ hroot (h ▸ (Finset.mem_sdiff.mp hzB).1)
    have he : s(z,root) ∈ E \ F := Sym2.eq_swap ▸ Finset.mem_sdiff.mpr ⟨(mem_nbr.mp hz).2, hzF⟩
    exact ⟨[], by simp, by simp, by simpa [line] using hne, by simpa [line, pathEdges] using he⟩
  | succ k ih =>
    have hup := layer_le_succ E X q root k
    by_cases hzin : z ∈ layer E X q root k
    · obtain ⟨i, hi, hlen, hN, hE⟩ := ih (by omega) z hzin hzB hzF
      exact ⟨i, fun a ha ↦ ⟨(hi a ha).1, hup (hi a ha).2⟩, hlen.trans (Nat.le_succ k), hN, hE⟩
    have hnew := mem_newcomers.mp ((Finset.mem_union.mp hz).resolve_left hzin)
    obtain ⟨w, hwL, hwB, he, hwF⟩ := hstep k (by omega) z (Finset.mem_sdiff.mp hnew.1).1 hnew.2
    obtain ⟨i, hi, hlen, hN, hE⟩ := ih (by omega) w hwL hwB hwF
    refine ⟨w :: i, ?_, Nat.succ_le_succ hlen, prepend_line ?_ ?_ ?_ hN he hE⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | hai
      · exact ⟨hwB, hup hwL⟩
      · exact ⟨(hi a hai).1, hup (hi a hai).2⟩
    · exact fun h ↦ hzin (h ▸ hwL)
    · exact fun h ↦ hroot (h ▸ (Finset.mem_sdiff.mp hzB).1)
    · exact fun h ↦ hzin (hi z h).2

end RoutingProof

open RoutingProof in
/-- Robust cut expansion at scale `r^98` gives the routing input as soon as the
large-set sampler is available. The layers are centered at the destination `y`;
the first edge out of `x` enters the sample, even if `s(x,y)` is forbidden. -/
theorem routingInput_of_sampler {V : Type*} [DecidableEq V] :
    ∃ r₀ : ℕ, ∀ r ≥ r₀, Sampler V r → RoutingInput V r := by
  classical
  refine ⟨4, ?_⟩
  intro r hr hsamp E X _hsimple _hverts htwo hn hrob
  let K := r^5 + 1
  have hrpos : 0 < r := by omega
  have hlen : K+1 ≤ r^6 := length_budget hr
  have hK := ((Nat.le_succ K).trans hlen).trans (Nat.pow_le_pow_right hrpos (show 6 ≤ 100 by decide))
  have hd := robust_min_nbr htwo hrob
  obtain ⟨B, hBX, hB, hfullhit, hlayerhit⟩ := sample_layers hr hK hn hd hsamp
  refine ⟨B, hBX, ?_, ?_⟩
  · obtain ⟨z, hz⟩ := Finset.card_pos.mp (show 0 < X.card by omega)
    calc
      r * B.card ≤ r * r^95 := Nat.mul_le_mul_left _ hB
      _ = r^96 := (pow_succ' r 95).symm
      _ ≤ r^98 := Nat.pow_le_pow_right hrpos (by decide)
      _ ≤ (nbr E z X).card := hd z hz
      _ ≤ X.card := Finset.card_le_card (nbr_sub _ _ _)
  intro F hF Z hZ x hx y hy hxy
  obtain ⟨hxX, hxB⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨hyX, hyB⟩ := Finset.mem_sdiff.mp hy
  obtain ⟨w, hwX, hwB, hxw, hwF⟩ := choose_free hr hF hZ y x (Finset.Subset.refl X) (hfullhit x hxX)
  have hwL : w ∈ layer E X (r^93) y K := by rw [layer_full hr htwo hn hrob y hyX]; exact hwX
  have step (k : ℕ) (hk : k < K) (z : V) (hz : z ∈ X) (hq : r^93 ≤ (nbr E z (layer E X (r^93) y k)).card) :=
    choose_free hr hF hZ y z (layer_sub _ _ _ _ _) (hlayerhit y hyX k hk z hz hq)
  obtain ⟨i, hi, hbound, hN, hE⟩ := descend hyB step K le_rfl w hwL hwB hwF
  refine ⟨w :: i, ?_, (Nat.succ_le_succ hbound).trans hlen, prepend_line ?_ hxy ?_ hN hxw hE⟩
  · intro a ha
    rcases List.mem_cons.mp (List.mem_toFinset.mp ha) with rfl | hai
    · exact hwB
    · exact (hi a hai).1
  · exact fun h ↦ hxB (h ▸ (Finset.mem_sdiff.mp hwB).1)
  · exact fun h ↦ hxB (Finset.mem_sdiff.mp (hi x h).1).1

end EG.CFS
