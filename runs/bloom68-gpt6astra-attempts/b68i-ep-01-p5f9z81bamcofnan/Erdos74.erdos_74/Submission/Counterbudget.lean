import Submission.Repair
import Submission.Kernel
import Submission.Transfer

/-!
# A divergent counterbudget

A bounded-diameter obstruction has a uniformly bounded finite kernel. Taking a
slow inverse of these bounds forces the local cut condition of the repair
lemma, and therefore forces three-colorability. All subgraphs used here are
actual induced subgraphs, including after flattening vertex subtypes.
-/

open SimpleGraph Filter

namespace E74

/-- A uniform size threshold for all local obstructions with this cut budget. -/
def threshold (k : ℕ) : ℕ :=
  k + (Finset.range (2*k+2)).sup (fun m => kernelBound k (4*16^m))

lemma le_threshold (k : ℕ) : k ≤ threshold k := Nat.le_add_right _ _

lemma kernel_le_threshold (m : ℕ) :
    kernelBound (m/2) (4*16^m) ≤ threshold (m/2) := by
  have hm : m ∈ Finset.range (2*(m/2)+2) := Finset.mem_range.mpr (by omega)
  change kernelBound (m/2) (4*16^m) ≤
    m/2 + (Finset.range (2*(m/2)+2)).sup (fun j => kernelBound (m/2) (4*16^j))
  exact (Finset.le_sup (f := fun j => kernelBound (m/2) (4*16^j)) hm).trans
    (Nat.le_add_left _ _)

/-- The least cut budget whose finite-kernel threshold reaches the given order. -/
def counterbudget (n : ℕ) : ℕ :=
  Nat.find (show ∃ k, n ≤ threshold k from ⟨n, le_threshold n⟩)

lemma counterbudget_spec (n : ℕ) : n ≤ threshold (counterbudget n) := by
  unfold counterbudget
  exact Nat.find_spec (show ∃ k, n ≤ threshold k from ⟨n, le_threshold n⟩)

lemma counterbudget_le {n k : ℕ} (h : n ≤ threshold k) : counterbudget n ≤ k :=
  Nat.find_min' _ h

/-- This inverse remains divergent even though its thresholds grow very rapidly. -/
theorem counterbudget_tendsto : Tendsto counterbudget atTop atTop := by
  apply tendsto_atTop_atTop.mpr
  intro b
  refine ⟨(Finset.range b).sup threshold + 1, ?_⟩
  intro n hn
  by_contra h
  have hi : counterbudget n ∈ Finset.range b := Finset.mem_range.mpr (by omega)
  have he := Finset.le_sup (f := threshold) hi
  have hs := counterbudget_spec n
  omega

universe u v
variable {V : Type u} {T : Type v}

set_option backward.isDefEq.respectTransparency false in
/-- Intrinsic diameter of an induced closed graph ball. -/
lemma diamBound_cball (G : SimpleGraph V) (x : V) (r : ℕ) :
    DiamBound (G.induce (cball G x r)) (2*r) := by
  classical
  let center : cball G x r := ⟨x, by simp [cball]⟩
  have hrad (y : cball G x r) :
      (G.induce (cball G x r)).edist center y ≤ r := by
    obtain ⟨p, hp⟩ := Kernel.exists_short_walk y.property
    have hin : ∀ z ∈ p.support, z ∈ cball G x r := by
      intro z hz
      change G.edist x z ≤ r
      apply (p.takeUntil z hz).edist_le.trans
      exact_mod_cast (p.length_takeUntil_le_length hz).trans hp
    let q := p.induce (cball G x r) hin
    have hlen : q.length = p.length := by
      have he := congrArg (fun w => w.length) (p.map_induce hin)
      simpa only [q, Walk.length_map] using he
    apply q.edist_le.trans
    rw [hlen]
    exact_mod_cast hp
  intro a b
  calc
    (G.induce (cball G x r)).edist a b ≤
        (G.induce (cball G x r)).edist a center +
          (G.induce (cball G x r)).edist center b :=
      (G.induce (cball G x r)).edist_triangle
    _ ≤ (r : ℕ∞) + r := by
      apply add_le_add
      · simpa only [SimpleGraph.edist_comm] using hrad a
      · exact hrad b
    _ = (2*r : ℕ) := by simp [two_mul]

/-- The hereditary cut-budget property, stated using finite vertex sets. -/
def Profile (G : SimpleGraph V) (f : ℕ → ℕ) : Prop :=
  ∀ S : Finset V, CutBound (G.induce (S : Set V)) (f S.card)

/-- Pull the profile back through any injective adjacency-preserving map. -/
lemma profile_of_injective {G : SimpleGraph V} {H : SimpleGraph T} {f : ℕ → ℕ}
    (hH : Profile H f) (e : V → T) (hi : Function.Injective e)
    (ha : ∀ ⦃x y⦄, G.Adj x y → H.Adj (e x) (e y)) : Profile G f := by
  classical
  intro S
  let U := S.image e
  have hU : U.card = S.card := Finset.card_image_of_injective S hi
  let j : ↥(S : Set V) → ↥(U : Set T) :=
    fun x => ⟨e x.val, Finset.mem_image.mpr ⟨x.val, x.property, rfl⟩⟩
  have hj : Function.Injective j := by
    intro x y hxy
    exact Subtype.ext (hi (congrArg Subtype.val hxy))
  obtain ⟨d, hd⟩ := hH U
  refine ⟨d ∘ j, ?_⟩
  have hc := Repair.bad_card_le_map (G := G.induce (S : Set V))
    (H := H.induce (U : Set T)) j hj (fun {_ _} hxy => ha hxy) d
  exact hc.trans (by simpa only [hU] using hd)

lemma profile_induce {G : SimpleGraph V} {f : ℕ → ℕ} (h : Profile G f) (S : Set V) :
    Profile (G.induce S) f :=
  profile_of_injective h Subtype.val Subtype.val_injective (fun {_ _} hxy => hxy)

/-- The counterbudget forces the local small-cut condition on every finite graph. -/
theorem localSmall_of_counterbudget [Fintype V] (G : SimpleGraph V)
    (h : Profile G counterbudget) : LocalSmall G := by
  classical
  intro x m hm
  by_contra hn
  have hdiam : DiamBound (G.induce (cball G x (2*16^m))) (4*16^m) := by
    convert diamBound_cball G x (2*16^m) using 1; ring
  obtain ⟨S, hS, hbad⟩ := bounded_diameter_kernel
    (G.induce (cball G x (2*16^m))) (m/2) (4*16^m) hdiam hn
  obtain ⟨c, hc⟩ := profile_induce h (cball G x (2*16^m)) S
  apply hbad
  exact ⟨c, hc.trans (counterbudget_le (hS.trans (kernel_le_threshold m)))⟩

/-- Every graph with this hereditary divergent budget is three-colorable. -/
theorem colorable_of_counterbudget (G : SimpleGraph V)
    (h : Profile G counterbudget) : G.Colorable 3 := by
  classical
  apply colorable_of_forall_finset_induce G 3
  intro S
  exact colorable_of_localSmall _
    (localSmall_of_counterbudget _ (profile_induce h (S : Set V)))

end E74
