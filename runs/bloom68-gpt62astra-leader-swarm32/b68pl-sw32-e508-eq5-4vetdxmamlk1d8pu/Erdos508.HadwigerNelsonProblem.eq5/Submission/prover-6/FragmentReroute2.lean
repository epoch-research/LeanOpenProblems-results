import Submission.ArmReroute2
import Submission.ClipHonest17

namespace HN.ArmReroute
noncomputable section
open Set Metric
open HN.ForestFill (Δ)
open HN.ForestPatch (mask)
open HN.ClipHonest (graph triple)

private lemma triple_isClosed {X J : Type*} [TopologicalSpace X] [Finite J]
    (G : J → Set X) (hG : ∀ i, IsClosed (G i)) : IsClosed (triple G) := by
  classical
  let P (i j k : J) : Set X := if i ≠ j ∧ i ≠ k ∧ j ≠ k then G i ∩ G j ∩ G k else ∅
  have hP (i j k) : IsClosed (P i j k) := by
    dsimp [P]; split_ifs
    · exact ((hG i).inter (hG j)).inter (hG k)
    · exact isClosed_empty
  have h : triple G = ⋃ i, ⋃ j, ⋃ k, P i j k := by
    ext x; simp [triple,P,ite_and, and_assoc]
  rw [h]
  exact isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun j => isClosed_iUnion_of_finite (hP i j)

private lemma mask_pair_of_not_triple {J X : Type*} {G : J → Set X} {x : X}
    (hx : ∃ a, x ∈ G a) (ht : x ∉ triple G) : ∃ a b : J, {v | x ∈ G v} ⊆ {a,b} := by
  obtain ⟨a,ha⟩ := hx
  by_cases h : ∃ b, x ∈ G b ∧ a ≠ b
  · obtain ⟨b,hb,hab⟩ := h
    refine ⟨a,b,fun j hj => ?_⟩
    by_contra hn
    simp only [mem_insert_iff,mem_singleton_iff,not_or] at hn
    exact ht ⟨a,b,j,hab,(Ne.symm hn.1),(Ne.symm hn.2),ha,hb,hj⟩
  · refine ⟨a,a,fun j hj => Or.inl ?_⟩
    exact by_contra (fun he => h ⟨j,hj,Ne.symm he⟩)

/-- Small fragments on a compact window with finite honest-link singularities and
no cycles of three or four genuine arms admit global two-tag approximate weights. -/
theorem fragment_globalizer {Y V : Type*} [MetricSpace Y] [Fintype V] [Nonempty V]
    (Q : Set Y) (hQ : IsCompact Q) (G : Fin 5 → Set Y) (hG : ∀ i, IsClosed (G i))
    (F : V → Set Y) (hF : ∀ v, IsClosed (F v)) (hf : (⋃ v, F v) = Q)
    (col : V → Fin 5) (hfull : ∀ i, (⋃ j ∈ {j | col j = i}, F j) = Q ∩ G i)
    (hdis : ∀ a b, a ≠ b → col a = col b → Disjoint (F a) (F b))
    (hd : IsTotallyDisconnected (triple G)) (he : (Q ∩ {x | ¬(graph G x).IsAcyclic}).Finite)
    (hmiss : ∀ x ∈ Q, ∃ i, x ∉ G i) (h3 : ∀ x ∈ Q, ¬ArmCycle 3 G x) (h4 : ∀ x ∈ Q, ¬ArmCycle 4 G x)
    (ε : ℝ) (hε : 0 < ε) : ∃ g : Q → Δ V, Continuous g ∧
      (∀ x, ∃ a b : V, ∀ j, g x j ≠ 0 → j = a ∨ j = b) ∧
      ∀ x j, g x j ≠ 0 → x.val ∈ thickening ε (F j) := by
  classical
  let : CompactSpace Q := isCompact_iff_compactSpace.mp hQ
  let E := Q ∩ {x | ¬(graph G x).IsAcyclic}
  let : Finite E := he
  let p (u : E) : Q := ⟨u.val,u.prop.1⟩
  let A (v : V) : Set Q := Subtype.val ⁻¹' F v
  have hA (v : V) : IsClosed (A v) := (hF v).preimage continuous_subtype_val
  have cov (x : Q) : ∃ j, x ∈ A j := by
    have hx : x.val ∈ ⋃ j, F j := hf ▸ x.prop
    obtain ⟨j,hj⟩ := mem_iUnion.mp hx
    exact ⟨j,hj⟩
  have hmap (v : V) : A v ⊆ Subtype.val ⁻¹' G (col v) := by
    intro x hx
    have hu : x.val ∈ ⋃ j ∈ {j | col j = col v}, F j := mem_iUnion₂.mpr ⟨v,rfl,hx⟩
    exact (hfull _ ▸ hu : x.val ∈ Q ∩ G (col v)).2
  have hac (u : E) : (armGraph A (p u)).IsAcyclic :=
    armGraph_acyclic A (p u) col G hmap (fun a b hab he =>
      Disjoint.preimage Subtype.val (hdis a b hab he))
      (hmiss u.val u.prop.1) (h3 u.val u.prop.1) (h4 u.val u.prop.1)
  have hs (K : Set Q) (hK : IsClosed K) (hm : ∀ i, p i ∉ K) (δ : ℝ) (hδ : 0 < δ) :
      ∃ ω : K → Δ V, Continuous ω ∧ (∀ x, ∃ a b : V, ∀ j, ω x j ≠ 0 → j = a ∨ j = b) ∧
      ∀ x j, ω x j ≠ 0 → x.val ∈ thickening δ (A j) := by
    let : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
    let φ (x : K) : Y := x.val.val
    let S (a : V) : Set K := φ ⁻¹' F a
    have hφ : Continuous φ := continuous_subtype_val.comp continuous_subtype_val
    have hφi : Function.Injective φ := Subtype.val_injective.comp Subtype.val_injective
    have maskmap (x : K) : col '' {v | x ∈ S v} = {i | φ x ∈ G i} ∧ InjOn col {v | x ∈ S v} :=
      HN.ClipHonest.fragment_masks col Q hfull hdis (φ x) x.val.prop
    have hSd : IsTotallyDisconnected (triple S) := HN.ClipHonest.td_map hφ hφi col
      (fun x => (maskmap x).1) (fun x => (maskmap x).2) hd
    have hS (v : V) : IsClosed (S v) := (hF v).preimage hφ
    have covS (x : K) : ∃ i, x ∈ S i := cov x.val
    have hSg (x : K) : (HN.ForestPatch.honest S x).IsAcyclic := by
      change (graph S x).IsAcyclic
      apply HN.ClipHonest.acyclic_map hφ col hS (fun x => (maskmap x).1) (fun x => (maskmap x).2)
      by_contra h
      exact hm ⟨φ x, x.val.prop, h⟩ x.prop
    obtain ⟨ω,hω,hw,hnear⟩ := HN.ForestPatch.fill S hS covS (triple S)
      (triple_isClosed S hS).isCompact hSd (fun x hx => mask_pair_of_not_triple (covS x) hx)
      (fun x _ => hSg x) hδ
    refine ⟨ω,hω,hw,?_⟩
    intro x j hj
    obtain ⟨y,hy,hxy⟩ := mem_thickening_iff.mp (hnear x j hj)
    exact mem_thickening_iff.mpr ⟨y.val,hy,hxy⟩
  obtain ⟨g,hg,hw,hnear⟩ := globalize A hA cov p (fun i j hh => Subtype.ext (congrArg (fun x : Q => x.val) hh)) hac hs ε hε
  refine ⟨g,hg,hw,?_⟩
  intro x j hj
  obtain ⟨y,hy,hxy⟩ := mem_thickening_iff.mp (hnear x j hj)
  exact mem_thickening_iff.mpr ⟨y.val,hy,hxy⟩

end
end HN.ArmReroute
