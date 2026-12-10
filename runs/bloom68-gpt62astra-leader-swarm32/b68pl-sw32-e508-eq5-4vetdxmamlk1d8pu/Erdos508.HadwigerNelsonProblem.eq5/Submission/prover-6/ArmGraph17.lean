import Mathlib

/-! # Acyclicity of the continuum-overlap graph at a five-hue centre -/
namespace HN.ArmReroute
open Set SimpleGraph
variable {X Y V : Type*} [MetricSpace X] [MetricSpace Y]

/-- A compact nondegenerate continuum based at `x` inside `S`. -/
def Arm (S : Set X) (x : X) : Prop :=
  ∃ A : Set X, IsCompact A ∧ IsPreconnected A ∧ x ∈ A ∧ (∃ y ∈ A, y ≠ x) ∧ A ⊆ S

/-- A nondegenerate connected compact arm at `p` inside both carriers. This is
 definitionally the condition `Grid6.PairArm`, without any dependence on grids. -/
abbrev PairAt (p : X) (A B : Set X) : Prop := Arm (A ∩ B) p

/-- The overlap graph detects genuine continuum arms, not just closure of
 two-label sites near `p`. -/
def armGraph (F : V → Set X) (p : X) : SimpleGraph V where
  Adj i j := i ≠ j ∧ Arm (F i ∩ F j) p
  symm.symm i j h := by
    refine ⟨h.1.symm, ?_⟩
    simpa [Set.inter_comm] using h.2
  loopless.irrefl i h := h.1 rfl

/-- `ArmCycle` is definitionally the predicate `Grid6.HasHueArms` on ambient hues. -/
def ArmCycle (n : ℕ) [NeZero n] (U : Fin 5 → Set Y) (p : Y) : Prop :=
  ∃ v : Fin n ↪ Fin 5, ∀ i, PairAt p (U (v i)) (U (v (i+1)))

lemma PairAt.root {p : X} {A B : Set X} (h : PairAt p A B) : p ∈ A := by
  obtain ⟨_,_,_,hp,_,hS⟩ := h
  exact (hS hp).1

lemma PairAt.map {p : X} {F G : Set X} {U V : Set Y} (h : PairAt p F G)
    {f : X → Y} (hc : Continuous f) (hi : Function.Injective f)
    (hFU : F ⊆ f ⁻¹' U) (hGV : G ⊆ f ⁻¹' V) : PairAt (f p) U V := by
  obtain ⟨K,hK,hcon,hp,⟨q,hq,hqp⟩,hKG⟩ := h
  refine ⟨f '' K,hK.image hc,hcon.image _ hc.continuousOn,mem_image_of_mem _ hp,
    ⟨f q,mem_image_of_mem _ hq,fun he ↦ hqp (hi he)⟩,?_⟩
  rintro _ ⟨x,hx,rfl⟩; exact ⟨hFU (hKG hx).1,hGV (hKG hx).2⟩

/-- A cycle of small fragments at `p` gives a cycle of genuine ambient hue arms,
 of length either 3 or 4; a fifth hue is absent at the root. Here `f` may be
 the inclusion of a compact square into the plane. -/
theorem cycle_of_armGraph (F : V → Set X) (p : X) (col : V → Fin 5) (U : Fin 5 → Set Y)
    {f : X → Y} (hfc : Continuous f) (hfi : Function.Injective f)
    (hmap : ∀ a, F a ⊆ f ⁻¹' U (col a))
    (hinj : InjOn col {a | p ∈ F a}) (hMiss : ∃ i, f p ∉ U i) (hnot : ¬ (armGraph F p).IsAcyclic) :
    ArmCycle 3 U (f p) ∨ ArmCycle 4 U (f p) := by
  classical
  rw [isAcyclic_iff_free_cycleGraph] at hnot
  push Not at hnot
  obtain ⟨n,hn,⟨d⟩⟩ := hnot
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hn
  replace hk : n = k+3 := by omega
  subst n
  let _ : NeZero (k+3) := ⟨by omega⟩
  have arm (i : Fin (k+3)) : PairAt p (F (d i)) (F (d (i+1))) := by
    have hg : (cycleGraph (k+3)).Adj i (i+1) := cycleGraph_adj.mpr (.inr (by simp))
    obtain ⟨_,h⟩ := d.toHom.map_rel' hg
    exact h
  let u : Fin (k+3) ↪ Fin 5 := ⟨col ∘ d,fun a b h ↦ d.injective (hinj (arm a).root (arm b).root h)⟩
  have arm' (i : Fin (k+3)) : PairAt (f p) (U (u i)) (U (u (i+1))) :=
    (arm i).map hfc hfi (hmap _) (hmap _)
  obtain ⟨m,hm⟩ := hMiss
  let z (i : Fin (k+3)) : {h : Fin 5 // h ≠ m} := ⟨u i,fun h ↦ hm (h ▸ (arm' i).root)⟩
  have hb := Fintype.card_le_of_injective z (fun i j h ↦ u.injective (congrArg Subtype.val h))
  rw [Fintype.card_fin, Fintype.card_subtype_compl (· = m)] at hb
  simp at hb
  obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  · exact Or.inl ⟨u,arm'⟩
  · exact Or.inr ⟨u,arm'⟩

/-- The geometric obstruction to 3/4 arms implies acyclicity on the fragments,
 which need only be disjoint for distinct tags of the same original hue. -/
theorem armGraph_acyclic {Q : Set Y} (F : V → Set Q) (p : Q) (col : V → Fin 5) (U : Fin 5 → Set Y)
    (hmap : ∀ a, F a ⊆ ((↑) : Q → Y) ⁻¹' U (col a))
    (hdis : ∀ a b, a ≠ b → col a = col b → Disjoint (F a) (F b))
    (hMiss : ∃ i, (p:Y) ∉ U i) (h3 : ¬ ArmCycle 3 U p.val) (h4 : ¬ ArmCycle 4 U p.val) :
    (armGraph F p).IsAcyclic := by
  by_contra h
  have hinj : InjOn col {a | p ∈ F a} := fun a ha b hb e ↦ by_contra
    (fun hn ↦ disjoint_left.mp (hdis a b hn e) ha hb)
  exact (cycle_of_armGraph F p col U continuous_subtype_val Subtype.val_injective hmap hinj hMiss h).elim h3 h4

end HN.ArmReroute
#print axioms HN.ArmReroute.armGraph_acyclic
