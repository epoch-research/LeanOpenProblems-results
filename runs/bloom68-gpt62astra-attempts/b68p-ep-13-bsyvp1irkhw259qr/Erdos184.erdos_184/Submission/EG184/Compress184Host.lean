import Submission.EG184.Compress184Core
import Submission.EG184.Pure184Color

/-! Restriction and extension by isolated vertices; the incidence inventory. -/
open SimpleGraph
open scoped Classical
namespace EG184Work.Compress184
open Tolerant184
variable {V : Type*} [Fintype V]

abbrev inc (H : Finset V) : H ↪ V := Function.Embedding.subtype (· ∈ H)
abbrev block (G : SimpleGraph V) (H : Finset V) := (G.induce (H : Set V)).map (inc H)

omit [Fintype V] in
theorem block_adj {G : SimpleGraph V} {H : Finset V} {x y : V} :
    (block G H).Adj x y ↔ G.Adj x y ∧ x ∈ H ∧ y ∈ H := by
  constructor
  · intro h; obtain ⟨a,b,ha,rfl,rfl⟩ := (map_adj ..).mp h; exact ⟨ha,a.prop,b.prop⟩
  · rintro ⟨a,hx,hy⟩; exact (map_adj ..).mpr ⟨⟨x,hx⟩,⟨y,hy⟩,a,rfl,rfl⟩

theorem router_pad {G : SimpleGraph V} {H : Finset V} {P : Finset H} {b ℓ : ℕ}
    (rt : Router (G.induce (H : Set V)) P b ℓ) : Router (block G H) (P.map (inc H)) b ℓ := by
  classical
  intro x hx y hy ne D hD hmax T hT hxT hyT
  obtain ⟨x,hxP,rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨y,hyP,rfl⟩ := Finset.mem_map.mp hy
  let D' := D.induce (H : Set V)
  have hd : D' ≤ G.induce (H : Set V) := fun _ _ h ↦ (block_adj.mp (hD h)).1
  have hm : D'.maxDegree ≤ b := ((Embedding.induce (G := D) (H : Set V)).toCopy.maxDegree_mono).trans hmax
  let T' := T.preimage (inc H) (inc H).injective.injOn
  have ht : T'.card ≤ b := (Finset.card_le_card_of_injOn (inc H) (fun _ h ↦ Finset.mem_preimage.mp h) (inc H).injective.injOn).trans hT
  obtain ⟨p,hp,hl,hs⟩ := rt x hxP y hyP (fun h ↦ ne (congrArg _ h)) D' hd hm T' ht
    (fun h ↦ hxT (Finset.mem_preimage.mp h)) (fun h ↦ hyT (Finset.mem_preimage.mp h))
  let f : (G.induce (H : Set V) \ D') →g (block G H \ D) :=
    ⟨inc H, fun {a c} h ↦ ⟨block_adj.mpr ⟨h.1,a.prop,c.prop⟩,h.2⟩⟩
  refine ⟨p.map f,hp.map (f := f) (inc H).injective,by simpa only [Walk.length_map] using hl,?_⟩
  intro v hv; rw [Walk.support_map] at hv; obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
  have h := hs u hu
  simp only [Finset.mem_sdiff] at h
  obtain ⟨hP,hn⟩ := h
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_map.mpr ⟨u,hP,rfl⟩,fun h ↦ hn (Finset.mem_preimage.mpr h)⟩

/-- The simple graph of just the crossing incidences. -/
def cross (G : SimpleGraph V) (H : Finset V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ (x ∈ H ↔ y ∉ H)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm,by tauto⟩⟩
  loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩

theorem cross_card (G : SimpleGraph V) (H : Finset V) :
    (cross G H).edgeFinset.card ≤ (G.interedges H Hᶜ).card := by
  classical
  let E := G.interedges H Hᶜ
  apply (Finset.card_le_card (t := E.image fun z ↦ s(z.1,z.2)) ?_).trans Finset.card_image_le
  intro e he; induction e using Sym2.ind with | h x y =>
  obtain ⟨adj,law⟩ := (mem_edgeFinset.mp he : (cross G H).Adj x y)
  by_cases hx : x ∈ H
  · exact Finset.mem_image.mpr ⟨(x,y),Rel.mk_mem_interedges_iff.mpr ⟨hx,Finset.mem_compl.mpr (law.mp hx),adj⟩,rfl⟩
  · exact Finset.mem_image.mpr ⟨(y,x),Rel.mk_mem_interedges_iff.mpr ⟨by tauto,Finset.mem_compl.mpr hx,adj.symm⟩,Sym2.eq_swap⟩

/-- The labels used in the quotient: exterior and hot labels are real;
all remaining ports in a private part have the same virtual label. -/
noncomputable def hot (G : SimpleGraph V) (H : Finset V) (r : ℕ) := H ∩ Pure184.hot (cross G H) r

@[simp] theorem mem_hot {G : SimpleGraph V} {H : Finset V} {r : ℕ} {x : V} :
    x ∈ hot G H r ↔ x ∈ H ∧ r < (cross G H).degree x := by simp [hot,Pure184.hot]

theorem hot_le (G : SimpleGraph V) (H : Finset V) {r m : ℕ} (hr : 0 < r) (hm : (cross G H).edgeFinset.card ≤ m) :
    (hot G H r).card ≤ 2*m/r := by
  apply (Nat.le_div_iff_mul_le hr).mpr
  exact ((Nat.mul_le_mul_right r (Finset.card_le_card Finset.inter_subset_right)).trans (Pure184.hot_count ..)).trans (Nat.mul_le_mul_left _ hm)

abbrev WType (H T : Finset V) (g : ℕ) := ↥(Hᶜ : Finset V) ⊕ ↥T ⊕ Fin g

noncomputable def label (H T : Finset V) {g : ℕ} (f : H → Fin g) (v : V) : WType H T g :=
  if hv : v ∈ H then if ht : v ∈ T then .inr (.inl ⟨v,ht⟩) else .inr (.inr (f ⟨v,hv⟩))
  else .inl ⟨v,Finset.mem_compl.mpr hv⟩

abbrev cell {H : Finset V} {g : ℕ} (f : H → Fin g) (c : Fin g) : Finset V :=
  (Finset.univ.filter (f · = c)).map (inc H)

@[simp] theorem label_virtual {H T : Finset V} {g : ℕ} {f : H → Fin g} {x : V} {c : Fin g} :
    label H T f x = .inr (.inr c) ↔ x ∈ cell f c ∧ x ∉ T := by
  classical
  by_cases hx : x ∈ H
  · have z : x ∈ cell f c ↔ f ⟨x,hx⟩ = c := by
      constructor
      · intro h; obtain ⟨⟨_,h⟩,hm,rfl⟩ := Finset.mem_map.mp h; exact (Finset.mem_filter.mp hm).2
      · intro h; exact Finset.mem_map.mpr ⟨⟨x,hx⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩
    by_cases ht : x ∈ T <;> simp [label,hx,ht,z]
  · have z : x ∉ cell f c := by rintro h; obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp h; exact hx x.prop
    simp [label,hx,z]

theorem label_pair {H T : Finset V} {g : ℕ} {f : H → Fin g} {x y : V}
    (eq : label H T f x = label H T f y) (hn : x ≠ y) : ∃ c, label H T f x = .inr (.inr c) := by
  classical
  unfold label at eq ⊢
  split_ifs at eq ⊢ <;> simp_all

end EG184Work.Compress184
