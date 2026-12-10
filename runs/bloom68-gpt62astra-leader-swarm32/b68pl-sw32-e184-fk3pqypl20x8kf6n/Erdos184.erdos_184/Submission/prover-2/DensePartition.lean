import FormalConjecturesUtil

/-! # Separating a dense part and its low-congestion incidence edges

The four edge layers are supported internally on the core, between the core and its
small enlargement, on the low-load exterior-to-core incidences, and on the ordinary
retained vertices, respectively. The latter graph has no retained internal-core edges.
-/

set_option linter.unusedSectionVars false

namespace Erdos184.DensePartition

open Finset SimpleGraph

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Degree into a specified vertex set. -/
abbrev degTo (S : Finset V) (v : V) : ℕ := (S.filter (G.Adj v)).card

/-- The high-load vertices of `C` are retained as ordinary vertices. -/
def heavy (C Y : Finset V) (h : ℕ) : Finset V := C.filter fun v => h < degTo G Y v

@[simp] theorem mem_heavy {C Y : Finset V} {h : ℕ} {v : V} :
    v ∈ heavy G C Y h ↔ v ∈ C ∧ h < degTo G Y v := by simp [heavy]

theorem heavy_subset (C Y : Finset V) (h : ℕ) : heavy G C Y h ⊆ C := filter_subset ..

theorem degTo_le_of_mem_sdiff_heavy {C Y : Finset V} {h : ℕ} {v : V}
    (hv : v ∈ C \ heavy G C Y h) : degTo G Y v ≤ h := by
  obtain ⟨hin, hout⟩ := mem_sdiff.mp hv
  simpa [hin] using hout

theorem card_interedges_eq_sum_degTo (C Y : Finset V) :
    (G.interedges C Y).card = ∑ v ∈ C, degTo G Y v := by
  simp only [SimpleGraph.interedges_def, degTo, Finset.card_filter, Finset.sum_product]

theorem card_interedges_le_of_degrees (C Y : Finset V) {t : ℕ}
    (ht : ∀ y ∈ Y, degTo G C y ≤ t) : (G.interedges C Y).card ≤ Y.card * t := by
  have hc : (G.interedges C Y).card = (G.interedges Y C).card := by
    have := G.symm
    exact Rel.card_interedges_comm ..
  rw [hc, card_interedges_eq_sum_degTo]
  simpa using sum_le_sum ht

theorem heavy_card_mul_succ_le (C Y : Finset V) (h : ℕ) :
    (heavy G C Y h).card * (h+1) ≤ (G.interedges C Y).card := by
  calc
    _ = ∑ _ ∈ heavy G C Y h, (h+1) := by simp
    _ ≤ ∑ x ∈ heavy G C Y h, degTo G Y x :=
      sum_le_sum fun _ hx => (mem_heavy G).1 hx |>.2
    _ = _ := (card_interedges_eq_sum_degTo G _ _).symm
    _ ≤ (G.interedges C Y).card := card_le_card <| G.interedges_mono
      (heavy_subset G _ _ _) (Subset.rfl)

theorem heavy_card_le_of_degrees (C Y : Finset V) (h t : ℕ)
    (ht : ∀ y ∈ Y, degTo G C y ≤ t) : (heavy G C Y h).card ≤ Y.card * t / (h+1) := by
  exact (Nat.le_div_iff_mul_le (by omega)).2 <| (heavy_card_mul_succ_le G C Y h).trans
    (card_interedges_le_of_degrees G C Y ht)

section finite
variable [Fintype V]

/-- Core and exterior with coarsely supported incidence/ordinary edge layers. `C ⊆ E`
means `E` is the enlargement of the core, so `Eᶜ` is the ordinary exterior. The
split `H ⊆ C` is arbitrary, allowing the cardinal estimates on `heavy` to be used independently. -/
def kernel (G : SimpleGraph V) (C : Finset V) : SimpleGraph V := G.between C C

def gray (G : SimpleGraph V) (C E : Finset V) : SimpleGraph V := G.between C ↑(E\C)

def incidence (G : SimpleGraph V) (C E H : Finset V) : SimpleGraph V := G.between (↑E : Set V)ᶜ ↑(C\H)

def ordinary (G : SimpleGraph V) (C E H : Finset V) : SimpleGraph V :=
  G.between (↑C : Set V)ᶜ (↑C : Set V)ᶜ ⊔ G.between H (↑E : Set V)ᶜ

inductive Layer | kernel | gray | incidence | ordinary deriving DecidableEq

instance : Fintype Layer := Fintype.ofList [.kernel, .gray, .incidence, .ordinary] (by intro x; cases x <;> simp)

/-- The four spanning edge layers. -/
def layer (C E H : Finset V) : Layer → SimpleGraph V
  | .kernel => kernel G C
  | .gray => gray G C E
  | .incidence => incidence G C E H
  | .ordinary => ordinary G C E H

omit [DecidableRel G.Adj] in
@[simp] lemma kernel_adj (C : Finset V) (v w : V) :
    (kernel G C).Adj v w ↔ G.Adj v w ∧ v ∈ C ∧ w ∈ C := by simp [kernel, between_adj]

omit [DecidableRel G.Adj] in
@[simp] lemma gray_adj (C E : Finset V) (v w : V) :
    (gray G C E).Adj v w ↔ G.Adj v w ∧ (v ∈ C ∧ w ∈ E \ C ∨ w ∈ C ∧ v ∈ E \ C) := by
  simp only [gray, between_adj, mem_coe]; tauto

omit [DecidableRel G.Adj] in
@[simp] lemma incidence_adj (C E H : Finset V) (v w : V) :
    (incidence G C E H).Adj v w ↔ G.Adj v w ∧ (v ∉ E ∧ w ∈ C\H ∨ w ∉ E ∧ v ∈ C\H) := by
  simp only [incidence, between_adj, Set.mem_compl_iff, mem_coe]; tauto

omit [DecidableRel G.Adj] in
@[simp] lemma ordinary_adj (C E H : Finset V) (v w : V) :
    (ordinary G C E H).Adj v w ↔ G.Adj v w ∧
      ((v ∉ C ∧ w ∉ C) ∨ (v ∈ H ∧ w ∉ E) ∨ (w ∈ H ∧ v ∉ E)) := by
  simp only [ordinary, sup_adj, between_adj, Set.mem_compl_iff, mem_coe]; tauto

omit [DecidableRel G.Adj] in
theorem layer_disjoint {C E H : Finset V} (hCE : C ⊆ E) (hHC : H ⊆ C) :
    Pairwise fun i j => Disjoint (layer G C E H i) (layer G C E H j) := by
  intro i j hij
  apply SimpleGraph.disjoint_left.2
  intro v w
  have h₁ : v ∈ C → v ∈ E := @hCE v
  have h₂ : w ∈ C → w ∈ E := @hCE w
  have h₃ : v ∈ H → v ∈ C := @hHC v
  have h₄ : w ∈ H → w ∈ C := @hHC w
  cases i <;> cases j <;> simp_all [layer, mem_sdiff] <;> tauto

omit [DecidableRel G.Adj] in
theorem iSup_layer (C E H : Finset V) :
    (⨆ i, layer G C E H i) = G := by
  ext v w
  simp only [iSup_adj]
  constructor
  · rintro ⟨i, hi⟩; cases i <;> simp [layer] at hi <;> exact hi.1
  · intro hadj
    by_cases hc : v ∈ C <;> by_cases hc' : w ∈ C
    · exact ⟨.kernel, (kernel_adj G _ _ _).2 ⟨hadj,hc,hc'⟩⟩
    · by_cases he : w ∈ E
      · exact ⟨.gray,(gray_adj G _ _ _ _).2 ⟨hadj, Or.inl ⟨hc,mem_sdiff.mpr ⟨he,hc'⟩⟩⟩⟩
      · by_cases hh : v ∈ H
        · exact ⟨.ordinary,(ordinary_adj G _ _ _ _ _).2 ⟨hadj, Or.inr <| Or.inl ⟨hh,he⟩⟩⟩
        · exact ⟨.incidence,(incidence_adj G _ _ _ _ _).2 ⟨hadj, Or.inr ⟨he,mem_sdiff.mpr ⟨hc,hh⟩⟩⟩⟩
    · by_cases he : v ∈ E
      · exact ⟨.gray,(gray_adj G _ _ _ _).2 ⟨hadj, Or.inr ⟨hc',mem_sdiff.mpr ⟨he,hc⟩⟩⟩⟩
      · by_cases hh : w ∈ H
        · exact ⟨.ordinary,(ordinary_adj G _ _ _ _ _).2 ⟨hadj, Or.inr <| Or.inr ⟨hh,he⟩⟩⟩
        · exact ⟨.incidence,(incidence_adj G _ _ _ _ _).2 ⟨hadj, Or.inl ⟨he,mem_sdiff.mpr ⟨hc',hh⟩⟩⟩⟩
    · exact ⟨.ordinary, (ordinary_adj G _ _ _ _ _).2 ⟨hadj,Or.inl ⟨hc,hc'⟩⟩⟩

/-- Ordinary vertices of the smaller graph; one fresh portal is added after this restriction. -/
abbrev retained (C H : Finset V) : Finset V := (C\H)ᶜ

theorem retained_card {C H : Finset V} (hHC : H ⊆ C) :
    (retained C H).card + C.card = Fintype.card V + H.card := by
  rw [retained, card_compl, card_sdiff_of_subset hHC]
  have h₁ := card_le_univ C
  have h₂ := card_le_card hHC
  omega

theorem retained_add_portal_card_le {C H : Finset V} (hHC : H ⊆ C)
    (hs : 2*(H.card+1) ≤ C.card) :
    2*((retained C H).card+1) + C.card ≤ 2*Fintype.card V := by
  have := retained_card hHC
  omega

omit [DecidableRel G.Adj] in
theorem union_edgeSets (C E H : Finset V) :
    (⋃ i, (layer G C E H i).edgeSet) = G.edgeSet := by
  rw [← edgeSet_iSup, iSup_layer]

omit [DecidableRel G.Adj] in
theorem pairwiseDisjoint_edgeSets {C E H : Finset V} (hCE : C ⊆ E) (hHC : H ⊆ C) :
    Pairwise fun i j => Disjoint (layer G C E H i).edgeSet (layer G C E H j).edgeSet :=
  fun _ _ hij => SimpleGraph.disjoint_edgeSet.2 <| layer_disjoint G hCE hHC hij

omit [DecidableRel G.Adj] in
/-- Restricting a supported layer to its support bound and mapping back changes nothing. -/
theorem map_induce_supported (S : Finset V) (h : ∀ {v w}, G.Adj v w → v ∈ S) :
    (G.induce (↑S : Set V)).map ((↑) : S → V) = G := by
  ext v w
  rw [map_adj' Subtype.val]
  constructor
  · rintro ⟨_, ⟨v',hv'⟩, ⟨w',hw'⟩, ha, rfl, rfl⟩; exact ha
  · intro ha
    exact ⟨ha.ne, ⟨v, h ha⟩, ⟨w, h ha.symm⟩, ha, rfl, rfl⟩

omit [DecidableRel G.Adj] in
theorem kernel_map (C : Finset V) :
    (G.induce (↑C : Set V)).map ((↑) : C → V) = kernel G C := by
  ext v w
  rw [map_adj' Subtype.val, kernel_adj]
  constructor
  · rintro ⟨_, ⟨a,ha⟩, ⟨b,hb⟩, he, rfl, rfl⟩; exact ⟨he,ha,hb⟩
  · rintro ⟨he,ha,hb⟩; exact ⟨he.ne,⟨v,ha⟩,⟨w,hb⟩,he,rfl,rfl⟩

omit [DecidableRel G.Adj] in
theorem gray_map {C E : Finset V} (hCE : C ⊆ E) :
    ((gray G C E).induce (↑E : Set V)).map ((↑) : E → V) = gray G C E :=
  map_induce_supported _ _ fun h => ((gray_adj G _ _ _ _).1 h).2.elim
    (fun h => hCE h.1) (fun h => (mem_sdiff.mp h.2).1)

omit [DecidableRel G.Adj] in
theorem gray_color (C E : Finset V) : ∃ color : E → Bool,
    ∀ u v, ((gray G C E).induce (↑E : Set V)).Adj u v → color u ≠ color v := by
  refine ⟨fun v => decide ((v:V) ∈ C), ?_⟩
  intro u v huv
  change (gray G C E).Adj (u:V) (v:V) at huv
  rcases ((gray_adj G C E _ _).1 huv).2 with ⟨hu,hv⟩ | ⟨hv,hu⟩
  · simp [hu, (mem_sdiff.mp hv).2]
  · simp [hv, (mem_sdiff.mp hu).2]

omit [DecidableRel G.Adj] in
theorem ordinary_supported {C E H : Finset V} (hCE : C ⊆ E)
    {v w : V} (h : (ordinary G C E H).Adj v w) : v ∈ retained C H := by
  simp only [retained, mem_compl, mem_sdiff]
  rcases ((ordinary_adj G _ _ _ _ _).1 h).2 with ha | ha | ha
  · tauto
  · tauto
  · intro hv; exact ha.2 (hCE hv.1)

/-- The residual ordinary graph on the correct smaller domain (excluding removable core
vertices). Edges internal to the retained high-load part are *not* included. -/
abbrev ordinarySub (G : SimpleGraph V) (C E H : Finset V) : SimpleGraph (retained C H) :=
  (ordinary G C E H).induce ↑(retained C H)

omit [DecidableRel G.Adj] in
theorem ordinary_map {C E H : Finset V} (hCE : C ⊆ E) :
    (ordinarySub G C E H).map ((↑) : retained C H → V) = ordinary G C E H :=
  map_induce_supported _ _ fun h => ordinary_supported G hCE h

/-- Precisely the incidence pairs to be passed to the stick/spoke pairing: the first coordinate
is an ordinary retained vertex in the *exterior of the enlarged core*, the second an unretained
core vertex. This orientation removes all duplication. -/
def links (C E H : Finset V) : Finset ((retained C H) × ↥(C \ H : Finset V)) :=
  univ.filter fun p => (p.1 : V) ∉ E ∧ G.Adj (p.1 : V) (p.2 : V)

@[simp] theorem mem_links {C E H : Finset V} {p : (retained C H) × ↥(C \ H : Finset V)} :
    p ∈ links G C E H ↔ (p.1 : V) ∉ E ∧ G.Adj (p.1 : V) (p.2 : V) := by simp [links]

theorem links_card {C E H : Finset V} (hCE : C ⊆ E) :
    (links G C E H).card = (G.interedges Eᶜ (C \ H)).card := by
  refine card_bij (fun p _ => ((p.1 : V), (p.2 : V))) ?_ ?_ ?_
  · intro p hp
    exact (G.mk_mem_interedges_iff).2 ⟨mem_compl.mpr ((mem_links G).1 hp).1, p.2.2,
      ((mem_links G).1 hp).2⟩
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩ _ ⟨⟨c,hc⟩,⟨d,hd⟩⟩ _ h
    simp at h; obtain ⟨rfl,rfl⟩ := h; rfl
  · rintro ⟨a,b⟩ hab
    obtain ⟨ha,hb,h⟩ := (G.mk_mem_interedges_iff).1 hab
    have ha' : a ∈ retained C H := mem_compl.mpr fun h' => mem_compl.mp ha (hCE (mem_sdiff.mp h').1)
    exact ⟨(⟨a,ha'⟩,⟨b,hb⟩), (mem_links G).2 ⟨mem_compl.mp ha,h⟩, rfl⟩

theorem links_card_le {C E H : Finset V} (hCE : C ⊆ E) {t : ℕ}
    (ht : ∀ y, y ∉ E → degTo G C y ≤ t) :
    (links G C E H).card ≤ Fintype.card V * t := by
  rw [links_card G hCE, card_interedges_eq_sum_degTo]
  calc
    _ ≤ ∑ _ ∈ Eᶜ, t := sum_le_sum fun x hx => le_trans
      (card_le_card <| filter_subset_filter _ sdiff_subset) (ht x <| mem_compl.mp hx)
    _ ≤ _ := by simp [card_le_univ, Nat.mul_le_mul_right]

theorem link_external_load {C E H : Finset V} {t : ℕ}
    (ht : ∀ y, y ∉ E → degTo G C y ≤ t) (r : retained C H) :
    ((links G C E H).filter fun p => p.1 = r).card ≤ t := by
  by_cases hr : (r:V) ∈ E
  · have he : ((links G C E H).filter fun p => p.1 = r) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr; rintro ⟨a,b⟩ hab
      obtain ⟨h₁, rfl⟩ := mem_filter.mp hab; exact ((mem_links G).1 h₁).1 hr
    simp [he]
  · refine le_trans (card_le_card_of_injOn (fun p => (p.2 : V)) ?_ ?_) (ht (r:V) hr)
    · rintro ⟨a,b⟩ hab; obtain ⟨h₁, rfl⟩ := mem_filter.mp hab
      exact mem_filter.mpr ⟨(mem_sdiff.mp b.2).1, ((mem_links G).1 h₁).2⟩
    · rintro ⟨a,b⟩ hab ⟨a',b'⟩ hab' hh
      exact Prod.ext ((mem_filter.mp hab).2.trans (mem_filter.mp hab').2.symm) (Subtype.ext hh)

theorem link_core_load (C E : Finset V) (h : ℕ) (b : ↥(C \ heavy G C Eᶜ h : Finset V)) :
    ((links G C E (heavy G C Eᶜ h)).filter fun p => p.2 = b).card ≤ h := by
  refine le_trans (card_le_card_of_injOn (fun p => (p.1 : V)) ?_ ?_)
    (degTo_le_of_mem_sdiff_heavy G b.2)
  · rintro ⟨a,b'⟩ hab; obtain ⟨h₁, rfl⟩ := mem_filter.mp hab
    exact mem_filter.mpr ⟨mem_compl.mpr ((mem_links G).1 h₁).1, ((mem_links G).1 h₁).2.symm⟩
  · rintro ⟨a,b⟩ hab ⟨a',b'⟩ hab' hh
    exact Prod.ext (Subtype.ext hh) ((mem_filter.mp hab).2.trans (mem_filter.mp hab').2.symm)

theorem links_image_eq_incidence {C E H : Finset V} (hCE : C ⊆ E) :
    (fun p : (retained C H) × ↥(C \ H : Finset V) => s((p.1:V),(p.2:V))) ''
      (↑(links G C E H) : Set _) = (incidence G C E H).edgeSet := by
  ext e
  induction e using Sym2.ind with | _ a b =>
  rw [Set.mem_image, mem_edgeSet, incidence_adj]
  constructor
  · rintro ⟨⟨⟨y,hy⟩,⟨u,hu⟩⟩, hm, he⟩
    obtain ⟨hout,hadj⟩ := (mem_links G).1 hm
    change s(y,u) = s(a,b) at he
    rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨hadj,Or.inl ⟨hout,hu⟩⟩
    · exact ⟨hadj.symm,Or.inr ⟨hout,hu⟩⟩
  · rintro ⟨hadj, ⟨ha,hb⟩ | ⟨hb,ha⟩⟩
    · have hret : a ∈ retained C H := mem_compl.mpr fun h' => ha (hCE (mem_sdiff.mp h').1)
      exact ⟨(⟨a,hret⟩,⟨b,hb⟩), (mem_links G).2 ⟨ha,hadj⟩,rfl⟩
    · have hret : b ∈ retained C H := mem_compl.mpr fun h' => hb (hCE (mem_sdiff.mp h').1)
      exact ⟨(⟨b,hret⟩,⟨a,ha⟩), (mem_links G).2 ⟨hb,hadj.symm⟩,Sym2.eq_swap⟩

end finite
end Erdos184.DensePartition
