import Submission.Core

/-! # Orienting consecutive pairs, including in rows of odd size

A row enumerates a set of half-edges. Require opposite orientations at positions
`0,1; 2,3; ...` of each row. To handle an odd last stub, concatenate each row
with a second copy and pair positions in the doubled row. Edge reversal in each
copy gives the other pair partition. Hall's theorem gives a common transversal;
restrict its orientation to the first copy. This is the port version of orienting
all the open and closed transition trails.
-/
namespace EGSolve.PathConstruction
open SimpleGraph Finset Function Equiv EG184Winding
noncomputable section

/-- Pick one half of each pair in the source, and one of each pair in the target. -/
private lemma transversal {X Y : Type*} [Fintype X] [Fintype Y] (f : X × Bool ≃ Y × Bool) :
    ∃ b : X → Bool, Bijective (fun x => (f (x,b x)).1) := by
  classical
  let N (x : X) := univ.image fun b : Bool => (f (x,b)).1
  have hall (s : Finset X) : s.card ≤ (s.biUnion N).card := by
    have sub : ((s ×ˢ (univ : Finset Bool)).image f) ⊆ s.biUnion N ×ˢ univ := by
      rintro _ hz
      obtain ⟨⟨x,b⟩,hx,rfl⟩ := mem_image.mp hz
      exact mem_product.mpr ⟨mem_biUnion.mpr ⟨x,(mem_product.mp hx).1,
        mem_image.mpr ⟨b,mem_univ _,rfl⟩⟩,mem_univ _⟩
    have h := card_le_card sub
    rw [card_image_of_injective _ f.injective] at h
    simp only [card_product, card_univ, Fintype.card_bool] at h
    omega
  obtain ⟨g,hg,hm⟩ := (all_card_le_biUnion_card_iff_exists_injective N).mp hall
  have sel (x : X) : ∃ b : Bool, (f (x,b)).1 = g x := by
    obtain ⟨b,_,hb⟩ := mem_image.mp (hm x); exact ⟨b,hb⟩
  choose b hb using sel
  refine ⟨b, ?_⟩
  simp_rw [hb]
  apply (Fintype.bijective_iff_injective_and_card g).mpr
  have hc := Fintype.card_congr f
  simp only [Fintype.card_prod, Fintype.card_bool] at hc
  exact ⟨hg, by omega⟩

private def flat {n : ℕ} (x : Fin n × Bool) := if x.2 then n+x.1.val else x.1.val
private def twice {n : ℕ} (x : Fin n × Bool) := 2*x.1.val + (if x.2 then 1 else 0)

/-- Convert (position, copy) to (pair number, position in pair). -/
private def groupSlots (n : ℕ) : Fin n × Bool ≃ Fin n × Bool where
  toFun x := (⟨flat x / 2, by rcases x with ⟨⟨i,hi⟩,b⟩; cases b <;> simp [flat] <;> omega⟩,
    decide (flat x % 2 = 1))
  invFun x := (⟨if twice x < n then twice x else twice x - n, by
    rcases x with ⟨⟨i,hi⟩,b⟩; cases b <;> simp only [twice, Bool.false_eq_true, ↓reduceIte,
      add_zero] <;> split <;> omega⟩, decide (n ≤ twice x))
  left_inv := by
    rintro ⟨⟨i,hi⟩,b⟩; cases b <;> apply Prod.ext
    all_goals first | apply Fin.ext | skip
    all_goals simp [flat, twice]; split_ifs <;> (try simp_all) <;> omega
  right_inv := by
    rintro ⟨⟨i,hi⟩,b⟩; cases b <;> apply Prod.ext
    all_goals first | apply Fin.ext | skip
    all_goals simp [flat, twice]; split_ifs <;> (try simp_all) <;> omega

variable {V : Type*} {G : SimpleGraph V}

/-- The edge represented by a physical dart, as an index. -/
def rep (d : G.Dart) : G.edgeSet := ⟨d.edge, d.edge_mem⟩

/-- Is this port the outgoing representative of its edge? -/
def Out (O : Orientation G) (d : G.Dart) : Prop := O.dart (rep d) = d

lemma rep_dart (O : Orientation G) (e : G.edgeSet) : rep (O.dart e) = e :=
  Subtype.ext (O.represents e)

@[simp] lemma rep_symm (d : G.Dart) : rep d.symm = rep d := Subtype.ext d.edge_symm

lemma out_dart (O : Orientation G) (e : G.edgeSet) : Out O (O.dart e) := by
  rw [Out, rep_dart]

lemma not_out_iff (O : Orientation G) (d : G.Dart) : ¬Out O d ↔ O.dart (rep d) = d.symm := by
  have h := (dart_edge_eq_iff _ _).mp (O.represents (rep d))
  exact ⟨h.resolve_left, fun he ho => d.symm_ne (he.symm.trans ho)⟩

lemma not_out_symm (O : Orientation G) (e : G.edgeSet) : ¬Out O (O.dart e).symm := by
  rw [not_out_iff, rep_symm, rep_dart, Dart.symm_symm]

variable [Fintype V]

open Classical in
private def edgeSlots (G : SimpleGraph V) : G.Dart ≃ G.edgeSet × Bool :=
  (sigmaFiberEquiv rep).symm.trans (sigmaEquivProdOfEquiv fun e => Fintype.equivOfCardEq <| by
    rw [Fintype.card_subtype, Fintype.card_bool]
    simpa only [rep, Subtype.ext_iff] using G.dart_edge_fiber_card e.val e.prop)

private def labels (G : SimpleGraph V) : G.Dart × Bool ≃ (G.edgeSet × Bool) × Bool :=
  ((edgeSlots G).prodCongr (Equiv.refl Bool)).trans (Equiv.prodAssoc .. |>.trans <|
    (Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm ..)).trans (Equiv.prodAssoc ..).symm)

private def slots {K : Type*} (n : K → ℕ) (port : (Σ k, Fin (n k)) ≃ G.Dart) :
    G.Dart × Bool ≃ (Σ k, Fin (n k)) × Bool :=
  (port.symm.prodCongr (Equiv.refl Bool)).trans <| (sigmaProdDistrib (fun k => Fin (n k)) Bool).trans <|
    (sigmaCongrRight fun k => groupSlots (n k)).trans (sigmaProdDistrib _ _).symm

omit [Fintype V] in
private lemma slots_first {K : Type*} (n : K → ℕ) (port : (Σ k, Fin (n k)) ≃ G.Dart)
    (k : K) (i : Fin (n k)) : slots n port (port ⟨k,i⟩,false) =
    (⟨k, ⟨i.val / 2, by omega⟩⟩, decide (i.val % 2 = 1)) := by
  simp only [slots, prodCongr_apply, Prod.map_apply, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.refl_apply]
  rfl

/-- In arbitrary given rows of darts, orient every full block of two consecutively
numbered ports with one outgoing and one incoming port. -/
theorem row_orientation {K : Type*} [Fintype K] (n : K → ℕ) (port : (Σ k, Fin (n k)) ≃ G.Dart) :
    ∃ O : Orientation G, ∀ (k : K) (i j : Fin (n k)),
      i.val / 2 = j.val / 2 → i ≠ j → (Out O (port ⟨k,i⟩) ↔ ¬Out O (port ⟨k,j⟩)) := by
  classical
  let S := slots n port
  obtain ⟨b,hb⟩ := transversal (S.symm.trans (labels G))
  let T := Equiv.ofBijective _ hb
  let sel (x : Σ k, Fin (n k)) := S.symm (x,b x)
  have selected (x) : (rep (sel x).1, (sel x).2) = T x := rfl
  have chosen (e : G.edgeSet) : (rep (sel (T.symm (e,false))).1, (sel (T.symm (e,false))).2) =
      (e,false) := (selected _).trans (T.apply_symm_apply _)
  let O : Orientation G := ⟨fun e => (sel (T.symm (e,false))).1,
    fun e => congrArg (fun x : G.edgeSet × Bool => x.1.val) (chosen e)⟩
  have crit (d : G.Dart) : Out O d ↔ (S (d,false)).2 = b (S (d,false)).1 := by
    constructor
    · intro hd
      let t := T.symm (rep d,false)
      have he : sel t = (d,false) := Prod.ext hd (congrArg (fun x : G.edgeSet × Bool => x.2) (chosen (rep d)))
      rw [← he, show S (sel t) = (t,b t) from S.apply_symm_apply _]
    · intro hd
      let t := (S (d,false)).1
      have hs : sel t = (d,false) := S.injective <| (S.apply_symm_apply _).trans (Prod.ext rfl hd.symm)
      have ht : T t = (rep d,false) := (selected _).symm.trans (congrArg (fun x => (rep x.1,x.2)) hs)
      change (sel (T.symm (rep d,false))).1 = d
      rw [← ht, T.symm_apply_apply, hs]
  refine ⟨O, fun k i j hij hne => ?_⟩
  rw [crit, crit]
  dsimp only [S]; rw [slots_first, slots_first]
  have hblock : (⟨k,⟨i.val/2, by omega⟩⟩ : Σ k, Fin (n k)) = ⟨k,⟨j.val/2, by omega⟩⟩ := by
    congr 2
  simp only [hblock]
  have hne' : i.val ≠ j.val := fun h => hne (Fin.ext h)
  cases b ⟨k,⟨j.val/2, by omega⟩⟩ <;> simp <;> omega

end
end EGSolve.PathConstruction
