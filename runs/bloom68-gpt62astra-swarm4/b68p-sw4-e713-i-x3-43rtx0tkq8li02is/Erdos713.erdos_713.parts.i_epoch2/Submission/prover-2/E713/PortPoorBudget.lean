import Submission.E713.PortUpperDefs
import Submission.E713.PortDRCFlag

/-! # The sharp budget for ordered pairs with few eligible vertices

Charge each poor common neighbor of `(a,b)` to the dart `(b,c)`. The key is to
bound the *sum* of the two loads on an edge: seven centers, even in a mixture
of the two orientations, yield seven internally disjoint paths.
-/

open Finset SimpleGraph
open scoped Classical BigOperators

noncomputable section
namespace E713.Port

variable {V : Type*}

/-- Reordering each pair of interior labels independently preserves injectivity. -/
private theorem mixed_injective {I : Type*} (a d : I → V)
    (h : Function.Injective (Sum.elim a d)) (L : I → Prop) [DecidablePred L] :
    Function.Injective (Sum.elim (fun i => if L i then d i else a i)
      (fun i => if L i then a i else d i)) := by
  let flip : I ⊕ I → I ⊕ I := Sum.elim
    (fun i => if L i then Sum.inr i else Sum.inl i)
    (fun i => if L i then Sum.inl i else Sum.inr i)
  have inv : Function.Involutive flip := by
    intro t
    cases t <;> rename_i i <;> by_cases hi : L i <;> simp [flip, hi]
  have heq : Sum.elim (fun i => if L i then d i else a i) (fun i => if L i then a i else d i)
      = Sum.elim a d ∘ flip := by
    funext t
    cases t <;> rename_i i <;> by_cases hi : L i <;> simp [flip, hi]
  rw [heq]
  exact h.comp inv.injective

/-- Each of the seven pools has at least sixteen labels. A pool must avoid the
seven centers, the two endpoints and at most six previously chosen partners. -/
private theorem choose_partners (a : Fin 7 → V) (b c : V) (N : Fin 7 → Finset V)
    (hN : ∀ i, 16 ≤ (N i).card) :
    ∃ d : Fin 7 → V, Function.Injective d ∧ (∀ i j, a i ≠ d j) ∧
      ∀ i, d i ∈ N i ∧ d i ≠ b ∧ d i ≠ c := by
  classical
  let T := insert b (insert c (univ.image a))
  have hT : T.card ≤ 9 := by
    have ha : (univ.image a).card ≤ 7 := card_image_le.trans_eq (by simp)
    calc T.card ≤ (insert c (univ.image a)).card + 1 := card_insert_le _ _
         _ ≤ (univ.image a).card + 1 + 1 := Nat.add_le_add_right (card_insert_le _ _) _
         _ ≤ 9 := by omega
  have hnew (i : Fin 7) (W : Finset V) (hW : W.card ≤ T.card + (Fintype.card (Fin 7) - 1)*1) :
      ∃ v : N i, Disjoint ({v.val} : Finset V) W := by
    have hw : W.card ≤ T.card + 6 := by simpa using hW
    obtain ⟨v, hv, hfresh⟩ := exists_mem_notMem_of_card_lt_card (s := W) (t := N i)
      (by have := hN i; omega)
    exact ⟨⟨v,hv⟩, disjoint_singleton_left.mpr hfresh⟩
  obtain ⟨g, gT, gg⟩ := drc_greedy_pack (D := fun i => ↥(N i)) T 1
    (fun _ d => {d.val}) (by simp) hnew
  have hfresh (i) : (g i).val ∉ T := disjoint_singleton_left.mp (gT i)
  have haT (i) : a i ∈ T := mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem a (mem_univ i)))
  have hbT : b ∈ T := mem_insert_self ..
  have hcT : c ∈ T := mem_insert_of_mem (mem_insert_self ..)
  refine ⟨fun i => (g i).val, ?_, ?_, ?_⟩
  · intro i j he
    by_contra hij
    simpa [he] using gg hij
  · change ∀ i j, a i ≠ (g j).val
    exact fun i j e => hfresh j (e ▸ haT i)
  · change ∀ i, (g i).val ∈ N i ∧ (g i).val ≠ b ∧ (g i).val ≠ c
    exact fun i => ⟨(g i).property, fun e => hfresh i (e.symm ▸ hbT),
      fun e => hfresh i (e.symm ▸ hcT)⟩

variable [Fintype V]

private def centers (G : SimpleGraph V) (A : Finset (V × V)) (b c : V) : Finset V :=
  univ.filter (fun a => (a,b) ∈ A ∧ G.Adj a c)

private theorem mem_centers {G : SimpleGraph V} {A : Finset (V × V)} {a b c : V} :
    a ∈ centers G A b c ↔ (a,b) ∈ A ∧ G.Adj a c := by simp [centers]

/-- At a poor edge at most six different centers can charge its two orientations together. -/
private theorem centers_le_six (G : SimpleGraph V) (A : Finset (V × V))
    (hA : ∀ p ∈ A, p.1 ≠ p.2 ∧ 16 ≤ C G p.1 p.2 ∧ ¬G.Adj p.1 p.2)
    (b c : V) (hn : ¬Rich G b c) : (centers G A b c).card + (centers G A c b).card ≤ 6 := by
  classical
  let U := centers G A b c
  let W := centers G A c b
  have hdis : Disjoint U W := by
    refine disjoint_left.mpr (fun a ha hw => ?_)
    exact (hA _ (mem_centers.mp ha).1).2.2 (mem_centers.mp hw).2
  by_contra! h
  apply hn
  have h7 : 7 ≤ (U ∪ W).card := by rw [card_union_of_disjoint hdis]; exact h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin 7) (β := ↥(U ∪ W))
    (by simpa only [Fintype.card_fin, Fintype.card_coe] using h7)
  let a : Fin 7 → V := fun i => (e i).val
  have hainj : Function.Injective a := Subtype.val_injective.comp e.injective
  have ha (i) : a i ∈ U ∨ a i ∈ W := mem_union.mp (e i).property
  let side (i : Fin 7) := if a i ∈ U then b else c
  have haA (i) : (a i, side i) ∈ A := by
    by_cases hi : a i ∈ U
    · simpa [side, hi] using (mem_centers.mp hi).1
    · simpa [side, hi] using (mem_centers.mp ((ha i).resolve_left hi)).1
  let N (i : Fin 7) := G.neighborFinset (a i) ∩ G.neighborFinset (side i)
  obtain ⟨d, hdinj, hdisj, hd⟩ := choose_partners a b c N (fun i => (hA _ (haA i)).2.1)
  refine ⟨fun i => if a i ∈ U then d i else a i, fun i => if a i ∈ U then a i else d i,
    mixed_injective a d (Sum.elim_injective.mpr ⟨hainj, hdinj, hdisj⟩) (fun i => a i ∈ U), ?_⟩
  intro i
  obtain ⟨hiN, hdb, hdc⟩ := hd i
  obtain ⟨had, hsd⟩ := mem_inter.mp hiN
  simp only [mem_neighborFinset] at had hsd
  by_cases hi : a i ∈ U
  · obtain ⟨hiA, hac⟩ := mem_centers.mp hi
    simp only [if_pos hi]
    simp only [side, if_pos hi] at hsd
    exact ⟨hdb, hdc, (hA _ hiA).1, hac.ne, hsd, had.symm, hac⟩
  · obtain ⟨hiA, hab⟩ := mem_centers.mp ((ha i).resolve_left hi)
    simp only [if_neg hi]
    simp only [side, if_neg hi] at hsd
    exact ⟨hab.ne, (hA _ hiA).1, hdb, hdc, hab.symm, had, hsd.symm⟩

private def poor (G : SimpleGraph V) (b c : V) : Prop := G.Adj b c ∧ ¬Rich G b c

omit [Fintype V] in
private theorem rich_reverse {G : SimpleGraph V} {b c : V} (h : Rich G b c) : Rich G c b := by
  obtain ⟨f, g, hinj, paths⟩ := h
  obtain ⟨hf, hg, hfg⟩ := Sum.elim_injective.mp hinj
  refine ⟨g, f, Sum.elim_injective.mpr ⟨hg, hf, fun i j => (hfg j i).symm⟩, ?_⟩
  intro i
  obtain ⟨hfb, hfc, hgb, hgc, hbf, hmid, hlast⟩ := paths i
  exact ⟨hgc, hgb, hfc, hfb, hlast.symm, hmid.symm, hbf.symm⟩

omit [Fintype V] in
private theorem poor_comm (G : SimpleGraph V) (b c : V) : poor G b c ↔ poor G c b :=
  ⟨fun h => ⟨h.1.symm, fun hr => h.2 (rich_reverse hr)⟩,
   fun h => ⟨h.1.symm, fun hr => h.2 (rich_reverse hr)⟩⟩

/-- Poor common neighbors charged by one pair. -/
private def charged (G : SimpleGraph V) (a b : V) : Finset V :=
  univ.filter (fun c => poor G b c ∧ G.Adj a c)

private theorem codeg_charge (G : SimpleGraph V) (a b : V) :
    C G a b ≤ (charged G a b).card + (Eligible G 7 a b).card := by
  classical
  change (G.neighborFinset a ∩ G.neighborFinset b).card ≤ _
  refine (card_le_card (t := charged G a b ∪ Eligible G 7 a b) ?_).trans (card_union_le _ _)
  intro c hc
  obtain ⟨hac, hbc⟩ := mem_inter.mp hc
  simp only [mem_neighborFinset] at hac hbc
  by_cases h : Rich G b c
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hbc.ne.symm, hac, h⟩)
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, ⟨hbc, h⟩, hac⟩)

/-- The load received by one ordered dart; nonpoor pairs do not receive a charge. -/
private def load (G : SimpleGraph V) (A : Finset (V × V)) (b c : V) : ℕ :=
  if poor G b c then (centers G A b c).card else 0

private theorem total_charge_eq (G : SimpleGraph V) (A : Finset (V × V)) :
    ∑ p ∈ A, (charged G p.1 p.2).card = ∑ p : V × V, load G A p.1 p.2 := by
  classical
  let token (a b c : V) : ℕ := if poor G b c ∧ (a,b) ∈ A ∧ G.Adj a c then 1 else 0
  calc
    (∑ p ∈ A, (charged G p.1 p.2).card) =
        ∑ p : V × V, if p ∈ A then (charged G p.1 p.2).card else 0 := by
      rw [sum_ite_mem, univ_inter]
    _ = ∑ a, ∑ b, ∑ c, token a b c := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl (fun a _ => sum_congr rfl fun b _ => ?_)
      by_cases h : (a,b) ∈ A <;> simp [token, charged, h, card_filter, -sum_boole]
    _ = ∑ b, ∑ c, ∑ a, token a b c := by
      rw [sum_comm]
      exact sum_congr rfl (fun b _ => sum_comm)
    _ = ∑ p : V × V, load G A p.1 p.2 := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl (fun b _ => sum_congr rfl fun c _ => ?_)
      by_cases h : poor G b c <;> simp [token, h, load, centers, card_filter, -sum_boole]

private theorem total_load_le (G : SimpleGraph V) (A : Finset (V × V))
    (hA : ∀ p ∈ A, p.1 ≠ p.2 ∧ 16 ≤ C G p.1 p.2 ∧ ¬G.Adj p.1 p.2) :
    ∑ p : V × V, load G A p.1 p.2 ≤ 3 * PoorDarts G := by
  classical
  have hswap : (∑ p : V × V, load G A p.2 p.1) = ∑ p : V × V, load G A p.1 p.2 :=
    (Equiv.prodComm V V).sum_comp (fun p : V × V => load G A p.1 p.2)
  have hsix (p : V × V) : load G A p.1 p.2 + load G A p.2 p.1 ≤
      if poor G p.1 p.2 then 6 else 0 := by
    by_cases h : poor G p.1 p.2
    · have h' := (poor_comm G p.1 p.2).mp h
      simpa only [load, if_pos h, if_pos h'] using centers_le_six G A hA _ _ h.2
    · have h' : ¬poor G p.2 p.1 := h ∘ (poor_comm G p.1 p.2).mpr
      simp [load, h, h']
  have hdouble : (∑ p : V × V, load G A p.1 p.2) + (∑ p : V × V, load G A p.1 p.2) ≤
      6 * PoorDarts G := by
    calc
      _ = ∑ p : V × V, (load G A p.1 p.2 + load G A p.2 p.1) := by
        rw [sum_add_distrib, hswap]
      _ ≤ ∑ p : V × V, if poor G p.1 p.2 then 6 else 0 := sum_le_sum (fun p _ => hsix p)
      _ = 6 * PoorDarts G := by
        rw [← sum_filter, sum_const, nsmul_eq_mul, Nat.mul_comm, PoorDarts]
        apply congrArg (fun n : ℕ => 6 * n)
        apply congrArg Finset.card
        exact filter_congr (fun _ _ => Iff.rfl)
  omega

/-- Sharp finite macro budget. Of the common neighbors of each ordered pair,
at most `k` need not charge a poor dart. Charging the rest and averaging the
two orientations of each edge costs at most `3 * PoorDarts G`. -/
theorem sharp_poor_budget (G : SimpleGraph V) (A : Finset (V × V)) (k : ℕ)
    (hA : ∀ p ∈ A, p.1 ≠ p.2 ∧ 16 ≤ C G p.1 p.2 ∧ ¬G.Adj p.1 p.2 ∧
      (Eligible G 7 p.1 p.2).card ≤ k) :
    ∑ p ∈ A, C G p.1 p.2 ≤ 3 * PoorDarts G + k * A.card := by
  classical
  calc
    (∑ p ∈ A, C G p.1 p.2) ≤ ∑ p ∈ A, ((charged G p.1 p.2).card + k) := by
      exact sum_le_sum (fun p hp => (codeg_charge G p.1 p.2).trans
        (Nat.add_le_add_left (hA p hp).2.2.2 _))
    _ = (∑ p ∈ A, (charged G p.1 p.2).card) + k * A.card := by
      rw [sum_add_distrib]; simp [Nat.mul_comm]
    _ ≤ 3 * PoorDarts G + k * A.card := by
      rw [total_charge_eq]
      exact Nat.add_le_add_right (total_load_le G A (fun p hp =>
        ⟨(hA p hp).1, (hA p hp).2.1, (hA p hp).2.2.1⟩)) _

end E713.Port
