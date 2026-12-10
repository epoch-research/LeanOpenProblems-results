import Submission.E713.LinkColumns

/-! # Reusable directed links

With pivots now fixed, exclude the old labels off the respective pivot by *row*
loads. Only after choosing the port edge do we build the right certificate;
its erasure list includes the entire bottom pin, including the left pivot.
-/
namespace E713.Pack.Link
open Finset SimpleGraph Gadget
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {R K : ℕ}

open scoped Classical in
private noncomputable def rowUsers (S : Finset (V × V)) (F : V × V → Finset V) (d z : V) :=
  univ.filter fun x => (d,x) ∈ S ∧ z ∈ F (d,x)

open scoped Classical in
private theorem row_bound (S : Finset (V × V)) (F : V × V → Finset V) (d z : V) :
    (rowUsers S F d z).card ≤ (S.filter fun p => p.1 = d ∧ z ∈ F p).card := by
  apply card_le_card_of_injOn (fun x => (d,x))
  · intro x hx; obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨h₁,rfl,h₂⟩
  · intro _ _ _ _ he; exact (Prod.mk.inj he).2

open scoped Classical in
private theorem choose_edge (win : Window G R K) {E : Bottom G} {T : TopSupply G}
    (load : E.Loaded G R K) (supply : T.Loaded G E R K) {d : V × V}
    (many : 10004*(K*R)^2 < (supports E T d).card) (W : Finset V) (size : W.card ≤ 5002) :
    ∃ e ∈ supports E T d, Disjoint (W.erase d.1) (E.parts G (d.1,e.1)) ∧
      Disjoint (W.erase d.2) (T.shield (d.2,e.2)) := by
  classical
  let A (z : V) := rowUsers E.rel (E.parts G) d.1 z
  let B (z : V) := rowUsers T.rel T.shield d.2 z
  let L (z : V) := rectEdges G (A z) univ
  let M (z : V) := rectEdges G univ (B z)
  have capL (z : V) (hz : z ∈ W.erase d.1) : (L z).card ≤ (K*R)^2 := by
    apply (rect_left win (A z) univ).trans
    simpa only [sq] using Nat.mul_le_mul_right (K*R) ((row_bound ..).trans (load.row d.1 z (mem_erase.mp hz).1))
  have capM (z : V) (hz : z ∈ W.erase d.2) : (M z).card ≤ (K*R)^2 := by
    apply (rect_right win univ (B z)).trans
    simpa only [sq] using Nat.mul_le_mul_right (K*R) ((row_bound ..).trans (supply.row d.2 z (mem_erase.mp hz).1))
  let bad := (W.erase d.1).biUnion L ∪ (W.erase d.2).biUnion M
  have cL : ((W.erase d.1).biUnion L).card ≤ 5002*(K*R)^2 := card_biUnion_le.trans (by
    have h := sum_le_sum capL
    simp only [sum_const,nsmul_eq_mul,Nat.cast_id] at h
    exact h.trans (Nat.mul_le_mul_right _ (card_erase_le.trans size)))
  have cM : ((W.erase d.2).biUnion M).card ≤ 5002*(K*R)^2 := card_biUnion_le.trans (by
    have h := sum_le_sum capM
    simp only [sum_const,nsmul_eq_mul,Nat.cast_id] at h
    exact h.trans (Nat.mul_le_mul_right _ (card_erase_le.trans size)))
  have cb : bad.card ≤ 10004*(K*R)^2 := (card_union_le ..).trans (by omega)
  obtain ⟨e,he,hgood⟩ := exists_mem_notMem_of_card_lt_card (cb.trans_lt many)
  obtain ⟨ha,hb,ht,_⟩ := mem_filter.mp he
  refine ⟨e,he,disjoint_left.mpr ?_,disjoint_left.mpr ?_⟩
  · intro z hz hit; apply hgood; apply mem_union_left _; apply mem_biUnion.mpr
    exact ⟨z,hz,mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,hb,hit⟩,mem_univ _⟩,mem_arcs.mp ha⟩⟩
  · intro z hz hit; apply hgood; apply mem_union_right _; apply mem_biUnion.mpr
    exact ⟨z,hz,mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,ht,hit⟩⟩,mem_arcs.mp ha⟩⟩

open scoped Classical in
omit [Fintype V] in
private theorem realize {E : Bottom G} {T : TopSupply G} {u x y v : V} (h : Clean E T (u,y) (x,v))
    {W : Finset V} (size : W.card ≤ 5002) (left : Disjoint (W.erase u) (E.parts G (u,x)))
    (right : Disjoint (W.erase y) (T.shield (y,v))) :
    u ≠ y ∧ ∃ P : PinAt G u x, ∃ Q : PlusAt G y v,
      Disjoint (insert x (univ.map P.inside)) W ∧ Disjoint (insert v (univ.map Q.inside)) W ∧
      Disjoint (insert x (univ.map P.inside)) (insert v (univ.map Q.inside)) := by
  classical
  obtain ⟨hp,hq,sep⟩ := h
  let S := E.parts G (u,x)
  let P := E.pin (u,x) hp
  have mem (z : PinLabels) : P.whole z ∈ S := by
    simp only [S,Bottom.parts,dif_pos hp]; exact mem_map_of_mem _ (mem_univ _)
  have uS : u ∈ S := mem (.inl false)
  have sub : insert x (univ.map P.inside) ⊆ S := by
    apply insert_subset (mem (.inl true)); intro t ht; obtain ⟨i,_,rfl⟩ := mem_map.mp ht; exact mem (.inr i)
  obtain ⟨hy,hv,ne⟩ := T.ends (y,v) hq
  refine ⟨fun eq => disjoint_left.mp sep uS (eq.symm ▸ hy),?_⟩
  let avoid := W.erase y ∪ S
  have size' : avoid.card ≤ 10000 := (card_union_le ..).trans (by
    have hs : S.card = 21 := parts_card E hp
    have := (card_erase_le (s := W) (a := y)).trans size; omega)
  obtain ⟨Q,hQ⟩ := T.buildPlus (y,v) hq avoid size' (disjoint_union_left.mpr ⟨right,sep⟩)
  obtain ⟨offW,offS⟩ := disjoint_union_right.mp hQ
  have uout : u ∉ insert x (univ.map P.inside) := by
    intro hu; rcases mem_insert.mp hu with eq|hu
    · exact P.terminals_ne eq
    obtain ⟨i,_,eq⟩ := mem_map.mp hu; exact (P.fresh i).1 eq
  have yout : y ∉ univ.map Q.inside := by
    intro hy; obtain ⟨⟨i,z⟩,_,eq⟩ := mem_map.mp hy; exact (Q.fresh i z).1 eq
  refine ⟨P,Q,disjoint_of_erase_right uout (disjoint_of_subset_left sub left.symm),?_,?_⟩
  · apply disjoint_insert_left.mpr; refine ⟨?_,disjoint_of_erase_right yout offW⟩
    intro hW; exact disjoint_left.mp right (mem_erase.mpr ⟨ne.symm,hW⟩) hv
  · exact disjoint_of_subset_left sub (disjoint_insert_right.mpr ⟨fun hS => disjoint_left.mp sep hS hv,offS.symm⟩)

/-- A plentiful clean support is a directed link, reusable for *every* erasure list. -/
theorem linked_of_many (win : Window G R K) {E : Bottom G} {T : TopSupply G}
    (load : E.Loaded G R K) (supply : T.Loaded G E R K) {d : V × V}
    (many : 10004*(K*R)^2 < (supports E T d).card) : Linked G d.1 d.2 := by
  classical
  have go (W : Finset V) (size : W.card ≤ 5002) := choose_edge win load supply many W size
  obtain ⟨e,he,hl,hr⟩ := go ∅ (by simp)
  refine ⟨(realize (mem_filter.mp he).2 (by simp) hl hr).1,?_⟩
  intro Z size
  let W := insert d.2 (insert d.1 Z)
  have size' : W.card ≤ 5002 := (card_insert_le ..).trans (by have := card_insert_le d.1 Z; omega)
  obtain ⟨e,he,hl,hr⟩ := go W size'
  obtain ⟨P,Q,hP,hQ,sep⟩ := (realize (mem_filter.mp he).2 size' hl hr).2
  exact ⟨e.1,e.2,P,Q,mem_arcs.mp (mem_filter.mp he).1,hP,hQ,sep⟩

/-- After the exceptional supports are discarded the link relation has positive
absolute density on the `R²` by `R²` scale. -/
theorem links_dense (win : Window G R K) {E : Bottom G} {T : TopSupply G}
    (load : E.Loaded G R K) (supply : T.Loaded G E R K) (pos : 0 < R) (large : 20052*K^7 ≤ R) :
    R^4 ≤ (2*K^6)*(links G).card := by
  classical
  have pt (d : V × V) : (supports E T d).card ≤
      10004*(K*R)^2 + if Linked G d.1 d.2 then K*R^3 else 0 := by
    split_ifs with h
    · exact ((card_filter_le ..).trans (arc_cap win)).trans (Nat.le_add_left ..)
    · simpa only [add_zero] using le_of_not_gt (fun h' => h (linked_of_many win load supply h'))
  have sm := sum_le_sum (s := univ) fun d _ => pt d
  rw [sum_add_distrib,← sum_filter (fun d : V × V => Linked G d.1 d.2) (fun _ => K*R^3)] at sm
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id,card_univ] at sm
  change _ ≤ Fintype.card (V × V)*(10004*(K*R)^2) + (links G).card*(K*R^3) at sm
  have cap : Fintype.card (V × V) ≤ R^4 := by
    rw [Fintype.card_prod]; nlinarith only [Nat.mul_le_mul win.card_le win.card_le]
  have upper : (∑ d, (supports E T d).card) ≤ 10004*K^2*R^6 + (links G).card*(K*R^3) := by
    nlinarith only [sm,Nat.mul_le_mul_right (10004*(K*R)^2) cap]
  apply Nat.le_of_mul_le_mul_right _ (pow_pos pos 3)
  nlinarith only [clean_mass win load supply pos,Nat.mul_le_mul_left (K^5) upper,
    Nat.mul_le_mul_right (R^6) large]

end E713.Pack.Link
