import Submission.RoutingDefs

/-! Finite packing and common-neighborhood selection for the global routing lemma. -/
namespace Erdos713.Routing.LayoutProof
open Finset
set_option backward.isDefEq.respectTransparency false

/-- A maximal packing covers the entire family by collisions with its used labels. -/
lemma maximal_pack {I W : Type*} [DecidableEq W] (T : Finset I) (F : I → Finset W)
    (hne : ∀ i ∈ T, (F i).Nonempty) :
    ∃ M ⊆ T, (M : Set I).PairwiseDisjoint F ∧ ∀ i ∈ T, ¬Disjoint (F i) (M.biUnion F) := by
  classical
  let choices := T.powerset.filter fun (M : Finset I) ↦ (M : Set I).PairwiseDisjoint F
  have h0 : ∅ ∈ choices := by simp [choices]
  obtain ⟨M,hm,hmax⟩ := exists_max_image choices card ⟨_,h0⟩
  obtain ⟨hMT,sep⟩ : M ⊆ T ∧ (M : Set I).PairwiseDisjoint F := by simpa [choices] using hm
  refine ⟨M,hMT,sep,?_⟩
  intro i hi hdis
  have sub {j : I} (hj : j ∈ M) : F j ⊆ M.biUnion F := fun _ hz ↦ mem_biUnion.mpr ⟨_,hj,hz⟩
  have him : i ∉ M := fun h ↦ (hne i hi).elim fun z hz ↦ disjoint_left.mp hdis hz (sub h hz)
  have hnew : insert i M ∈ choices := by
    apply mem_filter.mpr
    exact ⟨mem_powerset.mpr (insert_subset hi hMT), by
      rw [coe_insert]; exact sep.insert (fun _ hj _ ↦ hdis.mono_right (sub hj))⟩
  have := hmax _ hnew
  rw [card_insert_of_notMem him] at this
  omega

/-- An arbitrary finite label type can index distinct elements of a sufficiently large set. -/
lemma index_set (I : Type*) [Fintype I] {W : Type*} {s : Finset W} (hs : Fintype.card I ≤ s.card) :
    ∃ f : I ↪ W, ∀ i, f i ∈ s := by
  obtain ⟨e⟩ : Nonempty (I ↪ s) := Function.Embedding.nonempty_iff_card_le.mpr (by simpa using hs)
  exact ⟨e.trans (.subtype _), fun i ↦ (e i).2⟩

/-- The fixed center--anchor labels can be made globally disjoint by retaining a
constant fraction of the centers. No randomness or exceptional stars are needed. -/
lemma match_anchors {W : Type*} [Fintype W] [DecidableEq W] {d D c : ℕ} (hd : 0 < d)
    (H : SimpleGraph W) (X : Finset W) (P : W → Finset W)
    (hdeg : ∀ x, (Nbh H x).card ≤ D*d)
    (hP : ∀ x ∈ X, d ≤ c*(P x).card ∧ P x ⊆ Nbh H x) :
    ∃ p : W → W, (∀ x ∈ X, p x ∈ P x) ∧ ∃ S ⊆ X,
      X.card ≤ 2*(1+c*D)*S.card ∧ (S : Set W).PairwiseDisjoint (fun x ↦ {x,p x} : W → Finset W) := by
  classical
  let E := (X ×ˢ (univ : Finset W)).filter fun e ↦ e.2 ∈ P e.1
  let F := fun (e : W × W) ↦ ({e.1,e.2} : Finset W)
  obtain ⟨M,hME,sep,covers⟩ := maximal_pack E F (fun e _ ↦ ⟨e.1,mem_insert_self ..⟩)
  let S := M.image Prod.fst
  have pick (x : W) (hx : x ∈ S) : ∃ y, (x,y) ∈ M := by
    obtain ⟨⟨u,v⟩,h,rfl⟩ := mem_image.mp hx
    exact ⟨v,h⟩
  let p := fun x ↦ if h : x ∈ S then (pick x h).choose else
    if h' : x ∈ X then (card_pos.mp (Nat.pos_of_mul_pos_left (hd.trans_le (hP x h').1))).choose else x
  have hpm {x} (h : x ∈ S) : (x,p x) ∈ M := by simpa only [p,dif_pos h] using (pick x h).choose_spec
  have spec {e : W × W} (h : e ∈ M) : e.1 ∈ X ∧ e.2 ∈ P e.1 := by simpa [E] using hME h
  have hSX : S ⊆ X := fun _ hx ↦ (spec (hpm hx)).1
  have hp {x} (hx : x ∈ X) : p x ∈ P x := by
    by_cases hs : x ∈ S
    · exact (spec (hpm hs)).2
    · simp only [p,dif_neg hs,dif_pos hx]; exact Classical.choose_spec _
  have uniq {e : W × W} (he : e ∈ M) : e = (e.1,p e.1) := by
    have hh := hpm (mem_image_of_mem Prod.fst he)
    by_contra hn
    exact disjoint_left.mp (sep he hh hn) (mem_insert_self ..) (mem_insert_self ..)
  let Z := M.biUnion F
  have hZ : Z.card ≤ 2*S.card := by
    have hMS : M.card = S.card := (card_image_of_injOn (f := Prod.fst) (s := M) (by
      intro e he f hf (hef : e.1 = f.1); exact (uniq he).trans ((by rw [hef]) : (e.1,p e.1) = (f.1,p f.1)) |>.trans (uniq hf).symm)).symm
    exact (card_biUnion_le_card_mul _ _ 2 (fun _ _ ↦ card_le_two)).trans_eq (by rw [hMS,mul_comm])
  have sub {x} (hx : x ∈ X \ Z) : P x ⊆ Z := by
    intro y hy
    have hxy : (x,y) ∈ E := by simp [E,(mem_sdiff.mp hx).1,hy]
    obtain ⟨z,hz,hZ'⟩ := not_disjoint_iff.mp (covers _ hxy)
    rcases (show z = x ∨ z = y by simpa [F] using hz) with rfl | rfl
    · exact False.elim ((mem_sdiff.mp hx).2 hZ')
    · exact hZ'
  let R := fun x y ↦ y ∈ P x
  have hab {x} (hx : x ∈ X \ Z) : Z.bipartiteAbove R x = P x := by
    ext y; exact mem_filter.trans ⟨And.right,fun h ↦ ⟨sub hx h,h⟩⟩
  have hl : (X \ Z).card*d ≤ c*(Z.card*(D*d)) := calc
    _ = ∑ _x ∈ X \ Z, d := by simp
    _ ≤ ∑ x ∈ X \ Z, c*(Z.bipartiteAbove R x).card := sum_le_sum fun x hx ↦ by rw [hab hx]; exact (hP x (mem_sdiff.mp hx).1).1
    _ = c * ∑ y ∈ Z, ((X \ Z).bipartiteBelow R y).card := by rw [← mul_sum,sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow]
    _ ≤ c*(Z.card*(D*d)) := Nat.mul_le_mul_left _ <| sum_le_card_nsmul _ _ _ (fun y _ ↦ (card_le_card (t := Nbh H y) (fun x hx ↦
      mem_Nbh.mpr (mem_Nbh.mp ((hP x (mem_sdiff.mp (mem_filter.mp hx).1).1).2 (mem_filter.mp hx).2)).symm)).trans (hdeg y))
  have hcut := Nat.le_of_mul_le_mul_right (show (X \ Z).card*d ≤ (c*D*Z.card)*d from hl.trans_eq (by ring)) hd
  have htot : X.card ≤ (X \ Z).card + Z.card := card_le_card_sdiff_add_card
  refine ⟨p,fun _ hx ↦ hp hx,S,hSX,?_,fun x hx y hy hn ↦ sep (hpm hx) (hpm hy) (fun e ↦ hn (congrArg Prod.fst e))⟩
  calc X.card ≤ c*D*Z.card + Z.card := htot.trans (Nat.add_le_add_right hcut _)
       _ = (1+c*D)*Z.card := by ring
       _ ≤ (1+c*D)*(2*S.card) := Nat.mul_le_mul_left _ hZ
       _ = _ := by ring

/-- A fixed denominator for the retained common columns after `k` row selections. -/
def keep (E k : ℕ) := 2*E*(4*E)^k

/-- Dense bipartite selection allowing column-dependent forbidden choices, which
may also depend on all previously selected rows. -/
lemma common_rows {W V : Type*} [DecidableEq W] (X : Finset W) (Y : Finset V) (N : V → Finset W)
    (Good : Finset W → V → Prop) {t E : ℕ} (k : ℕ) (ht : 0 < t) (_he : 0 < E)
    (hx : X.card ≤ t) (hy : Y.card ≤ t) (hn : ∀ y ∈ Y, N y ⊆ X)
    (edges : t^2 ≤ E*∑ y ∈ Y, (N y).card) (init : ∀ y ∈ Y, Good ∅ y)
    (advance : ∀ S : Finset W, S ⊆ X → S.card < k → ∀ y ∈ Y, Good S y →
      ∃ F : Finset W, 4*E*F.card ≤ t ∧ ∀ x ∈ N y, x ∉ F → x ∉ S ∧ Good (insert x S) y) :
    ∃ S ⊆ X, S.card = k ∧ ∃ C ⊆ Y, t ≤ keep E k*C.card ∧ ∀ y ∈ C, Good S y := by
  classical
  let hi := fun y ↦ t ≤ 2*E*(N y).card
  let C₀ := Y.filter hi
  have hsum : 2*E*∑ y ∈ Y, (N y).card ≤ Y.card*t + C₀.card*(2*E*t) := calc
    _ = ∑ y ∈ Y, 2*E*(N y).card := mul_sum ..
    _ ≤ ∑ y ∈ Y, (t + if hi y then 2*E*t else 0) := by
      apply sum_le_sum; intro y hy
      split_ifs with h
      · exact (Nat.mul_le_mul_left _ ((card_le_card (hn y hy)).trans hx)).trans (Nat.le_add_left ..)
      · simpa using (le_of_not_ge h)
    _ = _ := by rw [sum_add_distrib, ← sum_filter]; simp [C₀]
  have hc₀ : t ≤ 2*E*C₀.card := by
    apply Nat.le_of_mul_le_mul_right (b := 2*E*C₀.card) (c := t) _ ht
    have h1 := Nat.mul_le_mul_left 2 edges
    rw [← mul_assoc] at h1
    have h2 := h1.trans (hsum.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hy) _))
    nlinarith only [h2]
  suffices aux : ∀ j ≤ k, ∃ S ⊆ X, S.card = j ∧ ∃ C ⊆ C₀, t ≤ keep E j*C.card ∧ ∀ y ∈ C, Good S y by
    obtain ⟨S,hs,hj,C,hC,ht',hg⟩ := aux k le_rfl
    exact ⟨S,hs,hj,C,hC.trans (filter_subset ..),ht',hg⟩
  intro j hj
  induction j with
  | zero => exact ⟨∅,empty_subset _,card_empty,C₀,Subset.rfl,by simpa [keep] using hc₀,fun y hy ↦ init y (mem_filter.mp hy).1⟩
  | succ j ih =>
    obtain ⟨S,hS,hj',C,hC,hm,hgood⟩ := ih (by omega)
    let r := fun x y ↦ x ∈ N y ∧ x ∉ S ∧ Good (insert x S) y
    have hlow (y : V) (h : y ∈ C) : t ≤ 4*E*(X.bipartiteBelow r y).card := by
      obtain ⟨hyY,hhi⟩ := mem_filter.mp (hC h)
      obtain ⟨F,hF,hnew⟩ := advance S hS (by omega) y hyY (hgood y h)
      have hsub : N y \ F ⊆ X.bipartiteBelow r y := fun x hx ↦ mem_filter.mpr ⟨hn y hyY (mem_sdiff.mp hx).1,
        (mem_sdiff.mp hx).1,hnew x (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2⟩
      have hle : (N y).card ≤ (X.bipartiteBelow r y).card + F.card := card_le_card_sdiff_add_card.trans (Nat.add_le_add_right (card_le_card hsub) _)
      have hh := (show t ≤ 2*E*(N y).card from hhi).trans (Nat.mul_le_mul_left _ hle)
      nlinarith only [hh,hF]
    have hXpos : X.Nonempty := by
      obtain ⟨y,hyC⟩ := card_pos.mp (Nat.pos_of_mul_pos_left (ht.trans_le hm))
      exact (card_pos.mp (Nat.pos_of_mul_pos_left (ht.trans_le (hlow _ hyC)))).mono (filter_subset ..)
    obtain ⟨x,hxX,hmax⟩ := exists_max_image X (fun x ↦ (C.bipartiteAbove r x).card) hXpos
    let C' := C.bipartiteAbove r x
    have hmc : C.card ≤ 4*E*C'.card := by
      apply Nat.le_of_mul_le_mul_right (c := t) _ ht
      calc
        C.card*t = ∑ _y ∈ C, t := by simp
        _ ≤ ∑ y ∈ C, 4*E*(X.bipartiteBelow r y).card := sum_le_sum hlow
        _ = 4*E*∑ x ∈ X, (C.bipartiteAbove r x).card := by rw [← mul_sum,sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow]
        _ ≤ 4*E*(X.card*C'.card) := Nat.mul_le_mul_left _ (sum_le_card_nsmul _ _ _ hmax)
        _ ≤ 4*E*(t*C'.card) := by gcongr
        _ = _ := by ring
    obtain ⟨y,hy'⟩ := card_pos.mp (Nat.pos_of_mul_pos_left ((Nat.pos_of_mul_pos_left (ht.trans_le hm)).trans_le hmc))
    have hxs : x ∉ S := (mem_filter.mp hy').2.2.1
    refine ⟨insert x S,insert_subset hxX hS,by rw [card_insert_of_notMem hxs,hj'],C',(filter_subset ..).trans hC,?_,fun y h ↦ (mem_filter.mp h).2.2.2⟩
    exact (hm.trans (Nat.mul_le_mul_left _ hmc)).trans_eq (by simp only [keep,pow_succ]; ring)

end Erdos713.Routing.LayoutProof
