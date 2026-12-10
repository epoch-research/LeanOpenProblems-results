import Submission.F96Fibers
import Submission.F96Packet

/-! # Rectangular bound for the actual good-cell graph

With a fixed pin in one slot, a chosen candidate center determines at most `M` original
slot edges. Every such edge fixes the hidden site; at most `2^3` full row tuples can then
occur. We apply the uniform pin certificate after a finite greedy conflict deletion.
The cap is local to the **visible pin**, not the hidden label. Swapping the roles gives
the supported-pin orientation too, without requiring globally bounded alternate load.
-/

noncomputable section

namespace Erdos104.F96KST

open PinTable F96Cleanup F96Cleanup.Stars F96Packet Finset Function
open Classical in
attribute [local instance] propDecidable

variable {E : Type*} {D : Stars E}

def PinLoad (D : Stars E) (M : ℕ) : Prop := ∀ b q,
  (D.es.filter (fun e => D.b e = b ∧ q ∈ D.choices e)).card ≤ M

def BCHolds (D : Stars E) : Prop := ∀ c b, (fiber (D.row c) D.b b).card ≤ 2

theorem pinLoad_of_local {M : ℕ} (G : D.Certified)
    (h : ∀ b q, (D.es.filter (fun e => D.b e = b ∧ D.q' e = q)).card ≤ M) :
    PinLoad D (M+1) := by
  classical
  intro b q
  let A := fiber D.es D.q q
  let B := D.es.filter (fun e => D.b e = b ∧ D.q' e = q)
  have hsub : (D.es.filter fun e => D.b e = b ∧ q ∈ D.choices e) ⊆ A ∪ B := by
    intro e he
    obtain ⟨he,hb,hq⟩ := mem_filter.mp he
    rcases D.mem_choices.mp hq with ht | ha
    · exact mem_union_left _ (mem_fiber.mpr ⟨he,ht.symm⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨he,hb,ha.symm⟩)
  have hA : A.card ≤ 1 := card_le_one.mpr fun i hi j hj =>
    G.actual_inj (mem_fiber.mp hi).1 (mem_fiber.mp hj).1 ((mem_fiber.mp hi).2.trans (mem_fiber.mp hj).2.symm)
  exact (card_le_card hsub).trans ((card_union_le ..).trans ((Nat.add_le_add hA (h b q)).trans_eq (Nat.add_comm ..)))

theorem pinLoad_of_global {M : ℕ} (G : D.Certified) (h : ∀ q, (fiber D.es D.q' q).card ≤ M) :
    PinLoad D (M+1) := pinLoad_of_local G fun b q => (card_le_card (show
      (D.es.filter fun e => D.b e = b ∧ D.q' e = q) ⊆ fiber D.es D.q' q from fun _ he =>
        mem_fiber.mpr ⟨(mem_filter.mp he).1,(mem_filter.mp he).2.2⟩)).trans (h q)

private theorem union_bound {α β : Type*} [DecidableEq β] (A : Finset α) (f : α → Finset β)
    (B : ℕ) (h : ∀ a ∈ A, (f a).card ≤ B) : (A.biUnion f).card ≤ A.card * B :=
  card_biUnion_le.trans (sum_le_card_nsmul A _ _ h)

def shadow (D : Stars E) (z : ℂ) (p : SiteTuple) : Finset SiteTuple :=
  Fintype.piFinset fun j => (fiber (D.row z) D.b (p j)).image D.a

theorem card_shadow_le (bc : BCHolds D) (z : ℂ) (p : SiteTuple) : (shadow D z p).card ≤ 8 := by
  have h (j : Fin 3) : ((fiber (D.row z) D.b (p j)).image D.a).card ≤ 2 := card_image_le.trans (bc z (p j))
  simpa [shadow, Fintype.card_piFinset, Fin.prod_univ_three] using Nat.mul_le_mul (Nat.mul_le_mul (h 0) (h 1)) (h 2)

private def conflicted (D : Stars E) (p : SiteTuple) (j : Fin 3) (q : ℂ) : Finset SiteTuple := by
  classical
  exact (D.es.filter (fun e => D.b e = p j ∧ q ∈ D.choices e)).biUnion fun e => shadow D (D.c e) p

private theorem card_conflicted {M : ℕ} (bc : BCHolds D) (hc : PinLoad D M) (p : SiteTuple) (j : Fin 3) (q : ℂ) :
    (conflicted D p j q).card ≤ M*8 :=
  (union_bound _ _ 8 fun _ _ => card_shadow_le bc ..).trans (Nat.mul_le_mul_right _ (hc _ _))

private theorem mem_conflicted {r p : SiteTuple} (h : (r,p) ∈ D.goodEdges) (j : Fin 3) (q : ℂ)
    (G : D.Certified) (hq : Center (split (r j)) (split (p j)) (split q)) : r ∈ conflicted D p j q := by
  classical
  obtain ⟨u,hu,hend⟩ := mem_image.mp h
  have he := D.mem_allTriples.mp (D.mem_goodTriples.mp hu).1
  have ha (i) : D.a (u i) = r i := congrFun (congrArg Prod.fst hend) i
  have hb (i) : D.b (u i) = p i := congrFun (congrArg Prod.snd hend) i
  rw [← ha,← hb] at hq
  obtain ⟨v,hv,hv'⟩ := (G.center_iff (he j).1 _).mp hq
  have hqv : q = v := congrArg Prod.fst hv'
  refine mem_biUnion.mpr ⟨u j,mem_filter.mpr ⟨(he j).1,hb j,hqv ▸ hv⟩,Fintype.mem_piFinset.mpr ?_⟩
  intro i
  exact mem_image.mpr ⟨u i,mem_fiber.mpr ⟨D.mem_row.mpr ⟨(he i).1,(he i).2.trans (he j).2.symm⟩,hb i⟩,ha i⟩

def Cross (p r t : SiteTuple) : Prop := ∀ j,
  Separate (split (r j)) (split (p j)) (split (t j)) (split (p j))

private theorem cross_symm {p r t} (h : Cross p r t) : Cross p t r := fun j z hz => h j z hz.symm

theorem conflict_le {M : ℕ} (G : D.Certified) (bc : BCHolds D) (load : PinLoad D M)
    {p r : SiteTuple} (X : Finset SiteTuple) (hr : (r,p) ∈ D.goodEdges)
    (hedge : ∀ t ∈ X, (t,p) ∈ D.goodEdges) : (X.filter (fun t => ¬Cross p r t)).card ≤ 48*M := by
  classical
  obtain ⟨u,hu,hend⟩ := mem_image.mp hr
  have he := D.mem_allTriples.mp (D.mem_goodTriples.mp hu).1
  have ha (j) : D.a (u j) = r j := congrFun (congrArg Prod.fst hend) j
  have hb (j) : D.b (u j) = p j := congrFun (congrArg Prod.snd hend) j
  let bad (j : Fin 3) := (D.choices (u j)).biUnion (conflicted D p j)
  have sub : (X.filter (fun t => ¬Cross p r t)) ⊆ univ.biUnion bad := by
    intro t ht
    obtain ⟨ht,hn⟩ := mem_filter.mp ht
    obtain ⟨j,hj⟩ := not_forall.mp hn
    obtain ⟨z,hz⟩ := not_forall.mp hj
    obtain ⟨h1,h2⟩ := not_not.mp hz
    rw [← ha,← hb] at h1
    obtain ⟨q,hq,rfl⟩ := (G.center_iff (he j).1 _).mp h1
    exact mem_biUnion.mpr ⟨j,mem_univ _,mem_biUnion.mpr ⟨q,hq,mem_conflicted (hedge _ ht) j q G h2⟩⟩
  have hbad (j : Fin 3) : (bad j).card ≤ 2*(M*8) := by
    have hc : (D.choices (u j)).card ≤ 2 := card_le_two
    exact (union_bound _ _ (M*8) (fun _ _ => card_conflicted bc load ..)).trans (Nat.mul_le_mul_right _ hc)
  calc
    _ ≤ _ := card_le_card sub
    _ ≤ _ := union_bound _ _ (2*(M*8)) (fun j _ => hbad j)
    _ = 48*M := by simp; ring

section Greedy
variable {V : Type*}

theorem exists_compatible (X : Finset V) (R : V → V → Prop) [DecidableRel R]
    (symm : ∀ x y, R x y → R y x) {d : ℕ} (cap : ∀ x ∈ X, (X.filter (fun y => ¬R x y)).card ≤ d)
    (s : ℕ) (large : s*(d+1) < X.card) : ∃ Y ⊆ X, Y.card=s ∧ (Y : Set V).Pairwise R := by
  classical
  induction s with
  | zero => exact ⟨∅,empty_subset _,rfl,by simp⟩
  | succ n ih =>
    obtain ⟨Y,hY,hn,hR⟩ := ih ((Nat.mul_le_mul_right _ (Nat.le_succ n)).trans_lt large)
    let B := Y.biUnion fun y => X.filter (fun z => ¬R y z)
    have hb : B.card ≤ n*d := hn ▸ union_bound Y _ d fun y hy => cap y (hY hy)
    have hsmall : (Y ∪ B).card < X.card := calc
      _ ≤ Y.card+B.card := card_union_le ..
      _ ≤ n+n*d := Nat.add_le_add hn.le hb
      _ ≤ (n+1)*(d+1) := by nlinarith only [Nat.zero_le d]
      _ < _ := large
    obtain ⟨x,hx,hnot⟩ := not_subset.mp fun h => hsmall.not_ge (card_le_card h)
    have good (y) (hy : y ∈ Y) : R y x := by
      by_contra h
      exact hnot (mem_union_right _ (mem_biUnion.mpr ⟨y,hy,mem_filter.mpr ⟨hx,h⟩⟩))
    refine ⟨insert x Y,insert_subset hx hY,by rw [card_insert_of_notMem (fun h => hnot (mem_union_left _ h)),hn],?_⟩
    rw [coe_insert]; exact hR.insert (fun y hy _ => ⟨symm _ _ (good y hy),good y hy⟩)

end Greedy

def Certificate (s T : ℕ) : Prop := ∀ r : Fin s → SiteTuple,
  (∀ j, Injective fun i => r i j) → (candidates r).encard ≤ T

theorem exists_certificate : ∃ s T, Certificate s T := PinFibers.uniform_pin_bound

theorem rectangle {s T M : ℕ} (C : Certificate s T) (G : D.Certified) (bc : BCHolds D) (load : PinLoad D M)
    (X P : Finset SiteTuple) (hP : T+1 ≤ P.card) (h : ∀ r ∈ X, ∀ p ∈ P, (r,p) ∈ D.goodEdges) :
    X.card ≤ s*((T+1)*(48*M)+1) := by
  classical
  obtain ⟨Q,hQ,cQ⟩ := exists_subset_card_eq hP
  let R (r t : SiteTuple) := ∀ p ∈ Q, Cross p r t
  have cap (r) (hr : r ∈ X) : (X.filter (fun t => ¬R r t)).card ≤ (T+1)*(48*M) := by
    have sub : (X.filter (fun t => ¬R r t)) ⊆ Q.biUnion (fun p => X.filter fun t => ¬Cross p r t) := by
      intro t ht
      obtain ⟨ht,hn⟩ := mem_filter.mp ht
      by_contra h'
      apply hn
      intro p hp
      by_contra ht'
      exact h' (mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨ht,ht'⟩⟩)
    rw [← cQ]
    exact (card_le_card sub).trans (union_bound _ _ _ fun p hp =>
      conflict_le G bc load X (h _ hr _ (hQ hp)) (fun t ht => h t ht _ (hQ hp)))
  by_contra! hl
  obtain ⟨Y,hY,cy,rel⟩ := exists_compatible X R (fun _ _ hh p hp => cross_symm (hh p hp)) cap s hl
  let e := (Y.equivFinOfCardEq cy).symm
  let r (i : Fin s) : SiteTuple := (e i).val
  have hp0 : Q.Nonempty := card_pos.mp (by omega)
  have edge (i : Fin s) {p} (hp : p ∈ Q) : (r i,p) ∈ D.goodEdges := h _ (hY (e i).property) p (hQ hp)
  have sep (i l : Fin s) (hil : i ≠ l) {p} (hp : p ∈ Q) : Cross p (r i) (r l) :=
    rel (e i).property (e l).property (fun he => hil (e.injective (Subtype.ext he))) p hp
  have inj (j : Fin 3) : Injective (fun i => r i j) := by
    intro i l hh
    by_contra hil
    obtain ⟨p,hp⟩ := hp0
    obtain ⟨u,v,_,hc⟩ := (D.cell_of_mem_goodEdges (edge i hp)).2.2.two j
    have hu := (hc u).mpr (Or.inl rfl)
    change r i j = r l j at hh
    have hu' : Center (split (r l j)) (split (p j)) u := by rw [← hh]; exact hu
    exact sep i l hil hp j u ⟨hu,hu'⟩
  have hCand : (Q : Set SiteTuple) ⊆ candidates r := fun p hp =>
    ⟨fun i => (D.cell_of_mem_goodEdges (edge i hp)).2.2,fun i l hil => sep i l hil hp⟩
  have hc := (Set.encard_mono hCand).trans (C r inj)
  rw [Set.encard_coe_eq_coe_finsetCard,cQ] at hc
  have hn : T+1 ≤ T := by exact_mod_cast hc
  omega

theorem commonCap {s T M : ℕ} (C : Certificate s T) (G : D.Certified) (bc : BCHolds D) (load : PinLoad D M) :
    CommonCap D (T+1) (s*((T+1)*(48*M)+1)) := by
  apply CommonCap.of_relation D (R := fun r p => (r,p) ∈ D.goodEdges) (fun _ _ h => h)
  intro X P hP h
  exact rectangle C G bc load X P hP.ge h

theorem exists_commonCap : ∃ s B : ℕ, 0 < s ∧ 0 < B ∧ ∀ {E : Type*} (D : Stars E)
    {M : ℕ}, D.Certified → BCHolds D → PinLoad D M → CommonCap D s (B*(M+1)) := by
  obtain ⟨s,T,C⟩ := exists_certificate
  let a := s*((T+1)*48+1)+1
  refine ⟨T+1,a,by omega,Nat.zero_lt_succ _,fun D M G bc hc P hP => ?_⟩
  apply (commonCap C G bc hc P hP).trans
  dsimp [a]
  nlinarith only [Nat.zero_le M,Nat.zero_le (s*T),Nat.zero_le s]

private theorem genuine_swap {K : Type*} [Field K] {a b c q : Pt K}
    (h : Genuine a b c q) : Genuine b a c q := by
  refine ⟨h.1.symm,h.2.1,fun hz => h.2.2 ?_⟩
  unfold area at *; linear_combination -hz

private theorem cell_swap {K : Type*} [Field K] {a b : Triple K} (h : Cell a b) : Cell b a where
  two j := by simpa only [TwoCenters,Center,and_comm] using h.two j
  apart j l hn q hq := h.apart j l hn q ⟨hq.1.symm,hq.2.symm⟩
  site := by
    obtain ⟨x,hx,hu⟩ := h.site
    have swap {u v : Triple K} {y} (f : Fits u v y) : Fits v u y := fun j =>
      let ⟨q,hq⟩ := f j; ⟨q,genuine_swap hq⟩
    exact ⟨x,swap hx,fun y hy => hu y (swap hy)⟩

def swap (D : Stars E) : Stars E := {D with a := D.b, b := D.a}

theorem certified_swap (G : D.Certified) : (swap D).Certified :=
  ⟨fun e he => genuine_swap (G.genuine e he), G.distinct,
  fun e he q => by simpa only [swap,Center,and_comm] using G.centers e he q,G.actual_inj⟩

theorem mem_goodEdges_swap {r p : SiteTuple} (h : (r,p) ∈ D.goodEdges) : (p,r) ∈ (swap D).goodEdges := by
  obtain ⟨u,hu,e⟩ := mem_image.mp h
  obtain ⟨hall,ha,hb,hc⟩ := D.mem_goodTriples.mp hu
  exact mem_image.mpr ⟨u,(swap D).mem_goodTriples.mpr ⟨hall,hb,ha,cell_swap hc⟩,congrArg Prod.swap e⟩

theorem swapped_pinLoad_of_menu {d : ℕ} (ab : ABCap D)
    (B : ℂ → ℂ → Finset ℂ) (cap : ∀ a q, (B a q).card ≤ d)
    (hits : ∀ e ∈ D.es, ∀ q ∈ D.choices e, D.b e ∈ B (D.a e) q) : PinLoad (swap D) (2*d) := by
  classical
  intro a q
  let F (b : ℂ) := abMarks D a b
  have sub : ((swap D).es.filter (fun e => (swap D).b e = a ∧ q ∈ (swap D).choices e)) ⊆
      (B a q).biUnion F := by
    intro e he
    obtain ⟨he,ha,hq⟩ := mem_filter.mp he
    change D.a e = a at ha
    exact mem_biUnion.mpr ⟨D.b e,ha ▸ hits e he q hq,mem_filter.mpr ⟨he,ha,rfl⟩⟩
  exact (card_le_card sub).trans ((union_bound _ F 2 (fun b _ => ab a b)).trans
    ((Nat.mul_le_mul_right 2 (cap a q)).trans_eq (Nat.mul_comm ..)))

theorem commonCap_swap {s T M : ℕ} (C : Certificate s T) (G : D.Certified) (bc : BCHolds (swap D))
    (load : PinLoad (swap D) M) : CommonCap D (s*((T+1)*(48*M)+1)+1) T := by
  apply CommonCap.of_relation D (R := fun r p => (r,p) ∈ D.goodEdges) (fun _ _ h => h)
  intro X P hP h
  by_contra! hn
  have hc := rectangle C (certified_swap G) bc load P X hn (fun p hp r hr => mem_goodEdges_swap (h r hr p hp))
  omega

theorem commonCap_of_circleMenu {s T d : ℕ} (C : Certificate s T) (G : D.Certified)
    (ac : BCHolds (swap D)) (ab : ABCap D) (B : ℂ → ℂ → Finset ℂ) (cap : ∀ a q, (B a q).card ≤ d)
    (hits : ∀ e ∈ D.es, ∀ q ∈ D.choices e, D.b e ∈ B (D.a e) q) :
    CommonCap D (s*((T+1)*(48*(2*d))+1)+1) T :=
  commonCap_swap C G ac (swapped_pinLoad_of_menu ab B cap hits)

end Erdos104.F96KST
end
