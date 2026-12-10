import Submission.Compiler713.Raw

/-! # The hereditary open-pool compiler
Screen once for collisions of corners at different hubs. Before each logical
line, first remove every neighbor of every previously occupied label and then
recompute the pair-richness bound in the resulting pool. Only 18, not a
positive fraction of sqrt(n), spots on the true line are needed. -/

open Finset SimpleGraph
open scoped Classical
namespace Compiler713
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

abbrev nbd (Z : Finset V) := Z.biUnion (fun z => G.neighborFinset z)

theorem nbd_le {Δ : ℕ} (hΔ : ∀ v,G.degree v≤Δ) (Z : Finset V) : (nbd G Z).card≤ Z.card*Δ := calc
  _ ≤ ∑ z∈Z,(G.neighborFinset z).card := card_biUnion_le
  _ ≤ ∑ _z∈Z,Δ := sum_le_sum (fun z _ => by simpa using hΔ z)
  _ = _ := by simp

theorem sum_in_degree (U : Finset V) : ∑ l,(inSet G U l).card = ∑ p∈U,G.degree p := by
  have h1 (l : V) : inSet G U l = U.filter (fun p => G.Adj p l) := by ext p; simp [G.adj_comm p l]
  simp only [h1]; rw [sum_counts_flip univ U (fun l p => G.Adj p l)]
  apply sum_congr rfl; intro p _
  have hf : univ.filter (G.Adj p) = G.neighborFinset p := by ext l; simp
  rw [hf,G.card_neighborFinset_eq_degree]

namespace Bare

structure SafeAt (π : Point → V) (p : V) : Prop where
  opened : ∀ j,OpenPair G 57 5000 (π j) p
  notAdj : ∀ j,¬G.Adj (π j) p
  apart : ∀ {j k w}, j≠k → G.Adj p w → G.Adj (π j) w → ¬G.Adj (π k) w

private def fixedTriple {x y z : V} (hxy : x≠y) (hzx : z≠x) (hzy : z≠y) : Fin 3 ↪ V :=
  ⟨![x,y,z],by intro i j e; fin_cases i <;> fin_cases j <;> simp_all [Ne.symm]⟩

private theorem choose_slots {V : Type*} (s : Finset V) (k : ℕ) (hs : k ≤ s.card) :
    ∃ e : Fin k ↪ V, ∀ i,e i∈s := by
  obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le (α:=Fin k) (β:=s) (by simpa using hs)
  exact ⟨a.trans (Function.Embedding.subtype _),fun i => (a i).property⟩

private theorem job_of_clean_pair {π : Point ↪ V} {l : Line} {W Z : Finset V} {x y : V}
    (hx : x∈W) (hy : y∈W) (hxy : x≠y) (ok : ∀ p∈W, SafeAt G π p)
    (fresh : ∀ p∈W, p∉Z ∧ ∀ a∈Z,¬G.Adj p a)
    (common15 : 15≤(common G x y).card)
    (clean : ∀ q∈common G x y, (∀ i,¬G.Adj (π i) q) ∧ 18≤(inSet G W q).card) :
    ∃ w : KernelJob → V, RawFlags G π l w ∧ Function.Injective w ∧ ∀ i,w i∉Z := by
  classical
  obtain ⟨b,hb⟩ := choose_slots _ 15 common15
  let F := insert x (insert y (univ.image b))
  have hF : F.card≤17 := by
    have h₀ : (univ.image b).card≤15 := by simpa using (card_image_le (f:=b) (s:=univ))
    have h₁ := card_insert_le y (univ.image b)
    have h₂ := card_insert_le x (insert y (univ.image b))
    change (insert x (insert y (univ.image b))).card≤17; omega
  obtain ⟨z,hz⟩ := card_pos.mp (show 0<(inSet G W (b 0) \ F).card by
    have := (clean _ (hb 0)).2
    have := card_le_card_sdiff_add_card (s:=inSet G W (b 0)) (t:=F); omega)
  obtain ⟨hz,hzF⟩ := mem_sdiff.mp hz
  have hzx : z≠x := fun h => hzF (by simp [F,h])
  have hzy : z≠y := fun h => hzF (by simp [F,h])
  let p := fixedTriple hxy hzx hzy
  have hp (i) : p i∈W := by fin_cases i <;> first | exact hx | exact hy | exact (mem_inter.mp hz).1
  have flags (i : Fin 3) (j : Fin 15) (h : i.val<2 ∨ j=0) : G.Adj (p i) (b j) := by
    fin_cases i
    · exact (G.mem_neighborFinset _ _).mp (mem_inter.mp (hb j)).1
    · exact (G.mem_neighborFinset _ _).mp (mem_inter.mp (hb j)).2
    · have hj : j=0 := by simpa using h
      subst j; exact ((G.mem_neighborFinset _ _).mp (mem_inter.mp hz).2).symm
  have pb (i : Fin 3) (j : Fin 15) : p i ≠ b j := by
    fin_cases i
    · exact ((G.mem_neighborFinset _ _).mp (mem_inter.mp (hb j)).1).ne
    · exact ((G.mem_neighborFinset _ _).mp (mem_inter.mp (hb j)).2).ne
    · exact fun h => hzF (by change z=b j at h; simp [F,h])
  choose r s ker using fun i => (ok _ (hp i)).opened (pointAt l i)
  let c (i : Fin 3) : Bool → V | false => r i | true => s i
  have hac (i) (h) : G.Adj (π (pointAt l i)) (c i h) := by
    cases h with
    | false => exact (ker i).square.2.2.1
    | true => exact (ker i).square.2.2.2.2.1
  have hpc (i) (h) : G.Adj (p i) (c i h) := by
    cases h with
    | false => exact (ker i).square.2.2.2.1
    | true => exact (ker i).square.2.2.2.2.2
  have ci : Function.Injective (Function.uncurry c) := by
    rintro ⟨i,k⟩ ⟨j,q⟩ he
    change c i k=c j q at he
    have ee : i=j := by
      by_contra ne
      exact (ok _ (hp i)).apart ((pointAt_inj l).ne ne) (hpc i k) (hac i k)
        (by rw [he]; exact hac j q)
    subst j
    cases k <;> cases q
    · rfl
    · exact ((ker i).square.2.1 he).elim
    · exact ((ker i).square.2.1 he.symm).elim
    · rfl
  let core := Sum.elim (p : Fin 3 → V) (b : Fin 15 → V)
  have corei : Function.Injective core := by
    rintro (i|i) (j|j) h
    · exact congrArg Sum.inl (p.injective h)
    · exact (pb _ _ h).elim
    · exact (pb _ _ h.symm).elim
    · exact congrArg Sum.inr (b.injective h)
  have cc (k : Job) (q : Fin 3 × Bool) : core k ≠ Function.uncurry c q := by
    intro he
    rcases k with i|j
    · exact (ok _ (hp i)).notAdj _ ((show p i = c q.1 q.2 from he) ▸ hac _ _)
    · exact (clean _ (hb j)).1 _ ((show b j = c q.1 q.2 from he) ▸ hac _ _)
  use Sum.elim core (Function.uncurry c)
  refine ⟨⟨flags,fun i => ker i⟩,?_,?_⟩
  · rintro (i|q) (j|q') h
    · exact congrArg Sum.inl (corei h)
    · exact (cc _ _ h).elim
    · exact (cc _ _ h.symm).elim
    · exact congrArg Sum.inr (ci h)
  · rintro ((i|j)|⟨i,k⟩)
    · exact (fresh _ (hp i)).1
    · exact fun h => (fresh _ hx).2 _ h ((G.mem_neighborFinset _ _).mp (mem_inter.mp (hb j)).1)
    · exact fun h => (fresh _ (hp i)).2 _ h (hpc i k)

set_option maxHeartbeats 1800000 in
/-- The exact candidate-pair obstruction. The RHS cost is cubic in Δ
plus a linear incidence term. No macroscopic near-twin/generic-line estimate. -/
theorem safe_pool_obstruction (free : S.Free G) {Δ : ℕ} (hΔ : ∀ x,G.degree x≤Δ)
    (π : Point ↪ V) (U : Finset V) (ok : ∀ p∈U,SafeAt G π p) :
    ∃ W : Finset V, W⊆U ∧ U.card≤ W.card + 199*(Δ+1) ∧
      (pairSet (fun x y => x≠y ∧ 15≤(common G x y).card) W W).card ≤ 7*Δ^3 + 18*Δ*W.card := by
  classical
  obtain ⟨l,Z,hZ,cover⟩ := raw_cover G free π
  let T := Z ∪ nbd G Z
  let W := U \ T
  have hT : T.card≤199*(Δ+1) := calc
    _ ≤ Z.card+(nbd G Z).card := card_union_le ..
    _ ≤ Z.card+Z.card*Δ := Nat.add_le_add_left (nbd_le G hΔ Z) _
    _ ≤ _ := by nlinarith [Nat.mul_le_mul_right Δ hZ]
  refine ⟨W,sdiff_subset,(card_le_card_sdiff_add_card (s:=U) (t:=T)).trans (Nat.add_le_add_left hT _),?_⟩
  let E := pairSet (fun x y => x≠y ∧ 15≤(common G x y).card) W W
  let A := nbd G (univ.image π)
  let small := (univ : Finset V).filter fun q => (inSet G W q).card<18
  have hA : A.card≤7*Δ := (nbd_le G hΔ _).trans_eq (by rw [card_image_of_injective _ π.injective]; rfl)
  have hit {p : V×V} (hp : p∈E) : ∃ q∈A∪small,q∈common G p.1 p.2 := by
    obtain ⟨hp1,hp2⟩ := mem_filter.mp hp
    obtain ⟨hx,hy⟩ := mem_product.mp hp1
    obtain ⟨hne,hco⟩ := hp2
    by_contra! no
    have clean (q) (hq : q∈common G p.1 p.2) : (∀ i,¬G.Adj (π i) q) ∧ 18≤(inSet G W q).card := by
      constructor
      · intro i h; exact no q (mem_union_left _ (mem_biUnion.mpr ⟨π i,mem_image_of_mem _ (mem_univ i),(G.mem_neighborFinset _ _).mpr h⟩)) hq
      · by_contra! h; exact no q (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩)) hq
    have fr (p) (h:p∈W) : p∉Z ∧ ∀ a∈Z,¬G.Adj p a := by
      have hn := (mem_sdiff.mp h).2
      exact ⟨fun h => hn (mem_union_left _ h), fun a ha he => hn (mem_union_right _
        (mem_biUnion.mpr ⟨a,ha,(G.mem_neighborFinset _ _).mpr he.symm⟩))⟩
    obtain ⟨w,hw,wi,hn⟩ := job_of_clean_pair G (l:=l) hx hy hne (fun _ h => ok _ (mem_sdiff.mp h).1) fr hco clean
    obtain ⟨i,hi⟩ := cover w hw wi; exact hn i hi
  let pairs (q : V) := inSet G W q ×ˢ inSet G W q
  have he : E ⊆ A.biUnion pairs ∪ small.biUnion pairs := by
    intro p hp
    obtain ⟨q,hq,hc⟩ := hit hp
    have hw := mem_product.mp (mem_filter.mp hp).1
    have hboth : p∈pairs q := mem_product.mpr ⟨mem_inter.mpr ⟨hw.1,(G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp (mem_inter.mp hc).1).symm⟩,
      mem_inter.mpr ⟨hw.2,(G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp (mem_inter.mp hc).2).symm⟩⟩
    rcases mem_union.mp hq with h|h
    · exact mem_union_left _ (mem_biUnion.mpr ⟨q,h,hboth⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨q,h,hboth⟩)
  have ha : (A.biUnion pairs).card≤7*Δ^3 := calc
    _ ≤ ∑ q∈A,(pairs q).card := card_biUnion_le
    _ ≤ ∑ _q∈A,Δ^2 := sum_le_sum (fun q _ => by
      simp only [pairs,card_product,←pow_two]
      exact Nat.pow_le_pow_left ((card_le_card inter_subset_right).trans (by simpa using hΔ q)) 2)
    _ ≤ _ := by simp; nlinarith [Nat.mul_le_mul_right (Δ^2) hA]
  have hs : (small.biUnion pairs).card ≤18*Δ*W.card := calc
    _ ≤ ∑ q∈small,(pairs q).card := card_biUnion_le
    _ ≤ ∑ q∈small,18*(inSet G W q).card := sum_le_sum (fun q hq => by
      rw [show (pairs q).card=_ from card_product ..]; exact Nat.mul_le_mul_right _ (mem_filter.mp hq).2.le)
    _ ≤ ∑ q:V,18*(inSet G W q).card := sum_le_sum_of_subset (subset_univ _)
    _ = 18*∑ q∈W,G.degree q := by rw [←mul_sum,sum_in_degree]
    _ ≤ 18*∑ _q∈W,Δ := Nat.mul_le_mul_left _ (sum_le_sum fun q _ => hΔ q)
    _ = _ := by simp [Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm]
  exact (card_le_card he).trans ((card_union_le ..).trans (Nat.add_le_add ha hs))

end Bare
end Compiler713
