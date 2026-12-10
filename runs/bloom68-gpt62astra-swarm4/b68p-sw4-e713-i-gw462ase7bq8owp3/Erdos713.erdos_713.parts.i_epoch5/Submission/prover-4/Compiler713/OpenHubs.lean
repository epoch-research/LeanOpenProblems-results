import Submission.Compiler713.OpenPool

/-! # Seven distinct simultaneous generic hubs with a hereditary open pool
Construct the hub set one label at a time. At each individual port keep a
large number of open incoming choices, excluding heavy terminal pairs and
neighbors of every old common corner before choosing the next hub. -/

open Finset SimpleGraph
open scoped Classical
namespace Compiler713.Bare

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

noncomputable def incoming (p : V) := (univ : Finset V).filter fun h => OpenPair G 57 5000 h p

private structure Good (A : Finset V) (L : ℕ) (p : V) : Prop where
  kernel : ∀ i∈A, OpenPair G 57 5000 i p
  small : ∀ i∈A, (common G p i).card≤L
  notAdj : ∀ i∈A, ¬G.Adj i p
  apart : ∀ {i j w}, i∈A → j∈A → i≠j → G.Adj p w → G.Adj i w → ¬G.Adj j w

omit [DecidableRel G.Adj] in
private theorem large_ports {K : ℕ} (X : Finset V)
    (hn : 0<Fintype.card V) (hu : (Fintype.card V)^2 ≤ K*∑ p∈X,(incoming G p).card) :
    ∃ Y ⊆ X, Fintype.card V≤2*K*Y.card ∧ ∀ p∈Y, Fintype.card V≤2*K*(incoming G p).card := by
  classical
  let n := Fintype.card V
  let Y := X.filter fun p => n≤2*K*(incoming G p).card
  refine ⟨Y, filter_subset ..,?_,fun _ h => (mem_filter.mp h).2⟩
  have one (p) (hp : p∈X) : 2*K*(incoming G p).card ≤ n+(if p∈Y then 2*K*n else 0) := by
    by_cases h:p∈Y
    · simp only [h,ite_true]; have hi := (incoming G p).card_le_univ; change _≤n at hi
      nlinarith [Nat.mul_le_mul_left (2*K) hi]
    · simp only [h,ite_false,add_zero]; exact (lt_of_not_ge (fun he => h (mem_filter.mpr ⟨hp,he⟩))).le
  have hi : (X.filter (·∈Y))=Y := by ext p; simp only [mem_filter]; exact ⟨And.right, fun h => ⟨(mem_filter.mp h).1,h⟩⟩
  have hh := sum_le_sum one
  rw [←mul_sum,sum_add_distrib,←sum_filter,hi] at hh
  simp only [sum_const, Nat.nsmul_eq_mul] at hh
  change n^2≤_ at hu
  apply Nat.le_of_mul_le_mul_left (c:=n) _ hn
  nlinarith [Nat.mul_le_mul_right n (X.card_le_univ : X.card≤n)]

private theorem pick_next {K L Δ D : ℕ} (hD : 0<D) (defL : L=8*K*D^2)
    (maxD : Δ^2≤D^2*Fintype.card V) (hΔ : ∀x,G.degree x≤Δ)
    (room : 8*K*(7+Δ+7*L*Δ)≤Fintype.card V) {A U : Finset V} (hA : A.card≤7)
    (big : ∀p∈U,Fintype.card V≤2*K*(incoming G p).card) (good : ∀p∈U,Good G A L p)
    (nonempty : U.Nonempty) (hn : 0<Fintype.card V) :
    ∃ h∉A, ∃ W⊆U, U.card≤4*K*W.card ∧ ∀p∈W,Good G (insert h A) L p := by
  classical
  let n := Fintype.card V
  let Heavy (p : V) := (univ : Finset V).filter (fun h => L<(common G p h).card)
  let Sh (p : V) := A.biUnion fun i => nbd G (common G p i)
  let Cut (p : V) := (A∪G.neighborFinset p) ∪ Sh p
  let Av (p : V) := incoming G p \ (Heavy p ∪ Cut p)
  have heavy (p : V) : 8*K*(Heavy p).card ≤ n := by
    have hh : L*(Heavy p).card ≤ ∑ h:V,(common G p h).card := calc
      _ = ∑ _h∈Heavy p,L := by simp [Nat.mul_comm]
      _ ≤ ∑ h∈Heavy p,(common G p h).card := sum_le_sum (fun _ h => (mem_filter.mp h).2.le)
      _ ≤ _ := sum_le_sum_of_subset (subset_univ _)
    have hv := sum_in_degree G (G.neighborFinset p)
    change (∑ h:V,(common G p h).card) = _ at hv
    have hV : (∑ h∈G.neighborFinset p,G.degree h) ≤ Δ^2 := calc
      _ ≤ ∑ _h∈G.neighborFinset p,Δ := sum_le_sum fun h _ => hΔ h
      _ ≤ _ := by simpa [pow_two] using Nat.mul_le_mul_right Δ (hΔ p)
    apply Nat.le_of_mul_le_mul_left (c:=D^2) _ (by positivity)
    calc
      _ = L*(Heavy p).card := by rw [defL]; ring
      _ ≤ _ := (hh.trans_eq hv).trans (hV.trans maxD)
  have cutSmall {p} (hp : p∈U) : (Cut p).card≤7+Δ+7*L*Δ := by
    have hSh : (Sh p).card ≤ 7*(L*Δ) := calc
      _ ≤ ∑ i∈A,(nbd G (common G p i)).card := card_biUnion_le
      _ ≤ ∑ _i∈A,L*Δ := sum_le_sum (fun i hi => (nbd_le G hΔ _).trans (Nat.mul_le_mul_right _ ((good p hp).small i hi)))
      _ ≤ _ := by simpa using Nat.mul_le_mul_right (L*Δ) hA
    have hN : (A∪G.neighborFinset p).card≤7+Δ := (card_union_le ..).trans (Nat.add_le_add hA (by simpa using hΔ p))
    exact (card_union_le ..).trans ((Nat.add_le_add hN hSh).trans_eq (by ring))
  have many p (hp : p∈U) : n≤4*K*(Av p).card := by
    have hdel := (card_le_card_sdiff_add_card (s:=incoming G p) (t:=Heavy p ∪ Cut p)).trans
      (Nat.add_le_add_left (card_union_le ..) _)
    change _≤(Av p).card+_ at hdel
    have hc := (Nat.mul_le_mul_left (8*K) (cutSmall hp)).trans room
    have hb := big p hp
    nlinarith [heavy p,Nat.mul_le_mul_left (8*K) hdel]
  have stepG {p h} (hp : p∈U) (hh : h∈Av p) : h∉A ∧ Good G (insert h A) L p := by
    obtain ⟨hin,hn⟩ := mem_sdiff.mp hh
    have h1 : h∉Heavy p := fun he => hn (mem_union_left _ he)
    have h2 : h∉Cut p := fun he => hn (mem_union_right _ he)
    have heavyh : (common G p h).card≤L := le_of_not_gt fun hi => h1 (mem_filter.mpr ⟨mem_univ _,hi⟩)
    have noA : h∉A := fun he => h2 (mem_union_left _ (mem_union_left _ he))
    have noP : ¬G.Adj h p := fun he => h2 (mem_union_left _ (mem_union_right _ ((G.mem_neighborFinset _ _).mpr he.symm)))
    have noS {a w} (ha : a∈A) (hpw : G.Adj p w) (haw : G.Adj a w) : ¬G.Adj h w := fun he =>
      h2 (mem_union_right _ (mem_biUnion.mpr ⟨a,ha,mem_biUnion.mpr ⟨w,mem_inter.mpr
        ⟨(G.mem_neighborFinset _ _).mpr hpw,(G.mem_neighborFinset _ _).mpr haw⟩,(G.mem_neighborFinset _ _).mpr he.symm⟩⟩))
    refine ⟨noA,⟨?_,?_,?_,?_⟩⟩
    · intro i hi; rcases mem_insert.mp hi with rfl|hi
      · exact (mem_filter.mp hin).2
      · exact (good p hp).kernel i hi
    · intro i hi; rcases mem_insert.mp hi with rfl|hi
      · exact heavyh
      · exact (good p hp).small i hi
    · intro i hi; rcases mem_insert.mp hi with rfl|hi
      · exact noP
      · exact (good p hp).notAdj i hi
    · intro i j w hi hj hne ha hb hc
      by_cases ei:i=h <;> by_cases ej:j=h
      · exact hne (ei.trans ej.symm)
      · exact noS ((mem_insert.mp hj).resolve_left ej) ha hc (ei ▸ hb)
      · exact noS ((mem_insert.mp hi).resolve_left ei) ha hb (ej ▸ hc)
      · exact (good p hp).apart ((mem_insert.mp hi).resolve_left ei) ((mem_insert.mp hj).resolve_left ej) hne ha hb hc
  let W (h : V) := U.filter fun p => h∈Av p
  have total : n*U.card ≤ 4*K*∑ h,(W h).card := calc
    _ = ∑ _p∈U,n := by simp [Nat.mul_comm]
    _ ≤ ∑ p∈U,4*K*(Av p).card := sum_le_sum many
    _ = _ := by
      rw [←mul_sum]; congr 1
      have hf := sum_counts_flip (univ : Finset V) U (fun h p => h∈Av p)
      simpa [W] using hf.symm
  have exists_h : ∃h,U.card≤4*K*(W h).card := by
    by_contra! h
    have inst : Nonempty V := Fintype.card_pos_iff.mp hn
    have hs := Finset.sum_lt_sum_of_nonempty (s:=univ) univ_nonempty (fun h' _ => h h')
    rw [←mul_sum] at hs; simp only [sum_const,card_univ,Nat.nsmul_eq_mul] at hs
    exact (not_lt_of_ge total) hs
  obtain ⟨h,hh⟩ := exists_h
  obtain ⟨p,hp⟩ := card_pos.mp (show 0<(W h).card by
    by_contra! hz; have := card_pos.mpr nonempty; rw [show (W h).card=0 by omega] at hh; simp_all)
  exact ⟨h,(stepG (mem_filter.mp hp).1 (mem_filter.mp hp).2).1, W h,filter_subset ..,hh,
    fun p hp => (stepG (mem_filter.mp hp).1 (mem_filter.mp hp).2).2⟩

/-- Finite selection from many open pairs into X. `Δ ≤ D sqrt(n)` and a
fixed lower order bound are enough. `good` is what prevents current-line
corner collisions in the hard core constructor. -/
theorem dense_safe_pool {K Δ D : ℕ} (hD : 0<D) (hn : 0<Fintype.card V)
    (maxD : Δ^2≤D^2*Fintype.card V) (hΔ : ∀x,G.degree x≤Δ)
    (room : 8*K*(7+Δ+7*(8*K*D^2)*Δ)≤Fintype.card V)
    (X : Finset V) (dense : (Fintype.card V)^2≤K*∑ p∈X,(incoming G p).card) :
    ∃ π : Point ↪ V, ∃ U⊆X, Fintype.card V ≤ (4*K)^8*U.card ∧ ∀p∈U,SafeAt G π p := by
  classical
  obtain ⟨Y,hYX,hY,hbig⟩ := large_ports G X hn dense
  let L := 8*K*D^2
  have stages (i : ℕ) (hi : i≤7) : ∃ (A U : Finset V), A.card=i ∧ U⊆Y ∧
      Fintype.card V ≤ (4*K)^(i+1)*U.card ∧ ∀p∈U, Good G A L p := by
    induction i with
    | zero =>
      refine ⟨∅,Y,rfl,Subset.rfl,by simpa using hY.trans (Nat.mul_le_mul_right Y.card (by omega : 2*K≤4*K)),?_⟩
      intro p _; exact ⟨by simp,by simp,by simp,by simp⟩
    | succ i ih =>
      obtain ⟨A,U,ha,hu,hvol,hg⟩ := ih (by omega)
      have hNon : U.Nonempty := card_pos.mp (by by_contra! h; rw [show U.card=0 by omega] at hvol; simp_all)
      obtain ⟨v,hv,W,hw,hh,hG⟩ := pick_next G hD (L:=L) rfl maxD hΔ room (A:=A) (by omega)
        (fun p hp => hbig p (hu hp)) hg hNon hn
      exact ⟨insert v A,W,by simp [hv,ha],hw.trans hu,hvol.trans (by
        have h := Nat.mul_le_mul_left ((4*K)^(i+1)) hh
        rwa [Nat.pow_succ (4*K) (i+1),Nat.mul_assoc] ),hG⟩
  obtain ⟨A,U,ha,hu,hv,hg⟩ := stages 7 (by decide)
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α:=Point) (β:=A) (by rw [Fintype.card_coe,ha]; decide)
  let π := f.trans (Function.Embedding.subtype _)
  exact ⟨π,U,hu.trans hYX,hv,fun p hp =>
    ⟨fun i => (hg _ hp).kernel _ (f i).property,fun i => (hg _ hp).notAdj _ (f i).property,
      fun {i j _} hn h h' => (hg _ hp).apart (f i).property (f j).property (π.injective.ne hn) h h'⟩⟩

end Compiler713.Bare
