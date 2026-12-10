import Submission.PocketCore

/-! # Robust subpockets of indexed marked triples

The marked rows keep their actual center identities, not just a deduplicated set of site
triples. First use pair multiplicity to choose linear rows, then maximize the density
functional on induced subsets of sites. -/

noncomputable section
namespace Erdos104.MarkedPocket
open Finset HeightFrame
variable {R V : Type*} [DecidableEq R] [DecidableEq V]

def LinearRows (row : R → Finset V) (O : Finset R) : Prop :=
  (O : Set R).Pairwise fun e f ↦ ((row e) ∩ (row f)).card ≤ 1

/-- Conflicts are charged to one of the three unordered pairs of the selected row. -/
theorem linearize (row : R → Finset V) (H : Finset R) (K : ℕ) (h3 : ∀e∈H, (row e).card=3)
    (cap : ∀i j : V, i≠j → (H.filter (fun e ↦ i∈row e ∧ j∈row e)).card ≤ K) :
    ∃ O ⊆ H, LinearRows row O ∧ H.card ≤ (3*K)*O.card := by
  classical
  let F := H.powerset.filter (LinearRows row)
  have hF : F.Nonempty := ⟨∅,by simp [F,LinearRows]⟩
  obtain ⟨O,hO,hm⟩ := F.exists_max_image Finset.card hF
  obtain ⟨hsub,lin⟩ := mem_filter.mp hO
  have hOH := mem_powerset.mp hsub
  let N (e : R) := ((row e).powersetCard 2).biUnion fun p ↦ H.filter fun f ↦ p ⊆ row f
  have near {a b : R} (hb : b∈H) (hab : 2 ≤ ((row a)∩(row b)).card) : b∈N a := by
    obtain ⟨p,hp,hc⟩ := exists_subset_card_eq hab
    exact mem_biUnion.mpr ⟨p,mem_powersetCard.mpr ⟨hp.trans inter_subset_left,hc⟩,
      mem_filter.mpr ⟨hb,hp.trans inter_subset_right⟩⟩
  have cover : H ⊆ O.biUnion N := by
    intro e he
    by_contra h
    have heO : e∉O := fun hin ↦ h (mem_biUnion.mpr ⟨e,hin,near he (by simp [h3 e he])⟩)
    have enear (f : R) (hf : f∈O) : ((row e)∩(row f)).card ≤ 1 := by
      by_contra! hn
      exact h (mem_biUnion.mpr ⟨f,hf,near he (by rwa [inter_comm])⟩)
    have hins : insert e O ∈ F := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset he hOH),?_⟩
      unfold LinearRows
      rw [coe_insert]
      exact lin.insert (fun b hb _ ↦ ⟨enear _ hb,by rw [inter_comm]; exact enear _ hb⟩)
    have hh := hm _ hins
    simp [card_insert_of_notMem heO] at hh
  have bound (e : R) (he : e∈O) : (N e).card ≤ 3*K := by
    refine card_biUnion_le.trans ?_
    calc ∑ p ∈ (row e).powersetCard 2, (H.filter fun f ↦ p ⊆ row f).card
        ≤ ∑ _ ∈ (row e).powersetCard 2, K := by
          apply sum_le_sum
          intro p hp
          obtain ⟨i,j,hne,rfl⟩ := card_eq_two.mp (mem_powersetCard.mp hp).2
          simpa only [insert_subset_iff,singleton_subset_iff] using cap i j hne
      _ = 3*K := by simp only [sum_const,card_powersetCard,h3 _ (hOH he),smul_eq_mul]; rfl
  refine ⟨O,hOH,lin,(card_le_card cover).trans (card_biUnion_le.trans ?_)⟩
  simpa only [sum_const,smul_eq_mul,mul_comm] using sum_le_sum bound

/-- On a linear roster of bona fide triples each original center is identified
by its triple; removing repeated rows has not silently discarded actual multiplicity. -/
theorem LinearRows.injective {row : R → Finset V} {O : Finset R} (h : LinearRows row O)
    (hrow : ∀e∈O, 1<(row e).card) : Set.InjOn row O := by
  intro a ha b hb heq
  by_contra hne
  have cut := h ha hb hne
  simp only [←heq,inter_self] at cut
  exact (hrow a ha).not_ge cut

omit [DecidableEq R] in
theorem LinearRows.triples {row : R → Finset V} {O : Finset R} (h : LinearRows row O) :
    Linear (O.image row) := by
  intro s hs t ht hst i hi j hj
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hs
  obtain ⟨b,hb,rfl⟩ := mem_image.mp ht
  exact card_le_one_iff.mp (h ha hb (fun he ↦ hst (congrArg _ he))) (mem_inter.mpr hi) (mem_inter.mpr hj)

lemma LinearRows.card_bound [Fintype V] {row : R→Finset V} {O : Finset R}
    (h : LinearRows row O) (hrow : ∀e∈O, 1<(row e).card) : O.card ≤ Fintype.card V^2 := by
  classical
  have h2 (e : O) : ∃ i∈row e, ∃j∈row e, i≠j := one_lt_card.mp (hrow e e.2)
  choose i hi j hj hne using h2
  let f (e : O) := (i e,j e)
  have hf : Function.Injective f := by
    intro a b eqv
    by_contra ab
    have cut := card_le_one.mp (h a.2 b.2 (Subtype.coe_injective.ne ab))
    have hab : i a=i b := congrArg Prod.fst eqv
    have jab : j a=j b := congrArg Prod.snd eqv
    exact hne a (cut _ (mem_inter.mpr ⟨hi a,hab ▸ hi b⟩) _ (mem_inter.mpr ⟨hj a,jab ▸ hj b⟩))
  simpa only [Fintype.card_coe,Fintype.card_prod,sq] using Fintype.card_le_of_injective f hf

private def mask (row : R→Finset V) (O : Finset R) (U : Finset V) := O.filter fun e ↦ row e ⊆ U

omit [DecidableEq V] in
private lemma all_mapped (U : Finset V) (t : Finset U) :
    t.map (Function.Embedding.subtype (·∈U)) ⊆ U := by
  intro i hi
  obtain ⟨j,_,rfl⟩ := mem_map.mp hi
  exact j.2

variable [Fintype V]

omit [DecidableEq R] in
private theorem mask_equiv (row : R→Finset V) (O : Finset R) (U : Finset V)
    (hinj : Set.InjOn row O) :
    ∃ e : mask row O U ≃ induced (O.image row) U,
      ∀a : mask row O U, ((e a : Finset U).map (Function.Embedding.subtype (·∈U))) = row a := by
  classical
  let f := Function.Embedding.subtype (·∈U)
  have hm (a : mask row O U) : ((row a).subtype (·∈U)).map f = row a :=
    subtype_map_of_mem (mem_filter.mp a.2).2
  let g (a : mask row O U) : induced (O.image row) U :=
    ⟨(row a).subtype (·∈U),mem_induced.mpr ((hm a).symm ▸ mem_image_of_mem _ (mem_filter.mp a.2).1)⟩
  have help (a : mask row O U) : (g a : Finset U).map f = row a := hm a
  have gi : Function.Injective g := by
    intro a b hh; apply Subtype.ext; apply hinj (mem_filter.mp a.2).1 (mem_filter.mp b.2).1
    rw [←help a,←help b,hh]
  have gs (b : induced (O.image row) U) : ∃a, g a=b := by
    obtain ⟨a,ha,hab⟩ := mem_image.mp (mem_induced.mp b.2)
    have ha' : a∈mask row O U := mem_filter.mpr ⟨ha,hab ▸ all_mapped U b⟩
    exact ⟨⟨a,ha'⟩,Subtype.ext ((map_injective f) ((help ⟨a,ha'⟩).trans hab))⟩
  exact ⟨Equiv.ofBijective g ⟨gi,gs⟩,help⟩

private lemma count_over_equiv {A B : Type*} (S : Finset A) (T : Finset B) (ρ : S ≃ T)
    (p : A→Prop) (q : B→Prop) [DecidablePred p] [DecidablePred q] (h : ∀i:S,p i ↔ q (ρ i)) :
    (S.filter p).card = (T.filter q).card := by
  refine card_bij' (fun a ha ↦ (ρ ⟨a,(mem_filter.mp ha).1⟩ : B))
    (fun b hb ↦ (ρ.symm ⟨b,(mem_filter.mp hb).1⟩ : A)) ?_ ?_ ?_ ?_
  · intro a ha; exact mem_filter.mpr ⟨(ρ _).2,(h ⟨a,(mem_filter.mp ha).1⟩).mp (mem_filter.mp ha).2⟩
  · intro b hb
    let b' : T := ⟨b,(mem_filter.mp hb).1⟩
    exact mem_filter.mpr ⟨(ρ.symm b').2,(h (ρ.symm b')).mpr (by rw [ρ.apply_symm_apply]; exact (mem_filter.mp hb).2)⟩
  · intro a ha; exact congrArg Subtype.val (ρ.symm_apply_apply ⟨a,(mem_filter.mp ha).1⟩)
  · intro b hb; exact congrArg Subtype.val (ρ.apply_symm_apply ⟨b,(mem_filter.mp hb).1⟩)

/-- Selected sites and selected *original* rows, with the induced hypergraph on those
sites and an endpoint-preserving bijection from the retained original labels. -/
structure Selection (row : R→Finset V) (H : Finset R) (U₀ : Finset V) (n D : ℕ) where
  U : Finset V
  O : Finset R
  T : Finset (Finset U)
  sites : U ⊆ U₀
  centers : O ⊆ H
  incidence : ∀e∈O, row e ⊆ U
  rho : O ≃ T
  aligned : ∀e:O, (rho e : Finset U).map (Function.Embedding.subtype (·∈U)) = row e
  pocket : Pocket T
  linear : Linear T
  linear_O : LinearRows row O
  three : ∀t∈T,t.card=3
  large : n ≤ D^3 * U.card
  dense : U.card^2 ≤ D*O.card
  degree : ∀i:U, U.card ≤ D*(O.filter (fun e ↦ (i:V)∈row e)).card

omit [DecidableEq R] [Fintype V] in
theorem Selection.card_eq {row : R→Finset V} {H U₀ n D} (s : Selection row H U₀ n D) :
    s.O.card = s.T.card := by simpa only [Fintype.card_coe] using Fintype.card_congr s.rho

omit [DecidableEq R] [Fintype V] in
theorem Selection.star_eq {row : R→Finset V} {H U₀ n D} (s : Selection row H U₀ n D) (i : s.U) :
    (s.O.filter fun e ↦ (i:V)∈row e).card = (starAt s.T i).card :=
  count_over_equiv s.O s.T s.rho _ _ (fun e ↦ by rw [←s.aligned e]; exact mem_map' _)

/-- From an ordinary cleaned marked roster with bounded pair multiplicity, choose a
single robust subpocket on actual rows, with a uniform linear lower bound on EVERY
site's true degree, BEFORE selecting any algebraic model. -/
theorem roster_core (row : R→Finset V) (H : Finset R) (U₀ : Finset V) (n d K : ℕ)
    (hn : 0<n) (hv : Fintype.card V ≤ n) (hden : n^2 ≤ d*H.card)
    (h3 : ∀e∈H,(row e).card=3) (hU₀ : ∀e∈H,row e ⊆ U₀)
    (cap : ∀i j : V, i≠j → (H.filter (fun e ↦ i∈row e ∧ j∈row e)).card ≤ K) :
    Nonempty (Selection row H U₀ n (3*K*d)) := by
  classical
  obtain ⟨A,hA,lin,size⟩ := linearize row H K h3 cap
  let D := 3*K*d
  have den : n^2 ≤ D*A.card := hden.trans ((Nat.mul_le_mul_left d size).trans_eq (by dsimp [D]; ring))
  have pos : 0 < D*A.card := (Nat.pow_pos hn).trans_le den
  have hD : 0<D := Nat.pos_of_ne_zero (fun hh ↦ (by simp [hh] at pos))
  have hA3 (e) (he : e∈A) : 1<(row e).card := by rw [h3 e (hA he)]; decide
  let T := A.image row
  have hAT : T.card = A.card := card_image_of_injOn (lin.injective hA3)
  have dT : Fintype.card V^2 ≤ D*T.card := hAT ▸ (Nat.pow_le_pow_left hv 2).trans den
  have bound := lin.card_bound hA3
  have hnV : n ≤ D*Fintype.card V := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
    calc n^2 ≤ D*A.card := den
      _ ≤ D*(Fintype.card V)^2 := Nat.mul_le_mul_left _ bound
      _ ≤ D^2*(Fintype.card V)^2 := Nat.mul_le_mul_right _ (by nlinarith : D≤D^2)
      _ = _ := by ring
  have positive : 0<Fintype.card V := by apply Nat.pos_of_ne_zero; intro h; rw [h,mul_zero] at hnV; omega
  obtain ⟨U,hlarge,hdense,lU,tU,pock⟩ := exists_core T D positive lin.triples
    (by rintro t ht; obtain ⟨e,he,rfl⟩ := mem_image.mp ht; exact h3 _ (hA he)) dT
  let O := mask row A U
  let S := induced T U
  obtain ⟨rho,al⟩ := mask_equiv row A U (lin.injective hA3)
  change O ≃ S at rho
  have cp : O.card = S.card := by simpa only [Fintype.card_coe] using Fintype.card_congr rho
  have stars (i : U) : (O.filter fun e ↦ (i:V)∈row e).card = (starAt S i).card :=
    count_over_equiv O S rho _ _ (by intro e; rw [←al e]; exact mem_map' _)
  have degree (i : U) : U.card ≤ D*(O.filter fun e ↦ (i:V)∈row e).card := by
    rw [stars]
    apply Nat.le_of_mul_le_mul_right (c:=U.card) _ (card_pos.mpr ⟨i,i.2⟩)
    have d₁ := pocket_degree S pock i
    rw [Fintype.card_coe] at d₁
    calc U.card*U.card = U.card^2 := (sq _).symm
      _ ≤ D*S.card := hdense
      _ ≤ D*((starAt S i).card*U.card) := Nat.mul_le_mul_left D d₁
      _ = _ := (mul_assoc _ _ _).symm
  have sub : O ⊆ A := filter_subset _ _
  refine ⟨⟨U,O,S,?_,sub.trans hA,fun _ he ↦ (mem_filter.mp he).2,rho,al,pock,lU,
    Set.Pairwise.mono sub lin,tU,hnV.trans ((Nat.mul_le_mul_left D hlarge).trans_eq (by ring)),cp ▸ hdense,degree⟩⟩
  intro i hi
  have d := degree (⟨i,hi⟩ : U)
  have hp : 0 < (O.filter fun e ↦ i∈row e).card := by
    by_contra! hz; rw [Nat.le_zero.mp hz,mul_zero] at d; exact (card_pos.mpr ⟨i,hi⟩).not_ge d
  obtain ⟨e,he⟩ := card_pos.mp hp
  obtain ⟨he,hie⟩ := mem_filter.mp he
  exact hU₀ _ (hA (sub he)) hie

/-- The original index-level realization of a row with its three distinguishable slots. -/
def slots (idx : R→Fin 3→V) (e : R) : Finset V := univ.image (idx e)

omit [Fintype V] [DecidableEq R] in
@[simp] lemma mem_slots {idx : R→Fin 3→V} {e i} : i∈slots idx e ↔ ∃k, idx e k=i := by
  simp [slots]

/-- One retained subpocket directly in slot coordinates. The cap and mask are tested
on the *input* roster only, so any final subsetting preserves its cleaning guards. -/
theorem indexed_core (idx : R→Fin 3→V) (H : Finset R) (U₀ : Finset V) (n d K : ℕ)
    (hn : 0<n) (hv : Fintype.card V ≤ n) (hden : n^2 ≤ d*H.card)
    (hj : ∀e∈H,Function.Injective (idx e)) (hU₀ : ∀e∈H,∀k,idx e k∈U₀)
    (hcap : ∀i j : V, i≠j → (H.filter (fun e ↦ (∃k,idx e k=i) ∧ ∃k,idx e k=j)).card ≤ K) :
    Nonempty (Selection (slots idx) H U₀ n (3*K*d)) := by
  apply roster_core (slots idx) H U₀ n d K hn hv hden
  · intro e he; simp [slots,card_image_of_injective univ (hj e he)]
  · intro e he i hi; obtain ⟨k,rfl⟩ := mem_slots.mp hi; exact hU₀ e he k
  · simpa only [mem_slots] using hcap

namespace Selection
variable {idx : R→Fin 3→V} {H U₀ n D} (s : Selection (slots idx) H U₀ n D)

/-- The restricted slots correspond to the very same old labels, not to a new
choice of an unordered triple. -/
def localSlot (e : s.O) (k : Fin 3) : s.U := ⟨idx e k,s.incidence _ e.2 (mem_slots.mpr ⟨k,rfl⟩)⟩

omit [DecidableEq R] [Fintype V] in
lemma rho_slots (e : s.O) : (s.rho e : Finset s.U) = slots (localSlot s) e := by
  ext i
  have hh : (i:V)∈ slots idx (e:R) ↔ i∈(s.rho e : Finset s.U) := by
    rw [←s.aligned e]; exact mem_map' _
  rw [←hh,mem_slots,mem_slots]
  exact ⟨fun ⟨k,h⟩ ↦ ⟨k,Subtype.ext h⟩,fun ⟨k,h⟩ ↦ ⟨k,congrArg Subtype.val h⟩⟩

omit [DecidableEq R] [Fintype V] in
lemma slot_degree (i : s.U) : s.U.card ≤ D*(s.O.filter (fun e ↦ ∃k, idx e k=(i:V))).card := by
  simpa only [mem_slots] using s.degree i

omit [DecidableEq R] [Fintype V] in
theorem pair_cap {row : R→Finset V} {H U₀ n D} (s : Selection row H U₀ n D)
    {i j : V} (hne : i≠j) : (s.O.filter fun e ↦ i∈row e ∧ j∈row e).card ≤ 1 := by
  refine card_le_one.mpr ?_
  intro a ha b hb
  obtain ⟨ha,hai,haj⟩ := mem_filter.mp ha
  obtain ⟨hb,hbi,hbj⟩ := mem_filter.mp hb
  by_contra ab
  exact hne (card_le_one_iff.mp (s.linear_O ha hb ab) (mem_inter.mpr ⟨hai,hbi⟩) (mem_inter.mpr ⟨haj,hbj⟩))

end Selection
end Erdos104.MarkedPocket
