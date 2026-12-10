import Submission.Proof.PlaceOrderCells
/-! # Averaging over one physical pair and one actual branch
Codegree two suffices; comparison sites need not be uniquely determined. -/
namespace PlaceOrder
noncomputable section
open SecantZoom Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {I O : Type*}
abbrev Triple (I : Type*) := I × I × I

def samples (A : Finset I) (B : I → Finset I) (C : I → I → Finset I) := A.biUnion (fun f => (B f).biUnion (fun g => (C f g).image (fun k => (f,g,k))))
theorem samples_mem {A : Finset I} {B : I → Finset I} {C : I → I → Finset I} {f g k} :
    (f,g,k) ∈ samples A B C ↔ f∈A ∧ g∈B f ∧ k∈C f g := by simp [samples]
theorem samples_card (A : Finset I) (B : I → Finset I) (C : I → I → Finset I) :
    (samples A B C).card = ∑ f ∈ A, ∑ g ∈ B f, (C f g).card := by
  rw [samples,card_biUnion]; swap
  · intro f _ f' _ ne; apply disjoint_left.mpr; intro t h h'; simp only [mem_biUnion,mem_image] at h h'; grind
  apply sum_congr rfl; intro f _; rw [card_biUnion]; swap
  · intro g _ g' _ ne; apply disjoint_left.mpr; intro t h h'; simp only [mem_image] at h h'; grind
  exact sum_congr rfl (fun g _ => card_image_of_injective _ (fun k k' e => congrArg (fun t : Triple I => t.2.2) e))

def nodes (t : Triple I) : Finset I := {t.1,t.2.1,t.2.2}
def star (T : Table) (m : ℂ) := T.sites.filter (fun h => T.w h 1=m)
def bin (S : Finset I) (c : I → ℤ) (r : ℤ) := S.filter (fun h => c h=r)
def preferred (S : Finset I) (c : I → ℤ) : ℤ := if h : (S.image c).Nonempty then (exists_max_image _ (fun r => (bin S c r).card) h).choose else 0

theorem preferred_max (S : Finset I) (c : I → ℤ) (r : ℤ) : (bin S c r).card ≤ (bin S c (preferred S c)).card := by
  by_cases hr : r∈S.image c
  · have h : (S.image c).Nonempty := ⟨_,hr⟩; unfold preferred; rw [dif_pos h]; exact (exists_max_image _ (fun r => (bin S c r).card) h).choose_spec.2 r hr
  · have zz : bin S c r=∅ := eq_empty_iff_forall_notMem.mpr (fun h hh => hr (mem_image.mpr ⟨h,(mem_filter.mp hh).1,(mem_filter.mp hh).2⟩)); simp [zz]

def Eligible (S : Finset I) (c : I → ℤ) (f g k : I) := f≠g ∧ f≠k ∧ g≠k ∧
  ((c f=preferred S c ∧ c g=preferred S c ∧ c k=preferred S c) ∨ (c f≠c g ∧ c f≠c k ∧ c g≠c k))

/-- A positive fraction even with arbitrary order multiplicities. -/
theorem star_samples (S : Finset I) (c : I → ℤ) (hd : 32≤S.card) :
    ∃ A : Finset (Triple I), S.card^3 ≤ 4096*A.card ∧
    ∀ t ∈ A, t.1∈S ∧ t.2.1∈S ∧ t.2.2∈S ∧ Eligible S c t.1 t.2.1 t.2.2 := by
  let V := bin S c (preferred S c); let n := S.card/8
  have le : S.card ≤ 16*n := by dsimp [n]; omega
  have build (A : Finset I) (B : I → Finset I) (C : I → I → Finset I) (ha : n≤A.card)
      (hb : ∀ f∈A,n≤(B f).card) (hc : ∀ f∈A,∀ g∈B f,n≤(C f g).card) : S.card^3 ≤ 4096*(samples A B C).card := by
    have lo f (hf:f∈A) : n*n ≤ ∑ g ∈ B f, (C f g).card := by
      simpa [nsmul_eq_mul] using (Nat.mul_le_mul_right n (hb f hf)).trans (by simpa using sum_le_sum (hc f hf))
    have lower : n*(n*n) ≤ (samples A B C).card := by rw [samples_card]; exact (Nat.mul_le_mul_right _ ha).trans (by simpa using sum_le_sum lo)
    nlinarith only [Nat.pow_le_pow_left le 3,lower]
  by_cases heavy : S.card ≤ 4*V.card
  · let B f := V.erase f; let C f g := (B f).erase g
    have cardB f : V.card ≤ (B f).card+1 := by dsimp [B]; have := pred_card_le_card_erase (s:=V) (a:=f); omega
    have cardC f g : (B f).card ≤ (C f g).card+1 := by dsimp only [C]; have := pred_card_le_card_erase (s:=B f) (a:=g); omega
    refine ⟨samples V B C,build _ _ _ (by dsimp [n]; omega) (fun f _ => by have := cardB f; dsimp [n]; omega) (fun f _ g _ => by have := cardB f; have := cardC f g; dsimp [n]; omega),?_⟩
    rintro ⟨f,g,k⟩ ht; obtain ⟨hf,hg,hk⟩ := samples_mem.mp ht; obtain ⟨gf,hg⟩ := mem_erase.mp hg; obtain ⟨kg,hk⟩ := mem_erase.mp hk; obtain ⟨kf,hk⟩ := mem_erase.mp hk
    obtain ⟨hf,ef⟩ := mem_filter.mp hf; obtain ⟨hg,eg⟩ := mem_filter.mp hg; obtain ⟨hk,ek⟩ := mem_filter.mp hk
    exact ⟨hf,hg,hk,gf.symm,kf.symm,kg.symm,Or.inl ⟨ef,eg,ek⟩⟩
  · let B f := S \ bin S c (c f); let C f g := S \ (bin S c (c f) ∪ bin S c (c g))
    have sb f : n ≤ (B f).card := by dsimp only [B]; rw [card_sdiff_of_subset (show bin S c (c f) ⊆ S from filter_subset ..)]; have := preferred_max S c (c f); change _ ≤ V.card at this; dsimp [n]; omega
    have sc f g : n ≤ (C f g).card := by
      dsimp only [C]; rw [card_sdiff_of_subset (union_subset (show bin S c (c f) ⊆ S from filter_subset ..) (show bin S c (c g) ⊆ S from filter_subset ..))]; have a := preferred_max S c (c f); have b := preferred_max S c (c g); change _ ≤ V.card at a b
      have := card_union_le (bin S c (c f)) (bin S c (c g)); dsimp [n]; omega
    refine ⟨samples S B C,build _ _ _ (by dsimp [n]; omega) (fun f _ => sb f) (fun f _ g _ => sc f g),?_⟩
    rintro ⟨f,g,k⟩ ht; obtain ⟨hf,hg,hk⟩ := samples_mem.mp ht; obtain ⟨hg,ng⟩ := mem_sdiff.mp hg; obtain ⟨hk,nk⟩ := mem_sdiff.mp hk
    have a : c g≠c f := fun e => ng (mem_filter.mpr ⟨hg,e⟩)
    have b : c k≠c f := fun e => nk (mem_union_left _ (mem_filter.mpr ⟨hk,e⟩))
    have d : c k≠c g := fun e => nk (mem_union_right _ (mem_filter.mpr ⟨hk,e⟩))
    exact ⟨hf,hg,hk,fun e => a (congrArg c e.symm),fun e => b (congrArg c e.symm),fun e => d (congrArg c e.symm),Or.inr ⟨a.symm,b.symm,d.symm⟩⟩

/-- The oriented experiment. Reordering a sampled triple is free up to an
absolute constant. `nodes` equality, rather than just membership, prevents
manufacturing a fourth test. -/
def Routes (T : Table) (c : ℂ → ℤ) (menu : ℂ → ℂ → Finset O) (test : O → ℂ → Prop) :=
  ∀ m, ∀ f ∈ star T m, ∀ g ∈ star T m, ∀ k ∈ star T m, Eligible (star T m) c f g k →
    ∃ a b d : ℂ, nodes (a,b,d)=nodes (f,g,k) ∧ ∃ o ∈ menu (T.w b 0) (T.w d 2), test o a

def tested (T : Table) (test : O → ℂ → Prop) (o : O) := T.sites.filter (test o)

theorem shared_probe {T : Table} {c : ℂ → ℤ} {menu : ℂ → ℂ → Finset O} {test : O → ℂ → Prop}
    (two : ∀ p q, (menu p q).card≤2) (route : Routes T c menu test) {ε : ℝ} (he : 0<ε)
    (big : 128 ≤ ε*size T) (dense : ε*(size T)^2 ≤ mass T) :
    ∃ p∈T.pins, ∃ q∈T.pins, ∃ o∈menu p q, ε^3/32000000*(size T)^2 ≤ (tested T test o).card := by
  let n := size T; let v := ε^3/32000000*n^2
  by_contra! no
  let P := T.pins ×ˢ T.pins
  let L (p f : ℂ) := (star T (T.w f 1)).filter (fun g => T.w g 0=p)
  let R (q f : ℂ) := (star T (T.w f 1)).filter (fun k => T.w k 2=q)
  let jobs (pq : ℂ × ℂ) (o : O) := samples (tested T test o) (L pq.1) (fun f _ => R pq.2 f)
  let G := P.biUnion (fun pq => (menu pq.1 pq.2).biUnion (jobs pq))
  have cap (pq : ℂ × ℂ) (o) : (jobs pq o).card ≤ 4*(tested T test o).card := by
    have l f : (L pq.1 f).card ≤ 2 := by simpa [L,star,filter_filter] using pair_cap T Subset.rfl (i:=1) (j:=0) (by decide) (T.w f 1) pq.1
    have r f : (R pq.2 f).card ≤ 2 := by simpa [R,star,filter_filter] using pair_cap T Subset.rfl (i:=1) (j:=2) (by decide) (T.w f 1) pq.2
    dsimp only [jobs]; rw [samples_card]; apply (sum_le_sum (g:=fun _ => 4) ?_).trans_eq (by simp [mul_comm]); intro f _; calc
      _ ≤ ∑ _g ∈ L pq.1 f, 2 := sum_le_sum fun _ _ => r f
      _ ≤ 4 := by simp; have := l f; omega
  have cg : (G.card:ℝ) ≤ 8*n^2*v := by
    have h (pq) (hpq : pq∈P) : (((menu pq.1 pq.2).biUnion (jobs pq)).card:ℝ) ≤ 8*v := by
      have c := card_biUnion_le (s:=menu pq.1 pq.2) (t:=jobs pq); have e : ∀ o∈menu pq.1 pq.2, ((jobs pq o).card:ℝ) ≤ 4*v := fun o ho => (show ((jobs pq o).card:ℝ) ≤ 4*(tested T test o).card by exact_mod_cast cap pq o).trans (mul_le_mul_of_nonneg_left (no _ (mem_product.mp hpq).1 _ (mem_product.mp hpq).2 _ ho).le (by norm_num))
      have aa := sum_le_sum e; rw [sum_const,nsmul_eq_mul] at aa
      have d : ((menu pq.1 pq.2).card:ℝ) ≤ 2 := by exact_mod_cast two pq.1 pq.2
      have vc : 0≤v := by dsimp [v]; positivity
      exact (Nat.cast_le.mpr c).trans (by rw [Nat.cast_sum]; nlinarith only [aa,mul_le_mul_of_nonneg_right d vc])
    have c := Nat.cast_le (α:=ℝ) |>.mpr (card_biUnion_le (s:=P) (t:=fun pq => (menu pq.1 pq.2).biUnion (jobs pq)))
    rw [Nat.cast_sum] at c; have le := c.trans (sum_le_sum h); simpa [G,P,n,size,nsmul_eq_mul,sq,mul_assoc,mul_left_comm,mul_comm] using le
  let pivot (t : Triple ℂ) := T.w t.1 1
  let Gm m := G.filter (fun t => pivot t=m)
  have localcap (m : ℂ) (hm : 32≤(star T m).card) : (star T m).card^3 ≤ 110592*(Gm m).card := by
    obtain ⟨A,ha,ok⟩ := star_samples (star T m) c hm
    let box (t : Triple ℂ) := samples (nodes t) (fun _ => nodes t) (fun _ _ => nodes t)
    have bb t : (box t).card≤27 := by
      have h : (nodes t).card ≤ 3 := (card_insert_le ..).trans (by have := card_insert_le t.2.1 {t.2.2}; simp at this ⊢; omega)
      simpa [box,samples_card,nsmul_eq_mul,pow_succ,mul_assoc] using Nat.pow_le_pow_left h 3
    have sub : A ⊆ (Gm m).biUnion box := by
      rintro ⟨f,g,k⟩ ht; obtain ⟨hf,hg,hk,el⟩ := ok _ ht; obtain ⟨a,b,d,ns,o,ho,hit⟩ := route m f hf g hg k hk el
      have inc : nodes (a,b,d) ⊆ star T m := by rw [ns]; intro h hh; simp only [nodes,mem_insert,mem_singleton] at hh; rcases hh with rfl|rfl|rfl <;> assumption
      have ha := inc (show a∈nodes (a,b,d) by simp [nodes]); have hb := inc (show b∈nodes (a,b,d) by simp [nodes]); have hd := inc (show d∈nodes (a,b,d) by simp [nodes])
      have am := (mem_filter.mp ha).2; have bm := (mem_filter.mp hb).2; have dm := (mem_filter.mp hd).2
      refine mem_biUnion.mpr ⟨(a,b,d),mem_filter.mpr ⟨mem_biUnion.mpr ⟨(T.w b 0,T.w d 2),mem_product.mpr ⟨T.pin_mem _ (mem_filter.mp hb).1 _,T.pin_mem _ (mem_filter.mp hd).1 _⟩,mem_biUnion.mpr ⟨o,ho,samples_mem.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp ha).1,hit⟩,mem_filter.mpr ⟨am ▸ hb,rfl⟩,mem_filter.mpr ⟨am ▸ hd,rfl⟩⟩⟩⟩,am⟩,?_⟩
      apply samples_mem.mpr; rw [ns]; simp [nodes]
    have u := (card_le_card sub).trans ((card_biUnion_le ..).trans (sum_le_sum (s:=Gm m) (fun t _ => bb t))); simp at u; omega
  let D := ε*n/4
  have d0 : 32≤D := by dsimp [D,n]; linarith
  have dp : 0<D := by linarith
  have each (m : ℂ) : D^2*((star T m).card:ℝ) ≤ D^3+110592*(Gm m).card := by
    by_cases h : D ≤ ((star T m).card:ℝ)
    · have hh := localcap m (by exact_mod_cast d0.trans h); have rr : ((star T m).card:ℝ)^3 ≤ 110592*(Gm m).card := by exact_mod_cast hh
      nlinarith only [rr,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ dp.le h 2) (Nat.cast_nonneg (star T m).card),pow_nonneg dp.le 3]
    · nlinarith only [mul_le_mul_of_nonneg_left (not_le.mp h).le (sq_nonneg D),Nat.cast_nonneg (Gm m).card (α:=ℝ)]
  have sm : ∑ m ∈ T.pins, (star T m).card = T.sites.card := (card_eq_sum_card_fiberwise (f:=fun h => T.w h 1) (fun h hh => T.pin_mem h hh 1)).symm
  have sg : ∑ m ∈ T.pins, (Gm m).card ≤ G.card := by rw [show (∑ m ∈ T.pins, (Gm m).card)=_ from sum_card_fiberwise_eq_card_filter G T.pins pivot]; exact card_filter_le ..
  have sum := sum_le_sum (s:=T.pins) (fun m _ => each m); simp only [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,← Nat.cast_sum,sm] at sum
  have sg' := (Nat.cast_le (α:=ℝ)).mpr sg; change D^2*mass T ≤ n*D^3+110592*↑(∑ m ∈ T.pins, (Gm m).card) at sum
  change ε*n^2 ≤ mass T at dense
  have pos : 0<n := by by_contra! hn; nlinarith only [mul_nonpos_of_nonneg_of_nonpos he.le hn,big]
  dsimp [D,v] at sum cg; nlinarith only [sum,cg,sg',mul_le_mul_of_nonneg_left dense (sq_nonneg (ε*n/4)),show 0<ε^3*n^4 by positivity]
end
end PlaceOrder
