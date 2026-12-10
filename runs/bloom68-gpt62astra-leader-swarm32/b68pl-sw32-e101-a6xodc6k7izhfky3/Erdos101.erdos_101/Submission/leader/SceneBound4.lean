import Submission.SceneExtract4

/-! The parallel versus concurrent alternatives in the direction graph. -/
open Finset
open scoped Classical BigOperators
noncomputable section
namespace Scene4

/-- Subquadratic incidence with endpoints in a plane, in the normalization used here. -/
def PlaneSparse : Prop := ∀ K : ℕ, 0<K → ∃ N:ℕ, ∀ n ≥ N, ∀ X Y : Finset V, ∀ B : Finset P,
  X.card≤n → Y.card≤n → B.card≤n → Cap X → Cap Y → ∀ (ℓ : V→ₗ[ℝ]ℝ) (c:ℝ),
  (B.filter fun d ↦ ℓ (d,(1:ℝ))=0).card≤4 → (∀y∈Y, ℓ y=c) →
  K*((X×ˢY).filter fun xy ↦ Adj B xy.1 xy.2).card<n^2

private def rdot (k p : P) := k.1*p.1+k.2*p.2
private def ell (k u : P) : V →ₗ[ℝ] ℝ where
  toFun := fun x ↦ rdot k (pr u x)
  map_add' x y := by simp [rdot,pr]; ring
  map_smul' a x := by simp [rdot,pr]; ring

private lemma exists_orth (t : P) : ∃ k : P, k≠0 ∧ rdot k t=0 := by
  by_cases h : t=0
  · subst t; exact ⟨(1,0),by norm_num,by simp [rdot]⟩
  refine ⟨(-t.2,t.1),?_,by dsimp [rdot]; ring⟩
  intro e; apply h
  have h₁ : -t.2=0 := congrArg Prod.fst e
  have h₂ : t.1=0 := congrArg Prod.snd e
  exact Prod.ext h₂ (by simpa using h₁)

private lemma ell_cap {B : Finset P} (hB : Cap B) {k : P} (hk : k≠0) (u : P) :
    (B.filter fun d ↦ ell k u (d,1)=0).card ≤4 := by
  apply (card_le_card ?_).trans (hB u (-k.2,k.1))
  intro d hd
  obtain ⟨hd,h⟩ := mem_filter.mp hd
  simp [ell,rdot,pr] at h
  apply mem_filter.mpr ⟨hd,?_⟩
  by_cases h₁ : k.1=0
  · have h₂ : k.2≠0 := fun hh ↦ hk (Prod.ext h₁ hh)
    rw [h₁,zero_mul,zero_add,mul_eq_zero] at h
    have hh := sub_eq_zero.mp (h.resolve_left h₂)
    refine ⟨(u.1-d.1)/k.2,Prod.ext ?_ ?_⟩
    · change d.1=u.1+((u.1-d.1)/k.2)*(-k.2); field_simp; ring
    · simpa [h₁] using hh
  · refine ⟨(d.2-u.2)/k.1,Prod.ext ?_ ?_⟩
    · change d.1=u.1+(d.2-u.2)/k.1*(-k.2); field_simp; linarith only [h]
    · change d.2=u.2+(d.2-u.2)/k.1*k.1; field_simp; ring

private lemma filter_image_le {α β : Type*} [DecidableEq β]
    (S : Finset α) (f : α → β) (p : β → Prop) [DecidablePred p] :
    ((S.image f).filter p).card ≤ (S.filter fun a ↦ p (f a)).card := by
  have he : ((S.image f).filter p) = (S.filter fun a ↦ p (f a)).image f := by
    ext b; simp only [mem_filter,mem_image]
    exact ⟨fun ⟨⟨a,ha,he⟩,hp⟩ ↦ ⟨a,⟨ha,he ▸ hp⟩,he⟩,fun ⟨a,⟨ha,hp⟩,he⟩ ↦ ⟨⟨a,ha,he⟩,he ▸ hp⟩⟩
  rw [he]; exact card_image_le ..

private theorem plane_extract {X Y : Finset V} {B : Finset P} {A : Finset (V×V)}
    {u t q : P} {n C L : ℕ} (iy : Set.InjOn (fun y : V ↦ y.2) Y) (hY : Cap Y) (hB : Cap B)
    (ha : ∀ yz∈A, yz.1∈Y ∧ yz.2∈Y ∧ yz.1≠yz.2 ∧ n ≤ C*(X.filter fun x ↦ Adj B x yz.1).card)
    (hr : n ≤ L*((HFamily A u).filter fun h ↦ mapH h t=q).card) :
    ∃ (Y₀ : Finset V) (ℓ : V→ₗ[ℝ]ℝ) (c : ℝ), Y₀⊆Y ∧
      (∀ y∈Y₀, ℓ y=c) ∧ (B.filter fun d ↦ ℓ (d,1)=0).card≤4 ∧
        n^2 ≤ (4*L*C)*((X×ˢY₀).filter fun xy ↦ Adj B xy.1 xy.2).card := by
  obtain ⟨k,hk,hkt⟩ := exists_orth t
  let ℓ := ell k u
  let c := rdot k q
  let Y₀ := Y.filter fun y ↦ ℓ y=c ∧ n≤ C*(X.filter fun x ↦ Adj B x y).card
  refine ⟨Y₀,ℓ,c,filter_subset ..,fun z hz ↦ (mem_filter.mp hz).2.1,ell_cap hB hk u,?_⟩
  let S := (fiber A pairDir u).filter fun yz ↦ mapH (hol u yz) t=q
  have hmem {yz} (h : yz∈S) : yz∈A ∧ pairDir yz=u ∧ mapH (hol u yz) t=q := by
    simpa only [S,mem_filter,mem_fiber,and_assoc] using h
  have hcnt : S.card ≤ 4*Y₀.card := by
    apply card_le_mul_card_image_of_maps_to (f:=Prod.fst) ?_ 4 ?_
    · intro yz hz
      have h := ha yz (hmem hz).1
      refine mem_filter.mpr ⟨h.1,?_,h.2.2.2⟩
      have he := congrArg (rdot k) (hmem hz).2.2
      change rdot k (pr u yz.1 + (yz.2.2-yz.1.2) • t) = rdot k q at he
      change rdot k (pr u yz.1) = rdot k q
      dsimp [rdot] at hkt he ⊢
      linear_combination he-(yz.2.2-yz.1.2)*hkt
    · intro y hy
      apply le_trans (card_le_card_of_injOn Prod.snd (t:=fiber Y (pr u) (pr u y)) ?_ ?_) (pr_fiber hY u _)
      · intro yz h
        obtain ⟨hs,hf⟩ := mem_filter.mp h
        have he := hmem hs; have ha' := ha yz he.1
        have hty : yz.1.2 ≠ yz.2.2 := fun hh ↦ ha'.2.2.1 (iy ha'.1 ha'.2.1 hh)
        apply mem_fiber.mpr ⟨ha'.2.1,?_⟩
        calc pr u yz.2 = pr u yz.1 := he.2.1 ▸ (pr_eq hty).symm
             _ = pr u y := congrArg _ hf
      · intro a ha b hb he; exact Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) he
  have hh := filter_image_le (fiber A pairDir u) (hol u) (fun h ↦ mapH h t=q)
  have hY₀ : n ≤ L*(4*Y₀.card) := hr.trans (Nat.mul_le_mul_left _ (hh.trans hcnt))
  have hs : n*Y₀.card ≤ C*((X×ˢY₀).filter fun xy ↦ Adj B xy.1 xy.2).card := calc
    _ = ∑ _y∈Y₀, n := by simp [Nat.mul_comm]
    _ ≤ ∑ y∈Y₀,C*(X.filter fun x ↦ Adj B x y).card := sum_le_sum fun y hy ↦ (mem_filter.mp hy).2.2
    _ = _ := by rw [←mul_sum]; congr 1; simp only [card_filter,sum_product]; rw [sum_comm]
  have h₁ := Nat.mul_le_mul_left n hY₀; have h₂ := Nat.mul_le_mul_left (4*L) hs
  nlinarith only [h₁,h₂]

private theorem scale_extract {Y : Finset V} {A : Finset (V×V)} {U : Finset P}
    {n C L : ℕ} (iy : Set.InjOn (fun y : V ↦ y.2) Y) (hc : n ≤ C*U.card)
    (ha : ∀ yz∈A, yz.1∈Y ∧ yz.2∈Y ∧ yz.1≠yz.2)
    (hr : ∀ u∈U, ∃ a : ℝ, n ≤ L*((HFamily A u).filter fun h ↦ h.2=a).card) :
    ∃ T : Finset V, T.card≤U.card ∧ n^2 ≤ (C*L)*((Y×ˢY).filter fun yz ↦ yz.2-yz.1∈T).card := by
  classical
  choose! a h using hr
  let T := U.image fun u ↦ (a u • u,a u)
  let E := (Y×ˢY).filter fun yz ↦ yz.2-yz.1 ∈ T
  refine ⟨T,card_image_le ..,?_⟩
  have hf (u : P) (hu : u∈U) : n ≤ L*(fiber E pairDir u).card := by
    apply (h u hu).trans (Nat.mul_le_mul_left L ((filter_image_le (fiber A pairDir u) (hol u) (fun h ↦ h.2=a u)).trans (card_le_card ?_)))
    intro yz hyz
    obtain ⟨hs,hm⟩ := mem_filter.mp hyz
    obtain ⟨hyz,he⟩ := mem_fiber.mp hs
    obtain ⟨hy,hz,hn⟩ := ha yz hyz
    apply mem_fiber.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hy,hz⟩,?_⟩,he⟩
    apply mem_image.mpr ⟨u,hu,?_⟩
    change yz.2.2 - yz.1.2=a u at hm
    change dir yz.1 yz.2=u at he
    apply Prod.ext _ hm.symm
    change a u • u = yz.2.1 - yz.1.1
    have he' := dir_spec (show yz.1.2 ≠ yz.2.2 from fun hh ↦ hn (iy hy hz hh))
    rw [←hm,←he,←neg_sub yz.1.2 yz.2.2,neg_smul,he',neg_sub]
  have hs : n * U.card ≤ L*E.card := calc
    _ = ∑ _u∈U,n := by simp [Nat.mul_comm]
    _ ≤ ∑ u∈U,L*(fiber E pairDir u).card := sum_le_sum hf
    _ ≤ _ := by
      rw [←mul_sum]; apply Nat.mul_le_mul_left
      convert (sum_card_fiberwise_eq_card_filter E U pairDir).le.trans (card_filter_le ..) using 1
      all_goals first | rfl | (apply sum_congr rfl; intro b hb; congr 1; ext a; simp [fiber])
  have h₁:=Nat.mul_le_mul_left n hc; have h₂:=Nat.mul_le_mul_left C hs
  change n^2 ≤ C*L*E.card; nlinarith only [h₁,h₂]

/-- The bipartite direction graph of two spatial caps and one planar cap is subquadratic in the
normal form where all directions are finite and the relevant two scalar projections are generic. -/
theorem sparse_normal_of (rh : RichHom P) (nd : NoDiff V) (ps : PlaneSparse) (K : ℕ) (hK : 0<K) :
    ∃ N, ∀ n ≥ N, ∀ (X Y : Finset V) (B : Finset P), X.card ≤ n → Y.card ≤ n → B.card ≤ n →
      Cap X → Cap Y → Cap B → Set.InjOn (fun y : V ↦ y.2) Y → Set.InjOn (fun b : P ↦ b.1) B →
        K*((X×ˢY).filter fun xy ↦ Adj B xy.1 xy.2).card<n^2 := by
  obtain ⟨C,N₀,hC,hex⟩ := extract K hK
  let D := C+4
  have hd : 0<D := by dsimp [D]; omega
  obtain ⟨L,N₁,hL,hRH⟩ := rh D hd
  let Z := (C+1)*(4*L+1)
  have hZ : 0<Z := by dsimp [Z]; positivity
  obtain ⟨N₂,hps⟩ := ps Z hZ
  obtain ⟨N₃,hnd⟩ := nd Z hZ
  refine ⟨N₀+N₁+N₂+N₃,?_⟩
  intro n hn X Y B hx hy hb hX hY hB iy ib
  by_contra! h
  obtain ⟨A,U,ha,hu,hc,hfa⟩ := hex n (by omega) X Y B hx hy hb hX hY hB iy ib h
  have hL' (u : P) (hu : u∈U) := hRH n (by omega) (HFamily A u) (allowedShifts B u) (X.image (pr u))
    ((hfa u hu).2.1.trans (Nat.mul_le_mul_right _ (by dsimp [D]; omega)))
    ((shifts_card hB ib u).trans (Nat.mul_le_mul (by dsimp [D]; omega) hb))
    ((card_image_le ..).trans (hx.trans (by dsimp [D]; nlinarith)))
    ((hfa u hu).1.trans (Nat.mul_le_mul_right _ (by dsimp [D]; omega)))
    (fun h hh ↦ by
      refine ⟨((hfa u hu).2.2 h hh).1,((hfa u hu).2.2 h hh).2.trans (Nat.mul_le_mul (by dsimp [D]; omega) (card_le_card ?_))⟩
      intro t ht; simpa using ht)
  have hs (u) (hu : u∈U) := (hL' u hu).resolve_right (by
    rintro ⟨t,q,hr⟩
    obtain ⟨Y₀,ℓ,c,hsub,hh,hl,hedge⟩ := plane_extract (u:=u) (t:=t) (q:=q) (L:=L) iy hY hB ha (by
      apply hr.trans (Nat.mul_le_mul_left _ (card_le_card ?_)); intro h hh; simpa using hh)
    have hh' := hps n (by omega) X Y₀ B hx ((card_le_card hsub).trans hy) hb hX (hY.mono hsub) ℓ c hl hh
    exact hh'.not_ge (hedge.trans (Nat.mul_le_mul_right _ (by dsimp [Z]; nlinarith))))
  obtain ⟨T,ht,hpairs⟩ := scale_extract iy hc (fun yz h ↦ ⟨(ha yz h).1,(ha yz h).2.1,(ha yz h).2.2.1⟩) hs
  have hYN : Y.card≤Z*n := hy.trans (Nat.le_mul_of_pos_left _ hZ)
  have hTN : T.card≤Z*n := ht.trans (hu.trans (Nat.mul_le_mul_right _ (by dsimp [Z]; nlinarith)))
  exact (hnd n (by omega) Y Y T hYN hYN hTN hY).not_ge (hpairs.trans (Nat.mul_le_mul (by dsimp [Z]; nlinarith) (card_le_card (by intro h hh; simpa using hh))))

end Scene4
#print axioms Scene4.sparse_normal_of
