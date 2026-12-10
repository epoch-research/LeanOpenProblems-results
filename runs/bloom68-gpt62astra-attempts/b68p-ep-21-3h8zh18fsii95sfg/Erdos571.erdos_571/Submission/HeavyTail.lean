import Submission.HeavyHub
/-! Long tails provide a second hub, with either one or two last edges exposed. -/
namespace TurEx.Hvy
open Finset SimpleGraph
open scoped Classical
variable {W : Type} [Fintype W] {G : SimpleGraph W} [DecidableRel G.Adj]

/-- Many clean paths with a common start and a popular terminal. -/
theorem tails_many {n B d K L T R M : ℕ} {A S : Finset (Word W (n+2))} (hs : S ⊆ A)
    (hb : ∀ s, 0 < s → s < n+2 → BoundedSeg A s B) {x z : W} (hx : x ≠ z)
    (hd : 0 < d) (Y : Finset W) (hY : d^(n+1) ≤ (4*L*K*B)*Y.card)
    (hy : ∀ y ∈ Y, y ≠ z ∧ supported S x y)
    (hm : (T+R)*K^(n+1)*(4*L*K*B) + (n+3)*(B*B) < M)
    (he : ∀ p ∈ A, M ≤ (fib A ends (ends p)).card) :
    ∃ F ⊆ A, (T+R)*(K*d)^(n+1) < F.card ∧
      ∀ p ∈ F, beg p = x ∧ tip p ∈ Y ∧ clean p {z} := by
  classical
  let F := A.filter (fun p ↦ beg p = x ∧ tip p ∈ Y ∧ clean p {z})
  let H := (T+R)*K^(n+1)*(4*L*K*B)
  have hmore : Y.card*(H+1) ≤ F.card := by
    apply lower tip
    intro y hyY
    obtain ⟨hyz,p,hp,heq⟩ := hy y hyY
    have h := he p (hs hp); rw [heq] at h
    have hres := reserve (S := A) Subset.rfl hb {z} (by simpa using hx) (by simpa using hyz)
    simp only [card_singleton,one_mul] at hres
    change _ ≤ _ + (n+3)*(B*B) at hres
    have hsub : (fib A ends (x,y)).filter (fun p ↦ clean p {z}) ⊆ fib F tip y := by
      intro p hp
      obtain ⟨hp,hc⟩ := mem_filter.mp hp
      obtain ⟨hp,he⟩ := mem_fib.mp hp
      obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
      exact mem_fib.mpr ⟨mem_filter.mpr ⟨hp,h₁,(by change tip p = y at h₂; rw [h₂]; exact hyY),hc⟩,h₂⟩
    have := card_le_card hsub
    change H + _ < M at hm
    omega
  refine ⟨F,filter_subset ..,?_,fun p hp ↦ (mem_filter.mp hp).2⟩
  have hpos : 0 < Y.card := by by_contra! hn; rw [Nat.eq_zero_of_le_zero hn,mul_zero] at hY; exact (pow_pos hd _).not_ge hY
  calc _ = ((T+R)*K^(n+1))*d^(n+1) := by rw [mul_pow]; ring
       _ ≤ ((T+R)*K^(n+1))*((4*L*K*B)*Y.card) := by gcongr
       _ = Y.card*H := by dsimp [H]; ring
       _ < Y.card*(H+1) := Nat.mul_lt_mul_of_pos_left (by omega) hpos
       _ ≤ _ := hmore

theorem tail_one {n Δ T : ℕ} (deg : ∀ v, G.degree v ≤ Δ) {F : Finset (Word W (n+2))}
    {x z : W} {Y : Finset W} (ok : ∀ p ∈ F, p.ok G)
    (hw : ∀ p ∈ F, beg p = x ∧ tip p ∈ Y ∧ clean p {z}) (hbig : T*Δ^(n+1) < F.card) :
    ∃ w : W, w ≠ z ∧ ∃ Y' ⊆ Y, T ≤ Y'.card ∧ ∀ b ∈ Y', G.Adj w b := by
  classical
  let V := F.image pre
  have hV : V.card ≤ Δ^(n+1) := from_count deg V
    (fun u hu ↦ by obtain ⟨p,hp,rfl⟩ := mem_image.mp hu; exact pre_ok (ok p hp))
    (fun u hu ↦ by obtain ⟨p,hp,rfl⟩ := mem_image.mp hu; exact (hw p hp).1)
  obtain ⟨u,hu,hh⟩ := maxFib pre (T := V) ((card_pos.mp (by omega : 0 < F.card)).image _)
    (fun _ hp ↦ mem_image_of_mem _ hp)
  let U := fib F pre u
  have hT : T ≤ U.card := by
    by_contra! hlt; have hle := Nat.mul_le_mul hV hlt.le; change F.card ≤ V.card*U.card at hh
    rw [Nat.mul_comm _ T] at hle; omega
  obtain ⟨p,hp,heq⟩ := mem_image.mp hu
  have hclean : tip u ≠ z := by simpa only [← heq,mem_singleton,ne_eq] using (hw p hp).2.2 (Fin.last (n+1)).castSucc
  refine ⟨tip u,hclean,U.image tip,?_,?_,?_⟩
  · intro b hb; obtain ⟨s,hs,rfl⟩ := mem_image.mp hb; exact (hw s (mem_fib.mp hs).1).2.1
  · rw [card_image_of_injOn (tip_inj (S := F) (u := u))]; exact hT
  · intro b hb; obtain ⟨s,hs,rfl⟩ := mem_image.mp hb
    obtain ⟨hs,h⟩ := mem_fib.mp hs; exact h ▸ lastStep (ok s hs)

private theorem manyLarge {α β : Type} (U : Finset α) (V : Finset β) (b : α → β) {Δ T R : ℕ}
    (hm : ∀ p ∈ U, b p ∈ V) (hV : V.card ≤ Δ) (hf : ∀ v ∈ V, (fib U b v).card ≤ Δ)
    (hbig : (T+R)*Δ < U.card) : T ≤ (V.filter (fun v ↦ R ≤ (fib U b v).card)).card := by
  classical
  let good := V.filter fun v ↦ R ≤ (fib U b v).card
  let H := U.filter (fun p ↦ b p ∈ good)
  let N := U.filter (fun p ↦ b p ∉ good)
  have h₁ : H.card ≤ good.card*Δ := by
    apply upper b (fun _ hp ↦ (mem_filter.mp hp).2)
    intro v hv; refine le_trans (card_le_card ?_) (hf v (mem_filter.mp hv).1)
    intro p hp; obtain ⟨hp,hv⟩ := mem_fib.mp hp; exact mem_fib.mpr ⟨(mem_filter.mp hp).1,hv⟩
  have h₂ : N.card ≤ V.card*R := by
    apply upper b (fun p hp ↦ hm p (mem_filter.mp hp).1)
    intro v hv
    by_cases hh : (fib N b v).Nonempty
    · obtain ⟨p,hp⟩ := hh
      obtain ⟨hpN,hvb⟩ := mem_fib.mp hp
      have hnot : v ∉ good := hvb ▸ (show b p ∉ good from (mem_filter.mp hpN).2)
      simp only [good,mem_filter,hv,true_and,not_le] at hnot
      refine le_trans (card_le_card ?_) hnot.le
      intro q hq; obtain ⟨hq,he⟩ := mem_fib.mp hq; exact mem_fib.mpr ⟨(mem_filter.mp hq).1,he⟩
    · rw [not_nonempty_iff_eq_empty.mp hh]; simp
  have hsum : H.card + N.card = U.card := card_filter_add_card_filter_not ..
  change T ≤ good.card; by_contra! h
  have h₃ := Nat.mul_le_mul_right Δ h.le
  have h₄ := Nat.mul_le_mul_right R hV
  rw [add_mul,Nat.mul_comm R Δ] at hbig
  omega

theorem tail_two {n Δ T R : ℕ} (deg : ∀ v, G.degree v ≤ Δ) {F : Finset (Word W (n+2))}
    {x z : W} {Y : Finset W} (ok : ∀ p ∈ F, p.ok G)
    (hw : ∀ p ∈ F, beg p = x ∧ tip p ∈ Y ∧ clean p {z}) (hbig : (T+R)*Δ^(n+1) < F.card) :
    ∃ w : W, w ≠ z ∧ ∃ V : Finset W, T ≤ V.card ∧ ∀ b ∈ V, G.Adj w b ∧
      ∃ Q ⊆ Y, R ≤ Q.card ∧ ∀ y ∈ Q, G.Adj b y := by
  classical
  let f (p : Word W (n+2)) := pre (pre p)
  let b (p : Word W (n+2)) := tip (pre p)
  let C := F.image f
  have hC : C.card ≤ Δ^n := from_count deg C
    (fun u hu ↦ by obtain ⟨p,hp,rfl⟩ := mem_image.mp hu; exact pre_ok (pre_ok (ok p hp)))
    (fun u hu ↦ by obtain ⟨p,hp,rfl⟩ := mem_image.mp hu; exact (hw p hp).1)
  obtain ⟨u,hu,hh⟩ := maxFib f (T := C) ((card_pos.mp (by omega : 0 < F.card)).image _)
    (fun _ hp ↦ mem_image_of_mem _ hp)
  let U := fib F f u
  have hU : (T+R)*Δ < U.card := by
    by_contra! hle; have hh' := Nat.mul_le_mul hC hle
    change F.card ≤ C.card*U.card at hh
    have he : Δ^n*((T+R)*Δ) = (T+R)*Δ^(n+1) := by rw [pow_succ]; ring
    omega
  let V := G.neighborFinset (tip u)
  have hV : V.card ≤ Δ := (G.card_neighborFinset_eq_degree _).le.trans (deg _)
  have hmap (p) (hp : p ∈ U) : b p ∈ V := by
    obtain ⟨hp,he⟩ := mem_fib.mp hp; exact (G.mem_neighborFinset ..).mpr (he ▸ lastStep (pre_ok (ok p hp)))
  have hinj (v) : Set.InjOn (@tip W (n+2)) (↑(fib U b v) : Set _) := by
    intro p hp q hq he
    obtain ⟨hp,hp'⟩ := mem_fib.mp hp; obtain ⟨hq,hq'⟩ := mem_fib.mp hq
    exact word_ext (word_ext ((mem_fib.mp hp).2.trans (mem_fib.mp hq).2.symm) (hp'.trans hq'.symm)) he
  have hadj (v p) (hp : p ∈ fib U b v) : G.Adj v (tip p) := by
    obtain ⟨hp,he⟩ := mem_fib.mp hp; exact he ▸ lastStep (ok p (mem_fib.mp hp).1)
  have hf (v) : (fib U b v).card ≤ Δ := by
    calc _ ≤ (G.neighborFinset v).card := card_le_card_of_injOn tip (fun p hp ↦ (G.mem_neighborFinset ..).mpr (hadj v p hp)) (hinj v)
         _ ≤ _ := (G.card_neighborFinset_eq_degree _).le.trans (deg _)
  obtain ⟨p,hp,heq⟩ := mem_image.mp hu
  have hclean : tip u ≠ z := by simpa only [← heq,mem_singleton,ne_eq] using (hw p hp).2.2 (Fin.last n).castSucc.castSucc
  refine ⟨tip u,hclean,_,manyLarge U V b hmap hV (fun v _ ↦ hf v) hU,?_⟩
  intro v hv
  obtain ⟨hv,hR⟩ := mem_filter.mp hv
  refine ⟨(G.mem_neighborFinset ..).mp hv,(fib U b v).image tip,?_,?_,?_⟩
  · intro y hy; obtain ⟨t,ht,rfl⟩ := mem_image.mp hy
    exact (hw t (mem_fib.mp (mem_fib.mp ht).1).1).2.1
  · rwa [card_image_of_injOn (hinj _)]
  · intro y hy; obtain ⟨t,ht,rfl⟩ := mem_image.mp hy; exact hadj _ _ ht

end TurEx.Hvy
