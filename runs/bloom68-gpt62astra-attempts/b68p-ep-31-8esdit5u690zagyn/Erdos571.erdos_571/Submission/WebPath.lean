import Submission.WebCounting

/-! Oriented paths are sequences indexed by ℕ, padded at the right with their last vertex.
Interval restriction and its finite fibers are independent of dependent casts. -/
namespace Erdos571.Work.WebCount
open Finset Classical
noncomputable section
variable {U : Type} {G : SimpleGraph U}
abbrev Seq (U : Type) := ℕ → U

structure Route (G : SimpleGraph U) (j : ℕ) (p : Seq U) : Prop where
  pad : ∀ t, p t = p (min t j)
  edge : ∀ i < j, G.Adj (p i) (p (i+1))
  inj : ∀ i ≤ j, ∀ t ≤ j, p i = p t → i = t

def seg (a j : ℕ) (p : Seq U) : Seq U := fun i => p (a + min i j)

theorem seg_at {i j : ℕ} (a : ℕ) (h : i ≤ j) (p : Seq U) : seg a j p i = p (a+i) := by
  simp [seg,min_eq_left h]

@[simp] theorem seg_zero (a j : ℕ) (p : Seq U) : seg a j p 0 = p a := by simp [seg]
@[simp] theorem seg_last (a j : ℕ) (p : Seq U) : seg a j p j = p (a+j) := by simp [seg]

theorem seg_seg (a j b m : ℕ) (h : b+m ≤ j) (p : Seq U) :
    seg b m (seg a j p) = seg (a+b) m p := by
  funext i; simp only [seg]; congr 1; omega

theorem Route.seg {j : ℕ} {p : Seq U} (hp : Route G j p) (a m : ℕ) (h : a+m ≤ j) :
    Route G m (seg a m p) where
  pad := by simp [WebCount.seg]
  edge := by
    intro i hi; rw [seg_at _ (by omega : i ≤ m),seg_at _ (by omega : i+1 ≤ m)]
    exact hp.edge (a+i) (by omega)
  inj := by
    intro i hi t ht he; rw [seg_at _ hi,seg_at _ ht] at he
    have := hp.inj _ (by omega) _ (by omega) he; omega

theorem Route.ext_on {j : ℕ} {p q : Seq U} (hp : Route G j p) (hq : Route G j q)
    (h : ∀ i ≤ j, p i = q i) : p = q := by
  funext i; exact (hp.pad i).trans ((h _ (min_le_right ..)).trans (hq.pad i).symm)

def ends (j : ℕ) (p : Seq U) := (p 0,p j)
def verts (j : ℕ) (p : Seq U) := (range (j+1)).image p

theorem mem_verts {j i : ℕ} {p : Seq U} (h : i ≤ j) : p i ∈ verts j p :=
  mem_image_of_mem _ (mem_range.mpr (by omega))

theorem card_verts (j : ℕ) (p : Seq U) : (verts j p).card ≤ j+1 := by
  exact card_image_le.trans (card_range _).le

def rev (j : ℕ) (p : Seq U) : Seq U := fun i => p (j-i)

theorem Route.rev {j : ℕ} {p : Seq U} (hp : Route G j p) : Route G j (rev j p) where
  pad := by intro t; unfold WebCount.rev; congr 1; omega
  edge := by
    intro i hi; have := (hp.edge (j-(i+1)) (by omega)).symm
    convert this using 1 <;> unfold WebCount.rev <;> congr 1 <;> omega
  inj := by intro i hi t ht h; have := hp.inj _ (Nat.sub_le ..) _ (Nat.sub_le ..) h; omega

theorem split_inj {j i : ℕ} (hi : i ≤ j) {p q : Seq U} (hp : Route G j p) (hq : Route G j q)
    (e : seg 0 i p = seg 0 i q) (f : seg i (j-i) p = seg i (j-i) q) : p = q := by
  apply hp.ext_on hq; intro t ht
  by_cases h : t ≤ i
  · simpa [seg,min_eq_left h] using congrFun e t
  · have hh : t-i ≤ j-i := by omega
    simpa [seg,min_eq_left hh, Nat.add_sub_of_le (show i ≤ t by omega)] using congrFun f (t-i)

/-- Splitting a path at a specified time injects a family into the product of its two shadows. -/
theorem split_count (S : Finset (Seq U)) {j i : ℕ} (hi : i ≤ j) (hr : ∀ p ∈ S, Route G j p) :
    S.card ≤ (S.image (seg 0 i)).card * (S.image (seg i (j-i))).card := by
  rw [← card_product]; apply card_le_card_of_injOn (fun p => (seg 0 i p,seg i (j-i) p))
  · intro p hp; exact mem_product.mpr ⟨mem_image_of_mem _ hp, mem_image_of_mem _ hp⟩
  · intro p hp q hq e; exact split_inj hi (hr p hp) (hr q hq) (congrArg Prod.fst e) (congrArg Prod.snd e)

variable [Fintype U] [DecidableRel G.Adj]

theorem route_count {Δ : ℕ} (hd : ∀ v, G.degree v ≤ Δ) (V : Finset U) (j : ℕ)
    (S : Finset (Seq U)) (hr : ∀ p ∈ S, Route G j p) (hv : ∀ p ∈ S, p 0 ∈ V) :
    S.card ≤ V.card * Δ^j := by
  induction j generalizing S with
  | zero =>
    simp only [pow_zero,mul_one]; apply card_le_card_of_injOn (fun p : Seq U => p 0) (fun _ hp => hv _ hp)
    intro p hp q hq he; apply (hr _ hp).ext_on (hr _ hq); simpa using he
  | succ j ih =>
    let A := S.image (seg 0 j)
    have hA := ih A (by
      intro q hq; obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
      exact (hr _ hp).seg _ _ (by omega)) (by
      intro q hq; obtain ⟨p,hp,rfl⟩ := mem_image.mp hq; simpa using hv _ hp)
    rw [pow_succ,← mul_assoc]; apply le_trans ?_ (Nat.mul_le_mul_right Δ hA)
    apply count_le S A (seg 0 j) (fun p hp => mem_image_of_mem _ hp)
    intro b _
    apply le_trans ?_ ((G.card_neighborFinset_eq_degree (b j)).le.trans (hd _))
    apply card_le_card_of_injOn (fun p => p (j+1))
    · intro p hp; obtain ⟨hm,he⟩ := mem_fib.mp hp
      have hj : p j = b j := by simpa using congrFun he j
      exact (G.mem_neighborFinset _ _).mpr (hj ▸ (hr _ hm).edge j (by omega))
    · intro p hp q hq hlast
      obtain ⟨hm,he⟩ := mem_fib.mp hp; obtain ⟨hn,hf⟩ := mem_fib.mp hq
      apply (hr _ hm).ext_on (hr _ hn); intro i hi
      rcases Nat.lt_or_eq_of_le hi with hi | rfl
      · simpa [seg,min_eq_left (show i ≤ j by omega)] using congrFun (he.trans hf.symm) i
      · exact hlast

theorem count_start {Δ j : ℕ} (hd : ∀ v, G.degree v ≤ Δ) (S : Finset (Seq U))
    (hr : ∀ p ∈ S, Route G j p) (x : U) (hx : ∀ p ∈ S, p 0 = x) : S.card ≤ Δ^j := by
  simpa using route_count hd {x} j S hr (by simpa using hx)

theorem count_end {Δ j : ℕ} (hd : ∀ v, G.degree v ≤ Δ) (S : Finset (Seq U))
    (hr : ∀ p ∈ S, Route G j p) (x : U) (hx : ∀ p ∈ S, p j = x) : S.card ≤ Δ^j := by
  have h := count_start hd (S.image (rev j)) (fun q hq => by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq; exact (hr _ hp).rev) x (fun q hq => by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq; simpa [rev] using hx _ hp)
  rwa [card_image_of_injOn] at h
  intro p hp q hq he; apply (hr _ hp).ext_on (hr _ hq); intro i hi
  simpa [rev,Nat.sub_sub_self hi] using congrFun he (j-i)

/-- Extensions of one interval may grow at either end, each step with at most Δ choices. -/
theorem extension_fiber {Δ L a j : ℕ} (hd : ∀ v, G.degree v ≤ Δ) (haj : a+j ≤ L)
    (S : Finset (Seq U)) (hr : ∀ p ∈ S, Route G L p) (b : Seq U) :
    (fib S (seg a j) b).card ≤ Δ^(L-j) := by
  let T := fib S (seg a j) b
  let A := T.image (seg 0 a); let B := T.image (seg (a+j) (L-(a+j)))
  have eq₁ (p) (hp : p ∈ T) : p a = b 0 := by simpa using congrFun (mem_fib.mp hp).2 0
  have eq₂ (p) (hp : p ∈ T) : p (a+j) = b j := by simpa using congrFun (mem_fib.mp hp).2 j
  have hA : A.card ≤ Δ^a := count_end hd A (fun q hq => by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq; exact (hr _ (mem_fib.mp hp).1).seg _ _ (by omega)) _ (fun q hq => by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq; simpa using eq₁ _ hp)
  have hB : B.card ≤ Δ^(L-(a+j)) := count_start hd B (fun q hq => by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq; exact (hr _ (mem_fib.mp hp).1).seg _ _ (by omega)) _ (fun q hq => by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq; simpa using eq₂ _ hp)
  have hT : T.card ≤ (A ×ˢ B).card := by
    apply card_le_card_of_injOn (fun p => (seg 0 a p,seg (a+j) (L-(a+j)) p))
    · intro p hp; exact mem_product.mpr ⟨mem_image_of_mem _ hp, mem_image_of_mem _ hp⟩
    · intro p hp q hq he
      apply (hr _ (mem_fib.mp hp).1).ext_on (hr _ (mem_fib.mp hq).1); intro i hi
      by_cases hl : i ≤ a
      · simpa [seg,min_eq_left hl] using congrFun (congrArg Prod.fst he) i
      by_cases hm : i ≤ a+j
      · have ef := congrFun ((mem_fib.mp hp).2.trans (mem_fib.mp hq).2.symm) (i-a)
        simpa [seg,min_eq_left (show i-a ≤ j by omega), Nat.add_sub_of_le (show a ≤ i by omega)] using ef
      · have ef := congrFun (congrArg Prod.snd he) (i-(a+j))
        simpa [seg,min_eq_left (show i-(a+j) ≤ L-(a+j) by omega), Nat.add_sub_of_le (show a+j ≤ i by omega)] using ef
  rw [card_product] at hT
  simpa [← pow_add,show a+(L-(a+j)) = L-j by omega] using hT.trans (Nat.mul_le_mul hA hB)

def snoc (j : ℕ) (p : Seq U) (v : U) : Seq U := fun i => if i ≤ j then p i else v

omit [Fintype U] [DecidableRel G.Adj] in
theorem Route.snoc {j : ℕ} {p : Seq U} (hp : Route G j p) {v : U}
    (hv : G.Adj (p j) v) (hn : v ∉ verts j p) : Route G (j+1) (snoc j p v) where
  pad := by intro i; unfold WebCount.snoc; split_ifs <;> first | rfl | congr 1; omega | omega
  edge := by
    intro i hi; rcases Nat.lt_or_eq_of_le (show i ≤ j by omega) with h | rfl
    · simpa [WebCount.snoc,show i ≤ j by omega,show i+1 ≤ j by omega] using hp.edge i h
    · simpa [WebCount.snoc] using hv
  inj := by
    intro i hi t ht he; unfold WebCount.snoc at he
    split_ifs at he with h₁ h₂ h₂
    · exact hp.inj _ h₁ _ h₂ he
    · exact (hn (he ▸ mem_verts (p := p) h₁)).elim
    · exact (hn (he ▸ mem_verts (p := p) h₂)).elim
    · omega

/-- At least n (d-L)^L simple oriented paths. -/
theorem many_routes {d : ℕ} (hd : ∀ v, d ≤ G.degree v) (L : ℕ) :
    ∃ S : Finset (Seq U), (∀ p ∈ S, Route G L p) ∧ Fintype.card U * (d-L)^L ≤ S.card := by
  suffices ∀ j ≤ L, ∃ S : Finset (Seq U), (∀ p ∈ S, Route G j p) ∧ Fintype.card U * (d-L)^j ≤ S.card by
    exact this L le_rfl
  intro j; induction j with
  | zero =>
    intro _; let S := (univ : Finset U).image (fun v => fun _ : ℕ => v)
    refine ⟨S,?_,?_⟩
    · intro p hp; obtain ⟨v,_,rfl⟩ := mem_image.mp hp; constructor <;> simp
    · simp [S,card_image_of_injective _ (show Function.Injective (fun v : U => fun _ : ℕ => v) from fun _ _ e => congrFun e 0)]
  | succ j ih =>
    intro hj; obtain ⟨S,hr,hc⟩ := ih (by omega)
    let N := fun p : Seq U => G.neighborFinset (p j) \ verts j p
    let T := S.biUnion fun p => (N p).image (snoc j p)
    refine ⟨T,?_,?_⟩
    · intro q hq; obtain ⟨p,hp,hq⟩ := mem_biUnion.mp hq
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hq
      exact (hr _ hp).snoc ((G.mem_neighborFinset _ _).mp (mem_sdiff.mp hv).1) (mem_sdiff.mp hv).2
    · rw [pow_succ,← mul_assoc]; apply le_trans (Nat.mul_le_mul_right _ hc)
      apply count_ge T S (seg 0 j); intro p hp
      have hN : d-L ≤ (N p).card := by
        have h := card_le_card_sdiff_add_card (s := G.neighborFinset (p j)) (t := verts j p)
        rw [G.card_neighborFinset_eq_degree] at h
        have := hd (p j); have := card_verts j p; dsimp [N]; omega
      apply hN.trans; apply card_le_card_of_injOn (snoc j p)
      · intro v hv; apply mem_fib.mpr
        refine ⟨mem_biUnion.mpr ⟨p,hp,mem_image_of_mem _ hv⟩,?_⟩
        funext i; simp [seg,snoc,min_le_right,(hr _ hp).pad i]
      · intro v _ w _ he; simpa [snoc] using congrFun he (j+1)

end
end Erdos571.Work.WebCount
