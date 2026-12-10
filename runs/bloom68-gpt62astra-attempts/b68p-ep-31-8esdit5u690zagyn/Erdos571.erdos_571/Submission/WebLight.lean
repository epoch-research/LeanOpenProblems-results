import Submission.WebSegments
import Submission.WebEmbed

/-! Light paths with two fixed hubs: color coding separates the vertex roles,
then a bounded collision count packs paths with private interiors. -/
namespace Erdos571.Work.WebCount
open Classical Finset
noncomputable section
variable {U : Type} {G : SimpleGraph U}

def Aligned (S : Finset (Seq U)) (L : ℕ) := ∀ p ∈ S, ∀ q ∈ S, ∀ i ≤ L, ∀ j ≤ L, p i = q j → i = j

private def rainbow (L : ℕ) (p : Seq U) (c : U → Fin (L+1)) := ∀ i : Fin (L+1), c (p i.val) = i

/-- A constant fraction of a family of injective paths can be aligned. Double count
colorings by recoloring the vertices of each path and recording the overwritten colors. -/
theorem align [Fintype U] (L : ℕ) (S : Finset (Seq U)) (hr : ∀ p ∈ S, Route G L p) :
    ∃ P ⊆ S, S.card ≤ (L+1)^(L+1)*P.card ∧ Aligned P L := by
  let V := (univ : Finset (U → Fin (L+1)))
  let R := rainbow (U := U) L
  obtain ⟨c,_,hc⟩ := popular S V R (T := (L+1)^(L+1)) univ_nonempty (by
    intro p hp
    let fix := fun (c : U → Fin (L+1)) x => if h : ∃ i : Fin (L+1), p i.val = x then h.choose else c x
    have hfix (c) : R p (fix c) := by
      intro i
      have h : ∃ t : Fin (L+1), p t.val = p i.val := ⟨i,rfl⟩
      simp only [fix,dif_pos h]; exact Fin.ext ((hr _ hp).inj _ (by have := h.choose.isLt; omega) _ (by have := i.isLt; omega) h.choose_spec)
    let W := (univ : Finset (Fin (L+1) → Fin (L+1)))
    have hh : V.card ≤ (W ×ˢ (V.filter (R p))).card := by
      apply card_le_card_of_injOn (fun c => ((fun i : Fin (L+1) => c (p i.val)),fix c))
      · intro c _; exact mem_product.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,hfix c⟩⟩
      · intro c _ d _ he; funext x; by_cases hx : ∃ i : Fin (L+1), p i.val = x
        · obtain ⟨i,rfl⟩ := hx; exact congrFun (congrArg Prod.fst he) i
        · simpa [fix,hx] using congrFun (congrArg Prod.snd he) x
    simpa only [card_product,W,card_univ,Fintype.card_fun,Fintype.card_fin] using hh)
  refine ⟨_,filter_subset ..,hc,?_⟩; intro p hp q hq i hi j hj e
  have eq := ((mem_filter.mp hp).2 ⟨i,by omega⟩).symm.trans ((congrArg c e).trans ((mem_filter.mp hq).2 ⟨j,by omega⟩))
  exact congrArg Fin.val eq

private def terms (k : ℕ) (p : Seq U) := (p 1,p (k+2))
private def collide (k : ℕ) (p q : Seq U) := terms k p = terms k q ∨ ∃ i : Fin k, p (i.val+2) = q (i.val+2)

private theorem collision_bound {k F : ℕ} (S P : Finset (Seq U)) (hP : P ⊆ S)
    (hr : ∀ p ∈ S, Route G (k+3) p) (u v : U) (he : ∀ p ∈ P, ends (k+3) p = (u,v))
    (hb : ∀ a j, j ≤ k+1 → a+j ≤ k+3 → Bounded S a j F) (p : Seq U) :
    (P.filter (collide k p)).card ≤ F+k*(F*F) := by
  let A := fib P (terms k) (terms k p)
  let B := fun i : Fin k => fib P (fun q => q (i.val+2)) (p (i.val+2))
  have hA : A.card ≤ F := by
    have hsub : A ⊆ P := fun _ h => (mem_fib.mp h).1
    apply le_trans ?_ ((hb 1 (k+1) le_rfl (by omega)).on_family (hsub.trans hP) (p 1) (p (k+2))
      (fun q h => congrArg Prod.fst (mem_fib.mp h).2) (fun q h => by
        rw [show 1+(k+1) = k+2 by omega]; exact congrArg Prod.snd (mem_fib.mp h).2))
    apply card_le_card_of_injOn (seg 1 (k+1)) (fun _ hm => mem_image_of_mem _ hm)
    intro q hq r hh eq; apply (hr _ (hP (hsub hq))).ext_on (hr _ (hP (hsub hh))); intro i hi
    have e := (he q (hsub hq)).trans (he r (hsub hh)).symm
    by_cases h : i = 0
    · subst i; exact congrArg Prod.fst e
    by_cases h' : i = k+3
    · subst i; exact congrArg Prod.snd e
    · simpa [seg,min_eq_left (show i-1 ≤ k+1 by omega),Nat.add_sub_of_le (show 1 ≤ i by omega)] using congrFun eq (i-1)
  have hB (i : Fin k) (_ : i ∈ univ) : (B i).card ≤ F*F := by
    have hi := i.isLt
    have hsub : B i ⊆ P := fun _ h => (mem_fib.mp h).1
    exact fixed_split (i := i.val+2) (by omega) (fun q h => hr _ (hP (hsub h))) (hsub.trans hP)
      (hb _ _ (by omega) (by omega)) (hb _ _ (by omega) (by omega)) u (p (i.val+2)) v
      (fun q h => congrArg Prod.fst (he q (hsub h))) (fun q h => (mem_fib.mp h).2)
      (fun q h => congrArg Prod.snd (he q (hsub h)))
  have hcov : P.filter (collide k p) ⊆ A ∪ univ.biUnion B := by
    intro q hq; obtain ⟨hq,hh⟩ := mem_filter.mp hq; rcases hh with hh | ⟨i,hi⟩
    · exact mem_union_left _ (mem_fib.mpr ⟨hq,hh.symm⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,mem_fib.mpr ⟨hq,hi.symm⟩⟩)
  apply ((card_le_card hcov).trans (card_union_le ..)).trans (Nat.add_le_add hA ?_)
  exact card_biUnion_le.trans ((sum_le_sum hB).trans_eq (by simp))

private theorem web_of_packed {k : ℕ} (P : Finset (Seq U)) (hP : P.Nonempty)
    (hr : ∀ p ∈ P, Route G (k+3) p) (u v : U) (he : ∀ p ∈ P, ends (k+3) p = (u,v))
    (ha : Aligned P (k+3)) (hc : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → ¬collide k p q) :
    ∃ w : Web G k, w.pairs.card = P.card := by
  let A := P.image (terms k)
  have hs (a : ↥A) : ∃ p ∈ P, terms k p = a.val := mem_image.mp a.2
  choose src hsrc hval using hs
  have hu (a) : src a 0 = u := congrArg Prod.fst (he _ (hsrc a))
  have hv (a) : src a (k+3) = v := congrArg Prod.snd (he _ (hsrc a))
  have hx (a : ↥A) : src a 1 = a.val.1 := congrArg Prod.fst (hval a)
  have hy (a : ↥A) : src a (k+2) = a.val.2 := congrArg Prod.snd (hval a)
  have hne (a b : ↥A) {i j : ℕ} (hi : i ≤ k+3) (hj : j ≤ k+3) (hij : i ≠ j) : src a i ≠ src b j :=
    fun eq => hij (ha _ (hsrc a) _ (hsrc b) i hi j hj eq)
  obtain ⟨p,hp⟩ := hP
  have huv : u ≠ v := by
    have ⟨h₁,h₂⟩ := Prod.mk.inj (he p hp); intro e
    have := (hr _ hp).inj 0 (by omega) (k+3) le_rfl (h₁.trans (e.trans h₂.symm)); omega
  let f := fun a : ↥A => seg 1 (k+1) (src a)
  have hmid (a : ↥A) (i : Fin k) : f a (i.val+1) = src a (i.val+2) := by
    dsimp [f,seg]; rw [min_eq_left (by have := i.isLt; omega : i.val+1 ≤ k+1)]; congr 1; omega
  let w := mkWeb u v huv A f (fun a => (hr _ (hsrc a)).seg _ _ (by omega))
    (fun a => by simpa [ends,f,terms,show 1+(k+1)=k+2 by omega] using hval a)
    (fun a hm => by let b : ↥A := ⟨a,hm⟩; exact hu b ▸ hx b ▸ (hr _ (hsrc b)).edge 0 (by omega))
    (fun a hm => by let b : ↥A := ⟨a,hm⟩; exact hv b ▸ hy b ▸ ((hr _ (hsrc b)).edge (k+2) (by omega)).symm)
    (fun a hm => by
      let b : ↥A := ⟨a,hm⟩; change b.val.1 ≠ v ∧ b.val.2 ≠ u
      rw [← hx b,← hv b,← hy b,← hu b]; exact ⟨hne _ _ (by omega) le_rfl (by omega),hne _ _ (by omega) (by omega) (by omega)⟩)
    (fun a hm b hn => by
      let a' : ↥A := ⟨a,hm⟩; let b' : ↥A := ⟨b,hn⟩
      change a'.val.1 ≠ b'.val.2; rw [← hx a',← hy b']; exact hne _ _ (by omega) (by omega) (by omega)) (by
      intro a b hab; apply disjoint_left.mpr; intro x hx hy
      obtain ⟨i,_,ei⟩ := mem_image.mp hx; obtain ⟨j,_,ej⟩ := mem_image.mp hy
      have eq : src a (i.val+2) = src b (j.val+2) := (hmid a i).symm.trans ((ei.trans ej.symm).trans (hmid b j))
      have hi := i.isLt; have hj := j.isLt
      have heq := ha _ (hsrc a) _ (hsrc b) _ (by omega) _ (by omega) eq
      have e : i = j := Fin.ext (by omega); subst j
      have hs : src a ≠ src b := fun e => hab (Subtype.ext ((hval a).symm.trans ((congrArg (terms k) e).trans (hval b))))
      exact hc _ (hsrc a) _ (hsrc b) hs (Or.inr ⟨i,eq⟩)) (by
      intro a x h; obtain ⟨i,_,rfl⟩ := mem_image.mp h; rw [hmid]; have hi := i.isLt
      refine ⟨hu a ▸ hne a a (by omega) (by omega) (by omega),hv a ▸ hne a a (by omega) le_rfl (by omega),?_⟩
      intro q hq; let b : ↥A := ⟨q,hq⟩; change _ ≠ b.val.1 ∧ _ ≠ b.val.2; rw [← hx b,← hy b]
      exact ⟨hne _ _ (by omega) (by omega) (by omega),hne _ _ (by omega) (by omega) (by omega)⟩)
  refine ⟨w,card_image_of_injOn ?_⟩
  intro p hp q hq eq; by_contra hn; exact hc p hp q hq hn (Or.inl eq)

/-- A light family lifts with bounded loss after fixing the two hubs. -/
theorem light_lift [Fintype U] (k F : ℕ) (S : Finset (Seq U)) (hS : S.Nonempty)
    (hr : ∀ p ∈ S, Route G (k+3) p) (hb : ∀ a j, j ≤ k+1 → a+j ≤ k+3 → Bounded S a j F) :
    ∃ w : Web G k, S.card ≤ Fintype.card U * Fintype.card U * ((k+4)^(k+4)*(F+k*(F*F))) * w.pairs.card := by
  haveI : Nonempty U := ⟨hS.choose 0⟩
  obtain ⟨⟨u,v⟩,_,hp⟩ := largest S (univ : Finset (U × U)) (ends (k+3)) univ_nonempty (by simp)
  let P := fib S (ends (k+3)) (u,v)
  have hsub : P ⊆ S := fun _ h => (mem_fib.mp h).1
  have hend (p) (h : p ∈ P) := (mem_fib.mp h).2
  obtain ⟨A,hA,ha,hal⟩ := align _ P (fun p h => hr p (hsub h))
  obtain ⟨Q,hQ,hc,hpack⟩ := pack A (collide k) (fun _ _ => Or.inl rfl)
    (fun p _ => collision_bound S A (hA.trans hsub) hr u v (fun q h => hend _ (hA h)) hb p)
  have hn : Q.Nonempty := by
    by_contra he; rw [not_nonempty_iff_eq_empty.mp he] at hc; simp at hc
    simp [hc] at ha; change _ ≤ _ * P.card at hp; simp [ha] at hp; exact hS.ne_empty hp
  obtain ⟨w,hw⟩ := web_of_packed Q hn (fun p h => hr p (hsub (hA (hQ h)))) u v (fun p h => hend _ (hA (hQ h)))
    (fun p h q h' => hal p (hQ h) q (hQ h')) (by
      intro p hp q hq hne h; apply hpack p hp q hq hne; refine ⟨h,?_⟩
      rcases h with eq | ⟨i,eq⟩
      · exact Or.inl eq.symm
      · exact Or.inr ⟨i,eq.symm⟩)
  refine ⟨w,?_⟩; rw [hw]; rw [card_univ,Fintype.card_prod] at hp
  calc S.card ≤ Fintype.card U * Fintype.card U * P.card := hp
       _ ≤ _ * (_ * A.card) := Nat.mul_le_mul_left _ ha
       _ ≤ _ * (_ * ((F+k*(F*F))*Q.card)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc)
       _ = _ := by simp only [Nat.mul_assoc]

end
end Erdos571.Work.WebCount
