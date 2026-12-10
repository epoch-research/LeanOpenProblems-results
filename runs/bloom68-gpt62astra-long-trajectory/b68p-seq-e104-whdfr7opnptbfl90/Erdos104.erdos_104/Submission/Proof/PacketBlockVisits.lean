import Submission.Proof.PacketBlockTree

/-! # Finite-to-finite blocking, including all partition walls
The charge for the degree of a partition wall is incurred **once**, at the
first wall in a pair of paths. At that parent use the dimension-one sign
bound for the *entire two subtrees' cut lists*. Their total degree (not the
maximum individual degree) is at most `2 (32 r²)^remainingDepth`. Before the
first wall only dimension-two bounds for the two current factor lists occur.
-/
namespace PacketBlock
noncomputable section
open HamPartition MvPolynomial Finset
open scoped Classical
variable {v : Type*} [Fintype v] {r L : ℕ}

private theorem price_mono (k : ℕ) {A B : ℕ} (h : A ≤ B) : price k A ≤ price k B := by unfold price; gcongr
private theorem price_pos (k B : ℕ) : 0 < price k B := by unfold price; positivity

def visits (k B r m : ℕ) := price k (B+16*r) * (8192 * price k B * r^2)^m

theorem addr_card (hr : 0 < r) (m : ℕ) : Fintype.card (Addr r m) ≤ (5*r^2)^m := by
  induction m with
  | zero => change Fintype.card Unit ≤ _; simp
  | succ k ih =>
    change Fintype.card (Fin ((r^2)^(k+1)) ⊕ (Bits r × Addr r k)) ≤ _
    rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,pow_succ (r^2) k,pow_succ (5*r^2) k]
    have h := Nat.pow_le_pow_left (by omega : r^2 ≤ 5*r^2) k
    have hb := Nat.mul_le_mul (Tree.bits_card hr) ih
    nlinarith only [Nat.mul_le_mul_right (r^2) h,hb]

theorem tree_visits (P₀ : Finset (Pol v)) (R : Pt v → Prop) (hp : stable P₀ R) (a c : Fin 2 → v)
    (hac : FiniteFrom R a c) (hca : FiniteFrom R c a) (hr : 0 < r)
    (m : ℕ) {P Q : Finset Plane} (T : Tree r L m P) (U : Tree r L m Q)
    (Z : Finset (Pt v)) (hz : ∀ z ∈ Z, R z ∧ view a z ∈ P ∧ view c z ∈ Q)
    (hi : Set.InjOn (fun z => (T.addr (view a z),U.addr (view c z))) Z) :
    Z.card ≤ visits (Fintype.card v) (TestCost P₀) r m := by
  induction m generalizing P Q Z with
  | zero =>
    cases T; cases U
    have hs := Fintype.card_le_of_injective (fun z : Z => ((),())) (fun i j _ => Subtype.ext (hi i.property j.property rfl))
    simpa [visits] using (show Z.card ≤ 1 by simpa using hs).trans (price_pos (Fintype.card v) (TestCost P₀+16*r))
  | succ k ih =>
    cases T with | fork A child => ?_
    cases U with | fork B child' => ?_
    let T := Tree.fork A child
    let U := Tree.fork B child'
    let dim := Fintype.card v
    let cost₀ := TestCost P₀
    let H := price dim cost₀
    let W := price dim (cost₀+16*r)
    let F := 8192*H*r^2
    let l (z : Pt v) := view a z
    let g (z : Pt v) := view c z
    let za (z : Pt v) := eval (l z) (wall A.F)=0
    let zb (z : Pt v) := eval (g z) (wall B.F)=0
    let X := Z.filter za
    let Y := Z.filter zb
    let O := Z.filter fun z => ¬za z ∧ ¬zb z
    have cover : Z ⊆ X ∪ Y ∪ O := by intro z h; simp [X,Y,O,h]; tauto
    have hz₀ {s : Finset (Pt v)} (sh : s ⊆ Z) (i : s) : R i := (hz _ (sh i.property)).1
    have sep {s : Finset (Pt v)} (sh : s ⊆ Z) (i j : s)
        (hl : Reads T.cuts (l i) (l j)) (hg : Reads U.cuts (g i) (g j)) : i=j := by
      have h1 := hz i (sh i.property); have h2 := hz j (sh j.property)
      exact Subtype.ext (hi (sh i.property) (sh j.property) (Prod.ext (T.sep h1.2.1 h2.2.1 hl) (U.sep h1.2.2 h2.2.2 hg)))
    have eqL {s : Finset (Pt v)} (i j : s) (hl : ∀ t, agrees (eval i.val (pairRead a c T.cuts U.cuts t)) (eval j.val (pairRead a c T.cuts U.cuts t))) : Reads T.cuts (l i) (l j) :=
      fun p hh => by simpa only [pairRead,Sum.elim_inl,eval_rename,l,view] using hl (.inl ⟨p,hh⟩)
    have eqR {s : Finset (Pt v)} (i j : s) (hl : ∀ t, agrees (eval i.val (pairRead a c T.cuts U.cuts t)) (eval j.val (pairRead a c T.cuts U.cuts t))) : Reads U.cuts (g i) (g j) :=
      fun p hh => by simpa only [pairRead,Sum.elim_inr,eval_rename,g,view] using hl (.inr ⟨p,hh⟩)
    have dw (C : Family r) : (wall C).totalDegree ≤ cost C := totalDegree_finsetProd ..
    have costT := T.cuts_cost hr; have costU := U.cuts_cost hr
    have small := Nat.pow_pos (n := k+1) (by positivity : 0 < 32*r^2)
    have hX : X.card ≤ W*(5*(32*r^2)^(k+1)) := by
      have h := wall_read P₀ R hp a c hac T.cuts U.cuts (Subtype.val : X → Pt v) (hz₀ (filter_subset ..))
        (fun i j he => sep (filter_subset ..) i j (eqL i j he) (eqR i j he)) (wall A.F) A.nz (fun i => (mem_filter.mp i.property).2)
      rw [Fintype.card_coe] at h
      exact h.trans (Nat.mul_le_mul (price_mono _ (Nat.add_le_add_left ((dw A.F).trans A.deg) _)) (by omega))
    have hY : Y.card ≤ W*(5*(32*r^2)^(k+1)) := by
      have h := wall_read P₀ R hp c a hca U.cuts T.cuts (Subtype.val : Y → Pt v) (hz₀ (filter_subset ..))
        (fun i j he => sep (filter_subset ..) i j (fun p h => by simpa only [pairRead,Sum.elim_inr,eval_rename,l,view] using he (.inr ⟨p,h⟩))
          (fun p h => by simpa only [pairRead,Sum.elim_inl,eval_rename,g,view] using he (.inl ⟨p,h⟩)))
        (wall B.F) B.nz (fun i => (mem_filter.mp i.property).2)
      rw [Fintype.card_coe] at h
      exact h.trans (Nat.mul_le_mul (price_mono _ (Nat.add_le_add_left ((dw B.F).trans B.deg) _)) (by omega))
    let key (z : Pt v) := (code A.F (l z),code B.F (g z))
    let J := O.image key
    have hpre (e : J) := mem_image.mp e.property
    choose rep hrep hkey using hpre
    have hj : J.card ≤ H * (65*r)^2 := by
      let S := univ.image A.F; let V := univ.image B.F
      have hs : TestCost S ≤ 16*r := (Tree.factor_cost ..).trans A.deg
      have hv : TestCost V ≤ 16*r := (Tree.factor_cost ..).trans B.deg
      have hh := plane_read P₀ R hp a c hac S V rep (fun i => (hz _ (mem_filter.mp (hrep i)).1).1) (fun i j h => ?_)
      · rw [Fintype.card_coe] at hh; exact hh.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
      · apply Subtype.ext; rw [← hkey i,← hkey j]; apply Prod.ext
        · funext t; apply decide_eq_decide.mpr
          simpa only [pairRead,Sum.elim_inl,eval_rename] using (h (.inl ⟨A.F t,mem_image_of_mem _ (mem_univ _)⟩)).2
        · funext t; apply decide_eq_decide.mpr
          simpa only [pairRead,Sum.elim_inr,eval_rename] using (h (.inr ⟨B.F t,mem_image_of_mem _ (mem_univ _)⟩)).2
    have ho : O.card ≤ visits dim cost₀ r k * J.card := by
      apply card_le_mul_card_image; intro e _
      let D := O.filter fun z => key z = e
      have mems (z : Pt v) (hh : z ∈ D) := mem_filter.mp hh
      have loc (z : Pt v) (hh : z ∈ D) : R z ∧ l z ∈ pool P A.F e.1 ∧ g z ∈ pool Q B.F e.2 := by
        obtain ⟨ho,he⟩ := mems z hh; obtain ⟨hz₁,ha,hb⟩ := mem_filter.mp ho; obtain ⟨hz₁,hp,hq⟩ := hz z hz₁
        refine ⟨hz₁,mem_filter.mpr ⟨hp,(mem_leaf_iff ..).mpr ⟨ha,congrArg Prod.fst he⟩⟩,
          mem_filter.mpr ⟨hq,(mem_leaf_iff ..).mpr ⟨hb,congrArg Prod.snd he⟩⟩⟩
      apply ih (child e.1) (child' e.2) D loc
      intro i hI j hJ haddr; obtain ⟨hiO,hiE⟩ := mems i hI; obtain ⟨hjO,hjE⟩ := mems j hJ
      obtain ⟨hiZ,ha,hb⟩ := mem_filter.mp hiO; obtain ⟨hjZ,ha',hb'⟩ := mem_filter.mp hjO
      apply hi hiZ hjZ; change (T.addr (l i),U.addr (g i)) = (T.addr (l j),U.addr (g j))
      rw [Tree.addr_open _ _ ha,Tree.addr_open _ _ hb,Tree.addr_open _ _ ha',Tree.addr_open _ _ hb']
      let left (t : Bits r) := (child t).addr; let right (t : Bits r) := (child' t).addr
      change (Sum.inr ((key i).1,left (key i).1 (l i)),Sum.inr ((key i).2,right (key i).2 (g i))) =
        (Sum.inr ((key j).1,left (key j).1 (l j)),Sum.inr ((key j).2,right (key j).2 (g j)))
      rw [hiE,hjE]; simp only [Sum.inr.injEq,Prod.mk.injEq,true_and]; exact ⟨congrArg Prod.fst haddr,congrArg Prod.snd haddr⟩
    have hZ := (card_le_card cover).trans ((card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _))
    have hH : 1 ≤ H := price_pos ..
    have hpow : (32*r^2)^k ≤ F^k := Nat.pow_le_pow_left (by dsimp [F]; nlinarith only [Nat.mul_le_mul_right (r^2) hH]) _
    have hx := Nat.mul_le_mul_left (W*(5*(32*r^2))) hpow
    rw [pow_succ] at hX hY
    have hO := ho.trans (Nat.mul_le_mul_left _ hj)
    change O.card ≤ W*F^k*(H*(65*r)^2) at hO
    change Z.card ≤ W*F^(k+1); rw [pow_succ]; dsimp only [F] at *
    nlinarith only [hZ,hX,hY,hO,hx,Nat.mul_le_mul_left (W*r^2*(8192*H*r^2)^k) hH]

end
end PacketBlock
