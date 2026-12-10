import Submission.Proof.PacketBlockSync

/-! # Deterministic seven-packet amplification
Color each heavy key's matching by its two vectors of seven local numbers.
Within one of the `L^14` colors there is at most one tuple per block per
role. The thinning to simple tuple pairs costs at most two, by the actual
first chord, not by an assumption on relabelled centers.
-/
namespace PacketBlock.Seven
noncomputable section
open Audit104.VelocityReflect Finset
open scoped Classical
variable {α β : Type*}

theorem amplify (M : Table) {L N J : ℕ} (hL : 0 < L) (packet : PacketCap M N)
    (l : ℂ → α) (r : ℂ → β) (hleft : ∀ j, (M.pins.filter (fun p => l p=j)).card ≤ L)
    (hright : ∀ j, (M.pins.filter (fun p => r p=j)).card ≤ L) (S : Finset ℂ) (hs : S ⊆ M.sites)
    (vis : ∀ c, ((S.filter (fun z => M.pivot z=c)).image (fun z => (l (M.left z),r (M.right z)))).card ≤ J) :
    S.card ≤ 28*M.pins.card*J + 4*L^15*N := by
  let bin (z : ℂ) := (l (M.left z),r (M.right z))
  let key (z : ℂ) := (bin z,M.pivot z)
  let K := S.image key; let row (k : (α × β) × ℂ) := S.filter fun z => key z=k
  let heavy := K.filter fun k => 28 ≤ (row k).card
  have rowm (k) (z : ℂ) (hz : z ∈ row k) := (mem_filter.mp hz)
  have side {c u : ℂ} (A : Finset ℂ) (hA : ∀ z ∈ A, z ∈ M.sites ∧ M.pivot z=c ∧ M.left z=u) : A.card ≤ 2 := by
    apply two_sites A c u; intro z hz; obtain ⟨ht,hc,hu⟩ := hA z hz; rw [← hc,← hu]
    exact ⟨(M.distinct _ ht).1,(M.bars _ ht).1.1,(M.bars _ ht).2.1.1⟩
  have left (k : (α × β) × ℂ) (p : ℂ) : ((row k).filter fun z => M.left z=p).card ≤ 2 := by
    apply side (c := k.2) (u := p); intro z hz; obtain ⟨hr,hp⟩ := mem_filter.mp hz
    exact ⟨hs (rowm _ _ hr).1,congrArg Prod.snd (rowm _ _ hr).2,hp⟩
  have right (k : (α × β) × ℂ) (p : ℂ) : ((row k).filter fun z => M.right z=p).card ≤ 2 := by
    apply two_sites _ k.2 p; intro z hz; obtain ⟨hr,hp⟩ := mem_filter.mp hz
    obtain ⟨hz,hk⟩ := rowm _ _ hr; have hc : M.pivot z=k.2 := congrArg Prod.snd hk
    rw [← hc,← hp]; exact ⟨(M.distinct _ (hs hz)).2.1,(M.bars _ (hs hz)).1.1,(M.bars _ (hs hz)).2.2.1⟩
  have rowcap (k) : (row k).card ≤ 2*L := by
    apply (card_le_mul_card_image_of_maps_to (f := M.left) (t := M.pins.filter (fun p => l p=k.1.1)) ?_ 2 (fun p _ => left k p)).trans
      (Nat.mul_le_mul_left _ (hleft _))
    intro z hz; obtain ⟨hz,hk⟩ := rowm _ _ hz
    exact mem_filter.mpr ⟨(M.labels _ (hs hz)).2.1,congrArg (fun t => t.1.1) hk⟩
  have nk : K.card ≤ J*M.pins.card := by
    apply card_le_mul_card_image_of_maps_to (f := Prod.snd)
    · intro k hk; obtain ⟨z,hz,rfl⟩ := mem_image.mp hk; exact (M.labels _ (hs hz)).1
    · intro c _; apply le_trans _ (vis c); apply card_le_card_of_injOn Prod.fst
      · intro k hk; obtain ⟨hk,hc⟩ := mem_filter.mp hk; obtain ⟨z,hz,rfl⟩ := mem_image.mp hk
        exact mem_image.mpr ⟨z,mem_filter.mpr ⟨hz,hc⟩,rfl⟩
      · intro i hi j hj he; exact Prod.ext he ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
  obtain ⟨nL,locL⟩ := local_numbers _ l hL hleft; obtain ⟨nR,locR⟩ := local_numbers _ r hL hright
  choose t ht htl htr using (fun k : heavy => greedy M.left M.right 7 (row k) (left k) (right k) (mem_filter.mp k.property).2)
  have mem (k : heavy) (i) := (rowm _ _ (ht k i)).1
  have addr (k : heavy) (i) := (rowm _ _ (ht k i)).2
  let col (k : heavy) := (nL ∘ M.left ∘ t k,nR ∘ M.right ∘ t k)
  have hHE : heavy.card ≤ (2*N)*L^14 := by
    have hh : (univ : Finset heavy).card ≤ (2*N)*(univ : Finset ((Fin 7 → Fin L) × (Fin 7 → Fin L))).card := by
      apply card_le_mul_card_image_of_maps_to (f := col) (fun _ _ => mem_univ _)
      intro d _; let C := univ.filter fun k : heavy => col k=d
      let w (k : C) := t k.val
      have eq (k : C) : col k.val=d := (mem_filter.mp k.property).2
      have yn (k : C) (i) : w k i ∈ M.sites := hs (mem k.val i)
      have add (k : C) (i) : key (w k i)=k.val.val := addr k.val i
      apply le_trans (by simp only [Fintype.card_coe,le_refl] : C.card ≤ Fintype.card C)
      refine synchronized M packet w yn ?_ ?_ (fun k => htl k.val) (fun k => htr k.val) ?_ ?_
      · intro a b he; have hkey := (add a.1 a.2).symm.trans ((congrArg key he).trans (add b.1 b.2))
        have hk : a.1=b.1 := Subtype.ext (Subtype.ext hkey)
        change w a.1 a.2 = w b.1 b.2 at he; rw [hk] at he
        apply Prod.ext hk; apply htl b.1.val; exact congrArg M.left he
      · intro k i; exact congrArg Prod.snd ((add k i).trans (add k 0).symm)
      · intro a b h0; funext i; apply locL _ (M.labels _ (yn a i)).2.1 _ (M.labels _ (yn b i)).2.1
        · have hkey := congrArg (fun (k : (α × β) × ℂ) => k.1.1) ((add a i).trans (add a 0).symm)
          exact hkey.trans ((congrArg l h0).trans (congrArg (fun (k : (α × β) × ℂ) => k.1.1) ((add b 0).trans (add b i).symm)))
        · exact congrArg (fun e => e.1 i) ((eq a).trans (eq b).symm)
      · intro a b h0; funext i; apply locR _ (M.labels _ (yn a i)).2.2 _ (M.labels _ (yn b i)).2.2
        · have hkey := congrArg (fun (k : (α × β) × ℂ) => k.1.2) ((add a i).trans (add a 0).symm)
          exact hkey.trans ((congrArg r h0).trans (congrArg (fun (k : (α × β) × ℂ) => k.1.2) ((add b 0).trans (add b i).symm)))
        · exact congrArg (fun e => e.2 i) ((eq a).trans (eq b).symm)
    simpa [Fintype.card_fun,show L^14=L^7*L^7 by ring] using hh
  have count := card_eq_sum_card_image key S
  change S.card = ∑ k ∈ K, (row k).card at count
  have hsplit := sum_filter_add_sum_filter_not K (fun k => 28 ≤ (row k).card) (fun k => (row k).card)
  have heavyCost : (∑ k ∈ heavy,(row k).card) ≤ heavy.card*(2*L) := by simpa using sum_le_sum (s := heavy) (fun k _ => rowcap k)
  have lightCost : (∑ k ∈ K.filter (fun k => ¬28 ≤ (row k).card),(row k).card) ≤ K.card*28 := by
    apply le_trans (sum_le_sum (fun k hk => (lt_of_not_ge (mem_filter.mp hk).2).le : ∀ k ∈ K.filter (fun k => ¬28 ≤ (row k).card), (row k).card ≤ 28))
    simpa using Nat.mul_le_mul_right 28 (card_filter_le ..)
  change (∑ k ∈ heavy,(row k).card) + _ = _ at hsplit
  nlinarith only [count,hsplit,heavyCost,lightCost,Nat.mul_le_mul_right 28 nk,Nat.mul_le_mul_right (2*L) hHE]

end
end PacketBlock.Seven
