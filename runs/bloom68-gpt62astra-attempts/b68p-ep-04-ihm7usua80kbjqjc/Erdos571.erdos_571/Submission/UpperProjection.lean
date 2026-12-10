import Submission.UpperFits
import Submission.PathPack
import Submission.PathSelect

/-! Project a separated pinned family onto its actual branch vertices. The simultaneous
fiber thinning takes care of all equal branch pairs and interior/interior collisions. -/
namespace E571.Light
open Finset StringPath
variable {V : Type} [Fintype V] {G : SimpleGraph V}

open scoped Classical in
private def leftIdx (l : ℕ) : Fin (l+4) := ⟨1,by omega⟩
open scoped Classical in
private def rightIdx (l : ℕ) : Fin (l+4) := ⟨l+2,by omega⟩
open scoped Classical in
private def innerIdx {l : ℕ} (i : Fin l) : Fin (l+4) := ⟨i+2,by omega⟩

open scoped Classical in
private theorem projection (l D : ℕ) (hD : ∀ v, G.degree v ≤ D) (Q : Finset (StringPath V (l+3)))
    (hQ : Q.Nonempty) (u v : V) (hp : ∀ p ∈ Q, Edges G p ∧ first p = u ∧ last p = v)
    (c : V → Fin (l+4)) (hc : ∀ p ∈ Q, ∀ i, c (p i) = i)
    (hkey : Set.InjOn (fun p : StringPath V (l+3) => (p (leftIdx l), p (rightIdx l))) Q)
    (hinter : ∀ i : Fin l, Set.InjOn (fun p : StringPath V (l+3) => p (innerIdx i)) Q) :
    ∃ T : Shape, Fintype.card T.V ≤ 2*D ∧ Q.card ≤ T.graph.edgeFinset.card ∧ Model T l G := by
  let L := Q.image (fun p => p (leftIdx l))
  let R := Q.image (fun p => p (rightIdx l))
  let left (p : Q) : ↥L := ⟨p.val (leftIdx l), mem_image_of_mem _ p.2⟩
  let right (p : Q) : ↥R := ⟨p.val (rightIdx l), mem_image_of_mem _ p.2⟩
  have hadjL (a : L) : G.Adj u a.val := by
    obtain ⟨p,hp',eq⟩ := mem_image.1 a.2; rw [←eq, ← (hp p hp').2.1]; exact (hp p hp').1 0
  have hadjR (b : R) : G.Adj v b.val := by
    obtain ⟨p,hp',eq⟩ := mem_image.1 b.2; rw [←eq, ← (hp p hp').2.2]; exact ((hp p hp').1 (Fin.last (l+2))).symm
  have hL : L.card ≤ D := (card_le_card (t := G.neighborFinset u) (fun x hx => (G.mem_neighborFinset _ _).2 (hadjL ⟨x,hx⟩))).trans (hD u)
  have hR : R.card ≤ D := (card_le_card (t := G.neighborFinset v) (fun x hx => (G.mem_neighborFinset _ _).2 (hadjR ⟨x,hx⟩))).trans (hD v)
  let T : Shape := {
    V := ↥L ⊕ ↥R, E := ↥Q, fv := inferInstance, fe := inferInstance
    side := Sum.elim (fun _ => false) (fun _ => true)
    left := fun p => .inl (left p), right := fun p => .inr (right p)
    left_side := fun _ => rfl, right_side := fun _ => rfl
    simple := by
      intro p q e; apply Subtype.ext; apply hkey p.2 q.2; apply Prod.ext
      · exact congrArg Subtype.val (Sum.inl.inj (congrArg Prod.fst e))
      · exact congrArg Subtype.val (Sum.inr.inj (congrArg Prod.snd e)) }
  have hpc := hp _ hQ.choose_spec
  have hu : c u = 0 := hpc.2.1 ▸ hc _ hQ.choose_spec 0
  have hv : c v = Fin.last (l+3) := hpc.2.2 ▸ hc _ hQ.choose_spec _
  have hcl (a : L) : c a.val = leftIdx l := by obtain ⟨p,h,e⟩ := mem_image.1 a.2; rw [←e]; exact hc _ h _
  have hcr (b : R) : c b.val = rightIdx l := by obtain ⟨p,h,e⟩ := mem_image.1 b.2; rw [←e]; exact hc _ h _
  let point : Bool ⊕ (↥L ⊕ ↥R) → V := Sum.elim (fun b => if b then v else u) (Sum.elim Subtype.val Subtype.val)
  have hi : Function.Injective point := by
    rintro ((_|_)|(x|x)) ((_|_)|(y|y)) h <;> try rfl
    all_goals first | exact congrArg (Sum.inr ∘ Sum.inl) (Subtype.ext h) | exact congrArg (Sum.inr ∘ Sum.inr) (Subtype.ext h) | skip
    all_goals have he := congrArg (fun w => (c w).val) h; dsimp [point] at he
    all_goals simp only [hu,hv,hcl,hcr, Fin.val_zero, Fin.val_last,leftIdx,rightIdx] at he; omega
  let A : Anchors T G := ⟨⟨point,hi⟩,fun v => by rcases v with x|y; exact hadjL x; exact hadjR y⟩
  let route (i : Q) := piece i.val 1 (l+1) (by omega)
  have mid (i : Q) (r : Fin l) : route i r.castSucc.succ = i.val (innerIdx r) := by
    apply congrArg i.val; apply Fin.ext; dsimp [innerIdx]; omega
  refine ⟨T, ?_, (Fintype.card_coe Q) ▸ T.edge_card_le, A.model l route (fun i => rfl) ?_ (fun i => edges_piece (hp i.val i.2).1 _ _ _) ?_ ?_⟩
  · change Fintype.card (↥L ⊕ ↥R) ≤ _; rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]; omega
  · intro i; change i.val ⟨1+(l+1),_⟩ = i.val (rightIdx l); apply congrArg i.val; apply Fin.ext; dsimp [rightIdx]; omega
  · intro i r hm; rw [mid] at hm; obtain ⟨s,-,he⟩ := mem_image.1 hm
    have h := congrArg (fun v => (c v).val) he
    rcases s with ((_|_)|(x|x)) <;> dsimp [A,point] at h <;> simp only [hc _ i.2,hu,hv,hcl,hcr,Fin.val_zero,Fin.val_last,innerIdx,leftIdx,rightIdx] at h <;> omega
  · rintro ⟨i,r⟩ ⟨i',r'⟩ e; change route i _ = route i' _ at e; rw [mid,mid] at e
    have he := congrArg c e; rw [hc _ i.2,hc _ i'.2] at he
    obtain rfl : r = r' := Fin.ext (Nat.add_right_cancel (congrArg Fin.val he))
    exact Prod.ext (Subtype.ext (hinter _ i.2 i'.2 e)) rfl

open scoped Classical in
/-- Pin apex positions, remove collisions, and project. The two powers of the host size
on the right are precisely the cost of pinning the ordered apex pair. -/
theorem light_projection (l D g : ℕ) (hD : ∀ v, G.degree v ≤ D) (P : Finset (StringPath V (l+3)))
    (hne : P.Nonempty) (hp : ∀ p ∈ P, Edges G p) (hg : Packed P (l+1) g)
    (c : V → Fin (l+4)) (hc : ∀ p ∈ P, ∀ i, c (p i) = i) :
    ∃ T : Shape, Fintype.card T.V ≤ 2*D ∧ Model T l G ∧
      P.card ≤ (Fintype.card V)^2 * (g*g+g)^(l+1) * T.graph.edgeFinset.card := by
  let E := P.image ends
  obtain ⟨⟨u,v⟩, hm, hsize⟩ := PathSelect.pin P E ends (fun p h => mem_image_of_mem _ h) (hne.image _)
  let family := between P (u,v)
  have hF : family.Nonempty := by obtain ⟨p,hp,eq⟩ := mem_image.1 hm; exact ⟨p,mem_filter.2 ⟨hp,eq⟩⟩
  have hb (p) (h : p ∈ family) : first p = u ∧ last p = v := ⟨congrArg Prod.fst (mem_filter.1 h).2,congrArg Prod.snd (mem_filter.1 h).2⟩
  let key : Option (Fin l) → StringPath V (l+3) → V × V
    | none, p => (p (leftIdx l), p (rightIdx l))
    | some i, p => (p (innerIdx i),p (innerIdx i))
  have bound t (b : V × V) : (family.filter (fun p => key t p = b)).card ≤ g*g+g := by
    let s := family.filter (fun p => key t p = b)
    cases t with
    | some i =>
      refine le_trans (count_split hg (P := P) (Q := family.filter (fun p => key (some i) p = b))
        ((filter_subset ..).trans (filter_subset ..)) (innerIdx i) (by dsimp [innerIdx]; omega) (by dsimp [innerIdx]; omega) u b.1 v ?_) (by omega)
      intro p h; have hh := hb p (mem_filter.1 h).1; exact ⟨hh.1,congrArg Prod.fst (mem_filter.1 h).2,hh.2⟩
    | none =>
      let part (p : StringPath V (l+3)) := piece p 1 (l+1) (by omega)
      refine (card_le_card_of_injOn (t := between (parts P 1 (l+1) (by omega)) b) part ?_ ?_).trans
        ((hg 1 (l+1) (by omega) le_rfl b).trans (by omega))
      · intro p h; obtain ⟨hm,eq⟩ := mem_filter.1 h
        have hl : last (part p) = p (rightIdx l) := by apply congrArg p; apply Fin.ext; dsimp [rightIdx]; omega
        exact mem_filter.2 ⟨mem_image_of_mem _ (mem_filter.1 hm).1, Prod.ext (show first (part p) = b.1 from congrArg Prod.fst eq) (hl.trans (congrArg Prod.snd eq))⟩
      · intro p hp q hq e; have h₁ := hb _ (mem_filter.1 hp).1; have h₂ := hb _ (mem_filter.1 hq).1
        funext i; by_cases hi : i.val = 0
        · rw [show i = 0 from Fin.ext hi]; exact h₁.1.trans h₂.1.symm
        by_cases hj : i.val = l+3
        · rw [show i = Fin.last _ from Fin.ext hj]; exact h₁.2.trans h₂.2.symm
        let j : Fin (l+2) := ⟨i.val-1,by omega⟩
        have eq : (⟨1+j.val,by dsimp [j]; omega⟩ : Fin (l+4)) = i := Fin.ext (by dsimp [j]; omega)
        simpa only [part,piece,eq] using congrFun e j
  obtain ⟨Q,hQs,hcard,hsep⟩ := PathSelect.thin_keys family key (g*g+g) (fun i b => by convert bound i b using 1; congr 1; ext; simp only [mem_filter]) hF
  have hQ : Q.Nonempty := card_pos.1 (by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hcard; exact hF.ne_empty hcard)
  obtain ⟨T,hs,he,hM⟩ := projection l D hD Q hQ u v (fun p h => ⟨hp _ (mem_filter.1 (hQs h)).1,hb _ (hQs h)⟩)
    c (fun p h => hc _ (mem_filter.1 (hQs h)).1) (hsep none) (fun i _ hp _ hq e => hsep (some i) hp hq (Prod.ext e e))
  have hE : E.card ≤ Fintype.card V ^ 2 := (card_le_univ E).trans_eq (by simp [sq])
  refine ⟨T,hs,hM, ?_⟩
  calc P.card ≤ E.card * family.card := by convert hsize using 3; ext; simp only [family,between,mem_filter]
       _ ≤ _ := Nat.mul_le_mul hE hcard
       _ ≤ _ := by rw [Fintype.card_option,Fintype.card_fin,←Nat.mul_assoc]; exact Nat.mul_le_mul_left _ he

end E571.Light
