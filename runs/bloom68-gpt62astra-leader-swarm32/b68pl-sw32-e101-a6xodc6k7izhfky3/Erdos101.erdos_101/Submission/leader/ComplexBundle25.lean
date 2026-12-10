import Submission.ComplexOrder25
import Submission.TransitiveBlock20

/-! Dense-template extraction on a common set of complex vertical parameters. -/

open Finset OrderedLayer20
open scoped Classical
namespace Erdos101.Blocks25
variable {α η : Type*}

noncomputable def deg (E : Finset η) (x : η → α) (a : α) : ℕ := by
  classical exact (E.filter (fun e => x e=a)).card
private theorem deg_mono (x : η → α) {E S : Finset η} (h : E ⊆ S) (a) : deg E x a ≤ deg S x a := by
  classical exact card_le_card (filter_subset_filter _ h)

private theorem cut_cost (P B : Finset α) (E : Finset η) (x y z : η → α) (A : ℕ)
    (hp : ∀ e ∈ E, x e∈P ∧ y e∈P ∧ z e∈P)
    (hA : ∀ a ∈ B, deg E x a ≤ A ∧ deg E y a ≤ A ∧ deg E z a ≤ A) :
    E.card ≤ (insideBlock E x y z (P \ B)).card + 3*B.card*A := by
  classical
  let H (f : η → α) := E.filter (fun e => f e∈B)
  have each (f) (h : ∀ a ∈ B, deg E f a ≤ A) : (H f).card ≤ B.card*A := by
    calc (H f).card = ∑ a ∈ B, deg E f a := by simpa only [H,deg] using (sum_card_fiberwise_eq_card_filter E B f).symm
         _ ≤ ∑ _a ∈ B,A := sum_le_sum h
         _ = _ := by simp
  have hx := each x (fun a ha => (hA a ha).1)
  have hy := each y (fun a ha => (hA a ha).2.1)
  have hz := each z (fun a ha => (hA a ha).2.2)
  let T := insideBlock E x y z (P \ B)
  have incl : E ⊆ ((T ∪ H x) ∪ H y) ∪ H z := by
    intro e he
    obtain ⟨hx,hy,hz⟩ := hp e he
    by_cases h₁ : x e∈B
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨he,h₁⟩)))
    by_cases h₂ : y e∈B
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨he,h₂⟩))
    by_cases h₃ : z e∈B
    · exact mem_union_right _ (mem_filter.mpr ⟨he,h₃⟩)
    apply mem_union_left _ (mem_union_left _ (mem_union_left _ ?_))
    exact mem_filter.mpr ⟨he,mem_sdiff.mpr ⟨hx,h₁⟩,mem_sdiff.mpr ⟨hy,h₂⟩,mem_sdiff.mpr ⟨hz,h₃⟩⟩
  have hc := card_le_card incl
  have ha := card_union_le ((T ∪ H x) ∪ H y) (H z)
  have hb := card_union_le (T ∪ H x) (H y)
  have hh := card_union_le T (H x)
  change E.card ≤ T.card + 3*B.card*A
  linarith

private theorem min_center (P : Finset α) (E : Finset η) (y : η → α) (k : ℕ)
    (hp : ∀ e ∈ E, y e∈P) : ∃ T : Finset η, T ⊆ E ∧ E.card ≤ T.card+P.card*k ∧
    ∀ e∈T, k ≤ (midFiber T y e).card := by
  classical
  let good := P.filter fun a => k ≤ deg E y a
  let T := E.filter fun e => y e∈good
  refine ⟨T,filter_subset _ _,?_,?_⟩
  · have hE : Set.MapsTo y ↑E ↑P := hp
    rw [card_eq_sum_card_fiberwise hE]
    have hsplit := sum_sdiff (f:=fun a => deg E y a) (filter_subset _ _ : good ⊆ P)
    have hT := sum_card_fiberwise_eq_card_filter E good y
    have hlo : ∀ a∈P \ good,deg E y a ≤ k := by
      intro a ha
      obtain ⟨ha,hb⟩ := mem_sdiff.mp ha
      by_contra! h
      exact hb (mem_filter.mpr ⟨ha,h.le⟩)
    have hb : (∑ a∈P \ good,deg E y a) ≤ (P \ good).card*k := by simpa using sum_le_sum hlo
    have hbc := Nat.mul_le_mul_right k (card_le_card (sdiff_subset (s:=P) (t:=good)))
    change ∑ a∈P, deg E y a ≤ T.card + P.card*k
    change (∑ a∈good,deg E y a) = T.card at hT
    change (∑ a∈P \ good,deg E y a)+(∑ a∈good,deg E y a) = (∑ a∈P,deg E y a) at hsplit
    rw [←hsplit,hT]
    omega
  · intro e he
    obtain ⟨_,hyg⟩ := mem_filter.mp he
    have hc := (mem_filter.mp hyg).2
    have hh : midFiber T y e = E.filter (fun v => y v=y e) := by
      ext v
      simp only [midFiber,T,mem_filter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2 ▸ hyg⟩,h.2⟩⟩
    simpa only [hh,deg] using hc

/-- One hot bounded-size block, guaranteed with pairwise injectivity for the
outer two adjacent slot pairs. Constants `a,b` control per-role label degrees
and comparison count, respectively, at base scale `k`. -/
theorem hot_block (P : Finset α) (E : Finset η) (x y z : η → α) (r : α → α → Prop)
    (ht : ∀ ⦃i j l⦄, r i j → r j l → r i l) (hchain : ∀ e∈E, r (x e) (y e) ∧ r (y e) (z e))
    (hp : ∀ e∈E, x e∈P ∧ y e∈P ∧ z e∈P)
    (hxy : Set.InjOn (fun e => (x e,y e)) (↑E)) (hyz : Set.InjOn (fun e => (y e,z e)) (↑E))
    (n k a b : ℕ) (hn : 0<n) (hk : 0<k) (hb : 0<b) (hP : P.card≤n) (hE : 3*n*k ≤ E.card)
    (ha : ∀ i∈P, deg E x i ≤ a*k ∧ deg E y i ≤ a*k ∧ deg E z i ≤ a*k)
    (hc : (comps P r).card ≤ b*n*k) :
    ∃ B : Finset α, B ⊆ P ∧ B.card ≤ 12*a*b*k ∧ k^2 ≤ b*(insideBlock E x y z B).card := by
  classical
  let out (i) := (P.filter (r i)).card
  let inn (i) := (P.filter (r · i)).card
  let bad := P.filter (fun i => 6*a*b*k < out i+inn i)
  let G := P \ bad
  let good := insideBlock E x y z G
  have hbad : bad ⊆ P := filter_subset _ _
  have hsumout : (∑ i∈P,out i) = (comps P r).card := by simp only [out,comps,card_filter,sum_product]
  have hsuminn : (∑ i∈P,inn i) = (comps P r).card := by
    simpa only [inn,comps,card_filter,sum_product] using
      Finset.sum_comm (s:=P) (t:=P) (f:=fun i j => if r j i then 1 else 0)
  have hmass : bad.card*(6*a*b*k) ≤ 2*(comps P r).card := by
    calc bad.card*(6*a*b*k) = ∑ _∈bad,6*a*b*k := by simp
         _ ≤ ∑ i∈bad,(out i+inn i) := sum_le_sum (fun i hi => (mem_filter.mp hi).2.le)
         _ ≤ ∑ i∈P,(out i+inn i) := sum_le_sum_of_subset_of_nonneg hbad (by intros;omega)
         _ = _ := by rw [sum_add_distrib,hsumout,hsuminn]; omega
  have boundbad : 3*bad.card*a ≤ n := by
    apply Nat.le_of_mul_le_mul_right (c:=2*b*k) _ (by positivity)
    calc _ = bad.card*(6*a*b*k) := by ring
         _ ≤ 2*(comps P r).card := hmass
         _ ≤ 2*(b*n*k) := Nat.mul_le_mul_left 2 hc
         _ = _ := by ring
  have hde := cut_cost P bad E x y z (a*k) hp (fun i hi => ha i (hbad hi))
  change E.card ≤ good.card + 3*bad.card*(a*k) at hde
  have hfare : 3*bad.card*(a*k) ≤ n*k := by simpa only [mul_assoc] using Nat.mul_le_mul_right k boundbad
  have hgp (e) (he : e∈good) : x e∈G ∧ y e∈G ∧ z e∈G := (mem_filter.mp he).2
  have ge : good ⊆ E := filter_subset _ _
  have gsub : G ⊆ P := sdiff_subset
  obtain ⟨T,hT,hkeep,hcenter⟩ := min_center G good y k (fun e he => (hgp e he).2.1)
  have Tsub := hT.trans ge
  have Ncost : G.card*k ≤ n*k := Nat.mul_le_mul_right k ((card_le_card gsub).trans hP)
  have cardT : n*k ≤ T.card := by rw [mul_assoc] at hE; omega
  have hne : T.Nonempty := card_pos.mp ((Nat.mul_pos hn hk).trans_le cardT)
  obtain ⟨w,hw,hlarge⟩ := dense_transitive_block G T hne r (fun ha hb => ht ha hb) x y z
    (fun e he => hgp e (hT he)) (fun e he => hchain e (Tsub he))
    (Set.InjOn.mono Tsub hxy) (Set.InjOn.mono Tsub hyz) k hcenter
  let blk := seedBlock G r w
  have hG : blk ⊆ G := filter_subset _ _
  have goodval (i) (hi : i∈G) : out i+inn i ≤ 6*a*b*k :=
    le_of_not_gt (fun ht => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨gsub hi,ht⟩))
  have hx := mem_product.mp (mem_filter.mp hw).1
  have hbsize : blk.card ≤ 12*a*b*k := by
    have h1 : (G.filter (r · w.2)).card ≤ inn w.2 := card_le_card (filter_subset_filter _ gsub)
    have h2 : (G.filter (r w.1)).card ≤ out w.1 := card_le_card (filter_subset_filter _ gsub)
    have hh := seedBlock_card_le G r w
    change blk.card ≤ _ at hh
    linarith [goodval w.1 hx.1,goodval w.2 hx.2]
  refine ⟨blk,hG.trans gsub,hbsize,?_⟩
  have comp_sub : comps G r ⊆ comps P r := filter_subset_filter _ (product_subset_product gsub gsub)
  have inside_sub : insideBlock T x y z blk ⊆ insideBlock E x y z blk := filter_subset_filter _ Tsub
  apply Nat.le_of_mul_le_mul_left (c:=n*k) _ (Nat.mul_pos hn hk)
  calc n*k*k^2 ≤ T.card*k^2 := Nat.mul_le_mul_right _ cardT
       _ ≤ (comps G r).card*(insideBlock T x y z blk).card := hlarge
       _ ≤ (b*n*k)*(insideBlock E x y z blk).card := Nat.mul_le_mul ((card_le_card comp_sub).trans hc) (card_le_card inside_sub)
       _ = _ := by ring

/-- Pack an arbitrary prescribed number of disjoint blocks if the ambient
incidence family is large enough. Deficit for each prior block is `O(k²)`. -/
theorem hot_blocks (n k a b : ℕ) (hn : 0<n) (hk : 0<k) (hb : 0<b) (x y z : η → α)
    (r : α → α → Prop) (ht : ∀ ⦃i j l⦄, r i j → r j l → r i l) :
    ∀ (q : ℕ) (P : Finset α) (E : Finset η),
    (∀ e∈E, r (x e) (y e) ∧ r (y e) (z e)) → (∀ e∈E, x e∈P ∧ y e∈P ∧ z e∈P) →
    Set.InjOn (fun e => (x e,y e)) (↑E) → Set.InjOn (fun e => (y e,z e)) (↑E) →
    P.card≤n → 3*n*k + q*(3*(12*a*b*k)*(a*k)) ≤ E.card →
    (∀ i∈P, deg E x i ≤ a*k ∧ deg E y i ≤ a*k ∧ deg E z i ≤ a*k) →
    (comps P r).card ≤ b*n*k → ∃ A : Fin q → Finset α,
      Pairwise (fun i j => Disjoint (A i) (A j)) ∧
      ∀ i, A i ⊆ P ∧ (A i).card ≤ 12*a*b*k ∧ k^2 ≤ b*(insideBlock E x y z (A i)).card := by
  classical
  intro q
  induction q with
  | zero => intro P E _ _ _ _ _ _ _ _; exact ⟨Fin.elim0,fun i => i.elim0,fun i => i.elim0⟩
  | succ q ih =>
    intro P E hchain hp hxy hyz hP hE ha hc
    obtain ⟨B,hBP,hBcard,hhot⟩ := hot_block P E x y z r @ht hchain hp hxy hyz
      n k a b hn hk hb hP ((Nat.le_add_right _ _).trans hE) ha hc
    let P' := P \ B
    let E' := insideBlock E x y z P'
    have P'sub : P' ⊆ P := sdiff_subset
    have E'sub : E' ⊆ E := filter_subset _ _
    have hrem := cut_cost P B E x y z (a*k) hp (fun i hi => ha i (hBP hi))
    change E.card ≤ E'.card + 3*B.card*(a*k) at hrem
    have huse := Nat.mul_le_mul_right (a*k) (Nat.mul_le_mul_left 3 hBcard)
    rw [Nat.succ_mul q] at hE
    have hl : 3*n*k + q*(3*(12*a*b*k)*(a*k)) ≤ E'.card := by omega
    obtain ⟨A,hdis,hAA⟩ := ih P' E' (fun e he => hchain e (E'sub he)) (fun e he => (mem_filter.mp he).2)
      (Set.InjOn.mono E'sub hxy) (Set.InjOn.mono E'sub hyz) ((card_le_card P'sub).trans hP) hl
      (fun i hi => let hi' := ha i (P'sub hi); ⟨(deg_mono _ E'sub _).trans hi'.1,
        (deg_mono _ E'sub _).trans hi'.2.1,(deg_mono _ E'sub _).trans hi'.2.2⟩)
      ((card_le_card (filter_subset_filter _ (product_subset_product P'sub P'sub))).trans hc)
    have hAB (j) : Disjoint (A j) B := disjoint_left.mpr (fun {_} h₁ h₂ => (mem_sdiff.mp ((hAA j).1 h₁)).2 h₂)
    use Fin.cases B A
    constructor
    · intro i j hij
      refine Fin.cases ?_ (fun i' => ?_) i j hij <;> clear hij j
      · exact fun j => Fin.cases (fun h => (h rfl).elim) (fun j' _ => (hAB j').symm) j
      · exact fun j => Fin.cases (fun _ => hAB i') (fun j' h => hdis (fun he => h (congrArg Fin.succ he))) j
    · refine Fin.cases ⟨hBP,hBcard,hhot⟩ (fun i => ?_)
      obtain ⟨hs,hsize,hm⟩ := hAA i
      have hsub : insideBlock E' x y z (A i) ⊆ insideBlock E x y z (A i) := filter_subset_filter _ E'sub
      exact ⟨hs.trans P'sub,hsize,hm.trans (Nat.mul_le_mul_left _ (card_le_card hsub))⟩

/-- Position labels actually used; padding labels need not be represented. -/
def Used {θ : Type*} {c : ℕ} (T : Finset (θ × (Fin 3 → Fin c))) (a : Fin c) : Prop :=
  ∃ w ∈ T, ∃ j, w.2 j=a

def feature {θ : Type*} {c : ℕ} (T : Finset (θ × (Fin 3 → Fin c))) {w} (hw : w∈T) (j : Fin 3) :
    {a : Fin c // Used T a} := ⟨w.2 j,w,hw,j,rfl⟩

/-- An actual template shared by `s` disjoint copies. Injectivity is joint on
copy index and USED position label, so no padding collisions or unfolded hull
points enter any of its assertions. -/
structure Copies {θ α η : Type*} {c : ℕ} (s : ℕ) (T : Finset (θ × (Fin 3 → Fin c)))
    (E : Finset η) (t : η → θ) (f : η → Fin 3 → α) where
  label : Fin s × {a : Fin c // Used T a} ↪ α
  realizes : ∀ (i : Fin s) (w) (hw : w∈T), ∃ e∈E, t e=w.1 ∧ ∀ j, f e j=label (i,feature T hw j)

/-- Each complete template is injected into the original MARK INDICES, not just
its site coordinates. In particular any given pair-injectivity property pulls
back to the corresponding slot projections in the template. -/
theorem Copies.lift_edges {θ α η : Type*} {s c : ℕ} {T : Finset (θ × (Fin 3 → Fin c))}
    {E : Finset η} {t : η → θ} {f : η → Fin 3 → α} (C : Copies s T E t f) (i : Fin s) :
    ∃ φ : T ↪ E, ∀ w : T, t (φ w).val=w.val.1 ∧ ∀ j, f (φ w).val j=C.label (i,feature T w.prop j) := by
  classical
  have hv (w : T) : ∃ e : E, t e.val=w.val.1 ∧ ∀ j, f e.val j=C.label (i,feature T w.prop j) := by
    obtain ⟨e,he,ht,hf⟩ := C.realizes i w.val w.prop
    exact ⟨⟨e,he⟩,ht,hf⟩
  choose φ hφ using hv
  have inj : Function.Injective φ := by
    intro u v hh
    obtain ⟨hu,fu⟩ := hφ u
    obtain ⟨hv,fv⟩ := hφ v
    rw [hh] at hu fu
    apply Subtype.ext (Prod.ext (hu.symm.trans hv) (funext ?_))
    intro j
    have he := C.label.injective ((fu j).symm.trans (fv j))
    exact congrArg (fun z => z.2.val) he
  exact ⟨⟨φ,inj⟩,hφ⟩

/-- Finite-pattern synchronization: exactly the same abstract coloured incidences
on the same static sites occur in each disjoint block chosen for the output. -/
theorem synchronize {θ : Type*} (Z : Finset θ) (E : Finset η) (t : η → θ) (f : η → Fin 3 → α)
    {q s c b H : ℕ} (B : Fin q → Finset α) (S : Fin q → Finset η)
    (hdis : Pairwise fun i j => Disjoint (B i) (B j)) (hcap : ∀i, (B i).card≤c)
    (hhot : ∀ i, H ≤ b*(S i).card) (hS : ∀ i, S i ⊆ E)
    (ht : ∀ i e, e∈S i → t e ∈ Z) (hB : ∀ i e, e∈S i → ∀ l,f e l ∈ B i)
    (hinj : Set.InjOn (fun e => (t e,f e 0)) (↑E)) (hs : 0 < s) (hq : 2^(Z.card*c^3)*s ≤ q) :
    ∃ T : Finset (θ × (Fin 3 → Fin c)), H ≤ b*T.card ∧ (∀w∈T,w.1∈Z) ∧ Nonempty (Copies s T E t f) := by
  classical
  let code (i : Fin q) : B i ↪ Fin c := Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa using hcap i))
  let loc (i : Fin q) (e : ↑(S i)) (j : Fin 3) : ↑(B i) := ⟨f e.val j,hB i e.val e.prop j⟩
  let pack (i : Fin q) (e : ↑(S i)) : θ × (Fin 3 → Fin c) := (t e, fun j => code i (loc i e j))
  let pat (i : Fin q) := Finset.univ.image (pack i)
  have cardPat (i) : (pat i).card=(S i).card := by
    have hin : Function.Injective (pack i) := by
      intro v w hvw
      apply Subtype.ext
      apply hinj (hS i v.prop) (hS i w.prop)
      refine Prod.ext ?_ ?_
      · change t v.val=t w.val
        exact congrArg (fun p : θ × (Fin 3 → Fin c) => p.1) hvw
      have hx := congrFun (congrArg Prod.snd hvw) (0 : Fin 3)
      exact congrArg Subtype.val ((code i).injective hx)
    simp [pat,Finset.card_image_of_injective _ hin]
  let colors := (Z ×ˢ (Finset.univ : Finset (Fin 3 → Fin c))).powerset
  have hb (i : Fin q) : pat i ∈ colors := by
    apply Finset.mem_powerset.mpr
    intro w hw
    obtain ⟨v,_,rfl⟩ := mem_image.mp hw
    exact mem_product.mpr ⟨ht i v.val v.prop,mem_univ _⟩
  have hnon : colors.Nonempty := ⟨∅,mem_powerset.mpr (Finset.empty_subset _)⟩
  obtain ⟨T,hT,hncopy⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
    (s:=Finset.univ) (t:=colors) (n:=s) (f:=pat) (fun x _ => hb x) hnon (by simpa [colors,Fintype.card_pi] using hq)
  let I := Finset.univ.filter fun i => pat i=T
  have hI : s≤I.card := hncopy
  let take : Fin s ↪ I := Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa using hI))
  let atI (i : Fin s) := (take i).val
  have at_eq (i : Fin s) : pat (atI i)=T := (mem_filter.mp (take i).prop).2
  have at_inj : Function.Injective atI := fun _ _ hh => take.injective (Subtype.ext hh)
  have avail (i : Fin s) (u : {x : Fin c // Used T x}) : ∃ v : B (atI i), code (atI i) v=u.val := by
    obtain ⟨w,hw,l,he⟩ := u.prop
    rw [←at_eq i] at hw
    obtain ⟨e,_,hwe⟩ := mem_image.mp hw
    exact ⟨loc (atI i) e l,(congrFun (congrArg Prod.snd hwe) l).trans he⟩
  choose get hg using avail
  let lbl (p : Fin s × {x : Fin c // Used T x}) := (get p.1 p.2).val
  have lInj : Function.Injective lbl := by
    intro ⟨i,u⟩ ⟨j,v⟩ h
    change (get i u).val=(get j v).val at h
    have heij : i=j := by
      by_contra hh
      have hh' := hdis (fun he => hh (at_inj he))
      exact disjoint_left.mp hh' (get i u).prop (h ▸ (get j v).prop)
    subst j
    have hue : get i u=get i v := Subtype.ext h
    have hh := (hg i u).symm.trans ((congrArg (code (atI i)) hue).trans (hg i v))
    exact Prod.ext rfl (Subtype.ext hh)
  have hcard : T.card=(S (atI ⟨0,hs⟩)).card := by rw [←at_eq ⟨0,hs⟩,cardPat]
  refine ⟨T,hcard ▸ hhot (atI ⟨0,hs⟩),fun w hw => (mem_product.mp ((mem_powerset.mp hT) hw)).1,⟨⟨⟨lbl,lInj⟩,?_⟩⟩⟩
  intro i w hw
  have hmem : w ∈ pat (atI i) := (at_eq i).symm ▸ hw
  obtain ⟨e,_,hwe⟩ := mem_image.mp hmem
  refine ⟨e,hS (atI i) e.prop,congrArg Prod.fst hwe,?_⟩
  intro j
  have h1 : code (atI i) (loc (atI i) e j) = w.2 j := congrFun (congrArg Prod.snd hwe) j
  exact congrArg Subtype.val ((code (atI i)).injective (h1.trans (hg i (feature T hw j)).symm))

open ComplexOrder25

private theorem perm_inj {u v w : Fin 3} (h1 : u≠v) (h2 : u≠w) (h3 : v≠w) :
    Function.Injective ![u,v,w] := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [Ne.symm h1,Ne.symm h2,Ne.symm h3]

/-- Complete multi-copy reduction for the complex parallel-class model. For every
fixed reciprocal density `d`, the constants controlling the number of static
labels, number of red positions and edge density are independent of both `k` and
copies `s`. Ambient size is allowed to grow with `k,s`, as needed for a repeated
bounded template. Every edge of every copy is one of the specified original marks.
The global injective label map permits a faithful NO-FIVE real primary model to
be retained jointly (it need not be the complex affine drawing). -/
theorem complex_bundle {d : ℕ} (hd : 0<d) : ∃ a l b : ℕ, ∀ k s : ℕ, 0<k → 0<s →
    ∃ N : ℕ, ∀ {η : Type*} (P : Finset ℂ) (V : Finset Line) (E : Finset η)
      (t : η → ℂ) (f : η → Fin 3 → Line) {n m : ℕ}, N ≤ n →
      V.card ≤ n → n ≤ d*P.card → n ≤ d*m →
      (∀ p∈P, m ≤ (E.filter fun e => t e=p).card) →
      (∀ e∈E, Function.Injective (f e)) → (∀ e∈E, ∀ i, f e i∈V) →
      (∀ e∈E, ∀ i j, (f e i).eval (t e)=(f e j).eval (t e)) →
      (∀ i, Set.InjOn (fun e => (t e, f e i)) (↑E)) →
      (∀ i j : Fin 3,i≠j → Set.InjOn (fun e => (f e i,f e j)) (↑E)) →
      ∃ (Z : Finset ℂ) (σ : Equiv.Perm (Fin 3)) (T : Finset (ℂ × (Fin 3 → Fin (l*k)))),
        Z ⊆ P ∧ Z.card=a*k ∧ (∀w∈T,w.1∈Z) ∧ k^2 ≤ b*T.card ∧ Nonempty (Copies s T E t (fun e i => f e (σ i))) := by
  classical
  obtain ⟨C,D,hCD⟩ := complex_window
  let a := 4*(C+1)*d
  let b := d*D*a+1
  let l := 12*a*b
  refine ⟨a,l,b,?_⟩
  intro k s hk hs
  let q := 2^(a*k*((l*k)^3))*s
  let loss := 3*(l*k)*(a*k)
  use 1+2*d*(a*k)+q*loss
  intro η P V E t f n m hN hV hP hm hdeg hinj hline hev ht0 hpairs
  have hn : 0<n := by omega
  have hmpos : 1 ≤ m := by
    by_contra! he
    have hh : m=0 := by omega
    simp [hh] at hm
    omega
  have hal : 4 ≤ a := by
    dsimp [a]
    have he := Nat.mul_le_mul (show 1≤C+1 by omega) (show 1≤d from hd)
    nlinarith
  have hK : 2 ≤ a*k := by nlinarith
  have hK' : 2*(a*k) ≤ P.card := by
    apply Nat.le_of_mul_le_mul_left _ hd
    calc d*(2*(a*k)) = 2*d*(a*k) := by ring
         _ ≤ n := by omega
         _ ≤ d*P.card := hP
  obtain ⟨Z,S,r,u,v,w,hZ,hZc,hSE,hS,hcr,huv,hvw,huw,hact,htrans,_⟩ := hCD P V E t f hK hK' hmpos hdeg hinj hev
  have hb : 0<b := by dsimp only [b];omega
  have hmass : 4*n*k ≤ S.card := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<C+1 by omega)
    calc (C+1)*(4*n*k) ≤ (C+1)*(4*(d*m)*k) := by gcongr
         _ = a*k*m := by dsimp [a]; ring
         _ ≤ C*S.card := hS
         _ ≤ (C+1)*S.card := Nat.mul_le_mul_right _ (by omega)
  have compcap : (comps V r).card ≤ b*n*k := by
    change P.card*(comps V r).card ≤ D*(a*k)*V.card^2 at hcr
    apply Nat.le_of_mul_le_mul_left _ hn
    calc n*(comps V r).card ≤ (d*P.card)*(comps V r).card := by gcongr
         _ ≤ d*(D*(a*k)*V.card^2) := by rw [mul_assoc]; gcongr
         _ ≤ d*(D*(a*k)*n^2) := by gcongr
         _ ≤ n*(b*n*k) := by dsimp [b]; nlinarith
  have hN' : q*loss ≤ n*k := by nlinarith
  have degree (i : Fin 3) (p : Line) : deg S (fun e => f e i) p ≤ a*k := by
    rw [← hZc]
    apply card_le_card_of_injOn t
    · intro e he
      exact (hact e (mem_filter.mp he).1).1
    · intro e he e' he' hh
      obtain ⟨heS,heP⟩ := mem_filter.mp he
      obtain ⟨heS',heP'⟩ := mem_filter.mp he'
      exact ht0 i (hSE heS) (hSE heS') (Prod.ext hh (heP.trans heP'.symm))
  let x (e) := f e u
  let y (e) := f e v
  let z (e) := f e w
  have hneed : 3*n*k + q*(3*(12*a*b*k)*(a*k)) ≤ S.card := by
    change q*(3*(12*a*b*k)*(a*k)) ≤ n*k at hN'
    linarith
  obtain ⟨B,hdis,hB⟩ := hot_blocks n k a b hn hk hb x y z r (fun {_ _ _} => htrans _ _ _) q V S
    (fun e he => (hact e he).2) (fun e he => ⟨hline e (hSE he) u,hline e (hSE he) v,hline e (hSE he) w⟩)
    (Set.InjOn.mono hSE (hpairs u v huv)) (Set.InjOn.mono hSE (hpairs v w hvw))
    hV hneed (fun i _ => ⟨degree u i,degree v i,degree w i⟩) compcap
  let perm : Fin 3 → Fin 3 := ![u,v,w]
  have permInj : Function.Injective perm := perm_inj huv huw hvw
  let σ := Equiv.ofBijective perm ((Finite.injective_iff_bijective).mp permInj)
  let Si (i) := insideBlock S x y z (B i)
  have ssub (i) : Si i ⊆ S := filter_subset _ _
  obtain ⟨T,hTc,hTZ,hcop⟩ := synchronize Z E t (fun e i => f e (σ i)) B Si hdis
    (fun i => show (B i).card ≤ l*k from (hB i).2.1) (fun i => (hB i).2.2)
    (fun i => (ssub i).trans hSE) (fun i e he => (hact e (ssub i he)).1) (by
      intro i e he j
      obtain ⟨hx,hy,hz⟩ := (mem_filter.mp he).2
      fin_cases j
      · exact hx
      · exact hy
      · exact hz) (ht0 (σ 0)) hs (by simpa only [hZc] using le_rfl (a:=q))
  exact ⟨Z,σ,T,hZ,hZc,hTZ,hTc,hcop⟩

end Erdos101.Blocks25

#print axioms Erdos101.Blocks25.hot_blocks
#print axioms Erdos101.Blocks25.synchronize
#print axioms Erdos101.Blocks25.complex_bundle
