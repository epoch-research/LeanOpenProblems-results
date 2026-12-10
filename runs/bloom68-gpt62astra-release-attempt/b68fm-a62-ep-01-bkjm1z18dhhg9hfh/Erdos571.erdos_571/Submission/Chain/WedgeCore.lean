import Submission.Chain.TreeCountExplore
import Submission.Chain.GeometryEdges

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Pinning a heavy middle and peeling the finite rich-pair graph inside its
neighborhood. Neither the size of the core nor its minimum-degree coefficient
deteriorates with the amplitude threshold. -/
namespace SC.Wedge
open Finset
open scoped Classical
noncomputable section

def Rich (H : Host) (M x y : ℕ) : Prop := x ≠ y ∧ M ≤ (H.nb x ∩ H.nb y).card

theorem rich_symm {H M x y} (h : Rich H M x y) : Rich H M y x :=
  ⟨h.1.symm,by simpa only [inter_comm] using h.2⟩

def friends (H : Host) (M : ℕ) (X : Finset ℕ) (x : ℕ) := X.filter (Rich H M x)

structure Core (H : Host) (o : Bool) (K L d M : ℕ) where
  X : Finset ℕ
  nonempty : X.Nonempty
  small : X.card ≤ K*d
  typed : ∀ x ∈ X, x ∈ H.verts ∧ H.side x = o
  degree : ∀ x ∈ X, d ≤ L*(friends H M X x).card
  bounded : ∀ z, (H.nb z).card ≤ K*d

lemma side_adj {H : Host} {a b : ℕ} (h : H.Adj a b) : H.side b = ! H.side a := by
  rcases h with h|h <;> obtain ⟨_,_,hf,ht⟩ := H.valid _ h <;> simp_all

private lemma ample_rich {H o M f} (hf : f ∈ amps (pathForm 2) H o M) : Rich H M (f 0) (f 2) := by
  obtain ⟨hr,F,hF,hroots⟩ := mem_filter.mp hf
  have hf' := TreeCount.row_fits hr
  refine ⟨fun e ↦ (by decide : (0:ℕ)≠2) (hf'.1 (by simp) (by simp) e),?_⟩
  let mid (i : Fin M) := F i 1
  have hinj : Function.Injective mid := by
    intro i j e; by_contra hn; exact (hF.2 i j hn).2 1 (by simp) 1 (by simp) e
  have h (i : Fin M) : mid i ∈ H.nb (f 0) ∩ H.nb (f 2) := by
    have fit := hF.1 i
    have hm := (fit.2.1 1 (by simp)).1
    rw [hroots i 0 (by simp),hroots i 2 (by simp)]
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨hm,fit.2.2 (0,1) (by simp)⟩,
      mem_filter.mpr ⟨hm,Or.symm (fit.2.2 (1,2) (by simp))⟩⟩
  simpa using card_le_card_of_injOn (s := univ) mid (fun i _ ↦ h i) hinj.injOn

private def pairs (H : Host) (M : ℕ) (X : Finset ℕ) :=
  (X ×ˢ X).filter fun e ↦ Rich H M e.1 e.2

private lemma pin_middle {H : Host} {n d M C : ℕ} {o : Bool} (hn : 0<n) (hd : 0<d)
    (hv : H.verts.card ≤ n) (hm : n*d^2 ≤ C*(amps (pathForm 2) H o M).card) :
    ∃ w ∈ H.verts, ∃ X ⊆ H.nb w, (∀ x ∈ X, x ∈ H.verts ∧ H.side x = o) ∧
      d^2 ≤ C*(pairs H M X).card := by
  let A := amps (pathForm 2) H o M
  let fiber (w : ℕ) := A.filter (fun f ↦ f 1 = w)
  have hne : A.Nonempty := card_pos.mp (by
    by_contra! hz; change n*d^2 ≤ C*A.card at hm; rw [Nat.le_zero.mp hz,mul_zero] at hm; exact (Nat.not_le_of_lt (Nat.mul_pos hn (pow_pos hd 2))) hm)
  obtain ⟨f,hf⟩ := hne
  have loc {g} (hg : g∈A) := (TreeCount.row_fits (mem_filter.mp hg).1).2.1 1 (by simp)
  obtain ⟨w,hw,hmax⟩ := exists_max_image H.verts (fun w ↦ (fiber w).card) ⟨_,(loc hf).1⟩
  have hfib := TreeCount.fiber_upper A (fun f ↦ f 1) H.verts (fun _ h ↦ (loc h).1) hmax
  let X := (H.nb w).filter fun x ↦ H.side x = o
  have hs {g} (h : g ∈ fiber w) : (g 0,g 2) ∈ pairs H M X := by
    obtain ⟨hg,hw'⟩ := mem_filter.mp h
    have fit := TreeCount.row_fits (mem_filter.mp hg).1
    have h0 := fit.2.1 0 (by simp); have h2 := fit.2.1 2 (by simp)
    have e0 := Or.symm (fit.2.2 (0,1) (by simp)); have e2 := fit.2.2 (1,2) (by simp)
    dsimp only [Prod.fst,Prod.snd] at e0 e2; rw [hw'] at e0 e2
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨h0.1,e0⟩,by simpa using h0.2⟩,
      mem_filter.mpr ⟨mem_filter.mpr ⟨h2.1,e2⟩,by simpa using h2.2⟩⟩,ample_rich hg⟩
  have hb : (fiber w).card ≤ (pairs H M X).card := by
    apply card_le_card_of_injOn (fun g : Lab ↦ (g 0,g 2)) (fun _ hg ↦ hs hg)
    intro a ha b hb e
    obtain ⟨ha,ea⟩ := mem_filter.mp ha; obtain ⟨hb,eb⟩ := mem_filter.mp hb
    funext x
    rcases (show x=0 ∨ x=1 ∨ x=2 ∨ 2<x by omega) with rfl|rfl|rfl|hx
    · exact congrArg Prod.fst e
    · exact ea.trans eb.symm
    · exact congrArg Prod.snd e
    · rw [TreeCount.row_off (mem_filter.mp ha).1 (by simpa using hx), TreeCount.row_off (mem_filter.mp hb).1 (by simpa using hx)]
  refine ⟨w,hw,X,filter_subset .., fun x hx ↦ ⟨(mem_filter.mp (mem_filter.mp hx).1).1,(mem_filter.mp hx).2⟩,?_⟩
  apply Nat.le_of_mul_le_mul_left (c:=n) _ hn
  calc n*d^2 ≤ C*A.card := hm
    _ ≤ C*(n*(pairs H M X).card) := Nat.mul_le_mul_left C (hfib.trans (Nat.mul_le_mul hv hb))
    _ = _ := by ring

private lemma erase_bound (H : Host) (M : ℕ) (U : Finset ℕ) (x : ℕ) :
    (pairs H M U).card ≤ (pairs H M (U.erase x)).card + 2*(friends H M U x).card := by
  let N := friends H M U x
  have hs : pairs H M U ⊆ (pairs H M (U.erase x) ∪ N.image (fun y ↦ (x,y))) ∪ N.image (fun y ↦ (y,x)) := by
    rintro ⟨a,b⟩ he
    obtain ⟨hab,hr⟩ := mem_filter.mp he
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    by_cases e : a = x
    · subst a; exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨_,mem_filter.mpr ⟨hb,hr⟩,rfl⟩))
    by_cases e' : b = x
    · subst b; exact mem_union_right _ (mem_image.mpr ⟨_,mem_filter.mpr ⟨ha,rich_symm hr⟩,rfl⟩)
    exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_product.mpr ⟨mem_erase.mpr ⟨e,ha⟩,mem_erase.mpr ⟨e',hb⟩⟩,hr⟩))
  have h1 := card_union_le (pairs H M (U.erase x)) (N.image (fun y ↦ (x,y)))
  have h2 := (card_le_card hs).trans (card_union_le ..)
  have h3 := card_image_le (f := (fun y ↦ (x,y))) (s:=N)
  have h4 := card_image_le (f := (fun y ↦ (y,x))) (s:=N)
  change _ ≤ _ + 2*N.card; omega

/-- Explicit coefficient of minimum rich degree in the pinned core. -/
def coeff (C K : ℕ) := 2*((K+1)*C+1)

theorem core_of_amps {H : Host} {n d M K C : ℕ} {o : Bool} (hn : 0<n) (hd : 0<d)
    (hv : H.verts.card ≤ n) (hD : ∀ z, (H.nb z).card ≤ K*d)
    (hm : n*d^2 ≤ C*(amps (pathForm 2) H o M).card) : Nonempty (Core H o K (coeff C K) d M) := by
  obtain ⟨w,_,V,hV,ht,hp⟩ := pin_middle hn hd hv hm
  let Z := (K+1)*C+1
  have hsize := (card_le_card hV).trans (hD w)
  let score (U : Finset ℕ) := Z*(pairs H M U).card + d*(V.card-U.card)
  obtain ⟨U,hU,hmx⟩ := exists_max_image V.powerset score ⟨V,mem_powerset_self _⟩
  have hsub := mem_powerset.mp hU
  have hne : U.Nonempty := by
    by_contra! h; have e : U = ∅ := by simpa using h
    have hs := hmx V (mem_powerset_self _)
    simp [score,e,pairs] at hs
    change Z*(pairs H M V).card ≤ d*V.card at hs
    have h₁ := Nat.mul_le_mul_left (K+1) hp
    have h₂ := hs.trans (Nat.mul_le_mul_left d hsize)
    dsimp [Z] at h₂; nlinarith [Nat.zero_lt_succ 0]
  refine ⟨⟨U,hne,(card_le_card hsub).trans hsize,fun x hx ↦ ht x (hsub hx),?_,hD⟩⟩
  intro x hx
  have he := hmx (U.erase x) (mem_powerset.mpr ((erase_subset ..).trans hsub))
  have hr : V.card - (U.erase x).card = (V.card-U.card)+1 := by
    rw [card_erase_of_mem hx]; have := card_le_card hsub; have := card_pos.mpr (show U.Nonempty from ⟨x,hx⟩); omega
  simp only [score,hr,Nat.mul_succ] at he
  have hl := Nat.mul_le_mul_left Z (erase_bound H M U x)
  change d ≤ (2*Z)*_; nlinarith only [hl,he]

end
end SC.Wedge
