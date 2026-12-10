import Submission.Light.PLMovable
import Submission.Light.PLGeometry

/-! # Simultaneous restoration at one-edge-short leaves -/
namespace PP.PL
open Finset
noncomputable section
open Classical
variable {T : Page} {P : Pin T} {W : Foot T P} {D : Middle T} {V : Type}

/-- Change every selected leaf once, preserving all other coordinates of the
original reference. Each individual change is witnessed in the same core. -/
theorem adjust {L : Finset W.dom} {C : Finset (W.dom→V)} {J : ℕ} (mob : Mobile W L C J)
    (r : W.dom→V) (hr : r∈C) (F : Finset V) (hF : F.card≤J) : ∃ q∈C, (∀ x∈L, q x∉F) ∧ ∀ x∉L, q x=r x := by
  have H (A : Finset W.dom) (sub : A⊆L) : ∃ q∈C, (∀ x∈A, q x∉F) ∧ ∀ x∉A, q x=r x := by
    induction A using Finset.induction_on with
    | empty => exact ⟨r,hr,by simp,by simp⟩
    | @insert x A hx ih =>
      obtain ⟨q,hq,fresh,old⟩ := ih (fun _ h => sub (mem_insert_of_mem h))
      obtain ⟨s,hs,eq,fr⟩ := mob x (sub (mem_insert_self ..)) q hq F hF
      have same y (hy : y≠x) : s y=q y := congrFun eq ⟨y,hy⟩
      refine ⟨s,hs,?_,?_⟩
      · intro y hy; rcases mem_insert.mp hy with rfl|h; exact fr; rw [same y (fun e => hx (e ▸ h))]; exact fresh y h
      · intro y hy; rw [same y (fun e => hy (mem_insert.mpr (Or.inl e)))]; exact old y (fun h => hy (mem_insert_of_mem h))
  exact H L Subset.rfl

/-- Missing positions are true tip/cut ends, never deleted engine positions.
Their surrogate leaves remain in the reference, and their inward neighbours
represent the prescribed true endpoint values. -/
structure Odd (W : Foot T P) (D : Middle T) where
  sub : W.dom⊆D.M
  sur : ↥(D.M\W.dom)→W.dom
  inn : ↥(D.M\W.dom)→W.dom
  inj : Function.Injective inn
  leaf : ∀ a, (sur a).val∈W.leaves
  inter : ∀ a, (inn a).val∉W.leaves
  near : ∀ a, Touch T (inn a) (sur a)
  missing : ∀ a : ↥(D.M\W.dom), a.val∈D.O ∨ a.val∈D.X
  actual : ∀ x : W.dom, (x.val∈D.O ∨ x.val∈D.X) ↔ x.val∈W.leaves ∧ ∀ a, sur a≠x
  edges : ∀ e∈D.inside, (e.1∈W.dom ∧ e.2∈W.dom ∧ Touch T e.1 e.2) ∨ ∃ a : ↥(D.M\W.dom),
    (e=(a.val,(sur a).val) ∨ e=((sur a).val,a.val))

variable (A : Odd W D)
def Odd.movable := univ.image A.sur
def Odd.ref (r : W.dom→V) (x : Pos) (hx : x∈D.M) := if h : x∈W.dom then r ⟨x,h⟩ else r (A.inn ⟨x,mem_sdiff.mpr ⟨hx,h⟩⟩)

lemma Odd.lift {K t : ℕ} {w : Host K} {C : Finset (Restr W w)} (B : Backed W w C)
    {J : ℕ} (enough : D.budget t+W.dom.card≤J) (fl : Flex W C J) (mob : Mobile W A.movable C J) {r} (hr : r∈C)
    (bd xs : Pos→Fin w.n) (cut : ∀ x (hx : x∈D.M), x∈D.O → A.ref r x hx=bd x)
    (fixed : ∀ x (hx : x∈D.M), x∈D.X → A.ref r x hx=xs x) : D.Restores w.G t bd xs := by
  intro F hF; let list := F∪univ.image r
  have hcard : list.card≤J := (card_union_le ..).trans ((Nat.add_le_add hF (by simpa using (card_image_le (s := univ) (f := r)))).trans enough)
  obtain ⟨q,hq,fresh,old⟩ := adjust mob r hr list hcard
  obtain ⟨s,hs,agree,avoid⟩ := fl q hq list hcard
  have mem (x : W.dom) : x∈A.movable ↔ ∃ a, A.sur a=x := by simp [Odd.movable]
  have retained (x : W.dom) (ha : x.val∈D.O ∨ x.val∈D.X) : s x=r x := by
    obtain ⟨hl,hn⟩ := (A.actual x).mp ha; exact (agree x hl).trans (old _ (fun h => by obtain ⟨a,e⟩ := (mem x).mp h; exact hn a e))
  have away (x : W.dom) (hn : ¬(x.val∈D.O ∨ x.val∈D.X)) : s x∉list := by
    by_cases hl : x.val∈W.leaves
    · rw [agree x hl]; apply fresh; rw [mem]; by_contra! h; exact hn ((A.actual x).mpr ⟨hl,h⟩)
    · exact avoid x hl
  let g x := if xh : x∈W.dom then s ⟨x,xh⟩ else if xh' : x∈D.M then r (A.inn ⟨x,mem_sdiff.mpr ⟨xh',xh⟩⟩) else r (⟨W.nonempty.choose,(mem_sdiff.mp W.nonempty.choose_spec).1⟩)
  have ins x (hx : x∈W.dom) : g x=s ⟨x,hx⟩ := dif_pos hx
  have del (a : ↥(D.M\W.dom)) : g a.val=r (A.inn a) := by simp only [g,dif_neg (mem_sdiff.mp a.prop).2,dif_pos (mem_sdiff.mp a.prop).1]
  have cross (a : ↥(D.M\W.dom)) (x : W.dom) : s x≠r (A.inn a) := by
    by_cases h : x.val∈D.O ∨ x.val∈D.X
    · rw [retained x h]; intro e; exact A.inter a (B.inj r hr e ▸ ((A.actual x).mp h).1)
    · intro e; exact away x h (mem_union_right _ (e ▸ mem_image_of_mem r (mem_univ (A.inn a))))
  have same x (hx : x∈D.M) (ha : x∈D.O ∨ x∈D.X) : g x=A.ref r x hx := by
    by_cases hh : x∈W.dom
    · simpa [Odd.ref,hh,ins x hh] using retained ⟨x,hh⟩ ha
    · simpa only [Odd.ref,dif_neg hh] using del ⟨x,mem_sdiff.mpr ⟨hx,hh⟩⟩
  refine ⟨g,?_,fun x hx ho => (same x hx (Or.inl ho)).trans (cut x hx ho),fun x hx hX => (same x hx (Or.inr hX)).trans (fixed x hx hX),?_,?_⟩
  · intro x hx y hy eq; by_cases p : x∈W.dom <;> by_cases q' : y∈W.dom
    · rw [ins _ p,ins _ q'] at eq; exact congrArg Subtype.val (B.inj s hs eq)
    · exact (cross ⟨y,mem_sdiff.mpr ⟨hy,q'⟩⟩ ⟨x,p⟩ ((ins _ p).symm.trans (eq.trans (del ⟨y,mem_sdiff.mpr ⟨hy,q'⟩⟩)))).elim
    · exact (cross ⟨x,mem_sdiff.mpr ⟨hx,p⟩⟩ ⟨y,q'⟩ ((ins _ q').symm.trans (eq.symm.trans (del ⟨x,mem_sdiff.mpr ⟨hx,p⟩⟩)))).elim
    · let a : ↥(D.M\W.dom) := ⟨x,mem_sdiff.mpr ⟨hx,p⟩⟩; let b : ↥(D.M\W.dom) := ⟨y,mem_sdiff.mpr ⟨hy,q'⟩⟩
      exact congrArg Subtype.val (A.inj (B.inj r hr ((del a).symm.trans (eq.trans (del b)))))
  · intro x hx ho hX hbad; by_cases h : x∈W.dom
    · rw [ins _ h] at hbad; exact away ⟨x,h⟩ (not_or.mpr ⟨ho,hX⟩) (mem_union_left _ hbad)
    · exact (A.missing ⟨x,mem_sdiff.mpr ⟨hx,h⟩⟩).elim ho hX
  · intro e he; rcases A.edges e he with ⟨hx,hy,ht⟩|⟨a,h⟩
    · rw [ins _ hx,ins _ hy]; exact B.edge s hs _ _ ht
    have h₁ : A.inn a∉A.movable := by intro hm; obtain ⟨b,eq⟩ := (mem _).mp hm; exact A.inter a (eq ▸ A.leaf b)
    have adj : w.G.Adj (g a) (g (A.sur a)) := by rw [del,ins _ (A.sur a).prop,agree _ (A.leaf a),← old _ h₁]; exact B.edge q hq _ _ (A.near a)
    rcases h with rfl|rfl; exacts [adj,adj.symm]

end
end PP.PL
