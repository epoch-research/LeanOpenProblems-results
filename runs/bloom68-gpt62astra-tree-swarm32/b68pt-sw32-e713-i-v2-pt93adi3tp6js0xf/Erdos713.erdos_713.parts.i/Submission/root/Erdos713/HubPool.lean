import Submission.Erdos713.EarPool
import Submission.Erdos713.HubCompiler

/-! # Routing private ear pools into the hub template -/

namespace E713.Pattern
open EarPool
variable {F : Pattern} {k t : ℕ} {V : Type*} {G : SimpleGraph V}

/-- The two testers at one site share a record, while each role has its own. -/
def Book.poolGroup : Book F k → F.Role ⊕ (F.IEdge × Fin k)
  | .role r => .inl r
  | .tester e j _ => .inr (e,j)

def Book.poolWidth (b : Book F k) (qr qt : ℕ) : ℕ := match b with
  | .role _ => qr
  | .tester .. => qt

/-- The role paths can already be shortened or rerouted. Their chosen
indices are taken as given, and only the paired tester paths need packing. -/
theorem fullCopy_of_role_picks (g : SimpleGraph.Copy (F.bareGraph k) G) (C : Finset V)
    (hC : ∀ c, g c ∈ C) {qr qt : ℕ} (raw : (b : Book F k) → Pool V (b.poolWidth qr qt))
    (hgroup : ∀ b c x y, raw b x = raw c y → b.poolGroup = c.poolGroup)
    (hrole : ∀ r, ∃ pick : Fin ((Book.role r : Book F k).length t) ↪ Fin qr,
      ∀ i a, raw (.role r) (pick i,a) ∉ C)
    (ht : 2*(t+1)+1 + C.card ≤ qt)
    (hL : ∀ b i, G.Adj (g b.left) (raw b (i,false)))
    (hM : ∀ b i, G.Adj (raw b (i,false)) (raw b (i,true)))
    (hR : ∀ b i, G.Adj (raw b (i,true)) (g b.right)) :
    Nonempty (SimpleGraph.Copy (F.graph k t) G) := by
  classical
  choose pr hpr using hrole
  have htst (e : F.IEdge) (j : Fin k) :=
    select_pair (raw (.tester e j false)) (raw (.tester e j true)) C (t+1) ht
  choose p0 p1 hp0 hp1 hp01 using htst
  let pick : (b : Book F k) → Fin (b.length t) ↪ Fin (b.poolWidth qr qt)
    | .role r => pr r
    | .tester e j false => p0 e j
    | .tester e j true => p1 e j
  let w : EarLabel F k t → V := fun p ↦ raw p.1 (pick p.1 p.2.1,p.2.2)
  have hfresh (b : Book F k) (i a) : raw b (pick b i,a) ∉ C := by
    cases b with
    | role r => exact hpr r i a
    | tester e j s => cases s with
      | false => exact hp0 e j i a
      | true => exact hp1 e j i a
  have hw : Function.Injective w := by
    apply injective_grouped raw pick Book.poolGroup hgroup
    intro b c hg hne
    cases b with
    | role r =>
      cases c with
      | role r' => obtain rfl := Sum.inl.inj hg; exact (hne rfl).elim
      | tester _ _ _ => simp [Book.poolGroup] at hg
    | tester e j s =>
      cases c with
      | role _ => simp [Book.poolGroup] at hg
      | tester f l d =>
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Sum.inr.inj hg)
        cases s <;> cases d
        · exact (hne rfl).elim
        · exact hp01 e j
        · intro i i' a z; exact (hp01 e j i' i z a).symm
        · exact (hne rfl).elim
  refine ⟨fullCopy g w hw (fun c i h ↦ hfresh i.1 i.2.1 i.2.2 (show w i ∈ C from h ▸ hC c)) ?_ ?_ ?_⟩
  · intro b i; exact hL b (pick b i)
  · intro b i; exact hM b (pick b i)
  · intro b i; exact hR b (pick b i)

/-- In the wide-pool case, simply discard every role ear meeting the core.
Each discarded ear costs a distinct core point. -/
theorem fullCopy_of_wide_pools (g : SimpleGraph.Copy (F.bareGraph k) G) (C : Finset V)
    (hC : ∀ c, g c ∈ C) {qr qt : ℕ} (raw : (b : Book F k) → Pool V (b.poolWidth qr qt))
    (hgroup : ∀ b c x y, raw b x = raw c y → b.poolGroup = c.poolGroup)
    (hr : ∀ r, (Book.role r : Book F k).length t + C.card ≤ qr)
    (ht : 2*(t+1)+1 + C.card ≤ qt)
    (hL : ∀ b i, G.Adj (g b.left) (raw b (i,false)))
    (hM : ∀ b i, G.Adj (raw b (i,false)) (raw b (i,true)))
    (hR : ∀ b i, G.Adj (raw b (i,true)) (g b.right)) :
    Nonempty (SimpleGraph.Copy (F.graph k t) G) :=
  fullCopy_of_role_picks g C hC raw hgroup
    (fun r ↦ select_one (raw (.role r)) C _ (hr r)) ht hL hM hR

end E713.Pattern
