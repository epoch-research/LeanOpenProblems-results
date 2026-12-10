import Submission.Chain.LongTransfer

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Partial labelled powers and the finite lifting lemma. A guide records its
actual old edges, including *every* previously placed short pin edge. -/
namespace SC.Long
open Finset Filter TreeCount
open scoped Classical
noncomputable section

structure Stage where
  V : Finset ℕ
  E : Finset (ℕ×ℕ)

def Stage.join (A B : Stage) : Stage := ⟨A.V ∪ B.V,A.E ∪ B.E⟩
def segment (q : Lab) (L : ℕ) : Stage := ⟨(range (L+1)).image q,(range L).image fun i ↦ (q i,q (i+1))⟩
def single (x p : ℕ) : Stage := ⟨{x,p},{(x,p)}⟩

/-- `rigid` encodes injectivity *across the whole labelled power*. In
particular an old root cannot collide with a new private vertex in any row. -/
structure Placed (P : Form) (B : Stage) (H : Host) (o : Bool) {b : ℕ} (f : Fin b → Lab) : Prop where
  typed : ∀ r x, x∈B.V → f r x∈H.verts ∧ H.side (f r x)=xor (P.side x) o
  adj : ∀ r e, e∈B.E → H.Adj (f r e.1) (f r e.2)
  rigid : ∀ r s x, x∈B.V → ∀ y∈B.V, f r x=f s y → x=y ∧ (r=s ∨ x∈P.roots)
  shared : ∀ r s x, x∈B.V → x∈P.roots → f r x=f s x

theorem Placed.subhost {P B H J o b} {f : Fin b → Lab} (h : Placed P B J o f) (hs : J.Sub H) : Placed P B H o f :=
  ⟨fun i x hx ↦ by simpa only [← hs.1,← hs.2.1] using h.typed i x hx,
   fun i e he ↦ adj_sub hs (h.adj i e he),h.rigid,h.shared⟩

theorem Placed.finish {P B H o b} {f : Fin b → Lab} (h : Placed P B H o f) (roots : P.roots ⊆ P.verts) (hv : P.verts⊆B.V) (he : P.edges⊆B.E) : Occurs P H o b := by
  refine ⟨f,fun i ↦ ⟨fun x hx y hy eq ↦ (h.rigid i i x (hv hx) y (hv hy) eq).1,
    fun x hx ↦ h.typed i x (hv hx),fun e e' ↦ h.adj i e (he e')⟩,?_⟩
  intro i j hij; refine ⟨?_,?_⟩
  · intro x hx; exact h.shared i j x (hv (roots hx)) hx
  · intro x hx y hy eq; exact ((h.rigid i j x (hv (mem_sdiff.mp hx).1) y (hv (mem_sdiff.mp hy).1) eq).2.elim hij (mem_sdiff.mp hx).2)

/-- A lane is attached at its zero slot. All positive positions are unused,
and the only new shared position is the far tip. -/
structure Attach (P : Form) (B : Stage) (q : Lab) (L p : ℕ) : Prop where
  socket : q 0∈B.V
  pin : p∈B.V
  root : p∈P.roots
  edge : (q 0,p)∈B.E
  len : 0<L
  inj : Function.Injective q
  new : ∀ a, 0<a → a≤L → q a ∉ B.V
  tip : ∀ a, 0<a → a≤L → (q a ∈ P.roots ↔ a=L)
  color : ∀ a≤L, P.side (q a) = phase a (P.side (q 0))

def used {b : ℕ} (V : Finset ℕ) (f : Fin b → Lab) := univ.biUnion fun i ↦ V.image (f i)
theorem mem_used {b V} {f : Fin b → Lab} (i) {x} (hx : x∈V) : f i x∈used V f :=
  mem_biUnion.mpr ⟨i,mem_univ _,mem_image_of_mem _ hx⟩
theorem used_bound {b : ℕ} (V : Finset ℕ) (f : Fin b → Lab) : (used V f).card ≤ b*V.card := by
  simpa only [used,card_univ,Fintype.card_fin] using union_bound (univ : Finset (Fin b)) (fun i ↦ V.image (f i)) (fun _ _ ↦ card_image_le)

def budget (b V L : ℕ) := b*V+b*(L+1)+L+2

/-- Thin a power in the refined host, then place mutually disjoint lanes in
the original host. The original assignment is unchanged on the whole of `B`. -/
theorem lift_guide {P B H J o b R q L p} (att : Attach P B q L p) (closed : ∀ e∈B.E, e.1∈B.V ∧ e.2∈B.V) (hs : J.Sub H)
    (menu : SocketMenu H J (xor (P.side (q 0)) o) L b R B.V.card (budget b B.V.card L))
    {f : Fin R → Lab} (old : Placed P B J o f) : ∃ f', Placed P (B.join (segment q L)) H o (b:=b) f' := by
  have oldH := old.subhost hs
  let pinVal := if h : 0<R then f ⟨0,h⟩ p else 0
  have hp (i : Fin R) : f i p=pinVal := by
    have h : 0<R := Nat.zero_lt_of_lt i.isLt
    simpa only [pinVal,dif_pos h] using old.shared i ⟨0,h⟩ p att.pin att.root
  obtain ⟨r,z,hz,extend⟩ := menu pinVal (fun i ↦ f i (q 0)) (used B.V f) (used_bound ..) (fun i ↦
    ⟨hp i ▸ old.adj i _ att.edge,(oldH.typed _ _ att.socket).2⟩)
  let F := used B.V (fun i ↦ f (r i))
  let Good (i : Fin b) (v : Lab) := Line H L v ∧ v 0=f (r i) (q 0) ∧ v L=z ∧ ∀ a, 0<a → a<L → v a∉F
  obtain ⟨v,hv,apart⟩ := choose_apart (inside L) Good (c:=L+1) (by
    intro i U hu
    have hc := (card_union_le F U).trans (Nat.add_le_add (used_bound B.V (fun i ↦ f (r i))) (by simpa using hu : U.card≤b*(L+1)))
    obtain ⟨v,hl,ey,ez,hv⟩ := extend i (F ∪ U) (Nat.add_le_add_right (Nat.add_le_add_right hc L) 2)
    exact ⟨v,⟨hl,ey,ez,fun a h0 ha hm ↦ hv a h0 ha (mem_union_left _ hm)⟩,inside_card ..,
      Finset.disjoint_left.mpr fun x hx hu ↦ by obtain ⟨a,ha,rfl⟩ := mem_image.mp hx; exact hv a (mem_Ioo.mp ha).1 (mem_Ioo.mp ha).2 (mem_union_right _ hu)⟩)
  let f' (i : Fin b) (x : ℕ) := if x∈B.V then f (r i) x else v i (Function.invFun q x)
  have keep (i) {x} (hx : x∈B.V) : f' i x=f (r i) x := if_pos hx
  have lane (i a) (ha : a≤L) : f' i (q a)=v i a := by
    by_cases h : a=0
    · subst a; exact (keep i att.socket).trans (hv i).2.1.symm
    · simp [f',att.new a (Nat.pos_of_ne_zero h) ha,Function.leftInverse_invFun att.inj a]
  have fresh (i a) (hp : 0<a) (ha : a≤L) (s : Fin b) (x) (hx : x∈B.V) : v i a ≠ f (r s) x := by
    by_cases ht : a=L
    · subst a; rw [(hv i).2.2.1]; exact fun he ↦ hz (he ▸ mem_used (r s) hx)
    · exact fun he ↦ (hv i).2.2.2 a hp (by omega) (he ▸ mem_used s hx)
  have classify {x} (hx : x ∈ (B.join (segment q L)).V) : x∈B.V ∨ ∃ a, 0<a ∧ a≤L ∧ q a=x := by
    rcases mem_union.mp hx with h|h
    · exact Or.inl h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h; by_cases eq : a=0
    · exact Or.inl (eq ▸ att.socket)
    · exact Or.inr ⟨a,Nat.pos_of_ne_zero eq,Nat.le_of_lt_succ (mem_range.mp ha),rfl⟩
  refine ⟨f',⟨?_,?_,?_,?_⟩⟩
  · intro i x hx; rcases classify hx with h|⟨a,_,ha,rfl⟩
    · rw [keep i h]; exact oldH.typed _ _ h
    rw [lane i a ha]; refine ⟨(hv i).1.mem _ ha,?_⟩
    rw [line_color (hv i).1 a ha,(hv i).2.1,(oldH.typed _ _ att.socket).2,att.color a ha]
    exact (Bool.xor_assoc ..).symm
  · intro i e he; rcases mem_union.mp he with he|he
    · have hEnds : e.1 ∈ B.V ∧ e.2∈B.V := closed e he
      simp only [keep i hEnds.1,keep i hEnds.2]; exact oldH.adj _ e he
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp he; have ha := mem_range.mp ha
      simpa only [lane i a ha.le,lane i (a+1) ha] using (hv i).1.edge a ha
  · intro i s x hx y hy eq
    rcases classify hx with hx|⟨a,hp,ha,rfl⟩ <;> rcases classify hy with hy|⟨c,hc,hcL,rfl⟩
    · rw [keep i hx,keep s hy] at eq; obtain ⟨e,hr|hr⟩ := oldH.rigid _ _ _ hx _ hy eq
      · exact ⟨e,Or.inl (r.injective hr)⟩
      · exact ⟨e,Or.inr hr⟩
    · rw [keep i hx,lane s c hcL] at eq; exact (fresh _ _ hc hcL _ _ hx eq.symm).elim
    · rw [lane i a ha,keep s hy] at eq; exact (fresh _ _ hp ha _ _ hy eq).elim
    · rw [lane i a ha,lane s c hcL] at eq
      by_cases e : i=s
      · subst s; exact ⟨congrArg q ((hv i).1.inj _ ha _ hcL eq),Or.inl rfl⟩
      have ez := (hv i).2.2.1.trans (hv s).2.2.1.symm
      by_cases ea : a=L
      · subst a; have ec := (hv s).1.inj _ hcL _ le_rfl (eq.symm.trans ez)
        exact ⟨congrArg q ec.symm,Or.inr ((att.tip _ hp ha).mpr rfl)⟩
      by_cases ec : c=L
      · subst c; exact (ea ((hv i).1.inj _ ha _ le_rfl (eq.trans ez.symm))).elim
      exact (Finset.disjoint_left.mp (apart i s e) (mem_image_of_mem _ (mem_Ioo.mpr ⟨hp,by omega⟩))
        (eq ▸ mem_image_of_mem _ (mem_Ioo.mpr ⟨hc,by omega⟩))).elim
  · intro i s x hx hr; rcases classify hx with hx|⟨a,hp,ha,rfl⟩
    · rw [keep i hx,keep s hx]; exact oldH.shared _ _ _ hx hr
    · obtain rfl := (att.tip a hp ha).mp hr; rw [lane i _ ha,lane s _ ha,(hv i).2.2.1,(hv s).2.2.1]

end
end SC.Long
