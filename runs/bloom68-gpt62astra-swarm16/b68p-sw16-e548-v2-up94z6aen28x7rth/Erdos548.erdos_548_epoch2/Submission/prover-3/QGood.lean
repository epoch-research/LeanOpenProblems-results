import Submission.QSlots
import Submission.QArr

/-! Auxiliary lemmas for adding a leaf to a partial copy. -/

noncomputable section
open scoped Classical
namespace Queue548
open SimpleGraph

variable {α β : Type*} {T : SimpleGraph α} {G : SimpleGraph β}

private theorem exists_split_first (P : β → Prop) :
    ∀ (s : List β), (∃ x ∈ s, P x) →
    ∃ l x r, s = l ++ x::r ∧ P x ∧ ∀ y ∈ l, ¬P y := by
  classical
  intro s h
  induction s with
  | nil => simp at h
  | cons a s ih =>
    by_cases ha : P a
    · exact ⟨[],a,s,rfl,ha,by simp⟩
    · obtain ⟨x,hx,hPx⟩ := h
      have hx' : x ∈ s := (List.mem_cons.mp hx).resolve_left (by rintro rfl; contradiction)
      obtain ⟨l, z, r, hs, hPz, hl⟩ := ih ⟨x,hx',hPx⟩
      exact ⟨a::l,z,r,by simp [hs],hPz,by simpa [ha] using hl⟩

private theorem sum_leaf_split [Fintype α] {M : Type*} [AddCommMonoid M] (v : α) (f : α → M) :
    ∑ x, f x = f v + ∑ x : ({v}ᶜ : Set α), f x := by
  classical
  exact ((Equiv.optionSubtypeNe v).sum_comp f).symm.trans (Fintype.sum_option _)


private theorem extend_leaf {v w : α} (hvw : T.Adj v w) (huniq : ∀ u, T.Adj v u → u = w)
    (f : (T.induce {v}ᶜ).Copy G) {z : β} (hz : z ∉ Set.range f)
    (hadj : G.Adj z (f ⟨w, hvw.ne.symm⟩)) :
    ∃ g : T.Copy G, g v = z ∧ ∀ (x : ({v}ᶜ : Set α)), g x = f x := by
  classical
  let g (a : α) := if ha : a = v then z else f ⟨a, ha⟩
  have hgv : g v = z := by simp [g]
  have hgc : ∀ (a : ({v}ᶜ : Set α)), g a = f a := by
    rintro ⟨a, ha⟩
    have ha' : a ≠ v := ha
    simp [g, ha']
  have hgo {a : α} (ha : a ≠ v) : g a = f ⟨a,ha⟩ := by simp [g, ha]
  have hg : Function.Injective g := by
    intro a b heq
    by_cases ha : a = v <;> by_cases hb : b = v
    · exact ha.trans hb.symm
    · rw [ha, hgv, hgo hb] at heq
      exact (hz ⟨_, heq.symm⟩).elim
    · rw [hb, hgv, hgo ha] at heq
      exact (hz ⟨_, heq⟩).elim
    · rw [hgo ha, hgo hb] at heq
      exact congrArg Subtype.val (f.injective heq)
  refine ⟨⟨⟨g, ?_⟩, hg⟩, hgv, hgc⟩
  intro a b hab
  by_cases ha : a = v
  · subst a
    have e := huniq b hab
    subst b
    rw [hgv, hgo hvw.ne.symm]
    exact hadj
  by_cases hb : b = v
  · subst b
    have e := huniq a hab.symm
    subst a
    rw [hgv, hgo hvw.ne.symm]
    exact hadj.symm
  rw [hgo ha, hgo hb]
  exact f.toHom.map_rel' hab

section Grow
variable {A V : Type*} [Fintype A] [Fintype V] {T : SimpleGraph A} {G : SimpleGraph V}

private abbrev childPort {S : SimpleGraph A} (s : Arr S G) (u : Slot S) : List V :=
  s.skip u.1 u.2

/-- Recover the old arrangement using the new copy, skipped list at the new port, and
surviving reserves. The description does not involve the choice of split operation. -/
private structure Precedes {v : A} (e : Option (Slot (T.induce {v}ᶜ)) ≃ Slot T)
    (s : Arr (T.induce {v}ᶜ) G) (t : Arr T G) : Prop where
  vals : ∀ x : ({v}ᶜ : Set A), t.f x = s.f x
  ports : ∀ u : Slot (T.induce {v}ᶜ), childPort t (e (some u)) = childPort s u
  reserve : s.U = childPort t (e none) ++ t.f v :: t.U
  stash : s.Z = t.Z

private theorem Precedes.single {v : A} {e : Option (Slot (T.induce {v}ᶜ)) ≃ Slot T}
    {s s' : Arr (T.induce {v}ᶜ) G} {t : Arr T G} (h : Precedes e s t) (h' : Precedes e s' t) :
    s = s' := by
  apply Arr.ext (SimpleGraph.Copy.ext fun x ↦ (h.vals x).symm.trans (h'.vals x)) _
    (h.reserve.trans h'.reserve.symm) (h.stash.trans h'.stash.symm)
  funext x i
  exact (h.ports ⟨x,i⟩).symm.trans (h'.ports ⟨x,i⟩)

private theorem exists_grown {v w : A} (adj : T.Adj v w) (hu : ∀ a, T.Adj v a → a = w)
    (e : Option (Slot (T.induce {v}ᶜ)) ≃ Slot T) (he : (e none).1 = w)
    (he' : ∀ u, (e (some u)).1 = (u.1 : A))
    (s : Arr (T.induce {v}ᶜ) G) (hs : ¬Bad ⟨w, adj.ne.symm⟩ s) :
    ∃ t : Arr T G, Precedes e s t := by
  classical
  let w' : ({v}ᶜ : Set A) := ⟨w, adj.ne.symm⟩
  have hhit : ∃ z ∈ s.U, G.Adj (s.f w') z := by simpa [Bad, w'] using hs
  obtain ⟨L, z, R, hU, hzw, hL⟩ := exists_split_first _ _ hhit
  have hzU : z ∈ s.U := by simp [hU]
  obtain ⟨g, hgv, hgrest⟩ := extend_leaf adj hu s.f (s.not_mem_f hzU) hzw.symm
  let src : Option (Slot (T.induce {v}ᶜ)) → List V := fun o ↦ o.elim L (childPort s)
  let port (u : Slot T) : List V := src (e.symm u)
  have hport (u) : port (e u) = src u := by simp [port]
  have hnport (u : Slot T) : ∀ y ∈ port u, ¬G.Adj (g u.1) y := by
    obtain ⟨o, rfl⟩ := e.surjective u
    rw [hport]
    cases o with
    | none =>
      rw [he]
      change ∀ y ∈ L, ¬G.Adj (g (w' : A)) y
      rw [hgrest w']
      exact hL
    | some b =>
      rw [he', hgrest]
      exact s.notAdj b.1 b.2
  have hvalsum : (∑ p : A, ({g p} : Multiset V)) =
      ({z} : Multiset V) + ∑ p : ({v}ᶜ : Set A), ({s.f p} : Multiset V) := by
    rw [sum_leaf_split v, hgv]
    simp only [hgrest]
  have hsum : (∑ p : A, ∑ i, (port ⟨p,i⟩ : Multiset V)) =
      (L : Multiset V) + ∑ p, ∑ i, (s.skip p i : Multiset V) := by
    rw [← Fintype.sum_sigma (fun u : Slot T ↦ (port u : Multiset V)),
      ← e.sum_comp (fun u ↦ (port u : Multiset V))]
    simp only [hport]
    rw [Fintype.sum_option]
    change (L : Multiset V) + (∑ u : Slot (T.induce {v}ᶜ), (childPort s u : Multiset V)) = _
    rw [Fintype.sum_sigma]
  have hUM : (s.U : Multiset V) = (L : Multiset V) + ({z} : Multiset V) + (R : Multiset V) := by
    rw [hU, ← Multiset.coe_singleton, Multiset.coe_add, Multiset.coe_add]
    simp
  let t : Arr T G := {
    f := g
    skip := fun p i ↦ port ⟨p,i⟩
    U := R
    Z := s.Z
    notAdj := fun p i ↦ hnport ⟨p,i⟩
    inv := by
      rw [← s.inv, inventory, inventory, hvalsum, hsum, hUM]
      ac_rfl }
  exact ⟨t, hgrest, fun u ↦ hport (some u), by simpa [t, childPort, hgv, hport, src] using hU, rfl⟩

/-- Successful old arrangements inject into the arrangements after adjoining a leaf. -/
theorem good_le {v w : A} (ht : T.IsTree) (h3 : 3 ≤ Fintype.card A) (adj : T.Adj v w)
    (hu : ∀ a, T.Adj v a → a = w) :
    Nat.card {s : Arr (T.induce {v}ᶜ) G // ¬Bad (⟨w, adj.ne.symm⟩ : ({v}ᶜ : Set A)) s} ≤
      Nat.card (Arr T G) := by
  classical
  obtain ⟨e, he, he'⟩ := exists_stepSlots ht h3 adj hu
  let Old := {s : Arr (T.induce {v}ᶜ) G // ¬Bad (⟨w, adj.ne.symm⟩ : ({v}ᶜ : Set A)) s}
  choose extend hext using fun s : Old ↦ exists_grown adj hu e he he' s.val s.prop
  apply Nat.card_le_card_of_injective extend
  intro s t heq
  exact Subtype.ext <| Precedes.single (heq ▸ hext s) (hext t)

end Grow
end Queue548
