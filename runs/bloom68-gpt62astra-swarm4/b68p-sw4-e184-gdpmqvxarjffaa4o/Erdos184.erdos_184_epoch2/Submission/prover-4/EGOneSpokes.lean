import Submission.EGOneDefs

/-! # Routing guest endpoints to a root bank

At each vertex `x ∈ S` reserve a different root neighbor for every guest containing `x`.
Use only the reservations at the two endpoints.  Since guest vertices avoid the root bank,
a spoke determines which of its vertices is the guest endpoint and which is the root.
-/

namespace EG.One

variable {V : Type*} [DecidableEq V]

/-- A guest has at least two vertices, so each vertex lies on one of its edges. -/
private theorem incident_edge {p : List V} {x : V} (hlen : 2 ≤ p.length) (hx : x ∈ p) :
    ∃ e ∈ pathEdges p, x ∈ e := by
  match p with
  | [] | [_] => simp at hlen
  | a :: b :: t =>
    by_cases ht : x ∈ t
    · obtain ⟨e, he, hxe⟩ := incident_edge (p := b :: t)
        (Nat.succ_le_succ (List.length_pos_of_mem ht)) (.tail _ ht)
      exact ⟨e, Finset.mem_insert_of_mem he, hxe⟩
    · exact ⟨s(a,b), Finset.mem_insert_self .., Sym2.mem_iff.mpr (by simpa [ht] using hx)⟩

private theorem append_root (a : V) (t : List V) (d r : V) :
    pathEdges ((a :: t) ++ [r]) = insert s((a :: t).getLastD d,r) (pathEdges (a :: t)) := by
  induction t generalizing a with
  | nil => simp [pathEdges]
  | cons b t ih =>
    change insert s(a,b) (pathEdges ((b :: t) ++ [r])) =
      insert s((b :: t).getLastD d,r) (insert s(a,b) (pathEdges (b :: t)))
    rw [ih b, Finset.insert_comm]

/-- Extending a nonempty list adds just the two endpoint spokes. -/
private theorem ext_eq_insert (d : V) (l r : List V → V) {p : List V} (hne : p ≠ []) :
    extEdges l r p = insert s(p.headD d,l p) (insert s(p.getLastD d,r p) (pathEdges p)) := by
  obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil hne
  change insert s(l (a :: t),a) (pathEdges ((a :: t) ++ [r (a :: t)])) = _
  rw [append_root a t d, Sym2.eq_swap (a := l (a :: t)) (b := a)]
  rfl

/-- Assign root neighbors to both ends of each guest without sharing any edge between
extended guests. No finiteness assumption on the ambient vertex type is needed. -/
theorem route_spokes [Nonempty V] (F E : Finset (Sym2 V)) (S R : Finset V)
    (P : Finset (List V)) (D L : ℕ) (hGE : Guests F S P D L) (hsub : F ⊆ E)
    (hsep : ∀ e ∈ F, ∀ r ∈ R, r ∉ e)
    (hbank : ∀ x ∈ S, D ≤ (R.filter (fun r => s(x,r) ∈ E)).card) :
    ∃ l r : List V → V, Routed P E R l r := by
  classical
  let A (x : V) := P.filter (fun p => x ∈ p)
  let B (x : V) := R.filter (fun r => s(x,r) ∈ E)
  have assign (x : V) (hx : x ∈ S) : ∃ f : List V → V,
      Set.MapsTo f (A x) (B x) ∧ Set.InjOn f (A x) := by
    refine (A x).finite_toSet.exists_injOn_of_encard_le (t := (B x : Set V)) ?_
    simpa using (show (A x).card ≤ (B x).card from (hGE.occ x).trans (hbank x hx))
  choose! f hf hinj using assign
  have hit {p : List V} {x : V} (hp : p ∈ P) (hx : x ∈ p) : p ∈ A x :=
    Finset.mem_filter.mpr ⟨hp, hx⟩
  have valid {x : V} {p : List V} (hx : x ∈ S) (hp : p ∈ P) (hx' : x ∈ p) :
      f x p ∈ R ∧ s(x,f x p) ∈ E := Finset.mem_filter.mp (hf x hx (hit hp hx'))
  have outside {x : V} {p : List V} (hx : x ∈ S) (hp : p ∈ P) (hx' : x ∈ p) :
      s(x,f x p) ∉ F := fun he => hsep _ he _ (valid hx hp hx').1 (Sym2.mem_mk_right ..)
  have pathF {p : List V} (hp : p ∈ P) : pathEdges p ⊆ F :=
    (Finset.subset_biUnion_of_mem pathEdges hp).trans hGE.inside
  have avoid {p : List V} (hp : p ∈ P) {x : V} (hx : x ∈ p) : x ∉ R := by
    obtain ⟨e, he, hxe⟩ := incident_edge (hGE.proper p hp).2 hx
    exact fun hr => hsep e (pathF hp he) x hr hxe
  let d : V := Classical.choice ‹Nonempty V›
  let a (p : List V) := p.headD d
  let b (p : List V) := p.getLastD d
  let l (p : List V) := f (a p) p
  let r (p : List V) := f (b p) p
  have ne {p : List V} (hp : p ∈ P) : p ≠ [] :=
    List.ne_nil_of_length_pos (lt_of_lt_of_le (by decide : 0 < 2) (hGE.proper p hp).2)
  have ends {p : List V} (hp : p ∈ P) : (a p ∈ S ∧ a p ∈ p) ∧ (b p ∈ S ∧ b p ∈ p) := by
    have ha : p.head? = some (a p) := by simp [a, List.head?_eq_some_head (ne hp)]
    have hb : p.getLast? = some (b p) := by simp [b, List.getLast?_eq_some_getLast (ne hp)]
    exact ⟨⟨hGE.ends p hp _ (.inl ha), List.mem_of_head? ha⟩,
      ⟨hGE.ends p hp _ (.inr hb), List.mem_of_getLast? hb⟩⟩
  have classify {p : List V} (hp : p ∈ P) {e : Sym2 V} (he : e ∈ extEdges l r p) :
      e ∈ pathEdges p ∨ ∃ x ∈ S, x ∈ p ∧ e = s(x,f x p) := by
    rw [ext_eq_insert d l r (ne hp), Finset.mem_insert, Finset.mem_insert] at he
    obtain ⟨⟨ha, hap⟩, hb, hbp⟩ := ends hp
    rcases he with he | he | he
    · exact .inr ⟨a p, ha, hap, he⟩
    · exact .inr ⟨b p, hb, hbp, he⟩
    · exact .inl he
  refine ⟨l, r, ?_, fun _ hp _ hx => avoid hp hx, ?_, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨⟨ha, hap⟩, hb, hbp⟩ := ends hp
    exact ⟨(valid ha hp hap).1, (valid hb hp hbp).1⟩
  · intro p hp q hq hpq
    apply Finset.disjoint_left.mpr
    intro e hep heq
    rcases classify hp hep with hep | ⟨x, hx, hxp, rfl⟩
    · rcases classify hq heq with heq | ⟨y, hy, hyq, rfl⟩
      · exact Finset.disjoint_left.mp (hGE.disj hp hq hpq) hep heq
      · exact outside hy hq hyq (pathF hp hep)
    · rcases classify hq heq with heq | ⟨y, hy, hyq, he⟩
      · exact outside hx hp hxp (pathF hq heq)
      · rcases Sym2.eq_iff.mp he with ⟨rfl, he⟩ | ⟨hswap, _⟩
        · exact hpq (hinj _ hx (hit hp hxp) (hit hq hyq) he)
        · exact avoid hp hxp (hswap ▸ (valid hy hq hyq).1)
  · intro p hp e he
    rcases classify hp he with he | ⟨x, hx, hxp, rfl⟩
    · exact hsub (pathF hp he)
    · exact (valid hx hp hxp).2
  · intro p hp e he
    rw [ext_eq_insert d l r (ne hp)]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem he)
  · intro p hp e he
    obtain ⟨he, hn⟩ := Finset.mem_sdiff.mp he
    obtain ⟨x, hx, hxp, rfl⟩ := (classify hp he).resolve_left hn
    exact ⟨f x p, (valid hx hp hxp).1, Sym2.mem_mk_right ..⟩

end EG.One
