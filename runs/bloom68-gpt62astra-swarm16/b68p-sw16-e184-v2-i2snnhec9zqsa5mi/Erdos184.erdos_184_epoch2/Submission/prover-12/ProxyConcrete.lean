import Submission.ProxyPlan

/-! # A proxy model for the surviving vertices and unpaired links -/

namespace EGProxy.Model
variable {V : Type*}

open scoped Classical in
private noncomputable def remPort (rem : Finset (V × V)) (x : V) : V :=
  if h : ∃ a, (a, x) ∈ rem then h.choose else x

private lemma remPort_mem (rem : Finset (V × V)) {x : V} (h : ∃ a, (a, x) ∈ rem) :
    (remPort rem x, x) ∈ rem := by
  simpa only [remPort, dif_pos h] using h.choose_spec

variable (G : SimpleGraph V) (T : Finset V) (rem : Finset (V × V))
  (hrem : ∀ e ∈ rem, e.2 ∈ T ∧ e.1 ∉ T ∧ G.Adj e.1 e.2)

/-- Keep `G` on the sites `T` and attach a proxy to the targets of `rem`.
The port at an unlinked site defaults to the site itself; it represents no edge. -/
noncomputable def ofRem : EGProxy.Model V ↥T where
  G := G
  J := G.induce (T : Set V)
  A := {t | ∃ a, (a, t.val) ∈ rem}
  site := Function.Embedding.subtype _
  port t := remPort rem t.val
  internal h := h
  spoke h := (hrem _ (remPort_mem rem h)).2.2
  outside h := by
    rintro ⟨t, ht⟩
    exact (hrem _ (remPort_mem rem h)).2.1 (ht ▸ t.property)

lemma ofRem_mem_A {t : ↥T} : t ∈ (ofRem G T rem hrem).A ↔ ∃ a, (a, t.val) ∈ rem := Iff.rfl

lemma ofRem_port_mem {t : ↥T} (ht : t ∈ (ofRem G T rem hrem).A) :
    ((ofRem G T rem hrem).port t, t.val) ∈ rem := remPort_mem rem ht

variable (huniq : ∀ a b x, (a, x) ∈ rem → (b, x) ∈ rem → a = b)

include huniq in
lemma ofRem_port_eq {a : V} {t : ↥T} (ha : (a, t.val) ∈ rem) : (ofRem G T rem hrem).port t = a :=
  huniq _ _ _ (ofRem_port_mem G T rem hrem (t := t) ⟨a, ha⟩) ha

include huniq in
/-- The represented edges are exactly the induced edges together with the unpaired links,
viewed as unoriented edges. -/
theorem ofRem_mem_phys_edgeSet (x y : V) :
    s(x, y) ∈ (ofRem G T rem hrem).phys (ofRem G T rem hrem).Q.edgeSet ↔
      (x ∈ T ∧ y ∈ T ∧ G.Adj x y) ∨ (x, y) ∈ rem ∨ (y, x) ∈ rem := by
  let M := ofRem G T rem hrem
  have link {a b : V} (h : (a, b) ∈ rem) : s(a, b) ∈ M.phys M.Q.edgeSet := by
    let t : ↥T := ⟨b, (hrem _ h).1⟩
    refine Or.inr ⟨t, show t ∈ M.A from ⟨a, h⟩, ?_⟩
    exact congrArg (fun z ↦ s(z, b)) (ofRem_port_eq G T rem hrem huniq (t := t) h).symm
  constructor
  · rintro (⟨e, he, hxy⟩ | ⟨t, ht, hxy⟩)
    · cases e using Sym2.ind with
      | h u v =>
        have huv : G.Adj u.val v.val := he
        rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact .inl ⟨u.property, v.property, huv⟩
        · exact .inl ⟨v.property, u.property, huv.symm⟩
    · have h := ofRem_port_mem G T rem hrem (t := t) ht
      rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inr (.inl h)
      · exact .inr (.inr h)
  · rintro (⟨hx, hy, hxy⟩ | h | h)
    · exact .inl ⟨s(⟨x, hx⟩, ⟨y, hy⟩), hxy, rfl⟩
    · exact link h
    · rw [Sym2.eq_swap]; exact link h

open scoped Classical in
/-- Charge a target with port `v` to its own remaining link `(v, t.val)`. -/
theorem ofRem_port_fiber_card_le (v : V) :
    (Finset.univ.filter (fun t : ↥T ↦ t ∈ (ofRem G T rem hrem).A ∧
      (ofRem G T rem hrem).port t = v)).card ≤ (rem.filter (fun e ↦ e.1 = v)).card := by
  apply Finset.card_le_card_of_injOn (fun t : ↥T ↦ (v, t.val))
  · intro t ht
    obtain ⟨ht, hp⟩ := (Finset.mem_filter.mp ht).2
    exact Finset.mem_filter.mpr ⟨hp ▸ ofRem_port_mem G T rem hrem ht, rfl⟩
  · intro a _ b _ hab
    exact Subtype.ext (congrArg Prod.snd hab)

end EGProxy.Model
