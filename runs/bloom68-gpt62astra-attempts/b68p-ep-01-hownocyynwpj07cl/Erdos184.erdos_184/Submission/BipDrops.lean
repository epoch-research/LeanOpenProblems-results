import Submission.BipOrient

/-! Descent accounting for a switch of two transitions and a bipartite circuit. -/
namespace EG184.BipProof
open Finset

lemma Circuitry.onto {D : Finset Arrow} {p : Arrow → Arrow} (h : Circuitry D p) :
    Set.SurjOn p (↑D) (↑D) := surjOn_of_injOn_of_card_le p (fun x hx => h.mem x hx) h.inj le_rfl

lemma Circuitry.restrict_diff {D C : Finset Arrow} {p : Arrow → Arrow} (h : Circuitry D p)
    (hC : C ⊆ D) (hcl : ∀ d ∈ C, p d ∈ C) : Circuitry C p ∧ Circuitry (D \ C) p := by
  have hc : Circuitry C p := ⟨hcl,Set.InjOn.mono hC h.inj,fun d hd => h.follow d (hC hd)⟩
  refine ⟨hc,⟨?_, Set.InjOn.mono sdiff_subset h.inj, fun d hd => h.follow d (mem_sdiff.mp hd).1⟩⟩
  intro d hd
  obtain ⟨hd,hn⟩ := mem_sdiff.mp hd
  refine mem_sdiff.mpr ⟨h.mem _ hd,fun hm => ?_⟩
  obtain ⟨y,hy,he⟩ := hc.onto hm
  exact hn (h.inj (hC hy) hd he ▸ hy)

/-- Interchange the destinations of arrows ending at the same vertex. -/
def switched (p : Arrow → Arrow) (z w d : Arrow) := p (Equiv.swap z w d)

lemma switched_circuit {D : Finset Arrow} {p : Arrow → Arrow} {z w : Arrow}
    (hp : Circuitry D p) (hz : z ∈ D) (hw : w ∈ D) (he : z.2 = w.2) :
    Circuitry D (switched p z w) := by
  have hs {d : Arrow} (hd : d ∈ D) : Equiv.swap z w d ∈ D ∧ (Equiv.swap z w d).2 = d.2 := by
    by_cases h : d = z
    · subst d; simpa using And.intro hw he.symm
    by_cases h' : d = w
    · subst d; simpa using And.intro hz he
    simp [Equiv.swap_apply_of_ne_of_ne h h',hd]
  refine ⟨fun d hd => hp.mem _ (hs hd).1,?_, fun d hd => (hp.follow _ (hs hd).1).trans (hs hd).2⟩
  intro d hd y hy h
  exact (Equiv.swap z w).injective (hp.inj (hs hd).1 (hs hy).1 h)

/-- Switching two destinations increases the *total* count of drops by at most one.
Indeed, both comparisons cannot simultaneously go from non-dropping to dropping. -/
lemma switched_cost (D : Finset Arrow) (p : Arrow → Arrow) (z w : Arrow) :
    (drops D (switched p z w)).card ≤ (drops D p).card + 1 := by
  let q := switched p z w
  have h₁ : q z = p w := by simp [q,switched]
  have h₂ : q w = p z := by simp [q,switched]
  have hd (x : Arrow) (hx : x ≠ z) (hy : x ≠ w) : q x = p x := by
    simp [q,switched,Equiv.swap_apply_of_ne_of_ne hx hy]
  have key : ((q z).2 < z.1 → (p z).2 < z.1) ∨ ((q w).2 < w.1 → (p w).2 < w.1) := by
    rw [h₁,h₂]; omega
  have aux (a b : Arrow) (ha : (q a).2 < a.1 → (p a).2 < a.1)
      (hg : ∀ x, x ≠ a → x ≠ b → q x = p x) : (drops D q).card ≤ (drops D p).card+1 := by
    apply (card_le_card (t := insert b (drops D p)) ?_).trans (card_insert_le ..)
    intro x hx
    obtain ⟨hx,hlt⟩ := mem_filter.mp hx
    by_cases hb : x = b
    · exact mem_insert.mpr (Or.inl hb)
    apply mem_insert_of_mem (mem_filter.mpr ⟨hx,?_⟩)
    by_cases h : x = a
    · subst x; exact ha hlt
    · simpa only [hg x h hb] using hlt
  rcases key with h|h
  · exact aux z w h hd
  · exact aux w z h fun x h₁ h₂ => hd x h₂ h₁

private lemma drop_on_side {D : Finset Arrow} {p : Arrow → Arrow} (hp : Circuitry D p)
    (hr : ∀ d ∈ D, d.swap ∉ D) (P : ℕ → Prop) (hP : ∀ d ∈ D, P d.1 ↔ ¬P d.2)
    (hn : ∃ d ∈ D, P d.1) : ∃ d ∈ drops D p, P d.1 := by
  classical
  let A := D.filter (fun x => P x.1)
  obtain ⟨d,hd,hP₁⟩ := hn
  obtain ⟨x,hx,hmax⟩ := exists_max_image A Prod.fst ⟨d,mem_filter.mpr ⟨hd,hP₁⟩⟩
  obtain ⟨hx,hside⟩ := mem_filter.mp hx
  have hy := hp.mem _ hx
  have hz := hp.mem _ hy
  have hstep := hp.follow _ hx
  have hstep' := hp.follow _ hy
  have hnot : ¬P (p x).1 := hstep ▸ (hP _ hx).mp hside
  have hside' : P (p (p x)).1 := by rw [hstep']; have := hP _ hy; tauto
  have hle := hmax (p (p x)) (mem_filter.mpr ⟨hz,hside'⟩)
  rw [hstep'] at hle
  have hne : (p x).2 ≠ x.1 := by
    intro he
    have ha : p x = x.swap := Prod.ext hstep he
    exact hr _ hx (ha ▸ hy)
  exact ⟨x,mem_filter.mpr ⟨hx,lt_of_le_of_ne hle hne⟩,hside⟩

/-- A nonempty closed system has a drop starting on each side: maximize the first
vertex on that side and compare it with the vertex two steps later. -/
lemma two_drops {D : Finset Arrow} {p : Arrow → Arrow} (hp : Circuitry D p) (hn : D.Nonempty)
    (hr : ∀ d ∈ D, d.swap ∉ D) (S : Finset ℕ) (hcut : ∀ d ∈ D, d.1 ∈ S ↔ d.2 ∉ S) :
    2 ≤ (drops D p).card := by
  obtain ⟨a,ha⟩ := hn
  have hy := hp.mem _ ha
  have hfst := hp.follow _ ha
  have hpart := hcut _ ha
  have hBoth : (∃ d ∈ D, d.1 ∈ S) ∧ (∃ d ∈ D, d.1 ∉ S) := by
    by_cases h : a.1 ∈ S
    · exact ⟨⟨a,ha,h⟩,⟨p a,hy,hfst ▸ hpart.mp h⟩⟩
    · exact ⟨⟨p a,hy,by rw [hfst]; tauto⟩,⟨a,ha,h⟩⟩
  obtain ⟨x,hx,hs⟩ := drop_on_side hp hr (· ∈ S) hcut hBoth.1
  obtain ⟨y,hy,ht⟩ := drop_on_side hp hr (· ∉ S) (fun d hd => not_congr (hcut d hd)) hBoth.2
  exact one_lt_card.mpr ⟨x,hx,y,hy,fun he => ht (he ▸ hs)⟩

end EG184.BipProof
