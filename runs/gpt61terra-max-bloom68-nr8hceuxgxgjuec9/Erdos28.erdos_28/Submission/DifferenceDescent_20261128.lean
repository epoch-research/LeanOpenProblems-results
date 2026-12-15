import FormalConjecturesUtil

/-!
# A finite-fiber cap-descent lemma

This companion result does not import `Submission.Spec` or assume the
Erdős–Turán conjecture.  For a set `E` whose translates `E` and `E+d` are
both inside `A` and are disjoint, it proves the actual ordered-sum inequality
`2 * sumRep E n ≤ sumRep A (n+d)` by an explicit injection.

No coverage of the descended set is claimed.
-/

open Finset Set AdditiveCombinatorics

namespace Erdos28DifferenceDescent

noncomputable def reps (A : Set ℕ) (n : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact (Finset.HasAntidiagonal.antidiagonal n).filter
    (fun p : ℕ × ℕ => p.1 ∈ A ∧ p.2 ∈ A)

lemma mem_reps (A : Set ℕ) (n : ℕ) (a b : ℕ) :
    (a,b) ∈ reps A n ↔ a+b=n ∧ a∈A ∧ b∈A := by
  classical
  simp [reps]

lemma reps_card (A : Set ℕ) (n : ℕ) : (reps A n).card = sumRep A n := by
  classical
  rw [sumRep_def]
  rfl

/-- Two disjoint translates turn each ordered representation in `E` into
    two *distinct* ordered representations in `A`. -/
theorem disjoint_translate_rep (A E : Set ℕ) (d n : ℕ)
    (hE : E ⊆ A) (hshift : ∀ x ∈ E, x+d ∈ A)
    (hdisj : ∀ x ∈ E, x+d ∉ E) :
    2 * sumRep E n ≤ sumRep A (n+d) := by
  classical
  let P : Finset (Bool × (ℕ × ℕ)) := Finset.univ ×ˢ reps E n
  let Q := reps A (n+d)
  let f : Bool × (ℕ × ℕ) → ℕ × ℕ := fun z =>
    if z.1 then (z.2.2,z.2.1+d) else (z.2.1+d,z.2.2)
  have hmap : Set.MapsTo f (P : Set (Bool × (ℕ × ℕ))) (Q : Set (ℕ × ℕ)) := by
    rintro ⟨b,⟨x,y⟩⟩ hp
    have hxy : (x,y) ∈ reps E n := by
      simpa [P] using hp
    obtain ⟨hs,hx,hy⟩ := (mem_reps E n x y).mp hxy
    change f (b,(x,y)) ∈ reps A (n+d)
    cases b
    · apply (mem_reps A (n+d) (x+d) y).mpr
      exact ⟨by omega, hshift x hx, hE hy⟩
    · apply (mem_reps A (n+d) y (x+d)).mpr
      exact ⟨by omega, hE hy, hshift x hx⟩
  have hinj : Set.InjOn f (P : Set (Bool × (ℕ × ℕ))) := by
    rintro ⟨b,⟨x,y⟩⟩ hp ⟨c,⟨u,v⟩⟩ hq he
    have hxy : (x,y) ∈ reps E n := by simpa [P] using hp
    have huv : (u,v) ∈ reps E n := by simpa [P] using hq
    have hx : x ∈ E := ((mem_reps E n x y).mp hxy).2.1
    have hu : u ∈ E := ((mem_reps E n u v).mp huv).2.1
    have hy : y ∈ E := ((mem_reps E n x y).mp hxy).2.2
    have hv : v ∈ E := ((mem_reps E n u v).mp huv).2.2
    cases b <;> cases c
    · have h1 := congrArg Prod.fst he
      have h2 := congrArg Prod.snd he
      simp [f] at h1 h2
      have : x=u := by omega
      simp_all
    · have h1 := congrArg Prod.fst he
      simp [f] at h1
      exact False.elim (hdisj x hx (by simpa [h1] using hv))
    · have h1 := congrArg Prod.fst he
      simp [f] at h1
      exact False.elim (hdisj u hu (by simpa [← h1] using hy))
    · have h1 := congrArg Prod.fst he
      have h2 := congrArg Prod.snd he
      simp [f] at h1 h2
      have : x=u := by omega
      simp_all
  have hc := Finset.card_le_card_of_injOn f hmap hinj
  change P.card ≤ Q.card at hc
  simpa [P,Q,reps_card,Finset.card_product] using hc

/-- In particular, a global ordered cap `K` descends to `K/2` on `E`. -/
theorem disjoint_translate_cap (A E : Set ℕ) (d K : ℕ)
    (hE : E ⊆ A) (hshift : ∀ x ∈ E, x+d ∈ A)
    (hdisj : ∀ x ∈ E, x+d ∉ E)
    (hcap : ∀ n, sumRep A n ≤ K) :
    ∀ n, sumRep E n ≤ K / 2 := by
  intro n
  have h := disjoint_translate_rep A E d n hE hshift hdisj
  have hK := hcap (n+d)
  omega

#print axioms disjoint_translate_rep
#print axioms disjoint_translate_cap

/-- A finite difference fiber has a half-sized subfiber disjoint from its
    translate.  The parity of `x/d` separates the two translates. -/
theorem fiber_select (V : Finset ℕ) (d : ℕ) (hd : 0 < d) :
    ∃ E : Finset ℕ, E ⊆ V ∧ V.card ≤ 2*E.card ∧
      ∀ x ∈ E, x+d ∉ E := by
  classical
  let L := V.filter (fun x => (x/d)%2=0)
  let R := V.filter (fun x => (x/d)%2≠0)
  have hc : L.card + R.card = V.card := by
    simpa [L,R] using (Finset.card_filter_add_card_filter_not
      (s := V) (fun x => (x/d)%2=0))
  have hl : ∀ x ∈ L, x+d ∉ L := by
    intro x hx hy
    have h0 : (x/d)%2=0 := (Finset.mem_filter.mp hx).2
    have h1 : ((x+d)/d)%2=0 := (Finset.mem_filter.mp hy).2
    rw [Nat.add_div_right x hd] at h1
    omega
  have hr : ∀ x ∈ R, x+d ∉ R := by
    intro x hx hy
    have h0 : (x/d)%2≠0 := (Finset.mem_filter.mp hx).2
    have h1 : ((x+d)/d)%2≠0 := (Finset.mem_filter.mp hy).2
    rw [Nat.add_div_right x hd] at h1
    omega
  by_cases h : L.card ≤ R.card
  · refine ⟨R, Finset.filter_subset _ _, by omega, hr⟩
  · refine ⟨L, Finset.filter_subset _ _, by omega, hl⟩

/-- Every finite `d`-fiber of a globally capped set has a half-sized subfiber
    with at most half the ordered representation cap. -/
theorem finite_fiber_cap_descent (A : Set ℕ) (V : Finset ℕ) (d K : ℕ)
    (hd : 0 < d) (hV : ∀ x ∈ V, x ∈ A ∧ x+d ∈ A)
    (hcap : ∀ n, sumRep A n ≤ K) :
    ∃ E : Finset ℕ, E ⊆ V ∧ V.card ≤ 2*E.card ∧
      (∀ x ∈ E, x+d ∉ E) ∧ (∀ n, sumRep (E : Set ℕ) n ≤ K/2) := by
  obtain ⟨E,hEV,hsize,hdisj⟩ := fiber_select V d hd
  refine ⟨E,hEV,hsize,hdisj,?_⟩
  apply disjoint_translate_cap A (E : Set ℕ) d K
  · intro x hx
    exact (hV x (hEV hx)).1
  · intro x hx
    exact (hV x (hEV hx)).2
  · exact hdisj
  · exact hcap

#print axioms fiber_select
#print axioms finite_fiber_cap_descent

end Erdos28DifferenceDescent


