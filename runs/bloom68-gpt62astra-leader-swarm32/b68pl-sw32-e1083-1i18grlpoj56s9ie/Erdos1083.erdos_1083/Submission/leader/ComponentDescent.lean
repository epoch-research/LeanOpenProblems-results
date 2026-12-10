import FormalConjecturesUtil

/-!
# Descent on isolated components, with redirection across their intersections

The component relation is reverse containment of prime ideals.  Samples may
be points or entire irreducible subvarieties; only the primality of a sample's
ideal enters the recursion.
-/

namespace Erdos1083.ComponentDescent

open Finset
variable {A : Type*} [CommRing A]

/-- Adjoin one cutting equation. -/
abbrev cut (I : Ideal A) (h : A) : Ideal A := I ⊔ Ideal.span {h}

/-- A sample with ideal `L` is assigned to `P` over system `I` only if no
component of larger dimension through that sample was overlooked. -/
def Owns (dim : Ideal A → ℕ) (I P L : Ideal A) : Prop :=
  P ≤ L ∧ ∀ Q ∈ I.minimalPrimes, Q ≤ L → dim Q ≤ dim P

/-- Every prime through a remaining sample after a simultaneous proper cut
has dimension strictly smaller than that of the old owner. -/
theorem dim_lt_after_cut (dim : Ideal A → ℕ)
    (hstrict : ∀ ⦃P Q : Ideal A⦄, P.IsPrime → Q.IsPrime → P < Q → dim Q < dim P)
    {I P L : Ideal A} (hown : Owns dim I P L) {h : A}
    (hproper : ∀ Q ∈ I.minimalPrimes, Q ≤ L → dim Q = dim P → h ∉ Q)
    {J : Ideal A} (hprime : J.IsPrime) (hJI : cut I h ≤ J) (hJL : J ≤ L) :
    dim J < dim P := by
  let := hprime
  obtain ⟨Q,hQ,hQJ⟩ := Ideal.exists_minimalPrimes_le (le_sup_left.trans hJI : I ≤ J)
  have hQL := hQJ.trans hJL
  have hdim := hown.2 Q hQ hQL
  rcases eq_or_lt_of_le hQJ with he | hlt
  · subst J
    refine lt_of_le_of_ne hdim fun hd => ?_
    exact hproper Q hQ hQL hd (hJI ((show Ideal.span {h} ≤ cut I h from le_sup_right) (Ideal.subset_span (Set.mem_singleton h))))
  · exact (hstrict hQ.isPrime hprime hlt).trans_le hdim

/-- At an owned sample, every pure child of the parent's section is a genuine
minimal prime of the **whole new system**, not merely of its parent section. -/
theorem owns_section_child (dim : Ideal A → ℕ)
    (hstrict : ∀ ⦃P Q : Ideal A⦄, P.IsPrime → Q.IsPrime → P < Q → dim Q < dim P)
    {I P L : Ideal A} (hparent : P ∈ I.minimalPrimes) (hown : Owns dim I P L) {h : A}
    (hproper : ∀ Q ∈ I.minimalPrimes, Q ≤ L → dim Q = dim P → h ∉ Q)
    {Q : Ideal A} (hQ : Q ∈ (cut P h).minimalPrimes) (hQL : Q ≤ L) (hpure : dim Q + 1 = dim P) :
    Q ∈ (cut I h).minimalPrimes ∧ Owns dim (cut I h) Q L := by
  have hI : cut I h ≤ Q := (sup_le_sup_right hparent.le _).trans hQ.le
  have hdrop := @dim_lt_after_cut _ _ dim hstrict I P L hown h hproper
  constructor
  · refine ⟨⟨hQ.isPrime,hI⟩,fun J hJ hJQ => ?_⟩
    by_contra hne
    have hlt := hstrict hJ.1 hQ.isPrime (lt_of_le_not_ge hJQ hne)
    have hsm := hdrop hJ.1 hJ.2 (hJQ.trans hQL)
    omega
  · refine ⟨hQL,fun J hJ hJL => ?_⟩
    have := hdrop hJ.isPrime hJ.le hJL
    omega

variable (A) in
/-- A `Finset` form of all the minimal components, hence of mixed-dimensional systems as well. -/
noncomputable def parts [IsNoetherianRing A] (I : Ideal A) : Finset (Ideal A) :=
  (I.finite_minimalPrimes_of_isNoetherianRing A).toFinset

@[simp] lemma mem_parts [IsNoetherianRing A] (I Q : Ideal A) : Q ∈ parts A I ↔ Q ∈ I.minimalPrimes := by
  simp [parts]

variable {K τ : Type*} [Field K] [Infinite K] [Algebra K A] [IsNoetherianRing A]

/-- Geometric information held fixed throughout the descent. For weighted
applications, `degree P` is the degree of the full power-map preimage of `P`. -/
structure Data (A τ : Type*) [CommRing A] where
  dim : Ideal A → ℕ
  degree : Ideal A → ℕ
  dim_lt : ∀ ⦃P Q : Ideal A⦄, P.IsPrime → Q.IsPrime → P < Q → dim Q < dim P
  degree_pos : ∀ P : Ideal A, P.IsPrime → 0 < degree P
  sample : τ → Ideal A
  prime : ∀ z, (sample z).IsPrime
  /-- A level-dependent bound on the degree of equations defining this system. -/
  legal : ℕ → Ideal A → Prop
  invariant : Ideal A → Prop

/-- A node contains only samples for which the tracked component truly can be
cut locally. Other siblings may remain larger or nonreduced elsewhere. -/
structure Node (c : Data A τ) where
  sys : Ideal A
  comp : Ideal A
  isolated : comp ∈ sys.minimalPrimes
  valid : c.legal (c.dim comp) sys
  bag : Finset τ
  owns : ∀ z ∈ bag, Owns c.dim sys comp (c.sample z)

/-- Data supplied by approximate separation and conormal generation at a
noninvariant component. The subspace typically is low-degree equations of
`comp` plus the span of one nonzero transverse derivative. -/
structure CutBundle (K : Type*) [Field K] [Algebra K A]
    (c : Data A τ) (N : Node c) (budget D : ℕ) where
  alternatives : Finset (Ideal A)
  siblings : ∀ Q ∈ alternatives, Q ∈ N.sys.minimalPrimes ∧ c.dim Q = c.dim N.comp
  parent_not : N.comp ∉ alternatives
  redir_cost : 2 * (∑ Q ∈ alternatives, c.degree Q) ≤ c.degree N.comp
  equations : Submodule K A
  vanishes : ∀ g ∈ equations, ∀ z ∈ N.bag, g ∈ c.sample z
  escapes : ∀ Q ∈ N.sys.minimalPrimes, c.dim Q = c.dim N.comp →
    Q ∉ alternatives → ∃ w ∈ equations, w ∉ Q
  preserves : ∀ h ∈ equations, h ∉ N.comp →
    c.legal (c.dim N.comp - 1) (cut N.sys h)
  pure : ∀ h ∈ equations, h ∉ N.comp →
    ∀ Q ∈ (cut N.comp h).minimalPrimes, c.dim Q + 1 = c.dim N.comp
  cut_cost : ∀ h ∈ equations, h ∉ N.comp →
    ∑ Q ∈ parts A (cut N.comp h), c.degree Q ≤ budget * D * c.degree N.comp

/-- A *single* cutting equation for all identical-dimension siblings which
were not redirected. This only requires finite linear avoidance. -/
theorem CutBundle.exists_cut {c : Data A τ} {N : Node c} {B D : ℕ} (b : CutBundle K c N B D) :
    ∃ h ∈ b.equations, ∀ Q ∈ N.sys.minimalPrimes, c.dim Q = c.dim N.comp →
      Q ∉ b.alternatives → h ∉ Q := by
  classical
  let T := {Q : Ideal A | Q ∈ N.sys.minimalPrimes ∧ c.dim Q = c.dim N.comp ∧ Q ∉ b.alternatives}
  have hT : T.Finite := N.sys.finite_minimalPrimes_of_isNoetherianRing.subset fun Q hQ => hQ.1
  let := hT.fintype
  let V (q : T) : Submodule K b.equations := (q.val.restrictScalars K).comap b.equations.subtype
  have hV (q : T) : V q ≠ ⊤ := by
    obtain ⟨w,hw,hn⟩ := b.escapes q.val q.property.1 q.property.2.1 q.property.2.2
    intro h
    have : (⟨w,hw⟩ : b.equations) ∈ V q := h ▸ Submodule.mem_top
    exact hn this
  obtain ⟨w,hw⟩ := Submodule.exists_forall_notMem_of_forall_ne_top V hV
  exact ⟨w,w.property,fun Q hm hd hb => hw ⟨Q,hm,hd,hb⟩⟩


/-- A descendant with a smaller degree and the same dimension retains the
parent system and needs no extra polynomial equation. -/
private def siblingNode {c : Data A τ} (N : Node c) (Q : Ideal A)
    (hQ : Q ∈ N.sys.minimalPrimes) (hd : c.dim Q = c.dim N.comp) [DecidablePred fun z => Q ≤ c.sample z] :
    Node c where
  sys := N.sys
  comp := Q
  isolated := hQ
  valid := hd ▸ N.valid
  bag := N.bag.filter (fun z => Q ≤ c.sample z)
  owns z hz := ⟨(mem_filter.mp hz).2,fun T hT hTz => hd ▸ (N.owns z (mem_filter.mp hz).1).2 T hT hTz⟩

/-- Weighted-degree counting by branchwise descent. One power of `D` is
spent per drop of dimension. Redirections, although arbitrarily numerous,
consume at most half the degree on their level and do not increase `D`.
The factor `2B` per dimension is independent of the degrees of the individual
components and of the number of available siblings. -/
theorem bound_card (K : Type*) [Field K] [Infinite K] [Algebra K A] {c : Data A τ}
    (B D scale coeff : ℕ)
    (hinv : ∀ N : Node c, c.invariant N.comp →
       scale * N.bag.card ≤ coeff * D ^ c.dim N.comp * c.degree N.comp)
    (hcut : ∀ N : Node c, ¬ c.invariant N.comp → Nonempty (CutBundle K c N B D))
    (hB : 1 ≤ B) (N : Node c) :
    scale * N.bag.card ≤ coeff * (2 * B * D) ^ c.dim N.comp * c.degree N.comp := by
  classical
  let cost (r : ℕ) := coeff * (2 * B * D) ^ r
  suffices main : ∀ r e : ℕ, ∀ N : Node c, c.dim N.comp = r → c.degree N.comp = e →
      scale * N.bag.card ≤ cost r * e from main _ _ N rfl rfl
  intro r
  induction r using Nat.strong_induction_on with
  | h r recR =>
    intro e
    induction e using Nat.strong_induction_on with
    | h e recE =>
      intro N hdim hdeg
      by_cases ht : c.invariant N.comp
      · have hh := hinv N ht
        rw [hdim,hdeg] at hh
        exact hh.trans (by dsimp [cost]; gcongr; nlinarith)
      obtain ⟨b⟩ := hcut N ht
      obtain ⟨h,hW,hsim⟩ := b.exists_cut
      have hnot : h ∉ N.comp := hsim _ N.isolated rfl b.parent_not
      let alt (Q : Ideal A) := N.bag.filter fun z => Q ≤ c.sample z
      let rest := N.bag.filter fun z => ∀ Q ∈ b.alternatives, ¬ Q ≤ c.sample z
      let child (Q : Ideal A) := rest.filter fun z => Q ≤ c.sample z
      let kids := parts A (cut N.comp h)
      have hcost : 2 * (∑ Q ∈ b.alternatives, c.degree Q) ≤ e := hdeg ▸ b.redir_cost
      have halts (Q) (hQ : Q ∈ b.alternatives) :
          scale * (alt Q).card ≤ cost r * c.degree Q := by
        have hsib := b.siblings Q hQ
        let N' := siblingNode N Q hsib.1 hsib.2
        have dq := single_le_sum (f := c.degree) (fun _ _ => Nat.zero_le _) hQ
        have hp0 := c.degree_pos N.comp N.isolated.isPrime
        have hsm : c.degree Q < e := by omega
        exact recE _ hsm N' (hsib.2.trans hdim) rfl
      have hchildren (Q) (hQ : Q ∈ kids) :
          scale * (child Q).card ≤ cost (r-1) * c.degree Q := by
        have hi : Q ∈ (cut N.comp h).minimalPrimes := (mem_parts _ _).mp hQ
        have hdQ := b.pure h hW hnot Q hi
        have hrQ : c.dim Q = r-1 := by omega
        by_cases hn : (child Q).Nonempty
        · have howners z (hz : z ∈ child Q) :
              Q ∈ (cut N.sys h).minimalPrimes ∧ Owns c.dim (cut N.sys h) Q (c.sample z) := by
            have hmeta := mem_filter.mp (mem_filter.mp hz).1
            refine owns_section_child c.dim c.dim_lt N.isolated (N.owns z hmeta.1) ?_ hi
              (mem_filter.mp hz).2 hdQ
            intro X hX hXz hdX
            exact hsim X hX hdX (fun hb => hmeta.2 X hb hXz)
          let N' : Node c := {
            sys := cut N.sys h
            comp := Q
            isolated := (howners _ hn.choose_spec).1
            valid := by rw [hrQ, ← hdim]; exact b.preserves h hW hnot
            bag := child Q
            owns := fun z hz => (howners z hz).2 }
          exact recR (r-1) (by omega) _ N' hrQ rfl
        · simp [not_nonempty_iff_eq_empty.mp hn]
      have hcover : N.bag ⊆ b.alternatives.biUnion alt ∪ kids.biUnion child := by
        intro z hz
        by_cases hx : ∃ Q ∈ b.alternatives, Q ≤ c.sample z
        · obtain ⟨Q,hQ,hQz⟩ := hx
          exact mem_union_left _ (mem_biUnion.mpr ⟨Q,hQ,mem_filter.mpr ⟨hz,hQz⟩⟩)
        · have := c.prime z
          have hzP := (N.owns z hz).1
          have hz' : cut N.comp h ≤ c.sample z := sup_le hzP (Ideal.span_le.mpr <| by
            intro a ha
            exact (Set.mem_singleton_iff.mp ha).symm ▸ b.vanishes h hW z hz)
          obtain ⟨Q,hQ,hQz⟩ := Ideal.exists_minimalPrimes_le hz'
          apply mem_union_right _ (mem_biUnion.mpr ⟨Q,(mem_parts _ _).mpr hQ,?_⟩)
          exact mem_filter.mpr ⟨mem_filter.mpr ⟨hz,fun X hX hXz => hx ⟨X,hX,hXz⟩⟩,hQz⟩
      have htotal : N.bag.card ≤ (∑ Q ∈ b.alternatives, (alt Q).card) + ∑ Q ∈ kids, (child Q).card :=
        (card_le_card hcover).trans ((card_union_le _ _).trans (Nat.add_le_add card_biUnion_le card_biUnion_le))
      have ha : 2 * (∑ Q ∈ b.alternatives, scale * (alt Q).card) ≤ cost r * e := calc
        _ ≤ 2 * (∑ Q ∈ b.alternatives, cost r * c.degree Q) := Nat.mul_le_mul_left _ (sum_le_sum halts)
        _ = cost r * (2 * ∑ Q ∈ b.alternatives, c.degree Q) := by rw [← mul_sum]; ring
        _ ≤ _ := Nat.mul_le_mul_left _ hcost
      have hc : 2 * (∑ Q ∈ kids, scale * (child Q).card) ≤ cost r * e := by
        cases r with
        | zero =>
          have hk : kids = ∅ := by
            apply eq_empty_iff_forall_notMem.mpr
            intro Q hQ
            have := b.pure h hW hnot Q ((mem_parts _ _).mp hQ)
            omega
          simp [hk]
        | succ t =>
          have hkc := b.cut_cost h hW hnot
          rw [hdeg] at hkc
          calc
            _ ≤ 2 * (∑ Q ∈ kids, cost t * c.degree Q) := Nat.mul_le_mul_left _ (sum_le_sum hchildren)
            _ = 2 * cost t * (∑ Q ∈ kids, c.degree Q) := by rw [← mul_sum]; ring
            _ ≤ 2 * cost t * (B * D * e) := Nat.mul_le_mul_left _ hkc
            _ = _ := by simp [cost, pow_succ]; ring
      have hscaled := Nat.mul_le_mul_left scale htotal
      rw [Nat.mul_add, Finset.mul_sum, Finset.mul_sum] at hscaled
      omega

end Erdos1083.ComponentDescent
