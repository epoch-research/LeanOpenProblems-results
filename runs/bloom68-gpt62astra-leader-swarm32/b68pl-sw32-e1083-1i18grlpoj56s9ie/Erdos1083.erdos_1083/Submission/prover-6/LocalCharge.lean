import Submission.DistanceEstimateImports
import Submission.QuaternionMotions
import Submission.KummerFrameCut
import Submission.ReducedUnion

/-! # Local Charge and its supporting estimates -/

section File_ComponentDescent
/-  # Descent on isolated components, with redirection across their intersections -/
namespace Erdos1083.ComponentDescent
open Finset
variable {A : Type*} [CommRing A]
abbrev cut (I : Ideal A) (h : A) : Ideal A := I ⊔ Ideal.span {h}
def Owns (dim : Ideal A → ℕ) (I P L : Ideal A) : Prop :=
  P ≤ L ∧ ∀ Q ∈ I.minimalPrimes, Q ≤ L → dim Q ≤ dim P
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
noncomputable def parts [IsNoetherianRing A] (I : Ideal A) : Finset (Ideal A) :=
  (I.finite_minimalPrimes_of_isNoetherianRing A).toFinset
@[simp] lemma mem_parts [IsNoetherianRing A] (I Q : Ideal A) : Q ∈ parts A I ↔ Q ∈ I.minimalPrimes := by
  simp [parts]
variable {K τ : Type*} [Field K] [Infinite K] [Algebra K A] [IsNoetherianRing A]
structure Data (A τ : Type*) [CommRing A] where
  dim : Ideal A → ℕ
  degree : Ideal A → ℕ
  dim_lt : ∀ ⦃P Q : Ideal A⦄, P.IsPrime → Q.IsPrime → P < Q → dim Q < dim P
  degree_pos : ∀ P : Ideal A, P.IsPrime → 0 < degree P
  sample : τ → Ideal A
  prime : ∀ z, (sample z).IsPrime
  legal : ℕ → Ideal A → Prop
  invariant : Ideal A → Prop
structure Node (c : Data A τ) where
  sys : Ideal A
  comp : Ideal A
  isolated : comp ∈ sys.minimalPrimes
  valid : c.legal (c.dim comp) sys
  bag : Finset τ
  owns : ∀ z ∈ bag, Owns c.dim sys comp (c.sample z)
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
private def siblingNode {c : Data A τ} (N : Node c) (Q : Ideal A)
    (hQ : Q ∈ N.sys.minimalPrimes) (hd : c.dim Q = c.dim N.comp) [DecidablePred fun z => Q ≤ c.sample z] :
    Node c where
  sys := N.sys
  comp := Q
  isolated := hQ
  valid := hd ▸ N.valid
  bag := N.bag.filter (fun z => Q ≤ c.sample z)
  owns z hz := ⟨(mem_filter.mp hz).2,fun T hT hTz => hd ▸ (N.owns z (mem_filter.mp hz).1).2 T hT hTz⟩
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
end File_ComponentDescent

section File_WeightedDescent
/-  # Weighted descent with a concrete linear filtration -/
namespace Erdos1083.WeightedDescent
open Finset MvPolynomial ComponentDescent
variable {K A σ τ : Type*} [Field K] [CommRing A] [Algebra K A]
variable (κ : A →ₐ[K] MvPolynomial σ K)
noncomputable def window (L : ℕ) : Submodule K A := (restrictTotalDegree σ K L).comap κ.toLinearMap
@[simp] theorem mem_window (L : ℕ) (f : A) : f ∈ window κ L ↔ (κ f).totalDegree ≤ L :=
  mem_restrictTotalDegree ..
def Presented (L : ℕ) (I : Ideal A) : Prop :=
  ∃ E : Finset A, Ideal.span (E : Set A) = I ∧ ∀ f ∈ E, (κ f).totalDegree ≤ L
lemma Presented.mono {I : Ideal A} {a b : ℕ} (hi : Presented κ a I) (h : a ≤ b) :
    Presented κ b I := by
  obtain ⟨E,he,hv⟩ := hi
  exact ⟨E,he,fun f hf => (hv f hf).trans h⟩
lemma Presented.cut {I : Ideal A} {L : ℕ} (hi : Presented κ L I) {h : A}
    (hh : (κ h).totalDegree ≤ L) : Presented κ L (ComponentDescent.cut I h) := by
  classical
  obtain ⟨E,rfl,hE⟩ := hi
  refine ⟨insert h E,?_,?_⟩
  · simp [Ideal.span_insert, ComponentDescent.cut, sup_comm]
  · intro f hf
    rcases mem_insert.mp hf with rfl|hv
    · exact hh
    · exact hE _ hv
variable [IsNoetherianRing A]
noncomputable def alternatives (dim : Ideal A → ℕ) (I P : Ideal A) (L : ℕ) : Finset (Ideal A) := by
  classical
  exact (parts A I).filter fun Q => Q ≠ P ∧ dim Q = dim P ∧
    ∀ f ∈ window κ L, f ∈ P → f ∈ Q
@[simp] theorem mem_alternatives (dim : Ideal A → ℕ) (I P : Ideal A) (L : ℕ) (Q : Ideal A) :
    Q ∈ alternatives κ dim I P L ↔ Q ∈ I.minimalPrimes ∧ Q ≠ P ∧ dim Q = dim P ∧
        ∀ f ∈ window κ L, f ∈ P → f ∈ Q := by
  classical
  simp [alternatives]
structure Geometry (κ : A →ₐ[K] MvPolynomial σ K) where
  dim : Ideal A → ℕ
  deg : Ideal A → ℕ
  strict : ∀ ⦃P Q : Ideal A⦄, P.IsPrime → Q.IsPrime → P < Q → dim Q < dim P
  positive : ∀ P : Ideal A, P.IsPrime → 0 < deg P
  ambient : ℕ
  dim_le : ∀ P : Ideal A, P.IsPrime → dim P ≤ ambient
  section_dim : ∀ ⦃P : Ideal A⦄, P.IsPrime → ∀ ⦃f : A⦄, f ∉ P → ∀ ⦃Q : Ideal A⦄,
    Q ∈ (ComponentDescent.cut P f).minimalPrimes → dim Q + 1 = dim P
  section_deg : ∀ ⦃P : Ideal A⦄, P.IsPrime → ∀ ⦃f : A⦄, f ∉ P →
    ∑ Q ∈ parts A (ComponentDescent.cut P f), deg Q ≤ (κ f).totalDegree * deg P
structure Samples (A τ : Type*) [CommRing A] where
  ideal : τ → Ideal A
  prime : ∀ z, (ideal z).IsPrime
  horizontal : Ideal A → Prop
  fixed : ∀ z, horizontal (ideal z)
def level (s G D r : ℕ) : ℕ := G ^ (s-r) * D
private lemma level_le (s G D r : ℕ) (hg : 1 ≤ G) : level s G D r ≤ G^s * D :=
  Nat.mul_le_mul_right D (Nat.pow_le_pow_right hg (Nat.sub_le ..))
private lemma level_succ {s G D r : ℕ} (hr : 0 < r) (hs : r ≤ s) :
    level s G D (r-1) = G * level s G D r := by
  unfold level
  rw [show s - (r - 1) = (s-r)+1 from by omega, pow_succ]
  ring
lemma dim_pos_of_nonhorizontal (γ : Geometry κ) (s : Samples A τ) {P : Ideal A}
    (hP : P.IsPrime) (hX : ¬ s.horizontal P) (z : τ) (hz : P ≤ s.ideal z) : 0 < γ.dim P := by
  have hs : P < s.ideal z := hz.lt_of_ne fun he => hX (he ▸ s.fixed z)
  exact (Nat.zero_le _).trans_lt (γ.strict hP (s.prime z) hs)
def model (γ : Geometry κ) (s : Samples A τ) (seed : Ideal A) (G D : ℕ) : Data A τ where
  dim := γ.dim
  degree := γ.deg
  dim_lt := γ.strict
  degree_pos := γ.positive
  sample := s.ideal
  prime := s.prime
  legal r I := seed ≤ I ∧ Presented κ (level γ.ambient G D r) I
  invariant P := s.horizontal P ∨ ∀ z : τ, ¬ P ≤ s.ideal z
structure Certificates (γ : Geometry κ) (s : Samples A τ) (G D : ℕ) : Prop where
  redirects : ∀ {I P : Ideal A}, P ∈ I.minimalPrimes → ∀ {L : ℕ},
    D ≤ L → Presented κ L I → (∃ z, P ≤ s.ideal z) →
      2 * (∑ Q ∈ alternatives κ γ.dim I P (G*L), γ.deg Q) ≤ γ.deg P
  transverse : ∀ {I P : Ideal A}, P ∈ I.minimalPrimes → ∀ {L : ℕ},
    D ≤ L → Presented κ L I → ¬ s.horizontal P → (∃ z, P ≤ s.ideal z) →
      ∃ h ∈ window κ (G*L), h ∉ P ∧ ∀ z, P ≤ s.ideal z → h ∈ s.ideal z
theorem Certificates.bundle (γ : Geometry κ) (s : Samples A τ) {G D : ℕ} (hg : 1 ≤ G)
    (cc : Certificates κ γ s G D) (seed : Ideal A) (N : Node (model κ γ s seed G D))
    (hn : ¬ (model κ γ s seed G D).invariant N.comp) :
    Nonempty (CutBundle K (model κ γ s seed G D) N (G^(γ.ambient+1)) D) := by
  classical
  change ¬ (s.horizontal N.comp ∨ ∀ z, ¬ N.comp ≤ s.ideal z) at hn
  obtain ⟨hnh,hpoint⟩ := not_or.mp hn
  push Not at hpoint
  let L := level γ.ambient G D (γ.dim N.comp)
  have hpres : Presented κ L N.sys := N.valid.2
  have hbase : D ≤ L := Nat.le_mul_of_pos_left D (pow_pos hg _)
  let T := alternatives κ γ.dim N.sys N.comp (G*L)
  let W := window κ (G*L) ⊓ ⨅ z : N.bag, ((s.ideal z).restrictScalars K)
  have hW (f : A) : f ∈ W ↔ f ∈ window κ (G*L) ∧ ∀ z ∈ N.bag, f ∈ s.ideal z := by
    simp [W, Submodule.mem_inf, Submodule.mem_iInf]
  obtain ⟨f,hf,hfP,hfx⟩ := cc.transverse N.isolated hbase hpres hnh hpoint
  have hdn := dim_pos_of_nonhorizontal κ γ s N.isolated.isPrime hnh hpoint.choose hpoint.choose_spec
  have hscale : G*L ≤ G^(γ.ambient+1) * D := calc
    _ ≤ G * (G ^ γ.ambient * D) := Nat.mul_le_mul_left _ (level_le _ _ _ _ hg)
    _ = _ := by rw [pow_succ]; ring
  refine ⟨{
    alternatives := T
    siblings := ?_
    parent_not := ?_
    redir_cost := cc.redirects N.isolated hbase hpres hpoint
    equations := W
    vanishes := fun _ hh => ((hW _).1 hh).2
    escapes := ?_
    preserves := ?_
    pure := fun _ _ hn _ hm => γ.section_dim N.isolated.isPrime hn hm
    cut_cost := fun h hh hn => (γ.section_deg N.isolated.isPrime hn).trans
      (Nat.mul_le_mul_right _ (((mem_window ..).1 ((hW h).1 hh).1).trans hscale))}⟩
  · intro Q hQ
    have hx := (mem_alternatives ..).1 hQ
    exact ⟨hx.1,hx.2.2.1⟩
  · intro h
    exact ((mem_alternatives ..).1 h).2.1 rfl
  · intro Q hQ hd hb
    by_cases he : Q = N.comp
    · subst Q
      exact ⟨f,(hW f).2 ⟨hf,fun z hz => hfx z (N.owns z hz).1⟩,hfP⟩
    · have : ¬ (∀ g ∈ window κ (G*L), g ∈ N.comp → g ∈ Q) := fun hh =>
        hb ((mem_alternatives ..).2 ⟨hQ,he,hd,hh⟩)
      push Not at this
      obtain ⟨g,hg',hgP,hgQ⟩ := this
      exact ⟨g,(hW g).2 ⟨hg',fun z hz => (N.owns z hz).1 hgP⟩,hgQ⟩
  · intro h hh _
    refine ⟨N.valid.1.trans le_sup_left,?_⟩
    change Presented κ (level γ.ambient G D (γ.dim N.comp-1)) _
    rw [level_succ hdn (γ.dim_le _ N.isolated.isPrime)]
    exact ((hpres.mono κ (Nat.le_mul_of_pos_left _ hg)).cut κ ((mem_window ..).1 <| ((hW h).1 hh).1))
theorem charge [Infinite K] (γ : Geometry κ) (s : Samples A τ) (seed : Ideal A)
    {G D M coeff : ℕ} (hg : 1 ≤ G) (cc : Certificates κ γ s G D)
    (ht : ∀ P : Ideal A, P.IsPrime → seed ≤ P → s.horizontal P → ∀ U : Finset τ,
      (∀ z ∈ U, P ≤ s.ideal z) → M * U.card ≤ coeff * D ^ γ.dim P * γ.deg P)
    {I P : Ideal A} (hPI : P ∈ I.minimalPrimes) (hseed : seed ≤ I)
    (hI : Presented κ (level γ.ambient G D (γ.dim P)) I) (E : Finset τ)
    (hown : ∀ z ∈ E, Owns γ.dim I P (s.ideal z)) :
    M * E.card ≤ coeff * (2 * G^(γ.ambient+1)) ^ γ.ambient * γ.deg P * D ^ γ.dim P := by
  let N : Node (model κ γ s seed G D) := ⟨I,P,hPI,⟨hseed,hI⟩,E,hown⟩
  have hterm (N' : Node (model κ γ s seed G D)) (hh : (model κ γ s seed G D).invariant N'.comp) :
      M * N'.bag.card ≤ coeff * D ^ γ.dim N'.comp * γ.deg N'.comp := by
    obtain h | h := hh
    · exact ht _ N'.isolated.isPrime (N'.valid.1.trans N'.isolated.le) h _ fun z hz => (N'.owns z hz).1
    · have he : N'.bag = ∅ := eq_empty_iff_forall_notMem.mpr fun z hz => h z (N'.owns z hz).1
      simp [he]
  have hB : 1 ≤ G^(γ.ambient+1) := one_le_pow_of_one_le' hg _
  have h := ComponentDescent.bound_card K (G^(γ.ambient+1)) D M coeff hterm
    (cc.bundle κ γ s hg seed) hB N
  change M * E.card ≤ coeff * (2 * G^(γ.ambient+1) * D) ^ γ.dim P * γ.deg P at h
  rw [mul_pow] at h
  have hpow := Nat.pow_le_pow_right (n := 2 * G^(γ.ambient+1)) (by omega) (γ.dim_le _ hPI.isPrime)
  exact h.trans (by calc
    _ ≤ coeff * ((2 * G^(γ.ambient+1)) ^ γ.ambient * D ^ γ.dim P) * γ.deg P := by gcongr
    _ = _ := by ring)
end Erdos1083.WeightedDescent
end File_WeightedDescent

section File_ProjectedCharge
/-  # Recovering evaluation rank from weighted horizontal sections -/
namespace Erdos1083.ProjectedCharge
open MvPolynomial Finset Hilbert BaseSupport WeightedDescent ComponentDescent
variable {K A σ υ τ B : Type*} [Field K] [CommRing A] [Algebra K A] [IsNoetherianRing A]
variable (κ : A →ₐ[K] MvPolynomial σ K) (γ : Geometry κ)
local notation "V" => MvPolynomial υ K
structure Cylinder (j : V →ₐ[K] A) where
  dim : Ideal V → ℕ
  deg : Ideal V → ℕ
  hidden : ℕ
  light : ∀ f : V, (κ (j f)).totalDegree ≤ f.totalDegree
  minpr : ∀ I : Ideal V, ∀ R : Ideal A, R ∈ (I.map j).minimalPrimes ↔
    ∃ P ∈ I.minimalPrimes, R = P.map j
  free_dim : ∀ P : Ideal V, P.IsPrime → γ.dim (P.map j) = dim P + hidden
  free_deg : ∀ P : Ideal V, P.IsPrime → γ.deg (P.map j) ≤ deg P
  dim_le : ∀ P : Ideal V, P.IsPrime → dim P ≤ Nat.card υ
def Charged {j : V →ₐ[K] A} (cy : Cylinder κ γ j) (s : Samples A τ) (D M b : ℕ) : Prop :=
  ∀ P : Ideal A, P.IsPrime → (∃ f : V, f ≠ 0 ∧ j f ∈ P) → s.horizontal P → ∀ U : Finset τ,
    (∀ z ∈ U, P ≤ s.ideal z) → (D^cy.hidden * M) * U.card ≤ b * D ^ γ.dim P * γ.deg P
lemma presented_cylinder [Fintype υ] [CommRing B] [Algebra K B] {j : V →ₐ[K] A} (cy : Cylinder κ γ j)
    (φ : V →ₐ[K] B) (D : ℕ) : Presented κ D ((baseIdeal φ D).map j) := by
  classical
  obtain ⟨E,hE,he⟩ := baseIdeal_generators φ D
  refine ⟨E.image j,by rw [he, Ideal.map_span, coe_image],?_⟩
  intro f hf
  obtain ⟨g,hg,rfl⟩ := mem_image.mp hf
  exact (cy.light g).trans (hE g hg).1
lemma owns_cylinder {j : V →ₐ[K] A} (cy : Cylinder κ γ j) (s : Samples A τ)
    {I P : Ideal V} (hP : P ∈ I.minimalPrimes) (E : Finset τ) {z : τ}
    (hz : z ∈ eligible I cy.dim E (fun z => (s.ideal z).comap j) P) :
    Owns γ.dim (I.map j) (P.map j) (s.ideal z) := by
  obtain ⟨_,hzP,hbig⟩ := (mem_eligible ..).1 hz
  refine ⟨Ideal.map_le_iff_le_comap.mpr hzP,?_⟩
  intro R hR hzR
  obtain ⟨Q,hQ,rfl⟩ := (cy.minpr _ _).1 hR
  rw [cy.free_dim _ hQ.isPrime, cy.free_dim _ hP.isPrime]
  exact Nat.add_le_add_right (hbig _ hQ (Ideal.map_le_iff_le_comap.mp hzR)) _
def fee (d G : ℕ) : ℕ := (2*G^(d+1))^d
def rankFee (a G d C b : ℕ) : ℕ := b * fee a G * (d+1) * d.factorial * (C*(d+1)+1)^d
def FiberEstimate [Fintype υ] {j : V →ₐ[K] A} (cy : Cylinder κ γ j) (I : Ideal V) (C D : ℕ) : Prop :=
  ∀ r ≤ Fintype.card υ, (∑ P ∈ components I with cy.dim P = r, cy.deg P) * (D+r).choose r ≤
    imageHilbert (Ideal.Quotient.mkₐ K I) (C*D)
theorem rank_of_wall [Fintype υ] [Infinite K] [CommRing B] [Algebra K B] {j : V →ₐ[K] A}
    (cy : Cylinder κ γ j) (s : Samples A τ)
    {G D b M C : ℕ} (hg : 1 ≤ G) (hd : 0 < D) (cc : Certificates κ γ s G D)
    (ht : Charged κ γ cy s D M b) (φ : V →ₐ[K] B) (E : Finset τ)
    (hker : ∀ z ∈ E, RingHom.ker φ ≤ (s.ideal z).comap j)
    (hfib : FiberEstimate κ γ cy (baseIdeal φ D) C D)
    (hwall : ∃ f : V, f ≠ 0 ∧ f ∈ baseIdeal φ D) :
    E.card * M ≤ rankFee γ.ambient G (Fintype.card υ) C b * imageHilbert φ D := by
  classical
  let I := baseIdeal φ D
  let m (z : τ) := (s.ideal z).comap j
  have hs (z : τ) : (m z).IsPrime := by
    let := s.prime z
    exact Ideal.comap_isPrime _ _
  have hterm (P : Ideal A) (hp : P.IsPrime) (hm : I.map j ≤ P) :=
    ht P hp (by obtain ⟨f,hf,h⟩ := hwall; exact ⟨f,hf,Ideal.map_le_iff_le_comap.mp hm h⟩)
  have hocc (P : Ideal V) (hP : P ∈ components I) :
      (eligible I cy.dim E m P).card * M ≤ b * fee γ.ambient G * (cy.deg P * D^cy.dim P) := by
    have hi := (mem_components I P).mp hP
    have hr : P.map j ∈ (I.map j).minimalPrimes := (cy.minpr _ _).mpr ⟨P,hi,rfl⟩
    let U := eligible I cy.dim E m P
    have hh := charge κ γ s (I.map j) hg cc hterm hr le_rfl
      ((presented_cylinder κ γ cy φ D).mono κ (Nat.le_mul_of_pos_left _ (Nat.pow_pos hg))) U
      (fun _ hz => owns_cylinder κ γ cy s hi E hz)
    rw [cy.free_dim P hi.isPrime, pow_add D (cy.dim P) cy.hidden] at hh
    apply Nat.le_of_mul_le_mul_left (c := D^cy.hidden) _ (Nat.pow_pos hd)
    calc
      D^cy.hidden * (U.card*M) = (D^cy.hidden * M) * U.card := by ring
      _ ≤ _ := hh
      _ ≤ b * fee γ.ambient G * cy.deg P * (D^cy.dim P * D^cy.hidden) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (cy.free_deg _ hi.isPrime))
      _ = _ := by ring
  exact base_rank_bound φ D C (Fintype.card υ) (b * fee γ.ambient G) M cy.dim cy.deg E m
    (fun z _ => hs z) hker (fun P hp => (cy.dim_le P ((mem_components I P).mp hp).isPrime).trans_eq
      (Nat.card_eq_fintype_card)) hfib hocc
section Full
variable [Fintype υ] [CommRing B] [Algebra K B]
theorem hilbert_of_no_wall (φ : V →ₐ[K] B) (D : ℕ)
    (hh : ¬ ∃ f : V, f ≠ 0 ∧ f ∈ baseIdeal φ D) :
    imageHilbert φ D = (D + Fintype.card υ).choose (Fintype.card υ) := by
  let f := φ.toLinearMap.domRestrict (restrictTotalDegree υ K D)
  have hinj : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    apply Subtype.ext
    by_contra hne
    exact hh ⟨_,hne,(mem_baseIdeal_iff φ ((mem_restrictTotalDegree ..).1 x.property)).mpr hx⟩
  change Module.finrank K ((restrictTotalDegree υ K D).map φ.toLinearMap) = _
  rw [← LinearMap.range_domRestrict, LinearMap.finrank_range_of_inj hinj,
    FiberRank.finrank_restrictTotalDegree, Nat.add_comm (Fintype.card υ) D, Nat.choose_symm_add]
theorem hilbert_le_ambient (φ : V →ₐ[K] B) (D : ℕ) :
    imageHilbert φ D ≤ (D + Fintype.card υ).choose (Fintype.card υ) := by
  calc
    _ ≤ Module.finrank K (restrictTotalDegree υ K D) := Submodule.finrank_map_le ..
    _ = _ := by rw [FiberRank.finrank_restrictTotalDegree, Nat.add_comm (Fintype.card υ) D, Nat.choose_symm_add]
end Full
theorem rank [Fintype υ] [Infinite K] [CommRing B] [Algebra K B] {j : V →ₐ[K] A}
    (cy : Cylinder κ γ j) (s : Samples A τ) {G D b M C b₀ : ℕ} (hg : 1 ≤ G) (hd : 0 < D)
    (cc : Certificates κ γ s G D) (ht : Charged κ γ cy s D M b) (φ : V →ₐ[K] B) (E : Finset τ)
    (hker : ∀ z ∈ E, RingHom.ker φ ≤ (s.ideal z).comap j)
    (hfib : FiberEstimate κ γ cy (baseIdeal φ D) C D)
    (hsize : E.card * M ≤ b₀ * D^(Fintype.card υ)) :
    E.card * M ≤ max (rankFee γ.ambient G (Fintype.card υ) C b) (b₀ * (Fintype.card υ).factorial) *
      imageHilbert φ D := by
  by_cases hw : ∃ f : V, f ≠ 0 ∧ f ∈ baseIdeal φ D
  · exact (rank_of_wall κ γ cy s hg hd cc ht φ E hker hfib hw).trans (Nat.mul_le_mul_right _ (le_max_left ..))
  · rw [hilbert_of_no_wall φ D hw]
    apply (hsize.trans (Nat.mul_le_mul_left _ (pow_le_fac_choose _ _))).trans
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (le_max_right ..)
theorem angular [Fintype υ] [Infinite K] [CommRing B] [Algebra K B] {j : V →ₐ[K] A}
    (cy : Cylinder κ γ j) (s : Samples A τ) {G D b C : ℕ} (hg : 1 ≤ G) (hd : 0 < D)
    (hv : 0 < Fintype.card υ) (cc : Certificates κ γ s G D) (ht : Charged κ γ cy s D D b)
    (φ : V →ₐ[K] B) (E : Finset τ) (hker : ∀ z ∈ E, RingHom.ker φ ≤ (s.ideal z).comap j)
    (hfib : FiberEstimate κ γ cy (baseIdeal φ D) C D)
    {F : V} (hn : F ≠ 0) (hF : F.totalDegree ≤ D) (hw : φ F = 0) :
    E.card ≤ rankFee γ.ambient G (Fintype.card υ) C b * (Fintype.card υ + 1)^(Fintype.card υ) *
      D^(Fintype.card υ - 1) := by
  let d := Fintype.card υ
  let c := rankFee γ.ambient G d C b
  have hr := rank_of_wall κ γ cy s hg hd cc ht φ E hker hfib
    ⟨F,hn,(mem_baseIdeal_iff φ hF).2 hw⟩
  apply Nat.le_of_mul_le_mul_right (c := D) _ hd
  calc
    E.card * D ≤ c * imageHilbert φ D := hr
    _ ≤ c * (D+d).choose d := Nat.mul_le_mul_left _ (hilbert_le_ambient ..)
    _ ≤ c * (D+d)^d := Nat.mul_le_mul_left _ (Nat.choose_le_pow ..)
    _ ≤ c * ((d+1)*D)^d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by nlinarith) _)
    _ = c * (d+1)^d * D^(d-1) * D := by
      rw [mul_pow, show D^d = D^(d-1) * D by rw [← pow_succ]; congr 1; dsimp [d]; omega]; ring
end Erdos1083.ProjectedCharge
end File_ProjectedCharge

section File_FamilyCharge
/-  # Passing the ordinary isolated-family estimate to the projected rank theorem -/
namespace Erdos1083.ProjectedCharge
open MvPolynomial Finset Hilbert BaseSupport WeightedDescent
variable {K σ ν τ υ A B : Type*} [Field K] [Fintype υ]
local notation "V" => MvPolynomial υ K
def IsolatedFamilyLower (I : Ideal V) (L : ℕ) : Prop :=
  ∀ (U : Finset (Ideal V)) (r n : ℕ), (∀ q ∈ U, q ∈ I.minimalPrimes ∧ Affine.dim K q = r) →
    (∑ q ∈ U, Affine.degree q) * (n+r).choose r ≤
      Erdos1083.BezoutCut.hilb (⨅ q : U, q.val) (Fintype.card υ * L + n)
lemma hilb_anti_left {I J : Ideal V} (h : I ≤ J) (T : ℕ) : BezoutCut.hilb J T ≤ BezoutCut.hilb I T := by
  apply imageHilbert_le_of_ker_le (Ideal.Quotient.mkₐ K I) (Ideal.Quotient.mkₐ K J)
  intro f _ hf
  exact (Ideal.Quotient.eq_zero_iff_mem).2 (h ((Ideal.Quotient.eq_zero_iff_mem).1 hf))
variable [CommRing A] [Algebra K A] [IsNoetherianRing A]
variable (κ : A →ₐ[K] MvPolynomial σ K) (γ : Geometry κ) {j : MvPolynomial υ K →ₐ[K] A}
variable (cy : Cylinder κ γ j)
theorem fiberEstimate_of_familyLower (hdim : cy.dim = Affine.dim K) (hdeg : cy.deg = Affine.degree)
    (I : Ideal V) (D : ℕ) (h : IsolatedFamilyLower I D) : FiberEstimate κ γ cy I (Fintype.card υ + 1) D := by
  classical
  intro r _
  let U := (components I).filter fun P => cy.dim P = r
  have hu (q) (hq : q ∈ U) : q ∈ I.minimalPrimes ∧ Affine.dim K q = r :=
    ⟨(mem_components I q).1 (mem_filter.1 hq).1,hdim ▸ (mem_filter.1 hq).2⟩
  have hh := h U r D hu
  have hle : I ≤ ⨅ q : U, q.val := le_iInf fun q => (hu _ q.property).1.le
  change (∑ q ∈ U, cy.deg q) * (D+r).choose r ≤ BezoutCut.hilb I ((Fintype.card υ+1)*D)
  rw [hdeg, Nat.add_one_mul]
  exact hh.trans (hilb_anti_left hle _)
theorem familyLower_of_presentation [CommRing B] [Algebra K B]
    (φ : V →ₐ[K] B) (D : ℕ)
    (fam : ∀ T : Finset V, (∀ f ∈ T, f.totalDegree ≤ D) →
      IsolatedFamilyLower (Ideal.span (T : Set V)) D) : IsolatedFamilyLower (baseIdeal φ D) D := by
  obtain ⟨T,hT,heq⟩ := baseIdeal_generators φ D
  rw [heq]
  exact fam T (fun f hf => (hT f hf).1)
end Erdos1083.ProjectedCharge
end File_FamilyCharge

section File_Cylinder
/-  # Cylinders over affine polynomial ideals -/
namespace Erdos1083.Cylinder
open MvPolynomial Function
variable {σ τ K A : Type*} [Field K] [CommRing A] [Algebra K A]
noncomputable def unfoldVars (σ τ K : Type*) [CommRing K] : MvPolynomial (σ ⊕ τ) K ≃ₐ[K]
    MvPolynomial τ (MvPolynomial σ K) :=
  (renameEquiv K (Equiv.sumComm σ τ)).trans (sumAlgEquiv K τ σ)
@[simp] lemma unfoldVars_Xl (i : σ) : unfoldVars σ τ K (X (.inl i)) = C (X i) := by
  simp [unfoldVars, renameEquiv_apply]
@[simp] lemma unfoldVars_Xr (i : τ) : unfoldVars σ τ K (X (.inr i)) = X i := by
  simp [unfoldVars, renameEquiv_apply]
@[simp] lemma unfoldVars_C (c : K) : unfoldVars σ τ K (C c) = C (C c) := by
  simp [unfoldVars, renameEquiv_apply]
lemma unfoldVars_rename (p : MvPolynomial σ K) :
    unfoldVars σ τ K (rename Sum.inl p) = C p := by
  induction p using MvPolynomial.induction_on with
  | C => simp
  | add f g hf hg => simp [hf,hg]
  | mul_X f i hf => simp [hf]
noncomputable def extend (τ : Type*) (φ : MvPolynomial σ K →ₐ[K] A) :
    MvPolynomial (σ ⊕ τ) K →ₐ[K] MvPolynomial τ A :=
  (MvPolynomial.mapAlgHom φ).comp (unfoldVars σ τ K).toAlgHom
noncomputable def cylinder (τ : Type*) (I : Ideal (MvPolynomial σ K)) :
    Ideal (MvPolynomial (σ ⊕ τ) K) := I.map (rename Sum.inl).toRingHom
@[simp] lemma extend_rename (φ : MvPolynomial σ K →ₐ[K] A) (p : MvPolynomial σ K) :
    extend τ φ (rename Sum.inl p) = C (φ p) := by simp [extend,unfoldVars_rename]
lemma ker_extend (φ : MvPolynomial σ K →ₐ[K] A) :
    RingHom.ker (extend τ φ) = cylinder τ (RingHom.ker φ) := by
  let e := unfoldVars σ τ K
  have hcomp : e.symm.toRingHom.comp (C : MvPolynomial σ K →+* MvPolynomial τ (MvPolynomial σ K)) =
      (rename (Sum.inl : σ → σ ⊕ τ)).toRingHom := by
    apply RingHom.ext; intro p
    apply e.injective
    change e (e.symm (C p)) = e (rename Sum.inl p)
    rw [e.apply_symm_apply, unfoldVars_rename]
  change RingHom.ker ((MvPolynomial.mapAlgHom (σ := τ) φ).toRingHom.comp e.toRingHom) = _
  rw [← RingHom.comap_ker]
  have hh := MvPolynomial.ker_mapAlgHom (σ := τ) φ
  change RingHom.ker (MvPolynomial.mapAlgHom (σ := τ) φ).toRingHom = _ at hh
  rw [hh]
  calc
    _ = ((RingHom.ker φ).map (C : _ →+* MvPolynomial τ (MvPolynomial σ K))).map e.symm.toRingHom :=
      Ideal.comap_symm e.symm.toRingEquiv
    _ = _ := by rw [Ideal.map_map,hcomp]; rfl
lemma ker_extend_mk (I : Ideal (MvPolynomial σ K)) :
    RingHom.ker (extend τ (Ideal.Quotient.mkₐ K I)) = cylinder τ I := by
  rw [ker_extend]
  change cylinder τ (RingHom.ker (Ideal.Quotient.mk I)) = _
  rw [Ideal.mk_ker]
noncomputable def quotientEquiv (I : Ideal (MvPolynomial σ K)) :
    (MvPolynomial (σ ⊕ τ) K ⧸ cylinder τ I) ≃ₐ[K] MvPolynomial τ (MvPolynomial σ K ⧸ I) :=
  (Ideal.quotientEquivAlgOfEq K (ker_extend_mk I).symm).trans <|
    Ideal.quotientKerAlgEquivOfSurjective (f := extend τ (Ideal.Quotient.mkₐ K I))
      ((MvPolynomial.map_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective).comp
        (unfoldVars σ τ K).surjective)
lemma prime_cylinder (I : Ideal (MvPolynomial σ K)) [I.IsPrime] : (cylinder τ I).IsPrime := by
  rw [← ker_extend_mk]; exact RingHom.ker_isPrime _
@[simp] lemma comap_cylinder (I : Ideal (MvPolynomial σ K)) :
    (cylinder τ I).comap (rename (Sum.inl : σ → σ ⊕ τ)).toRingHom = I := by
  ext p
  rw [← ker_extend_mk]
  change extend τ (Ideal.Quotient.mkₐ K I) (rename Sum.inl p) = 0 ↔ p ∈ I
  rw [extend_rename, C_eq_zero]
  exact Ideal.Quotient.eq_zero_iff_mem
lemma mem_minimalPrimes_iff (I : Ideal (MvPolynomial σ K)) (Q : Ideal (MvPolynomial (σ ⊕ τ) K)) :
    Q ∈ (cylinder τ I).minimalPrimes ↔ ∃ P ∈ I.minimalPrimes, cylinder τ P = Q := by
  let inc := (rename (R := K) (Sum.inl : σ → σ ⊕ τ)).toRingHom
  constructor
  · intro hQ
    have := hQ.isPrime
    have hh : I ≤ Q.comap inc := Ideal.map_le_iff_le_comap.mp hQ.le
    obtain ⟨P,hP,hPQ⟩ := Ideal.exists_minimalPrimes_le hh
    let := hP.isPrime
    have he : cylinder τ P ≤ Q := Ideal.map_le_iff_le_comap.mpr hPQ
    exact ⟨P,hP,le_antisymm he (hQ.2 ⟨prime_cylinder P,Ideal.map_mono hP.le⟩ he)⟩
  · rintro ⟨P,hP,rfl⟩
    let := hP.isPrime
    refine ⟨⟨prime_cylinder P, Ideal.map_mono hP.le⟩, ?_⟩
    intro Q ⟨hQ,hIQ⟩ hQP
    apply Ideal.map_le_iff_le_comap.mpr
    apply hP.2 ⟨Q.comap_isPrime inc,Ideal.map_le_iff_le_comap.mp hIQ⟩
    have := Ideal.comap_mono (f := inc) hQP
    exact this.trans_eq (comap_cylinder P)
lemma dim_cylinder [Finite σ] [Fintype τ] (I : Ideal (MvPolynomial σ K)) [I.IsPrime] :
    (Algebra.trdeg K (MvPolynomial (σ ⊕ τ) K ⧸ cylinder τ I)).toNat =
      (Algebra.trdeg K (MvPolynomial σ K ⧸ I)).toNat + Fintype.card τ := by
  let S := MvPolynomial σ K ⧸ I
  have he := congr_arg Cardinal.toNat (@AlgEquiv.lift_trdeg_eq K
    (MvPolynomial (σ ⊕ τ) K ⧸ cylinder τ I) (MvPolynomial τ S) _ _ _ _ _ (quotientEquiv I))
  simp only [Cardinal.toNat_lift] at he
  have ht := lift_trdeg_add_eq K S (MvPolynomial τ S)
  rw [MvPolynomial.trdeg_of_isDomain] at ht
  have hf : Algebra.trdeg K S < Cardinal.aleph0 := trdeg_lt_aleph0_of_finiteType
  have h := congr_arg Cardinal.toNat ht
  rw [Cardinal.toNat_add (Cardinal.lift_lt_aleph0.mpr hf)
      (Cardinal.lift_lt_aleph0.mpr (Cardinal.lift_lt_aleph0.mpr (Cardinal.lt_aleph0_of_finite τ)))] at h
  exact he.trans (by simpa [S] using h.symm)
def wt {ι : Type*} (m : ι →₀ ℕ) := m.sum fun _ a ↦ a
lemma wt_sumElim (a : σ →₀ ℕ) (b : τ →₀ ℕ) : wt (a.sumElim b) = wt a + wt b :=
  Finsupp.sum_sumElim ..
abbrev Exp (ι : Type*) (D : ℕ) := {m : ι →₀ ℕ // wt m ≤ D}
noncomputable instance expFintype {ι : Type*} [Fintype ι] (D : ℕ) : Fintype (Exp ι D) := by
  classical
  have he (m : Exp ι D) (j : ι) : m.val j ≤ D := by
    apply le_trans _ m.2
    rw [wt,Finsupp.sum_fintype _ _ (by simp)]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
  let f : Exp ι D → (ι → Fin (D+1)) := fun m j ↦ ⟨m.val j, Nat.lt_succ_of_le (he m j)⟩
  exact Fintype.ofInjective f fun a b hab ↦ Subtype.ext (Finsupp.ext (fun j ↦ congr_arg Fin.val (congr_fun hab j)))
lemma extend_rename_inr (φ : MvPolynomial σ K →ₐ[K] A) (p : MvPolynomial τ K) :
    extend τ φ (rename Sum.inr p) = MvPolynomial.map (algebraMap K A) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [extend]
  | add f g hf hg => simp [hf,hg]
  | mul_X f i hf => simp [extend] at hf ⊢; rw [hf]
private lemma extend_product (φ : MvPolynomial σ K →ₐ[K] A) (p : MvPolynomial σ K)
    (b : τ →₀ ℕ) : extend τ φ (rename Sum.inl p * rename Sum.inr (monomial b 1)) =
      monomial b (φ p) := by
  rw [map_mul,extend_rename,extend_rename_inr,map_monomial,map_one,C_mul_monomial,mul_one]
lemma extend_monomial (φ : MvPolynomial σ K →ₐ[K] A) (a : σ →₀ ℕ) (b : τ →₀ ℕ) (c : K) :
    extend τ φ (monomial (a.sumElim b) c) = monomial b (φ (monomial a c)) := by
  simpa only [rename_monomial,monomial_mul,mul_one,← Finsupp.sumElim_eq_add]
    using extend_product φ (monomial a c) b
open Erdos1083.Hilbert Finset
private noncomputable def assemble [Fintype τ] (φ : MvPolynomial σ K →ₐ[K] A) (D : ℕ) :
    ((e : Exp τ D) → filteredImage φ (D - wt e.1)) →ₗ[K] MvPolynomial τ A where
  toFun g := ∑ e, monomial e.val (g e).val
  map_add' g h := by simp [Finset.sum_add_distrib]
  map_smul' c g := by
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl; intro e _
    change monomial e.val (c • (g e).val) = c • monomial e.val (g e).val
    rw [MvPolynomial.smul_monomial]
private lemma coeff_assemble [Fintype τ] (φ : MvPolynomial σ K →ₐ[K] A) (D : ℕ)
    (g : (e : Exp τ D) → filteredImage φ (D - wt e.1)) (e : Exp τ D) :
    coeff e.val (assemble φ D g) = (g e).val := by
  classical
  unfold assemble
  simp only [LinearMap.coe_mk,AddHom.coe_mk,coeff_sum,coeff_monomial,Subtype.val_inj]
  simp
private lemma assemble_injective [Fintype τ] (φ : MvPolynomial σ K →ₐ[K] A) (D : ℕ) :
    Injective (assemble (τ := τ) φ D) := by
  intro x y h
  funext e
  exact Subtype.ext (by simpa [coeff_assemble] using congr_arg (coeff e.val) h)
lemma hilbert_cylinder [Fintype σ] [Fintype τ] (φ : MvPolynomial σ K →ₐ[K] A) (D : ℕ) :
    imageHilbert (extend τ φ) D = ∑ e : Exp τ D, imageHilbert φ (D - wt e.val) := by
  classical
  have hrow (g : (e : Exp τ D) → filteredImage φ (D - wt e.val)) :
      assemble φ D g ∈ filteredImage (extend τ φ) D := by
    refine Submodule.sum_mem _ (fun e _ ↦ ?_)
    obtain ⟨p,hp,hp'⟩ := (g e).property
    refine ⟨rename Sum.inl p * rename Sum.inr (monomial e.val 1), ?_, ?_⟩
    · apply (mem_restrictTotalDegree _ _ _).mpr
      have hpd := (mem_restrictTotalDegree _ _ _).mp hp
      apply (totalDegree_mul _ _).trans
      have hleft := (totalDegree_rename_le (Sum.inl : σ → σ ⊕ τ) p).trans hpd
      have hright := (totalDegree_rename_le (Sum.inr : τ → σ ⊕ τ) (monomial e.val (1 : K))).trans
        (totalDegree_monomial_le e.val 1)
      have hsum := add_le_add hleft hright
      exact hsum.trans_eq (Nat.sub_add_cancel e.property)
    · exact (extend_product φ p e.val).trans (congr_arg _ hp')
  have hrange : (assemble (τ := τ) φ D).range = filteredImage (extend τ φ) D := by
    refine le_antisymm (by rintro q ⟨g,rfl⟩; exact hrow g) ?_
    rintro _ ⟨p,hp,rfl⟩
    have hD := (mem_restrictTotalDegree _ _ _).mp hp
    change extend τ φ p ∈ _
    rw [as_sum p,map_sum]
    apply Submodule.sum_mem
    intro m hm
    let a := Finsupp.comapDomain Sum.inl m Sum.inl_injective.injOn
    let b := Finsupp.comapDomain Sum.inr m Sum.inr_injective.injOn
    have hab : a.sumElim b = m := Finsupp.comapDomain_sumElim_comapDomain m
    have htot : wt a + wt b ≤ D := by rw [← wt_sumElim, hab]; exact (le_totalDegree hm).trans hD
    let e : Exp τ D := ⟨b,by omega⟩
    let q : MvPolynomial σ K := monomial a (coeff m p)
    let c : filteredImage φ (D - wt e.val) := ⟨φ q, q, (mem_restrictTotalDegree _ _ _).mpr
      ((totalDegree_monomial_le a _).trans (by change wt a ≤ D - wt b; omega)), rfl⟩
    refine ⟨Pi.single e c, ?_⟩
    rw [← hab,extend_monomial]
    change (∑ e' : Exp τ D, monomial e'.val ((Pi.single (M := fun j : Exp τ D ↦ filteredImage φ (D-wt j.val)) e c e').val)) = _
    rw [Finset.sum_eq_single e]
    · rw [Pi.single_eq_same,hab]
    · intro i _ hne; simp [Pi.single_eq_of_ne hne]
    · simp
  rw [imageHilbert,← hrange,LinearMap.finrank_range_of_inj (assemble_injective φ D),Module.finrank_pi_fintype]
  rfl
lemma hilbert_injective [Fintype σ] (φ : MvPolynomial σ K →ₐ[K] A) (hφ : Injective φ) (D : ℕ) :
    imageHilbert φ D = (D+Fintype.card σ).choose (Fintype.card σ) := by
  rw [imageHilbert,filteredImage, ← LinearMap.range_domRestrict, LinearMap.finrank_range_of_inj]
  · rw [Erdos1083.FiberRank.finrank_restrictTotalDegree, Nat.add_comm D (Fintype.card σ),
      ← Nat.choose_symm_add]
  · intro x y h; exact Subtype.ext (hφ h)
lemma simplex_convolution (τ : Type*) [Fintype τ] (D j : ℕ) :
    (∑ e : Exp τ D, (D - wt e.val + j).choose j) =
      (D + (j + Fintype.card τ)).choose (j + Fintype.card τ) := by
  let idP := AlgHom.id ℚ (MvPolynomial (Fin j) ℚ)
  have he : Injective (extend τ idP) :=
    (MvPolynomial.map_injective idP.toRingHom Function.injective_id).comp (unfoldVars _ _ _).injective
  have h := hilbert_cylinder (τ := τ) idP D
  simpa [hilbert_injective _ he, hilbert_injective idP Function.injective_id] using h.symm
lemma upper_cylinder [Fintype σ] [Fintype τ] (φ : MvPolynomial σ K →ₐ[K] A) (e j : ℕ)
    (h : ∀ D, imageHilbert φ D ≤ e * (D+j).choose j) (D : ℕ) :
    imageHilbert (extend τ φ) D ≤ e * (D + (j + Fintype.card τ)).choose (j + Fintype.card τ) := by
  rw [hilbert_cylinder,← simplex_convolution,Finset.mul_sum]
  exact sum_le_sum (fun i _ ↦ h (D - wt i.val))
lemma hilbert_quotient [Fintype σ] [Fintype τ] (I : Ideal (MvPolynomial σ K)) (D : ℕ) :
    imageHilbert (Ideal.Quotient.mkₐ K (cylinder τ I)) D =
    imageHilbert (extend τ (Ideal.Quotient.mkₐ K I)) D := by
  have hh (p : MvPolynomial (σ ⊕ τ) K) : Ideal.Quotient.mkₐ K (cylinder τ I) p = 0 ↔
      extend τ (Ideal.Quotient.mkₐ K I) p = 0 := by
    change Ideal.Quotient.mk (cylinder τ I) p = 0 ↔ p ∈ RingHom.ker (extend τ (Ideal.Quotient.mkₐ K I))
    rw [Ideal.Quotient.eq_zero_iff_mem,ker_extend_mk]
  exact le_antisymm (BaseSupport.imageHilbert_le_of_ker_le _ _ _ (fun p _ ↦ (hh p).mpr))
    (BaseSupport.imageHilbert_le_of_ker_le _ _ _ (fun p _ ↦ (hh p).mp))
lemma map_fixed (I : Ideal (MvPolynomial σ K)) (g : MvPolynomial (σ ⊕ τ) K →ₐ[K] MvPolynomial (σ ⊕ τ) K)
    (hg : ∀ i : σ, g (X (.inl i)) = X (.inl i)) : (cylinder τ I).map g.toRingHom = cylinder τ I := by
  have hh : g.comp (rename Sum.inl) = rename Sum.inl := by
    apply MvPolynomial.algHom_ext
    intro i; simpa using hg i
  exact (Ideal.map_mapₐ _ g).trans (congr_arg (fun h : MvPolynomial σ K →ₐ[K] MvPolynomial (σ ⊕ τ) K ↦
    I.map h.toRingHom) hh)
end Erdos1083.Cylinder
end File_Cylinder

section File_CylinderAffine
/-  # Canonical affine degree and dimension at the root of a cylindrical descent -/
namespace Erdos1083.Cylinder
open MvPolynomial Erdos1083.Hilbert Erdos1083.Affine Erdos1083.BezoutCut
variable {σ τ K : Type*} [Fintype σ] [Fintype τ] [Field K]
lemma affine_dim (I : Ideal (MvPolynomial σ K)) [I.IsPrime] :
    dim K (cylinder τ I) = dim K I + Fintype.card τ := dim_cylinder _
lemma upper (I : Ideal (MvPolynomial σ K)) [I.IsPrime] (e : ℕ) (h : Upper I e) :
    Upper (cylinder τ I) e := by
  intro n
  rw [affine_dim]
  change imageHilbert (Ideal.Quotient.mkₐ K (cylinder τ I)) n ≤ _
  rw [hilbert_quotient]
  exact upper_cylinder _ _ _ h n
lemma degree_le (I : Ideal (MvPolynomial σ K)) [I.IsPrime] (h : ∃ e, Upper I e) :
    degree (cylinder τ I) ≤ degree I := by
  have hu : Upper I (degree I) := Nat.sInf_mem (s := {e | Upper I e}) h
  exact Nat.sInf_le (s := {e | Upper (cylinder τ I) e}) (upper I _ hu)
end Erdos1083.Cylinder
end File_CylinderAffine

section File_LiftComponents
/-  # Affine components under faithful integral maps with going down -/
namespace Erdos1083.Affine
open MvPolynomial Algebra Ideal
section IntegralComponents
variable {R T : Type*} [CommRing R] [CommRing T] [Algebra R T]
theorem under_eq_of_mem_components [HasGoingDown R T] {p : Ideal R} [p.IsPrime]
    {Q : Ideal T} (hmin : Q ∈ (p.map (algebraMap R T)).minimalPrimes) : Q.under R = p := by
  have h : Q.IsPrime := hmin.isPrime
  have hle : p ≤ Q.under R := map_le_iff_le_comap.mp hmin.le
  obtain ⟨P,hPQ,hP,hPp⟩ := Ideal.exists_ideal_le_liesOver_of_le (p := p) (q := Q.under R) Q hle
  have hQle : Q ≤ P := hmin.2 ⟨hP, map_le_iff_le_comap.mpr (P.over_def p).le⟩ hPQ
  rw [show Q = P from le_antisymm hQle hPQ]
  exact (P.over_def p).symm
theorem exists_component_above_parent [HasGoingDown R T] [Algebra.IsIntegral R T]
    {P Q : Ideal R} [P.IsPrime] {f : R} (hq : Q ∈ (P ⊔ Ideal.span {f}).minimalPrimes)
    (q' : Ideal T) (hq' : q' ∈ (Q.map (algebraMap R T)).minimalPrimes) :
    ∃ p' ∈ (P.map (algebraMap R T)).minimalPrimes,
      q' ∈ (p' ⊔ Ideal.span {algebraMap R T f}).minimalPrimes := by
  have hQ : Q.IsPrime := hq.isPrime
  have : q'.IsPrime := hq'.isPrime
  have hu := under_eq_of_mem_components hq'
  have hle : P ≤ Q := le_sup_left.trans hq.le
  have hft : f ∈ Q := (le_sup_right.trans hq.le : Ideal.span {f} ≤ Q)
    (Ideal.subset_span (Set.mem_singleton f))
  obtain ⟨p',hp',hpq⟩ := Ideal.exists_minimalPrimes_le ((Ideal.map_mono hle).trans hq'.le)
  refine ⟨p',hp',⟨⟨hq'.isPrime, sup_le hpq ((q'.span_singleton_le_iff_mem).2
    (show f ∈ q'.under R from hu.symm ▸ hft))⟩,?_⟩⟩
  intro j hj hjq
  have hJP : p' ≤ j := le_sup_left.trans hj.2
  have hfj : f ∈ j.under R := (le_sup_right.trans hj.2 : Ideal.span {algebraMap R T f} ≤ j)
    (Ideal.subset_span (Set.mem_singleton _))
  have hpJ : P ≤ j.under R := by
    rw [← under_eq_of_mem_components hp']; exact Ideal.comap_mono hJP
  have hqJ : Q ≤ j.under R := hq.2 ⟨hj.1.under R, sup_le hpJ ((j.under R).span_singleton_le_iff_mem.2 hfj)⟩
    ((Ideal.comap_mono hjq).trans hu.le)
  have := hj.1
  by_contra h
  exact ((Ideal.IsIntegral.comap_lt_comap (R := R) (hjq.lt_of_not_ge h)).not_ge) (hu.trans_le hqJ)
theorem dim_under (k : Type*) [Field k] [Algebra k R] [Algebra k T] [IsScalarTower k R T]
    [Algebra.IsIntegral R T] (q : Ideal T) [q.IsPrime] : dim k (q.under R) = dim k q := by
  let p := q.under R
  have hi : Algebra.IsIntegral (R ⧸ p) (T ⧸ q) := Ideal.Quotient.algebra_isIntegral_of_liesOver q p
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis k (R ⧸ p)
  have hu := ht.algebraMap_comp (A := T ⧸ q)
  have h₁ := congrArg Cardinal.toNat ht.lift_cardinalMk_eq_trdeg
  have h₂ := congrArg Cardinal.toNat hu.lift_cardinalMk_eq_trdeg
  simp only [Cardinal.toNat_lift] at h₁ h₂
  exact h₁.symm.trans h₂
theorem mem_components_extended_iff [HasGoingDown R T] [Algebra.IsIntegral R T]
    (H : Ideal R) (Q : Ideal T) :
    Q ∈ (H.map (algebraMap R T)).minimalPrimes ↔ Q.IsPrime ∧ Q.under R ∈ H.minimalPrimes := by
  constructor
  · intro h
    have := h.isPrime
    refine ⟨h.isPrime, ⟨⟨inferInstance, map_le_iff_le_comap.mp h.le⟩,?_⟩⟩
    intro p hp hpq
    have := hp.1
    obtain ⟨P,hPQ,hP,hPp⟩ := Ideal.exists_ideal_le_liesOver_of_le (q := Q.under R) Q hpq
    have heq : Q = P := le_antisymm (h.2 ⟨hP, map_le_iff_le_comap.mpr (hp.2.trans_eq (P.over_def p))⟩ hPQ) hPQ
    exact heq ▸ (P.over_def p).ge
  · rintro ⟨hQ,hmin⟩
    refine ⟨⟨hQ, map_le_iff_le_comap.mpr hmin.le⟩,?_⟩
    intro P hP hPQ
    have := hP.1
    have hu := hmin.2 ⟨hP.1.under R, map_le_iff_le_comap.mp hP.2⟩ (Ideal.comap_mono hPQ)
    by_contra hh
    exact (Ideal.IsIntegral.comap_lt_comap (R := R) (hPQ.lt_of_not_ge hh)).not_ge hu
section Weight
variable [IsNoetherianRing T]
noncomputable def liftWeight (φ : R →+* T) (weight : Ideal T → ℕ) (P : Ideal R) : ℕ :=
  ∑ p ∈ components (P.map φ), weight p
private theorem sum_union_image_le {ι τ : Type*} [DecidableEq τ] (s : Finset ι)
    (u : ι → Finset τ) (w : τ → ℕ) :
    ∑ x ∈ s.biUnion u, w x ≤ ∑ i ∈ s, ∑ x ∈ u i, w x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    have h := Finset.sum_union_inter (s₁ := u i) (s₂ := s.biUnion u) (f := w)
    omega
theorem liftWeight_section [HasGoingDown R T] [Algebra.IsIntegral R T] (w : Ideal T → ℕ)
    (P : Ideal R) [P.IsPrime] (f : R) (J : Finset (Ideal R)) (c : ℕ)
    (hJ : ∀ Q ∈ J, Q ∈ (P ⊔ Ideal.span {f}).minimalPrimes)
    (hcut : ∀ p ∈ components (P.map (algebraMap R T)),
      ∑ q ∈ components (p ⊔ Ideal.span {algebraMap R T f}), w q ≤ c * w p) :
    ∑ Q ∈ J, liftWeight (algebraMap R T) w Q ≤ c * liftWeight (algebraMap R T) w P := by
  classical
  let M (p : Ideal R) := components (p.map (algebraMap R T))
  let E (p : Ideal T) := components (p ⊔ Ideal.span {algebraMap R T f})
  have hd : (↑J : Set (Ideal R)).PairwiseDisjoint M := by
    intro Q hQ V hV hne
    have := (hJ _ hQ).isPrime
    have := (hJ _ hV).isPrime
    refine Finset.disjoint_left.mpr fun q hq hv => ?_
    exact hne ((under_eq_of_mem_components (mem_components.mp hq)).symm.trans
      (under_eq_of_mem_components (mem_components.mp hv)))
  have hsub : J.biUnion M ⊆ (M P).biUnion E := by
    intro q hq
    obtain ⟨Q,hQ,hq⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨p,hp,hpq⟩ := exists_component_above_parent (hJ Q hQ) q (mem_components.mp hq)
    exact Finset.mem_biUnion.mpr ⟨p,mem_components.mpr hp,mem_components.mpr hpq⟩
  calc
    ∑ Q ∈ J, liftWeight (algebraMap R T) w Q = ∑ q ∈ J.biUnion M, w q := (Finset.sum_biUnion hd).symm
    _ ≤ ∑ q ∈ (M P).biUnion E, w q := Finset.sum_le_sum_of_subset hsub
    _ ≤ ∑ p ∈ M P, ∑ q ∈ E p, w q := sum_union_image_le _ _ _
    _ ≤ ∑ p ∈ M P, c*w p := Finset.sum_le_sum hcut
    _ = _ := (Finset.mul_sum ..).symm
end Weight
end IntegralComponents
theorem lifted_degree_section {k σ τ : Type*} [Field k] [Fintype τ]
    (φ : MvPolynomial σ k →ₐ[k] MvPolynomial τ k) (hi : Function.Injective φ) (hint : φ.IsIntegral)
    (P : Ideal (MvPolynomial σ k)) [P.IsPrime] (f : MvPolynomial σ k) (hf : f ∉ P)
    (J : Finset (Ideal (MvPolynomial σ k)))
    (hJ : ∀ Q ∈ J, Q ∈ (P ⊔ Ideal.span {f}).minimalPrimes)
    (hw : ∀ (p : Ideal (MvPolynomial τ k)), p.IsPrime → ∃ b, HasDegree p b) :
    ∑ Q ∈ J, liftWeight φ.toRingHom degree Q ≤ (φ f).totalDegree * liftWeight φ.toRingHom degree P := by
  let R := MvPolynomial σ k
  let T := MvPolynomial τ k
  let : Algebra R T := φ.toRingHom.toAlgebra
  have hint' : Algebra.IsIntegral R T := ⟨hint⟩
  have hfaith : FaithfulSMul R T := (faithfulSMul_iff_algebraMap_injective R T).mpr hi
  apply liftWeight_section (R := R) (T := T) degree P f J _ hJ
  intro p hp
  have hmin := mem_components.mp hp
  have := hmin.isPrime
  have hu := under_eq_of_mem_components hmin
  have hf' : algebraMap R T f ∉ p := fun h => hf (hu ▸ (show f ∈ p.under R from h))
  exact sum_degree_components p _ hf' _ (fun Q hQ => mem_components.mp hQ)
    (hw p hmin.isPrime) (fun Q hQ => hw Q (mem_components.mp hQ).isPrime)
theorem kummer_properties {k σ : Type*} [Field k] [IsAlgClosed k]
    (φ : MvPolynomial σ k →ₐ[k] MvPolynomial σ k) (w : σ → ℕ) (c : σ → k) (hw : ∀ i, 0 < w i)
    (hφ : ∀ i, φ (X i) = (X i)^(w i) + C (c i)) : Function.Injective φ ∧ φ.IsIntegral := by
  constructor
  · intro f g h
    apply MvPolynomial.funext
    intro x
    choose z hz using fun i => IsAlgClosed.exists_pow_nat_eq (x i-c i) (hw i)
    have he : (aeval z).comp φ = aeval x := by ext i; simp [hφ, hz]
    exact (DFunLike.congr_fun he f).symm.trans ((congrArg (aeval z) h).trans (DFunLike.congr_fun he g))
  · let R := MvPolynomial σ k
    let : Algebra R R := φ.toRingHom.toAlgebra
    have hC (z : k) : IsIntegral R (C (σ:=σ) z) := by
      rw [← show φ (C z) = (C z : R) from φ.commutes z]
      exact isIntegral_algebraMap (x := (C z : R))
    have hx (i : σ) : IsIntegral R (X (R:=k) i) := by
      apply IsIntegral.of_pow (hw i)
      rw [show (X i : R) ^ w i = φ (X i) - C (c i) by rw [hφ]; ring]
      exact (isIntegral_algebraMap (R := R) (A := R) (x := X i)).sub (hC _)
    apply (@algebraMap_isIntegral_iff R R _ _ _).mpr
    refine ⟨fun p => ?_⟩
    induction p using MvPolynomial.induction_on with
    | C a => exact hC a
    | add p q hp hq => exact hp.add hq
    | mul_X p i hp => exact hp.mul (hx i)
end Erdos1083.Affine
end File_LiftComponents

section File_KummerGeometry
/-  # Concrete Kummer geometry for weighted descent -/
namespace Erdos1083.WeightedDescent
open MvPolynomial
variable {K σ : Type*} [Field K] [Fintype σ]
theorem affineDim_le_card (P : Ideal (MvPolynomial σ K)) : Affine.dim K P ≤ Fintype.card σ := by
  simpa [Affine.dim] using Cardinal.toNat_le_toNat
    (trdeg_le_of_surjective (Ideal.Quotient.mkₐ K P) (Ideal.Quotient.mkₐ_surjective K P))
    (trdeg_lt_aleph0_of_finiteType (R := K) (S := MvPolynomial σ K))
theorem affineDegree_pos (P : Ideal (MvPolynomial σ K)) [P.IsPrime]
    (h : ∃ e, Affine.HasDegree P e) : 0 < Affine.degree P := by
  have h1 : (1 : MvPolynomial σ K ⧸ P) ∈ BezoutCut.slice P 0 :=
    ⟨1, (mem_restrictTotalDegree _ _ _).2 (by simp), map_one (Ideal.Quotient.mkₐ K P)⟩
  have : Module.IsTorsionFree K (BezoutCut.slice P 0) := DivisionSemiring.to_moduleIsTorsionFree
  have hpos : 0 < BezoutCut.hilb P 0 :=
    (Module.finrank_pos_iff_exists_ne_zero (R := K) (M := BezoutCut.slice P 0)).2
      ⟨⟨1, h1⟩, fun hzero => one_ne_zero (congrArg Subtype.val hzero)⟩
  exact hpos.trans_le (by simpa using (Affine.hasDegree_degree h).upper 0)
noncomputable def integralGeometry {τ : Type*} [Fintype τ]
    (φ : MvPolynomial σ K →ₐ[K] MvPolynomial τ K) (hi : Function.Injective φ) (hint : φ.IsIntegral)
    (hpp : ∀ P : Ideal (MvPolynomial τ K), P.IsPrime → ∃ e, Affine.HasDegree P e) : Geometry φ where
  dim := Affine.dim K
  deg := Affine.liftWeight φ.toRingHom Affine.degree
  ambient := Fintype.card σ
  strict := by
    intro P Q hP hQ hPQ
    exact Affine.dim_strictAnti K hPQ
  dim_le := fun P _ => affineDim_le_card P
  positive := by
    intro P hP
    have hne : P.map φ.toRingHom ≠ ⊤ := (Ideal.map_eq_top_iff φ.toRingHom hi hint).not.mpr hP.ne_top
    obtain ⟨⟨Q,hQ⟩⟩ := Ideal.nonempty_minimalPrimes hne
    have := hQ.isPrime
    exact (affineDegree_pos Q (hpp Q hQ.isPrime)).trans_le
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Affine.mem_components.mpr hQ))
  section_dim := by
    intro P hP f hf Q hQ
    exact Affine.dim_section_add_one K P Q hf hQ
  section_deg := by
    intro P hP f hf
    exact Affine.lifted_degree_section φ hi hint P f hf _
      (fun Q hQ => (ComponentDescent.mem_parts _ Q).mp hQ) hpp
section Power
open KummerPieces
variable (w : σ → ℕ) (hw : ∀ i, 0 < w i)
include hw
theorem kummerLift_injective : Function.Injective (lift (K := K) w) := by
  apply AddMonoidAlgebra.mapDomain_injective (f := raiseExp w)
  intro a b h
  ext i
  exact Nat.mul_left_cancel (hw i) (congrArg (fun m : σ →₀ ℕ => m i) h)
theorem kummerLift_finite : (lift (K := K) w).toRingHom.Finite := by
  classical
  let R := MvPolynomial σ K
  let : Algebra R R := (lift (K := K) w).toRingHom.toAlgebra
  let : Module R R := Algebra.toModule
  let m (e : Index w) : R := monomial (pad e) 1
  have htop : Submodule.span R (Set.range m) = ⊤ := by
    apply Submodule.eq_top_iff'.2
    intro f
    rw [← reconstruct w hw f]
    apply Submodule.sum_mem
    intro e _
    rw [mul_comm]
    exact (Submodule.span R (Set.range m)).smul_mem (piece w hw e f)
      (Submodule.subset_span (Set.mem_range_self e))
  exact Module.Finite.of_fg_top (htop ▸ Submodule.fg_span (Set.finite_range m))
noncomputable def KummerGeometry
    (hpp : ∀ P : Ideal (MvPolynomial σ K), P.IsPrime → ∃ e, Affine.HasDegree P e) :
    Geometry (lift (K := K) w) :=
  integralGeometry (lift w) (kummerLift_injective w hw) (kummerLift_finite w hw).to_isIntegral hpp
variable (hpp : ∀ P : Ideal (MvPolynomial σ K), P.IsPrime → ∃ e, Affine.HasDegree P e)
@[simp] theorem KummerGeometry_dim : (KummerGeometry w hw hpp).dim = Affine.dim K := rfl
@[simp] theorem KummerGeometry_deg : (KummerGeometry w hw hpp).deg =
    Affine.liftWeight (lift (K := K) w).toRingHom Affine.degree := rfl
@[simp] theorem KummerGeometry_ambient : (KummerGeometry w hw hpp).ambient = Fintype.card σ := rfl
end Power
end Erdos1083.WeightedDescent
end File_KummerGeometry

section File_KummerCylinder
/-  # The visible cylinder for a Kummer power map -/
namespace Erdos1083.ProjectedCharge
open MvPolynomial KummerPieces WeightedDescent
open Erdos1083.Cylinder (cylinder mem_minimalPrimes_iff prime_cylinder map_fixed affine_dim degree_le)
variable {K V H : Type*} [Field K] [Fintype V] [Fintype H]
variable (w : V ⊕ H → ℕ) (hw : ∀ i, 0 < w i) (hvis : ∀ v : V, w (.inl v) = 1)
include hvis in
private theorem lift_inl_X (v : V) : lift (K := K) w (X (.inl v)) = X (.inl v) := by
  classical
  have he : raiseExp w (Finsupp.single (.inl v) 1) = Finsupp.single (.inl v) 1 := by
    ext i
    by_cases hi : Sum.inl v = i
    · subst i; simp [hvis]
    · simp [hi]
  simp only [X, lift_monomial, he]
include hvis in
theorem kummerLift_rename_inl (f : MvPolynomial V K) :
    lift w (rename Sum.inl f) = rename Sum.inl f := by
  have he : (lift (K := K) w).comp (rename Sum.inl) = rename (Sum.inl : V → V ⊕ H) := by
    apply MvPolynomial.algHom_ext
    intro v
    simpa only [AlgHom.comp_apply, rename_X] using lift_inl_X (K := K) w hvis v
  exact DFunLike.congr_fun he f
variable (hppVis : ∀ P : Ideal (MvPolynomial V K), P.IsPrime → ∃ e, Affine.HasDegree P e)
variable (hppAug : ∀ P : Ideal (MvPolynomial (V ⊕ H) K), P.IsPrime → ∃ e, Affine.HasDegree P e)
noncomputable def kummerCylinder :
    Cylinder (lift (K := K) w) (KummerGeometry w hw hppAug) (rename (Sum.inl : V → V ⊕ H)) where
  dim := Affine.dim K
  deg := Affine.degree
  hidden := Fintype.card H
  light f := by
    rw [kummerLift_rename_inl w hvis f]
    exact totalDegree_rename_le _ f
  minpr I R := (mem_minimalPrimes_iff I R).trans (exists_congr fun _ => and_congr_right' eq_comm)
  free_dim P _ := affine_dim P
  free_deg := by
    classical
    intro P hP
    change Affine.liftWeight (lift w).toRingHom Affine.degree (cylinder H P) ≤ Affine.degree P
    rw [Affine.liftWeight, map_fixed P _ (lift_inl_X w hvis)]
    have : (cylinder H P).IsPrime := prime_cylinder P
    have hs : Affine.components (cylinder H P) = {cylinder H P} := by
      ext Q
      simp only [Affine.mem_components, Ideal.minimalPrimes_eq_subsingleton_self,
        Set.mem_singleton_iff, Finset.mem_singleton]
    rw [hs, Finset.sum_singleton]
    exact degree_le P ⟨_, (Affine.hasDegree_degree (hppVis P hP)).upper⟩
  dim_le P _ := (affineDim_le_card P).trans_eq Nat.card_eq_fintype_card.symm
@[simp] theorem kummerCylinder_dim : (kummerCylinder w hw hvis hppVis hppAug).dim = Affine.dim K := rfl
@[simp] theorem kummerCylinder_deg : (kummerCylinder w hw hvis hppVis hppAug).deg = Affine.degree := rfl
@[simp] theorem kummerCylinder_hidden : (kummerCylinder w hw hvis hppVis hppAug).hidden = Fintype.card H := rfl
noncomputable abbrev kummerCylinderD (D : ℕ) (hD : 0 < D)
    (hppVis : ∀ P : Ideal (MvPolynomial V K), P.IsPrime → ∃ e, Affine.HasDegree P e)
    (hppAug : ∀ P : Ideal (MvPolynomial (V ⊕ H) K), P.IsPrime → ∃ e, Affine.HasDegree P e) :=
  kummerCylinder (Sum.elim (fun _ : V => 1) (fun _ : H => D))
    (by rintro (v | h); exact Nat.zero_lt_one; exact hD) (fun _ => rfl) hppVis hppAug
end Erdos1083.ProjectedCharge
end File_KummerCylinder

section File_LocalCharge
/-  # The weighted projected-rank argument on the marked subfamily only -/
namespace Erdos1083.WeightedDescent
variable {A τ υ : Type*} [CommRing A]
def Samples.pull (s : Samples A τ) (ι : υ → τ) : Samples A υ where
  ideal := s.ideal ∘ ι
  prime := fun z => s.prime (ι z)
  horizontal := s.horizontal
  fixed := fun z => s.fixed (ι z)
variable {K σ : Type*} [Field K] [Algebra K A] [IsNoetherianRing A] (κ : A →ₐ[K] MvPolynomial σ K)
theorem Certificates.pull {γ : Geometry κ} {s : Samples A τ} {G D : ℕ}
    (h : Certificates κ γ s G D) (ι : υ → τ) : Certificates κ γ (s.pull ι) G D := by
  refine ⟨fun {_ _} hP {_} hD hI hz => ?_,fun {_ _} hP {_} hD hI hnh hz => ?_⟩
  · exact h.redirects hP hD hI ⟨ι hz.choose,hz.choose_spec⟩
  · obtain ⟨f,hf,hfr,hfx⟩ := h.transverse hP hD hI hnh ⟨ι hz.choose,hz.choose_spec⟩
    exact ⟨f,hf,hfr,fun z hz => hfx (ι z) hz⟩
end Erdos1083.WeightedDescent
namespace Erdos1083.ProjectedCharge
open MvPolynomial Finset Hilbert BaseSupport WeightedDescent
variable {K A σ υ τ B : Type*} [Field K] [CommRing A] [Algebra K A] [IsNoetherianRing A]
variable (κ : A →ₐ[K] MvPolynomial σ K) (γ : Geometry κ) {j : MvPolynomial υ K →ₐ[K] A}
variable (cy : Cylinder κ γ j) (s : Samples A τ)
def ChargedOn (E : Finset τ) (D M b : ℕ) : Prop :=
  ∀ P : Ideal A, P.IsPrime → (∃ f : MvPolynomial υ K, f ≠ 0 ∧ j f ∈ P) → s.horizontal P →
    ∀ U ⊆ E, (∀ z ∈ U, P ≤ s.ideal z) → (D^cy.hidden * M) * U.card ≤ b * D ^ γ.dim P * γ.deg P
lemma ChargedOn.restrict {E : Finset τ} {D M b : ℕ} (h : ChargedOn κ γ cy s E D M b) :
    Charged κ γ cy (s.pull (Subtype.val : E → τ)) D M b := by
  classical
  intro P hp he hh U hu
  let W := U.map (Function.Embedding.subtype _)
  have hw : W ⊆ E := by intro z hz; obtain ⟨w,hwU,rfl⟩ := Finset.mem_map.1 hz; exact w.property
  have hz : ∀ z ∈ W, P ≤ s.ideal z := by
    intro z hz
    obtain ⟨w,hwU,rfl⟩ := Finset.mem_map.1 hz
    exact hu _ hwU
  simpa only [W, Finset.card_map] using h P hp he hh W hw hz
variable [Fintype υ] [Infinite K] [CommRing B] [Algebra K B]
theorem rank_on (E : Finset τ) {G D M b C b₀ : ℕ} (hg : 1 ≤ G) (hd : 0 < D)
    (cc : Certificates κ γ s G D) (ht : ChargedOn κ γ cy s E D M b) (φ : MvPolynomial υ K →ₐ[K] B)
    (hker : ∀ z ∈ E, RingHom.ker φ ≤ (s.ideal z).comap j)
    (hfib : FiberEstimate κ γ cy (baseIdeal φ D) C D) (hsize : E.card * M ≤ b₀ * D^Fintype.card υ) :
    E.card * M ≤ max (rankFee γ.ambient G (Fintype.card υ) C b) (b₀ * (Fintype.card υ).factorial) *
      imageHilbert φ D := by
  classical
  let ι := (Subtype.val : E → τ)
  have h := rank κ γ cy (s.pull ι) hg hd (cc.pull κ ι) (ht.restrict κ γ cy s) φ univ
    (fun z _ => hker z z.property) hfib (by simpa using hsize)
  simpa using h
theorem angular_on (E : Finset τ) {G D b C : ℕ} (hg : 1 ≤ G) (hd : 0 < D)
    (hv : 0 < Fintype.card υ) (cc : Certificates κ γ s G D) (ht : ChargedOn κ γ cy s E D D b)
    (φ : MvPolynomial υ K →ₐ[K] B) (hker : ∀ z ∈ E, RingHom.ker φ ≤ (s.ideal z).comap j)
    (hfib : FiberEstimate κ γ cy (baseIdeal φ D) C D)
    {F : MvPolynomial υ K} (hn : F ≠ 0) (hF : F.totalDegree ≤ D) (hw : φ F = 0) :
    E.card ≤ rankFee γ.ambient G (Fintype.card υ) C b * (Fintype.card υ + 1)^Fintype.card υ *
      D^(Fintype.card υ - 1) := by
  classical
  let ι := (Subtype.val : E → τ)
  have h := angular κ γ cy (s.pull ι) hg hd hv (cc.pull κ ι) (ht.restrict κ γ cy s)
    φ univ (fun z _ => hker z z.property) hfib hn hF hw
  simpa using h
end Erdos1083.ProjectedCharge
end File_LocalCharge

