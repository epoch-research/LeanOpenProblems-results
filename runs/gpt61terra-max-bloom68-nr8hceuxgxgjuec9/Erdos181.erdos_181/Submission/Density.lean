import FormalConjecturesUtil

/-!
# A quartic Ramsey bound for the hypercube

This module is independent of `Submission.Spec`.  It proves the unconditional bound
`R(Q_n) ≤ 2^(4*n+10) = 1024 * |V(Q_n)|^4` for every natural `n`.  It does not
prove the desired linear bound.

The proof is a finite, bipartite form of dependent random choice.  We count all
length-`t` tuples of right vertices (with repetition), and then delete one left
vertex from each bad ordered `r`-tuple.  Rather than introducing probabilities or
Jensen's inequality, the bound uses that in a half-dense square bipartite graph at
least one quarter of the left vertices have at least one quarter of the right
vertices as neighbours.  A finite matching argument embeds any bounded-degree
bipartite graph into the resulting common-neighbourhood set.  Splitting the
vertex set into two equal halves reduces any two-colouring to the half-dense
case.  The sample length is `t = n + (n+1)/2 = ceil(3n/2)`.

Main results:
* `dependent_random_choice`: a reusable finite DRC lemma for arbitrary relations;
* `embed_bipartite_relation` and `embed_bipartite_graph`: embedding lemmas;
* `bipartite_graph_monochromatic` and `bipartite_graph_ramsey_bound`:
  quantitative statements for every bipartite graph with the specified order
  and degree bounds;
* `cube_ramsey_witness`, `cube_ramsey_le_pow`, and `cube_ramsey_quartic`:
  the concrete cube results, including the zero-dimensional case.
-/
namespace Erdos181Density

open Finset
open scoped BigOperators

noncomputable section

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Common neighbours on the right of a finite set of left vertices. -/
def common (R : X → Y → Prop) (S : Finset X) : Finset Y := by
  classical
  exact univ.filter (fun y => ∀ x ∈ S, R x y)

/-- Common neighbours on the left of a tuple of right vertices. -/
def sample (R : X → Y → Prop) {t : ℕ} (T : Fin t → Y) : Finset X := by
  classical
  exact univ.filter (fun x => ∀ i, R x (T i))

/-- The `r`-tuples in the sample whose common neighbourhood has fewer than `m` vertices. -/
def badSample (R : X → Y → Prop) (m : ℕ) {r t : ℕ} (T : Fin t → Y) :
    Finset (Fin r → X) := by
  classical
  exact univ.filter (fun s => (common R (univ.image s)).card < m ∧
    ∀ i, s i ∈ sample R T)

lemma mem_common (R : X → Y → Prop) (S : Finset X) (y : Y) :
    y ∈ common R S ↔ ∀ x ∈ S, R x y := by
  classical
  simp [common]

omit [Fintype Y] in
lemma mem_sample (R : X → Y → Prop) {t : ℕ} (T : Fin t → Y) (x : X) :
    x ∈ sample R T ↔ ∀ i, R x (T i) := by
  classical
  simp [sample]

open Classical in
lemma mem_badSample (R : X → Y → Prop) (m : ℕ) {r t : ℕ}
    (T : Fin t → Y) (s : Fin r → X) :
    s ∈ badSample R m T ↔ (common R (univ.image s)).card < m ∧
      ∀ i, s i ∈ sample R T := by
  classical
  simp [badSample]

open Classical in
/-- Counting functions into a fixed finite set. -/
lemma card_filter_functions (s : Finset Y) (t : ℕ) :
    (univ.filter (fun f : Fin t → Y => ∀ i, f i ∈ s)).card = s.card ^ t := by
  classical
  have h : (univ.filter (fun f : Fin t → Y => ∀ i, f i ∈ s)) =
      Fintype.piFinset (fun _ : Fin t => s) := by
    ext f
    simp [Fintype.mem_piFinset]
  rw [h, Fintype.card_piFinset_const]

open Classical in
/-- Sum of common-neighbourhood sizes is the sum of the powers of the degrees. -/
lemma sum_sample_eq (R : X → Y → Prop) (t : ℕ) :
    (∑ T : Fin t → Y, (sample R T).card) =
      ∑ x : X, ((univ.filter (R x) : Finset Y).card) ^ t := by
  classical
  have hd := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := (univ : Finset (Fin t → Y))) (t := (univ : Finset X))
    (r := fun T x => ∀ i, R x (T i))
  calc
    (∑ T : Fin t → Y, (sample R T).card) =
        ∑ x : X, (univ.filter (fun T : Fin t → Y => ∀ i, R x (T i))).card := by
      simpa [sample, Finset.bipartiteAbove, Finset.bipartiteBelow] using hd
    _ = ∑ x : X, ((univ.filter (R x) : Finset Y).card) ^ t := by
      apply Finset.sum_congr rfl
      intro x _
      simpa using card_filter_functions (univ.filter (R x) : Finset Y) t

/-- The total number of bad ordered tuples, summed over all samples, is bounded by
`|X|^r * m^t`. -/
lemma sum_badSample_le (R : X → Y → Prop) (m r t : ℕ) :
    (∑ T : Fin t → Y, (badSample R m (r := r) T).card) ≤
      Fintype.card X ^ r * m ^ t := by
  classical
  let P : (Fin t → Y) → (Fin r → X) → Prop := fun T s =>
    (common R (univ.image s)).card < m ∧ ∀ i, s i ∈ sample R T
  have hd := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := (univ : Finset (Fin t → Y))) (t := (univ : Finset (Fin r → X))) (r := P)
  have hswap : (∑ T : Fin t → Y, (badSample R m (r := r) T).card) =
      ∑ s : Fin r → X, (univ.filter (fun T : Fin t → Y => P T s)).card := by
    simpa [P, badSample, Finset.bipartiteAbove, Finset.bipartiteBelow] using hd
  rw [hswap]
  calc
    (∑ s : Fin r → X, (univ.filter (fun T : Fin t → Y => P T s)).card) ≤
        ∑ _s : Fin r → X, m ^ t := by
      apply Finset.sum_le_sum
      intro s _
      by_cases hs : (common R (univ.image s)).card < m
      · have heq : (univ.filter (fun T : Fin t → Y => P T s)) =
            univ.filter (fun T : Fin t → Y => ∀ j, T j ∈ common R (univ.image s)) := by
          ext T
          simp only [mem_filter, mem_univ, true_and, P, hs, true_and, mem_sample, mem_common,
            mem_image, forall_exists_index]
          constructor
          · intro h j x i heq
            subst x
            exact h i j
          · intro h i j
            exact h j (s i) i rfl
        rw [heq, card_filter_functions]
        exact Nat.pow_le_pow_left (Nat.le_of_lt hs) t
      · have hempty : (univ.filter (fun T : Fin t → Y => P T s)) = ∅ := by
          ext T
          simp [P, hs]
        simp [hempty]
    _ = Fintype.card X ^ r * m ^ t := by simp

open Classical in
/-- Dependent random choice for a bipartite relation, with a precise integer hypothesis.
A tuple is sampled with replacement, and at most one vertex is deleted for each bad
ordered `r`-tuple. The conclusion allows subsets of size at most `r`. -/
theorem dependent_random_choice (R : X → Y → Prop) (a m r t : ℕ)
    (hr : 0 < r) (har : r ≤ a)
    (hnum : a * Fintype.card Y ^ t + Fintype.card X ^ r * m ^ t <
      ∑ x : X, ((univ.filter (R x) : Finset Y).card) ^ t) :
    ∃ U : Finset X, a ≤ U.card ∧
      ∀ S : Finset X, S ⊆ U → S.card ≤ r → m ≤ (common R S).card := by
  classical
  have hbad := sum_badSample_le R m r t
  have hsample := sum_sample_eq R t
  have hex : ∃ T : Fin t → Y, a + (badSample R m (r := r) T).card ≤ (sample R T).card := by
    by_contra hn
    have hall : ∀ T : Fin t → Y,
        (sample R T).card ≤ a + (badSample R m (r := r) T).card := by
      intro T
      exact le_of_lt (Nat.lt_of_not_ge (fun h => hn ⟨T, h⟩))
    have hsum : (∑ T : Fin t → Y, (sample R T).card) ≤
        ∑ T : Fin t → Y, (a + (badSample R m (r := r) T).card) := by
      exact Finset.sum_le_sum (fun T _ => hall T)
    have hsum' : (∑ T : Fin t → Y, (a + (badSample R m (r := r) T).card)) =
        a * Fintype.card Y ^ t + ∑ T : Fin t → Y, (badSample R m (r := r) T).card := by
      simp [Finset.sum_add_distrib, Nat.mul_comm]
    omega
  obtain ⟨T, hT⟩ := hex
  let i₀ : Fin r := ⟨0, hr⟩
  let B := badSample R m (r := r) T
  let D := B.image (fun s => s i₀)
  let U := sample R T \ D
  have hcard : a ≤ U.card := by
    have hdel := Finset.card_le_card_sdiff_add_card (s := sample R T) (t := D)
    have himage : D.card ≤ B.card := Finset.card_image_le
    change a + B.card ≤ (sample R T).card at hT
    change a ≤ (sample R T \ D).card
    omega
  refine ⟨U, hcard, ?_⟩
  intro S hSU hSr
  have hrU : r ≤ U.card := har.trans hcard
  obtain ⟨S', hSS', hS'U, hS'card⟩ := Finset.exists_subsuperset_card_eq hSU hSr hrU
  let e : Fin r ≃ {x // x ∈ S'} := Fintype.equivOfCardEq (by simp [hS'card])
  let s : Fin r → X := fun i => (e i).val
  have hsU : ∀ i, s i ∈ U := fun i => hS'U (e i).property
  have hsSample : ∀ i, s i ∈ sample R T := by
    intro i
    exact (Finset.mem_sdiff.mp (hsU i)).1
  have hgood : m ≤ (common R (univ.image s)).card := by
    by_contra hn
    have hsB : s ∈ B := by
      exact (mem_badSample R m T s).2 ⟨Nat.lt_of_not_ge hn, hsSample⟩
    have hsD : s i₀ ∈ D := Finset.mem_image.mpr ⟨s, hsB, rfl⟩
    exact (Finset.mem_sdiff.mp (hsU i₀)).2 hsD
  have hS' : S' = univ.image s := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := e.surjective ⟨x, hx⟩
      apply Finset.mem_image.mpr
      exact ⟨i, mem_univ _, congrArg Subtype.val hi⟩
    · intro hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact (e i).property
  have hsub : common R (univ.image s) ⊆ common R S := by
    intro y hy
    apply (mem_common R S y).2
    intro x hx
    exact (mem_common R _ y).1 hy x (hS' ▸ hSS' hx)
  exact hgood.trans (Finset.card_le_card hsub)


open Classical in
/-- Half of the `N × N` entries present implies at least `N/4` left vertices have
at least `N/4` right neighbours, for `N = 4D`. -/
theorem half_dense_many_high (N D : ℕ) (hN : N = 4 * D) (hD : 0 < D)
    (R : Fin N → Fin N → Prop)
    (hdense : N * N ≤ 2 * ∑ x : Fin N, ((univ.filter (R x) : Finset (Fin N)).card)) :
    D ≤ (univ.filter (fun x : Fin N => D ≤ (univ.filter (R x) : Finset (Fin N)).card)).card := by
  classical
  let deg : Fin N → ℕ := fun x => (univ.filter (R x) : Finset (Fin N)).card
  let high : Finset (Fin N) := univ.filter (fun x => D ≤ deg x)
  let low : Finset (Fin N) := univ.filter (fun x => ¬D ≤ deg x)
  have hdeg : ∀ x, deg x ≤ N := by
    intro x
    simpa [deg] using (Finset.card_le_univ (univ.filter (R x) : Finset (Fin N)))
  have hsplit : (∑ x ∈ high, deg x) + ∑ x ∈ low, deg x = ∑ x : Fin N, deg x := by
    simpa [high, low] using (Finset.sum_filter_add_sum_filter_not (univ : Finset (Fin N))
      (fun x => D ≤ deg x) deg)
  have hhighsum : (∑ x ∈ high, deg x) ≤ high.card * N := by
    simpa [nsmul_eq_mul] using (Finset.sum_le_card_nsmul high deg N (by intro x hx; exact hdeg x))
  have hlowdeg : ∀ x ∈ low, deg x ≤ D := by
    intro x hx
    have hx' : ¬D ≤ deg x := (Finset.mem_filter.mp hx).2
    omega
  have hlowsum0 : (∑ x ∈ low, deg x) ≤ low.card * D := by
    simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul low deg D hlowdeg
  have hlowsum : (∑ x ∈ low, deg x) ≤ N * D := by
    exact hlowsum0.trans (Nat.mul_le_mul_right D (by simpa using Finset.card_le_univ low))
  have hNpos : 0 < N := by omega
  change D ≤ high.card
  by_contra hn
  have hm : high.card * N < D * N := Nat.mul_lt_mul_of_pos_right (Nat.lt_of_not_ge hn) hNpos
  change N * N ≤ 2 * ∑ x : Fin N, deg x at hdense
  nlinarith

open Classical in
/-- Many large degrees give a lower bound on the sum of the degree powers. -/
theorem many_high_power_sum (N D t : ℕ) (R : Fin N → Fin N → Prop)
    (h : D ≤ (univ.filter (fun x : Fin N => D ≤ (univ.filter (R x) : Finset (Fin N)).card)).card) :
    D * D ^ t ≤ ∑ x : Fin N, ((univ.filter (R x) : Finset (Fin N)).card) ^ t := by
  classical
  let deg : Fin N → ℕ := fun x => (univ.filter (R x) : Finset (Fin N)).card
  let high : Finset (Fin N) := univ.filter (fun x => D ≤ deg x)
  change D ≤ high.card at h
  change D * D ^ t ≤ ∑ x : Fin N, (deg x) ^ t
  have hpow : (∑ x ∈ high, D ^ t) ≤ ∑ x ∈ high, (deg x) ^ t := by
    apply Finset.sum_le_sum
    intro x hx
    exact Nat.pow_le_pow_left (Finset.mem_filter.mp hx).2 t
  have hsub : (∑ x ∈ high, (deg x) ^ t) ≤ ∑ x : Fin N, (deg x) ^ t := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ high)
    intros
    exact Nat.zero_le _
  calc
    D * D ^ t ≤ high.card * D ^ t := Nat.mul_le_mul_right _ h
    _ = ∑ x ∈ high, D ^ t := by simp
    _ ≤ ∑ x ∈ high, (deg x) ^ t := hpow
    _ ≤ ∑ x : Fin N, (deg x) ^ t := hsub

/-- A convenient pair of exponent gaps implies a strict sum bound. -/
lemma sum_two_powers_lt {a b c : ℕ} (ha : a + 2 ≤ c) (hb : b + 2 ≤ c) :
    2 ^ a + 2 ^ b < 2 ^ c := by
  have ha' : 2 ^ a * 4 ≤ 2 ^ c := by
    calc
      2 ^ a * 4 = 2 ^ (a + 2) := by rw [pow_add]; norm_num
      _ ≤ 2 ^ c := Nat.pow_le_pow_right (by decide) ha
  have hb' : 2 ^ b * 4 ≤ 2 ^ c := by
    calc
      2 ^ b * 4 = 2 ^ (b + 2) := by rw [pow_add]; norm_num
      _ ≤ 2 ^ c := Nat.pow_le_pow_right (by decide) hb
  have hp : 0 < 2 ^ c := pow_pos (by decide) _
  nlinarith

/-- The inequality needed by dependent random choice, with the sampling length `ceil(3n/2)`.
The target sides have `2^(4n+9)` vertices, and a quarter have degree at least a quarter. -/
lemma drc_numeric (n : ℕ) :
    let N := 2 ^ (4 * n + 9)
    let D := 2 ^ (4 * n + 7)
    let m := 2 ^ n
    let t := n + (n + 1) / 2
    m * N ^ t + N ^ n * m ^ t < D * D ^ t := by
  dsimp only
  let t := n + (n + 1) / 2
  have htlo : 3 * n ≤ 2 * t := by dsimp [t]; omega
  have hthi : 2 * t ≤ 3 * n + 1 := by dsimp [t]; omega
  have htimes := Nat.mul_le_mul_left (3 * n) htlo
  have h1 : n + (4 * n + 9) * t + 2 ≤ (4 * n + 7) * (t + 1) := by
    nlinarith
  have h2 : (4 * n + 9) * n + n * t + 2 ≤ (4 * n + 7) * (t + 1) := by
    nlinarith
  have hp := sum_two_powers_lt h1 h2
  have hid1 : 2 ^ n * (2 ^ (4 * n + 9)) ^ t = 2 ^ (n + (4 * n + 9) * t) := by
    rw [← pow_mul, ← pow_add]
  have hid2 : (2 ^ (4 * n + 9)) ^ n * (2 ^ n) ^ t =
      2 ^ ((4 * n + 9) * n + n * t) := by rw [← pow_mul, ← pow_mul, ← pow_add]
  have hid3 : 2 ^ (4 * n + 7) * (2 ^ (4 * n + 7)) ^ t =
      2 ^ ((4 * n + 7) * (t + 1)) := by
    rw [← pow_mul, ← pow_add]
    congr 1
    ring
  change 2 ^ n * (2 ^ (4 * n + 9)) ^ t + (2 ^ (4 * n + 9)) ^ n * (2 ^ n) ^ t <
    2 ^ (4 * n + 7) * (2 ^ (4 * n + 7)) ^ t
  rw [hid1, hid2, hid3]
  exact hp


variable {A B : Type*} [Fintype A] [Fintype B]

open Classical in
/-- Any finite bipartite relation with bounded right degrees embeds in a host relation whose
left side contains a large set with large common neighbourhoods. The two target sides need not
be distinct types; the two injections are independent. -/
theorem embed_bipartite_relation (P : A → B → Prop) (R : X → Y → Prop)
    (U : Finset X) (r m : ℕ)
    (hleft : Fintype.card A ≤ U.card) (hright : Fintype.card B ≤ m)
    (hdegree : ∀ b, (univ.filter (fun a : A => P a b)).card ≤ r)
    (hcommon : ∀ S : Finset X, S ⊆ U → S.card ≤ r → m ≤ (common R S).card) :
    ∃ f : A → X, ∃ g : B → Y, Function.Injective f ∧ (∀ a, f a ∈ U) ∧
      Function.Injective g ∧ ∀ a b, P a b → R (f a) (g b) := by
  classical
  obtain ⟨e⟩ : Nonempty (A ↪ {x // x ∈ U}) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hleft)
  let f : A → X := fun a => (e a).val
  have hf_inj : Function.Injective f := by
    intro x y h
    apply e.injective
    exact Subtype.ext h
  have hf_mem : ∀ a, f a ∈ U := fun a => (e a).property
  let candidates : B → Finset Y := fun b =>
    common R ((univ.filter (fun a : A => P a b)).image f)
  have hlarge : ∀ b, m ≤ (candidates b).card := by
    intro b
    apply hcommon
    · intro x hx
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
      exact hf_mem a
    · exact (Finset.card_image_le).trans (hdegree b)
  have hHall : ∀ S : Finset B, S.card ≤ (S.biUnion candidates).card := by
    intro S
    by_cases he : S.Nonempty
    · obtain ⟨b, hb⟩ := he
      have hsub : candidates b ⊆ S.biUnion candidates := by
        intro y hy
        exact Finset.mem_biUnion.mpr ⟨b, hb, hy⟩
      exact (Finset.card_le_univ S).trans (hright.trans ((hlarge b).trans (Finset.card_le_card hsub)))
    · simp [Finset.not_nonempty_iff_eq_empty.mp he]
  obtain ⟨g, hginj, hgmem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' candidates).1 hHall
  refine ⟨f, g, hf_inj, hf_mem, hginj, ?_⟩
  intro a b hab
  have ha : f a ∈ (univ.filter (fun a : A => P a b)).image f := by
    exact Finset.mem_image.mpr ⟨a, by simp [hab], rfl⟩
  exact (mem_common R _ _).1 (hgmem b) (f a) ha


/-- The relation between the two disjoint halves of a finite graph. -/
def crossRel {N : ℕ} (C : SimpleGraph (Fin (N + N))) (x y : Fin N) : Prop :=
  C.Adj (Fin.castAdd N x) (Fin.natAdd N y)

open Classical in
/-- A common-neighbourhood set in one half contains every bounded-degree bipartite graph.
The two injections land in opposite halves, so their images are automatically disjoint. -/
theorem embed_bipartite_graph {V : Type*} [Fintype V] {N : ℕ}
    (G : SimpleGraph V) (C : SimpleGraph (Fin (N + N)))
    (r m : ℕ) (U : Finset (Fin N))
    (hbip : G.IsBipartite) (hcard : Fintype.card V ≤ m)
    (hdegree : ∀ v, G.degree v ≤ r)
    (hU : m ≤ U.card)
    (hcommon : ∀ S : Finset (Fin N), S ⊆ U → S.card ≤ r →
      m ≤ (common (crossRel C) S).card) : G.IsContained C := by
  classical
  obtain ⟨c⟩ := hbip
  let A := {v : V // c v = 0}
  let B := {v : V // c v ≠ 0}
  let P : A → B → Prop := fun a b => G.Adj a.val b.val
  have hcardA : Fintype.card A ≤ U.card :=
    (Fintype.card_subtype_le (fun v : V => c v = 0)).trans (hcard.trans hU)
  have hcardB : Fintype.card B ≤ m :=
    (Fintype.card_subtype_le (fun v : V => c v ≠ 0)).trans hcard
  have hP : ∀ b : B, (univ.filter (fun a : A => P a b)).card ≤ r := by
    intro b
    let S : Finset A := univ.filter (fun a : A => P a b)
    have himage : (S.image (fun a => a.val)) ⊆ G.neighborFinset b.val := by
      intro v hv
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv
      have hadj : G.Adj a.val b.val := (Finset.mem_filter.mp ha).2
      exact (G.mem_neighborFinset b.val a.val).2 hadj.symm
    calc
      (univ.filter (fun a : A => P a b)).card = (S.image (fun a => a.val)).card :=
        (Finset.card_image_of_injective S Subtype.val_injective).symm
      _ ≤ (G.neighborFinset b.val).card := Finset.card_le_card himage
      _ = G.degree b.val := rfl
      _ ≤ r := hdegree b.val
  obtain ⟨f, g, hfinj, hfU, hginj, hpres⟩ :=
    embed_bipartite_relation P (crossRel C) U r m hcardA hcardB hP hcommon
  let phi : V → Fin N ⊕ Fin N := fun v =>
    if hv : c v = 0 then Sum.inl (f ⟨v, hv⟩) else Sum.inr (g ⟨v, hv⟩)
  have hphiinj : Function.Injective phi := by
    intro x y heq
    dsimp [phi] at heq
    by_cases hx : c x = 0 <;> by_cases hy : c y = 0
    · simp only [dif_pos hx, dif_pos hy, Sum.inl.injEq] at heq
      exact congrArg Subtype.val (hfinj heq)
    · simp [hx, hy] at heq
    · simp [hx, hy] at heq
    · simp only [dif_neg hx, dif_neg hy, Sum.inr.injEq] at heq
      exact congrArg Subtype.val (hginj heq)
  refine ⟨{toHom := {toFun := fun v => finSumFinEquiv (phi v), map_rel' := ?_}, injective' := finSumFinEquiv.injective.comp hphiinj}⟩
  intro x y hxy
  have hcol : c x ≠ c y := c.valid hxy
  have hc1 : ∀ z : Fin 2, z ≠ 0 → z = 1 := by
    intro z hz
    fin_cases z <;> simp_all
  have hcross : (c x = 0 ∧ c y ≠ 0) ∨ (c x ≠ 0 ∧ c y = 0) := by
    by_cases hx : c x = 0
    · exact Or.inl ⟨hx, by intro hy; exact hcol (hx.trans hy.symm)⟩
    · by_cases hy : c y = 0
      · exact Or.inr ⟨hx, hy⟩
      · exact (hcol ((hc1 _ hx).trans (hc1 _ hy).symm)).elim
  rcases hcross with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · have he := hpres ⟨x, hx⟩ ⟨y, hy⟩ hxy
    simpa [phi, hx, hy, crossRel, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right] using he
  · have he := hpres ⟨y, hy⟩ ⟨x, hx⟩ hxy.symm
    have he' := he.symm
    simpa [phi, hx, hy, crossRel, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right] using he'


open Classical in
/-- A half-dense square bipartite graph has a large left subset all of whose small subsets
have large common right neighbourhoods. The exponent `ceil(3n/2)` is rounded up exactly. -/
theorem half_dense_drc (n : ℕ) (hn : 0 < n)
    (R : Fin (2 ^ (4 * n + 9)) → Fin (2 ^ (4 * n + 9)) → Prop)
    (hdense : (2 ^ (4 * n + 9)) * (2 ^ (4 * n + 9)) ≤
      2 * ∑ x, ((univ.filter (R x) : Finset (Fin (2 ^ (4 * n + 9)))).card)) :
    ∃ U : Finset (Fin (2 ^ (4 * n + 9))), 2 ^ n ≤ U.card ∧
      ∀ S : Finset (Fin (2 ^ (4 * n + 9))), S ⊆ U → S.card ≤ n →
        2 ^ n ≤ (common R S).card := by
  classical
  let N := 2 ^ (4 * n + 9)
  let D := 2 ^ (4 * n + 7)
  let m := 2 ^ n
  let t := n + (n + 1) / 2
  have hN : N = 4 * D := by
    dsimp [N, D]
    have he : 4 * n + 9 = (4 * n + 7) + 2 := by omega
    rw [he, pow_add]
    norm_num
    omega
  have hD : 0 < D := Nat.two_pow_pos _
  have hhigh : D ≤ (univ.filter (fun x : Fin N =>
      D ≤ (univ.filter (R x) : Finset (Fin N)).card)).card :=
    half_dense_many_high N D hN hD R hdense
  have hpower : D * D ^ t ≤ ∑ x : Fin N, ((univ.filter (R x) : Finset (Fin N)).card) ^ t :=
    many_high_power_sum N D t R hhigh
  have hnum : m * N ^ t + N ^ n * m ^ t < D * D ^ t := by
    simpa [N, D, m, t] using drc_numeric n
  have hnum' : m * Fintype.card (Fin N) ^ t + Fintype.card (Fin N) ^ n * m ^ t <
      ∑ x : Fin N, ((univ.filter (R x) : Finset (Fin N)).card) ^ t := by
    simpa using hnum.trans_le hpower
  have hnle : n ≤ m := (Nat.lt_pow_self (a := 2) (by decide)).le
  exact dependent_random_choice R m m n t hn hnle hnum'

open Classical in
/-- One of a relation and its complement occupies at least half of an `N × N` grid. -/
theorem relation_or_complement_half_dense (N : ℕ) (R : Fin N → Fin N → Prop) :
    (N * N ≤ 2 * ∑ x : Fin N, (univ.filter (R x) : Finset (Fin N)).card) ∨
    (N * N ≤ 2 * ∑ x : Fin N, (univ.filter (fun y => ¬R x y) : Finset (Fin N)).card) := by
  classical
  have hsum : (∑ x : Fin N, (univ.filter (R x) : Finset (Fin N)).card) +
      (∑ x : Fin N, (univ.filter (fun y => ¬R x y) : Finset (Fin N)).card) = N * N := by
    calc
      _ = ∑ x : Fin N, ((univ.filter (R x) : Finset (Fin N)).card +
          (univ.filter (fun y => ¬R x y) : Finset (Fin N)).card) := by rw [Finset.sum_add_distrib]
      _ = ∑ _x : Fin N, N := by
        apply Finset.sum_congr rfl
        intro x _
        simpa using (Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin N))) (R x))
      _ = N * N := by simp
  omega

/-- Across two disjoint halves, complementing a simple graph just negates adjacency. -/
lemma crossRel_compl {N : ℕ} (C : SimpleGraph (Fin (N + N))) :
    crossRel Cᶜ = fun x y => ¬crossRel C x y := by
  classical
  funext x y
  apply propext
  have hne : Fin.castAdd N x ≠ Fin.natAdd N y := by
    intro h
    have h' : (Sum.inl x : Fin N ⊕ Fin N) = Sum.inr y := by
      apply finSumFinEquiv.injective
      simpa using h
    cases h'
  change Cᶜ.Adj (Fin.castAdd N x) (Fin.natAdd N y) ↔ ¬C.Adj (Fin.castAdd N x) (Fin.natAdd N y)
  rw [SimpleGraph.compl_adj]
  exact and_iff_right hne

set_option maxHeartbeats 2000000 in
open Classical in
/-- Every bipartite graph of order at most `2^n` and maximum degree at most `n` occurs in
one of the colors on `2^(4n+10)` vertices, for positive `n`. -/
theorem bipartite_graph_monochromatic {V : Type*} [Fintype V]
    (G : SimpleGraph V) (n : ℕ) (hn : 0 < n)
    (hbip : G.IsBipartite) (hcard : Fintype.card V ≤ 2 ^ n)
    (hdegree : ∀ v, G.degree v ≤ n) :
    ∀ C : SimpleGraph (Fin (2 ^ (4 * n + 10))), G.IsContained C ∨ G.IsContained Cᶜ := by
  classical
  let N := 2 ^ (4 * n + 9)
  have hN : N + N = 2 ^ (4 * n + 10) := by
    dsimp [N]
    have he : 4 * n + 10 = (4 * n + 9) + 1 := by omega
    have hp : 2 ^ (4 * n + 10) = 2 ^ (4 * n + 9) * 2 := by
      conv_lhs => rw [he, pow_succ]
    rw [hp]
    omega
  have hwitness : ∀ C : SimpleGraph (Fin (N + N)), G.IsContained C ∨ G.IsContained Cᶜ := by
    intro C
    let R : Fin N → Fin N → Prop := crossRel C
    rcases relation_or_complement_half_dense N R with hR | hR
    · obtain ⟨U, hU, hcommon⟩ := half_dense_drc n hn R hR
      left
      exact embed_bipartite_graph G C n (2 ^ n) U hbip hcard hdegree hU hcommon
    · have hR' : N * N ≤ 2 * ∑ x : Fin N,
          (univ.filter (crossRel Cᶜ x) : Finset (Fin N)).card := by
        rw [crossRel_compl]
        simpa only [R] using hR
      obtain ⟨U, hU, hcommon⟩ := half_dense_drc n hn (crossRel Cᶜ) hR'
      right
      exact embed_bipartite_graph G Cᶜ n (2 ^ n) U hbip hcard hdegree hU hcommon
  rw [← hN]
  exact hwitness

open Classical in
/-- The resulting explicit Ramsey-number bound for any bounded-degree bipartite graph. -/
theorem bipartite_graph_ramsey_bound {V : Type*} [Fintype V]
    (G : SimpleGraph V) (n : ℕ) (hn : 0 < n)
    (hbip : G.IsBipartite) (hcard : Fintype.card V ≤ 2 ^ n)
    (hdegree : ∀ v, G.degree v ≤ n) :
    SimpleGraph.diagonalGraphRamsey G ≤ 2 ^ (4 * n + 10) :=
  Nat.sInf_le (bipartite_graph_monochromatic G n hn hbip hcard hdegree)

open SimpleGraph

local instance (n : ℕ) : DecidableRel (hypercube n).Adj := Classical.decRel _

private def cubeFlip {n : ℕ} (u : Fin n → Bool) (i : Fin n) : Fin n → Bool :=
  Function.update u i (!u i)

private lemma diff_cubeFlip {n : ℕ} (u : Fin n → Bool) (i : Fin n) :
    (Finset.univ.filter fun j : Fin n => u j ≠ cubeFlip u i j) = {i} := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  by_cases h : j = i
  · subst j
    simp [cubeFlip]
  · simp [cubeFlip, h]

private def cubeNeighborEquiv {n : ℕ} (u : Fin n → Bool) :
    Fin n ≃ (hypercube n).neighborSet u := by
  classical
  let f : Fin n → (hypercube n).neighborSet u := fun i => ⟨cubeFlip u i, by
    simp only [mem_neighborSet, hypercube_adj, diff_cubeFlip, Finset.card_singleton]⟩
  apply Equiv.ofBijective f
  constructor
  · intro i j hij
    have h : cubeFlip u i = cubeFlip u j := congrArg Subtype.val hij
    by_contra hne
    have heval := congrFun h i
    simp only [cubeFlip, Function.update_self, Function.update_of_ne hne] at heval
    simp at heval
  · rintro ⟨v, hv⟩
    have hadj : (hypercube n).Adj u v := hv
    have hu : ∃! i, u i ≠ v i := by
      simpa only [hypercube_adj, Finset.card_eq_one_iff_existsUnique,
        Finset.mem_filter, Finset.mem_univ, true_and] using hadj
    obtain ⟨i, hi, huniq⟩ := hu
    refine ⟨i, Subtype.ext ?_⟩
    funext j
    by_cases hj : j = i
    · subst j
      simpa [f, cubeFlip] using Bool.not_eq_iff.mpr hi
    · have h' : u j = v j := not_ne_iff.mp (fun hn => hj (huniq j hn))
      simpa [f, cubeFlip, Function.update_of_ne hj] using h'

theorem cube_degree (n : ℕ) (u : Fin n → Bool) : (hypercube n).degree u = n := by
  classical
  rw [← card_neighborSet_eq_degree]
  calc
    Fintype.card ((hypercube n).neighborSet u) = Fintype.card (Fin n) :=
      Fintype.card_congr (cubeNeighborEquiv u).symm
    _ = n := Fintype.card_fin n

theorem cube_maxDegree (n : ℕ) : (hypercube n).maxDegree = n := by
  classical
  apply IsRegularOfDegree.maxDegree_eq
  intro u
  rw [← card_neighborSet_eq_degree]
  calc
    Fintype.card ((hypercube n).neighborSet u) = Fintype.card (Fin n) :=
      Fintype.card_congr (cubeNeighborEquiv u).symm
    _ = n := Fintype.card_fin n

theorem cube_bipartite (n : ℕ) : (hypercube n).IsBipartite := by
  classical
  let col : (Fin n → Bool) → Fin 2 :=
    fun u => ∑ j, if u j then (1 : Fin 2) else 0
  refine ⟨Coloring.mk col ?_⟩
  intro u v hadj
  have hu : ∃! i, u i ≠ v i := by
    simpa only [hypercube_adj, Finset.card_eq_one_iff_existsUnique,
      Finset.mem_filter, Finset.mem_univ, true_and] using hadj
  obtain ⟨i, hi, huniq⟩ := hu
  have hdiff : (if u i then (1 : Fin 2) else 0) ≠ (if v i then 1 else 0) := by
    cases hui : u i <;> cases hvi : v i <;> simp_all
  have hsum : (∑ j ∈ Finset.univ.erase i, if u j then (1 : Fin 2) else 0) =
      ∑ j ∈ Finset.univ.erase i, if v j then (1 : Fin 2) else 0 := by
    apply Finset.sum_congr rfl
    intro j hj
    have hjne : j ≠ i := (Finset.mem_erase.mp hj).1
    have hj_eq : u j = v j := not_ne_iff.mp (fun hne => hjne (huniq j hne))
    simp [hj_eq]
  intro heq
  have hparts :
      (∑ j ∈ Finset.univ.erase i, if u j then (1 : Fin 2) else 0) +
          (if u i then 1 else 0) =
        (∑ j ∈ Finset.univ.erase i, if v j then (1 : Fin 2) else 0) +
          (if v i then 1 else 0) := by
    rw [Finset.sum_erase_add _ _ (Finset.mem_univ i),
      Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    exact heq
  exact hdiff (add_left_cancel (hsum ▸ hparts))


/-- The zero-dimensional hypercube consists of one isolated vertex. -/
theorem cube_zero_eq_bot : hypercube 0 = ⊥ := by
  ext u v
  simp [hypercube_adj]

/-- Every two-colouring on `2^(4*n+10)` vertices has a monochromatic `n`-cube. -/
theorem cube_ramsey_witness (n : ℕ) :
    ∀ C : SimpleGraph (Fin (2 ^ (4 * n + 10))),
      (hypercube n).IsContained C ∨ (hypercube n).IsContained Cᶜ := by
  classical
  by_cases hn : n = 0
  · subst n
    intro C
    left
    rw [cube_zero_eq_bot, bot_isContained_iff_card_le]
    simp
  · apply bipartite_graph_monochromatic (hypercube n) n (Nat.pos_of_ne_zero hn)
    · exact cube_bipartite n
    · simp
    · intro v
      rw [cube_degree n v]

/-- Unconditional quartic-exponential Ramsey bound for the `n`-cube. -/
theorem cube_ramsey_le_pow (n : ℕ) :
    diagonalGraphRamsey (hypercube n) ≤ 2 ^ (4 * n + 10) :=
  Nat.sInf_le (cube_ramsey_witness n)

/-- The same result as a genuine polynomial in the number of cube vertices. -/
theorem cube_ramsey_quartic (n : ℕ) :
    diagonalGraphRamsey (hypercube n) ≤ 1024 * (Fintype.card (Fin n → Bool)) ^ 4 := by
  have heq : 2 ^ (4 * n + 10) = 1024 * (2 ^ n) ^ 4 := by
    rw [show 4 * n + 10 = n * 4 + 10 by omega, pow_add, pow_mul]
    norm_num
    ring
  simpa [Fintype.card_fun, heq] using cube_ramsey_le_pow n

end
end Erdos181Density
