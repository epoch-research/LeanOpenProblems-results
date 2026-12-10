import Submission.RollCount18
import Submission.ProfileTail24

/-! # Finite-key probability estimates on actual rolling representation packets

An arbitrary subset of raw n-representations with no slot loops splits in two directed
classes. Each is weighted exactly by `edges` between disjoint collections of the real
model keys, not independent samples of occurrences. This applies with asymmetric `keep`
predicates, including the one-sided hue-collision test. -/
noncomputable section
namespace Erdos66.Roll.Model
open Finset Erdos66.Bern
variable (M : Model)

/-- The complementary low residue as read off a single endpoint key. -/
private lemma mod_comp24 {L a b n : ℕ} (hn : a + b = n) :
    (n-a%L)%L = b%L := by
  have h := Nat.mod_add_div a L
  have : n-a%L = L*(a/L)+b := by omega
  rw [this, Nat.mul_add_mod_self_left]

/-- A key coloring that makes every n-representation outside the matching slot
bipartite. For distinct epochs the coloring is even constant on each side. -/
def side24 (n t s : ℕ) (i : Key) : Bool :=
  if t ≠ s then decide (i.t = t)
  else if i.lo = (n - i.lo) % M.L t then decide (2 * i.hi < n / M.U t)
  else decide (i.lo < (n - i.lo) % M.L t)

lemma side24_ne {n t s a b : ℕ} (hn : a+b=n) (h : t=s → ¬M.loop t a b) :
    M.side24 n t s (M.key t a) ≠ M.side24 n t s (M.key s b) := by
  by_cases hts : t = s
  · subst s
    have h' := h rfl
    simp only [loop, not_and_or] at h'
    simp only [side24, key, mod_comp24 hn,
      mod_comp24 ((add_comm b a).trans hn)]
    by_cases he : a % M.L t = b % M.L t
    · simp only [he, ↓reduceIte]
      have hdiv := Nat.add_div (a := a) (b := b) (M.U_pos t)
      rw [hn] at hdiv
      split at hdiv <;> by_cases hh : 2*(a/M.U t)< n/M.U t <;>
        by_cases hh' : 2*(b/M.U t)< n/M.U t <;> simp_all <;> omega
    · simp [he, Ne.symm he]; omega
  · simp [side24, hts, key, Ne.symm hts]

/-- Left and right support of the edge matrix (in particular, no ambient key counts). -/
def src24 (t : ℕ) (E : Finset (ℕ × ℕ)) : Finset Key := E.image (M.key t ∘ Prod.fst)
def dst24 (s : ℕ) (E : Finset (ℕ × ℕ)) : Finset Key := E.image (M.key s ∘ Prod.snd)

lemma key_mem_src24 {t : ℕ} {e : ℕ × ℕ} {E : Finset (ℕ × ℕ)} (h : e ∈ E) :
    M.key t e.1 ∈ M.src24 t E := mem_image_of_mem _ h
lemma key_mem_dst24 {s : ℕ} {e : ℕ × ℕ} {E : Finset (ℕ × ℕ)} (h : e ∈ E) :
    M.key s e.2 ∈ M.dst24 s E := mem_image_of_mem _ h
lemma src24_mono (t : ℕ) {E E' : Finset (ℕ × ℕ)} (h : E' ⊆ E) :
    M.src24 t E' ⊆ M.src24 t E := image_subset_image h
lemma dst24_mono (s : ℕ) {E E' : Finset (ℕ × ℕ)} (h : E' ⊆ E) :
    M.dst24 s E' ⊆ M.dst24 s E := image_subset_image h
lemma edges24_mono (t s : ℕ) {E E' : Finset (ℕ × ℕ)} (h : E' ⊆ E) (i j : Key) :
    M.edges t s E' i j ≤ M.edges t s E i j := by
  unfold edges; exact card_le_card (filter_subset_filter _ h)

/-- Deterministic product-rate center. No assumption on repeated-key independence. -/
def expect24 (t s : ℕ) (E : Finset (ℕ × ℕ)) (p : Key → ℝ) : ℝ :=
  ∑ e ∈ E, p (M.key t e.1) * p (M.key s e.2)

lemma expect24_mono (t s : ℕ) {E E' : Finset (ℕ × ℕ)} (h : E' ⊆ E) {p : Key → ℝ}
    (hp : ∀ i, 0 ≤ p i) : M.expect24 t s E' p ≤ M.expect24 t s E p :=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => mul_nonneg (hp _) (hp _))

/-- Pointwise graph hypotheses. `hw`, `hr`, `hc` and `hcard` are direct row/column/edge
and vertex estimates on the endpoint keys; see `RollKeys13` for the `weighted_row_le`,
`weighted_col_le`, and `card_keys_le` geometric bounds in this format. -/
structure PackGeom24 (t s : ℕ) (E : Finset (ℕ × ℕ)) (p : Key → ℝ)
    (W C R cardUB : ℝ) : Prop where
  hw : ∀ i j, (M.edges t s E i j : ℝ) ≤ W
  hr : ∀ i ∈ M.src24 t E, ∑ j ∈ M.dst24 s E, p j * M.edges t s E i j ≤ R
  hc : ∀ j ∈ M.dst24 s E, ∑ i ∈ M.src24 t E, p i * M.edges t s E i j ≤ C
  hcard : ((M.src24 t E).card : ℝ) ≤ Real.exp cardUB

lemma PackGeom24.mono {t s : ℕ} {E' E : Finset (ℕ × ℕ)} {p : Key → ℝ} {W C R D : ℝ}
    (h : M.PackGeom24 t s E p W C R D) (hE : E' ⊆ E) (hp : ∀ i, 0 ≤ p i) :
    M.PackGeom24 t s E' p W C R D where
  hw i j := le_trans (Nat.cast_le.2 <| M.edges24_mono t s hE i j) (h.hw i j)
  hr i hi := calc
    _ ≤ ∑ j ∈ M.dst24 s E', p j * M.edges t s E i j := by
      gcongr with j; exacts [hp _, M.edges24_mono t s hE _ _]
    _ ≤ ∑ j ∈ M.dst24 s E, p j * M.edges t s E i j :=
      sum_le_sum_of_subset_of_nonneg (M.dst24_mono s hE) (fun j _ _ => mul_nonneg (hp _) (Nat.cast_nonneg _))
    _ ≤ R := h.hr i (M.src24_mono t hE hi)
  hc j hj := calc
    _ ≤ ∑ i ∈ M.src24 t E', p i * M.edges t s E i j := by
      gcongr with i; exacts [hp _, M.edges24_mono t s hE _ _]
    _ ≤ ∑ i ∈ M.src24 t E, p i * M.edges t s E i j :=
      sum_le_sum_of_subset_of_nonneg (M.src24_mono t hE) (fun i _ _ => mul_nonneg (hp _) (Nat.cast_nonneg _))
    _ ≤ C := h.hc j (M.dst24_mono s hE hj)
  hcard := (Nat.cast_le.2 <| card_le_card <| M.src24_mono t hE).trans h.hcard

/-- Exact finite-table injection. -/
private def incl24 {I K : Finset Key} (h : I ⊆ K) (i : I) : K := ⟨i.val, h i.property⟩

private abbrev weight24 (t s : ℕ) (E : Finset (ℕ × ℕ))
    (i : M.src24 t E) (j : M.dst24 s E) : ℝ := M.edges t s E i j

private lemma sum_subfin24 (S : Finset Key) (f : Key → ℝ) : (∑ i : S, f i) = ∑ i ∈ S, f i :=
  (sum_subtype S (fun _ => Iff.rfl) f).symm

private lemma graphControl24 {t s H : ℕ} {E : Finset (ℕ × ℕ)} {p : Key → ℝ}
    (hI : M.src24 t E ⊆ M.keyUniverse H) (hJ : M.dst24 s E ⊆ M.keyUniverse H)
    (hd : Disjoint (M.src24 t E) (M.dst24 s E)) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    {W C R L r B D : ℝ} (h : M.PackGeom24 t s E p W C R D)
    (hW : 0<W) (hC : 0<C) (hL : 0<L) (hr : 0<r) (hR : R ≤ W*Real.exp (-r))
    (hcut : B+D+1 ≤ r*L/W) :
    GraphControl (fun i : M.keyUniverse H => p i) (incl24 hI) (incl24 hJ) (M.weight24 t s E)
      W C L R r B D where
  hp i := hp i
  hf _ _ h' := Subtype.ext (congrArg (fun i : M.keyUniverse H => i.val) h')
  hg _ _ h' := Subtype.ext (congrArg (fun i : M.keyUniverse H => i.val) h')
  hd i j h' := disjoint_iff_ne.mp hd i i.property j j.property (congrArg Subtype.val h')
  hW := hW
  hC := hC
  hL := hL
  hw i j := ⟨Nat.cast_nonneg _, h.hw i j⟩
  hc j := (sum_subfin24 _ (fun i => p i * (M.edges t s E i j : ℝ))).le.trans (h.hc j j.property)
  hr i := (sum_subfin24 _ (fun j => p j * (M.edges t s E i j : ℝ))).le.trans (h.hr i i.property)
  hr' := hr
  hR := hR
  hcard := by simpa [Fintype.card_coe] using h.hcard
  hcut := hcut

private lemma exact_mean24 {t s H : ℕ} {E : Finset (ℕ × ℕ)} {p : Key → ℝ}
    (hI : M.src24 t E ⊆ M.keyUniverse H) (hJ : M.dst24 s E ⊆ M.keyUniverse H) :
    mean ((fun i : M.keyUniverse H => p i) ∘ incl24 hJ)
      (col ((fun i : M.keyUniverse H => p i) ∘ incl24 hI) (M.weight24 t s E)) = M.expect24 t s E p := by
  change ∑ j : M.dst24 s E, p j * ∑ i : M.src24 t E, p i * (M.edges t s E i j : ℝ) = _
  have hinner (j : Key) := sum_subfin24 (M.src24 t E) (fun i => p i * (M.edges t s E i j : ℝ))
  simp_rw [hinner]
  rw [sum_subfin24 (M.dst24 s E) (fun j => p j * ∑ i ∈ M.src24 t E, p i * (M.edges t s E i j : ℝ))]
  simp_rw [mul_sum]; rw [Finset.sum_comm]
  refine Eq.trans ?_ (M.sum_edges_nsmul_eq t s E _ _ (fun i j => p i * p j)
    (fun _ he => M.key_mem_src24 he) (fun _ he => M.key_mem_dst24 he))
  apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _; simp [nsmul_eq_mul]; ring

private lemma exact_score24 {t s H : ℕ} {E : Finset (ℕ × ℕ)}
    (hI : M.src24 t E ⊆ M.keyUniverse H) (hJ : M.dst24 s E ⊆ M.keyUniverse H)
    (z : M.keyUniverse H → Bool) :
    edgeScore (M.weight24 t s E) (z ∘ incl24 hI) (z ∘ incl24 hJ) = M.onCount t s E (M.liftMask H z) := by
  classical
  change (∑ i : M.src24 t E, if z (incl24 hI i) then
    ∑ j : M.dst24 s E, if z (incl24 hJ j) then (M.edges t s E i j : ℝ) else 0 else 0) = _
  have hi (i : M.src24 t E) : z (incl24 hI i) = M.liftMask H z i := (M.liftMask_mem H z (hI i.property)).symm
  have hj (j : M.dst24 s E) : z (incl24 hJ j) = M.liftMask H z j := (M.liftMask_mem H z (hJ j.property)).symm
  simp_rw [hi, hj]
  have hinner (i : Key) := sum_subfin24 (M.dst24 s E) (fun j => if M.liftMask H z j then (M.edges t s E i j : ℝ) else 0)
  simp_rw [hinner]
  rw [sum_subfin24 (M.src24 t E) (fun i => if M.liftMask H z i then
    ∑ j ∈ M.dst24 s E, if M.liftMask H z j then (M.edges t s E i j : ℝ) else 0 else 0)]
  rw [M.onCount_eq_sum_edges t s E (M.src24 t E) (M.dst24 s E) _
    (fun _ he => M.key_mem_src24 he) (fun _ he => M.key_mem_dst24 he)]
  push_cast
  apply sum_congr rfl; intro i _
  by_cases hi : M.liftMask H z i = true <;> simp [hi]


/-- First restrict an edge test to the directed bipartite case. These conclusions
are uniform in the finite horizon `H`, once it contains the two endpoint supports. -/
theorem directed_moderate24 {t s H : ℕ} {E : Finset (ℕ × ℕ)} {p : Key → ℝ}
    (hI : M.src24 t E ⊆ M.keyUniverse H) (hJ : M.dst24 s E ⊆ M.keyUniverse H)
    (hd : Disjoint (M.src24 t E) (M.dst24 s E)) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    {W C R L r B D : ℝ} (h : M.PackGeom24 t s E p W C R D)
    (hW : 0<W) (hC : 0<C) (hL : 0<L) (hr : 0<r) (hR : R ≤ W*Real.exp (-r))
    (hcut : B+D+1 ≤ r*L/W) {ε T : ℝ} (hCL : C ≤ L)
    (hT : M.expect24 t s E p ≤ T) (hε : 0≤ε) (hε' : ε≤1) (hB : B ≤ ε^2*T/(20*L)) :
    prob (fun i : M.keyUniverse H => p i)
      (fun z => ε*T ≤ |(M.onCount t s E (M.liftMask H z) : ℝ) - M.expect24 t s E p|) ≤
        4 * Real.exp (-B) := by
  have hc := M.graphControl24 hI hJ hd hp h hW hC hL hr hR hcut
  have hm := (M.exact_mean24 (p:=p) hI hJ)
  have h' := hc.moderate hCL (hm.le.trans hT) hε hε' hB
  simpa only [M.exact_score24 hI hJ, hm] using h'

theorem directed_rare24 {t s H : ℕ} {E : Finset (ℕ × ℕ)} {p : Key → ℝ}
    (hI : M.src24 t E ⊆ M.keyUniverse H) (hJ : M.dst24 s E ⊆ M.keyUniverse H)
    (hd : Disjoint (M.src24 t E) (M.dst24 s E)) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    {W C R L r B D : ℝ} (h : M.PackGeom24 t s E p W C R D)
    (hW : 0<W) (hC : 0<C) (hL : 0<L) (hr : 0<r) (hR : R ≤ W*Real.exp (-r))
    (hcut : B+D+1 ≤ r*L/W) {m x : ℝ} (hm : 0 < m) (hm' : M.expect24 t s E p ≤ m)
    (hmx : m ≤ x) (hc : C*x ≤ L*m) (hB : B ≤ (x/L)*(Real.log (x/m)-2)) :
    prob (fun i : M.keyUniverse H => p i)
      (fun z => x ≤ (M.onCount t s E (M.liftMask H z) : ℝ)) ≤ 2 * Real.exp (-B) := by
  have hG := M.graphControl24 hI hJ hd hp h hW hC hL hr hR hcut
  have hm1 := M.exact_mean24 (p:=p) hI hJ
  simpa only [M.exact_score24 hI hJ] using hG.rare hm (hm1.le.trans hm') hmx hc hB

/-- Decompose an arbitrary (possibly asymmetric) non-loop slice into two directed
bipartite slices. This never doubles the individual packet weight! -/
def half24 (n t s : ℕ) (E : Finset (ℕ × ℕ)) (d : Bool) : Finset (ℕ × ℕ) :=
  E.filter (fun e => M.side24 n t s (M.key t e.1) = d)

lemma half24_subset (n t s : ℕ) (E : Finset (ℕ × ℕ)) (d : Bool) : M.half24 n t s E d ⊆ E :=
  filter_subset _ _

lemma half24_disjoint {n t s : ℕ} {E : Finset (ℕ × ℕ)}
    (hn : ∀ e ∈ E, e.1+e.2=n) (hloop : ∀ e ∈ E, t=s → ¬ M.loop t e.1 e.2) (d : Bool) :
    Disjoint (M.src24 t (M.half24 n t s E d)) (M.dst24 s (M.half24 n t s E d)) := by
  apply disjoint_left.mpr
  intro i hi hj
  obtain ⟨a, ha, hia⟩ := mem_image.mp hi
  obtain ⟨b, hb, hib⟩ := mem_image.mp hj
  have ha' := mem_filter.mp ha
  have hb' := mem_filter.mp hb
  have heq : M.key t a.1 = M.key s b.2 := hia.trans hib.symm
  exact M.side24_ne (hn _ hb'.1) (hloop _ hb'.1) (hb'.2.trans (heq ▸ ha'.2).symm)

lemma half24_expect_add (n t s : ℕ) (E : Finset (ℕ × ℕ)) (p : Key → ℝ) :
    M.expect24 t s (M.half24 n t s E true) p + M.expect24 t s (M.half24 n t s E false) p =
      M.expect24 t s E p := by
  simpa only [expect24, half24, Bool.not_eq_true] using
    sum_filter_add_sum_filter_not E (fun e => M.side24 n t s (M.key t e.1) = true)
      (fun e => p (M.key t e.1) * p (M.key s e.2))

lemma half24_onCount_add (n t s : ℕ) (E : Finset (ℕ × ℕ)) (on : Key → Bool) :
    M.onCount t s (M.half24 n t s E true) on + M.onCount t s (M.half24 n t s E false) on =
      M.onCount t s E on := by
  simpa only [onCount, half24, card_filter, Bool.not_eq_true] using
    sum_filter_add_sum_filter_not E (fun e => M.side24 n t s (M.key t e.1) = true)
      (fun e => if on (M.key t e.1) = true ∧ on (M.key s e.2) = true then (1:ℕ) else 0)

lemma horizon24 {n t s H : ℕ} {keep : ℕ → ℕ → Prop} {E : Finset (ℕ × ℕ)}
    (hn : n ≤ H) (hE : E ⊆ M.pairs n t s keep) : M.src24 t E ⊆ M.keyUniverse H ∧ M.dst24 s E ⊆ M.keyUniverse H := by
  constructor <;> rintro i hi <;> obtain ⟨e, he, rfl⟩ := mem_image.mp hi
  · exact (M.pairs_keyUniverse hn (hE he)).1
  · exact (M.pairs_keyUniverse hn (hE he)).2

/-- Two-orientation estimate for one good-packet slice, with tolerance `ε*T` in
EACH directed component, hence `2*(ε*T)` in the full slice. The event uses the full
edge matrix only, and thus respects its target-profile compression. -/
theorem moderate24 {n t s H : ℕ} {keep : ℕ → ℕ → Prop} {E : Finset (ℕ × ℕ)} {p : Key → ℝ}
    (hn : n ≤ H) (hE : E ⊆ M.pairs n t s keep) (hloop : ∀ e ∈ E, t=s → ¬ M.loop t e.1 e.2)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) {W C R L r B D : ℝ} (h : M.PackGeom24 t s E p W C R D)
    (hW : 0<W) (hC : 0<C) (hL : 0<L) (hr : 0<r) (hR : R ≤ W*Real.exp (-r))
    (hcut : B+D+1 ≤ r*L/W) {ε T : ℝ} (hCL : C ≤ L)
    (hT : M.expect24 t s E p ≤ T) (hε : 0≤ε) (hε' : ε≤1) (hB : B ≤ ε^2*T/(20*L)) :
    prob (fun i : M.keyUniverse H => p i)
      (fun z => 2*(ε*T) ≤ |(M.onCount t s E (M.liftMask H z) : ℝ) - M.expect24 t s E p|) ≤
        8 * Real.exp (-B) := by
  let bad (d : Bool) (z : M.keyUniverse H → Bool) :=
    ε*T ≤ |(M.onCount t s (M.half24 n t s E d) (M.liftMask H z) : ℝ) - M.expect24 t s (M.half24 n t s E d) p|
  have Hbad (d : Bool) : prob (fun i : M.keyUniverse H => p i) (bad d) ≤ 4 * Real.exp (-B) := by
    have hs := M.half24_subset n t s E d
    obtain ⟨hI,hJ⟩ := M.horizon24 hn (hs.trans hE)
    exact M.directed_moderate24 hI hJ (M.half24_disjoint (fun _ he => (M.mem_pairs_iff.mp (hE he)).1) hloop d) hp
      (h.mono _ hs (fun i => (hp i).1)) hW hC hL hr hR hcut hCL
      ((M.expect24_mono t s hs (fun i => (hp i).1)).trans hT) hε hε' hB
  have hsplit (z : M.keyUniverse H → Bool)
      (hz : 2*(ε*T) ≤ |(M.onCount t s E (M.liftMask H z) : ℝ) - M.expect24 t s E p|) :
      bad true z ∨ bad false z := by
    rw [← M.half24_expect_add n t s E p, ← M.half24_onCount_add n t s E (M.liftMask H z), Nat.cast_add,
      add_sub_add_comm] at hz
    dsimp [bad]
    by_contra! hd
    linarith [le_trans hz (abs_add_le _ _)]
  have hp' : Valid (fun i : M.keyUniverse H => p i) := fun i => hp i
  exact (((prob_mono hp' hsplit).trans (prob_or_le hp' _ _)).trans (add_le_add (Hbad _) (Hbad _))).trans (by ring_nf; rfl)

/-- Rare-packet upper estimate for a raw target. In an unambiguously directed slice
(e.g. distinct epochs), `directed_rare24` instead saves factors of two. -/
theorem rare24 {n t s H : ℕ} {keep : ℕ → ℕ → Prop} {E : Finset (ℕ × ℕ)} {p : Key → ℝ}
    (hn : n ≤ H) (hE : E ⊆ M.pairs n t s keep) (hloop : ∀ e ∈ E, t=s → ¬ M.loop t e.1 e.2)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) {W C R L r B D : ℝ} (h : M.PackGeom24 t s E p W C R D)
    (hW : 0<W) (hC : 0<C) (hL : 0<L) (hr : 0<r) (hR : R ≤ W*Real.exp (-r))
    (hcut : B+D+1 ≤ r*L/W) {m x : ℝ} (hm : 0 < m) (hm' : M.expect24 t s E p ≤ m)
    (hmx : m ≤ x) (hc : C*x ≤ L*m) (hB : B ≤ (x/L)*(Real.log (x/m)-2)) :
    prob (fun i : M.keyUniverse H => p i)
      (fun z => 2*x ≤ (M.onCount t s E (M.liftMask H z) : ℝ)) ≤ 4 * Real.exp (-B) := by
  let bad (d : Bool) (z : M.keyUniverse H → Bool) :=
    x ≤ (M.onCount t s (M.half24 n t s E d) (M.liftMask H z) : ℝ)
  have Hbad (d : Bool) : prob (fun i : M.keyUniverse H => p i) (bad d) ≤ 2 * Real.exp (-B) := by
    have hs := M.half24_subset n t s E d
    obtain ⟨hI,hJ⟩ := M.horizon24 hn (hs.trans hE)
    exact M.directed_rare24 hI hJ (M.half24_disjoint (fun _ he => (M.mem_pairs_iff.mp (hE he)).1) hloop d) hp
      (h.mono _ hs (fun i => (hp i).1)) hW hC hL hr hR hcut hm
      ((M.expect24_mono t s hs (fun i => (hp i).1)).trans hm') hmx hc hB
  have hsplit (z : M.keyUniverse H → Bool) (hz : 2*x ≤ (M.onCount t s E (M.liftMask H z) : ℝ)) :
      bad true z ∨ bad false z := by
    rw [← M.half24_onCount_add n t s E (M.liftMask H z), Nat.cast_add] at hz
    dsimp [bad]; by_contra! hd; linarith
  have hp' : Valid (fun i : M.keyUniverse H => p i) := fun i => hp i
  exact (((prob_mono hp' hsplit).trans (prob_or_le hp' _ _)).trans (add_le_add (Hbad _) (Hbad _))).trans (by ring_nf; rfl)

end Erdos66.Roll.Model
