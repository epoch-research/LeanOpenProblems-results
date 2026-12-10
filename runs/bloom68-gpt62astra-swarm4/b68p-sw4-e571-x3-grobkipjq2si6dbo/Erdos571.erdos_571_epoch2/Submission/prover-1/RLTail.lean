import Submission.Trace

/-! # Extracting one pole with a pool of robust tails

A rich pair gives a pack of internally disjoint simple traces. Counting all the
packs from a fixed start gives a lower bound at scale `D^(j-1)`. At this scale
we can discard *all* traces meeting the fixed blockers, including at their tip.
A prefix and its remaining tail then determine the trace, with a single edge
between the two pieces. A bad tail-start contributes only tails hitting a
bounded set, which saves one power of `D`.
-/

open SimpleGraph Finset

namespace Erdos571.PathCount.RLTail

variable {V : Type*} {G : SimpleGraph V} {j h : ℕ}

abbrev Rich (G : SimpleGraph V) (B j : ℕ) (a r : V) : Prop :=
  ∀ S : Finset V, S.card ≤ B → ∃ p : Trace G j, Function.Injective p.atPos ∧
    first p = a ∧ last p = r ∧ ∀ i : Fin (j+1), 0 < i.val → i.val < j → p i ∉ S

abbrev FreeTail (S : Finset V) (t : Trace G h) : Prop :=
  ∀ i : Fin (h+1), 0 < i.val → t i ∉ S

abbrev PoleTail (G : SimpleGraph V) (R : Finset V) (h W : ℕ) (b : V) : Prop :=
  ∀ S : Finset V, S.card ≤ W → ∃ t : Starts G h b, Function.Injective t.val.atPos ∧
    last t.val ∈ R ∧ FreeTail S t.val

/-- A budget uniform over all `h < j` (in particular, for the two calls at
`0` and `L % j`). No parameter of the host enters this budget. -/
def budget (c j W M J : ℕ) : ℕ := (c * (J*j + M + W*j + 1)) * (j+1)

/-- Strictly internal positions only; endpoints of different petals can agree. -/
noncomputable def interior (p : Trace G j) : Finset V := by
  classical
  exact (univ.filter (fun i : Fin (j+1) => 0 < i.val ∧ i.val < j)).image p.atPos

private lemma mem_interior {p : Trace G j} {x : V} :
    x ∈ interior p ↔ ∃ i : Fin (j+1), (0 < i.val ∧ i.val < j) ∧ p i = x := by
  classical
  simp [interior]

private lemma card_interior_le (p : Trace G j) : (interior p).card ≤ j+1 := by
  classical
  exact card_image_le.trans ((card_filter_le ..).trans (by simp))

/-- From literal blocker-richness, obtain `C` *distinct* injective traces,
with common endpoints and pairwise disjoint interiors. -/
theorem rich_pack {a r : V} {B C : ℕ} (hj : 2 ≤ j) (hc : C*(j+1) ≤ B)
    (hr : Rich G B j a r) :
    ∃ T : Finset (Starts G j a), T.card = C ∧
      (∀ p ∈ T, Function.Injective p.val.atPos ∧ last p.val = r) ∧
      ∀ p ∈ T, ∀ q ∈ T, p ≠ q → Disjoint (interior p.val) (interior q.val) := by
  classical
  induction C with
  | zero => exact ⟨∅, by simp, by simp, by simp⟩
  | succ C ih =>
    have hsize : C*(j+1) ≤ B := (Nat.mul_le_mul_right _ (Nat.le_succ C)).trans hc
    obtain ⟨T, hT, hall, hd⟩ := ih hsize
    let U := T.biUnion (fun p => interior p.val)
    have hU : U.card ≤ B := calc
      U.card ≤ ∑ p ∈ T, (interior p.val).card := card_biUnion_le
      _ ≤ ∑ _ ∈ T, (j+1) := sum_le_sum fun p _ => card_interior_le p.val
      _ = C*(j+1) := by simp [hT]
      _ ≤ B := hsize
    obtain ⟨p, hp, ha, hpLast, havoid⟩ := hr U hU
    let n : Starts G j a := ⟨p, ha⟩
    have hnew (q) (hq : q ∈ T) : Disjoint (interior n.val) (interior q.val) := by
      apply Finset.disjoint_left.mpr
      intro x hx hx'
      obtain ⟨i, ⟨hi, hi'⟩, rfl⟩ := mem_interior.mp hx
      exact havoid i hi hi' (mem_biUnion.mpr ⟨q, hq, hx'⟩)
    have hn : n ∉ T := by
      intro hn
      let i : Fin (j+1) := ⟨1, by omega⟩
      have hm : n.val i ∈ interior n.val := mem_interior.mpr ⟨i, ⟨Nat.zero_lt_one, hj⟩, rfl⟩
      exact Finset.disjoint_left.mp (hnew n hn) hm hm
    refine ⟨insert n T, by rw [card_insert_of_notMem hn, hT], ?_, ?_⟩
    · intro q hq
      rcases mem_insert.mp hq with rfl | hq
      · exact ⟨hp, hpLast⟩
      · exact hall q hq
    · intro u hu v hv huv
      rcases mem_insert.mp hu with rfl | hu <;> rcases mem_insert.mp hv with rfl | hv
      · exact (huv rfl).elim
      · exact hnew v hv
      · exact (hnew u hu).symm
      · exact hd u hu v hv huv

/-- All simple traces from `a` with tips in `R`. -/
private noncomputable def toTips [Fintype V] (G : SimpleGraph V) (j : ℕ) (a : V)
    (R : Finset V) : Finset (Starts G j a) := by
  classical
  exact univ.filter fun p => Function.Injective p.val.atPos ∧ last p.val ∈ R

private lemma pack_mass [Fintype V] {a : V} {R : Finset V} {B C : ℕ}
    (hj : 2 ≤ j) (hc : C*(j+1) ≤ B) (hr : ∀ r ∈ R, Rich G B j a r) :
    C*R.card ≤ (toTips G j a R).card := by
  classical
  let T := toTips G j a R
  calc C*R.card = ∑ _ ∈ R, C := by simp [mul_comm]
       _ ≤ ∑ r ∈ R, #(T.filter (fun p => last p.val = r)) := by
         apply sum_le_sum; intro r hrR
         obtain ⟨A,hA,hp,-⟩ := rich_pack hj hc (hr r hrR)
         rw [← hA]; apply card_le_card; intro p hpm
         obtain ⟨hi,he⟩ := hp p hpm
         exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hi, he ▸ hrR⟩, he⟩
       _ = T.card := (card_eq_sum_card_fiberwise (fun _ hp => (mem_filter.mp hp).2.2)).symm

private lemma bad_tails [Fintype V] [DecidableRel G.Adj] {D W : ℕ}
    (hD : ∀ v, G.degree v ≤ D) {b : V} {R : Finset V} (hb : ¬ PoleTail G R h W b) :
    (toTips G h b R).card ≤ W*h*D^(h-1) := by
  classical
  obtain ⟨S, hS⟩ := not_forall.mp hb
  obtain ⟨hw, hn⟩ := Classical.not_imp.mp hS
  calc (toTips G h b R).card ≤ #{t : Starts G h b | ∃ i : Fin h, t.val i.succ ∈ S} := by
         apply card_le_card; intro t ht
         refine mem_filter.mpr ⟨mem_univ _, ?_⟩
         by_contra! hmiss
         apply hn
         obtain ⟨hi, hR⟩ := (mem_filter.mp ht).2
         refine ⟨t, hi, hR, fun i hpos => ?_⟩
         obtain ⟨u, rfl⟩ := Fin.eq_succ_of_ne_zero (show i ≠ 0 by rintro rfl; simp at hpos)
         exact hmiss u
       _ ≤ S.card*h*D^(h-1) := starts_hitting_le hD h b S
       _ ≤ W*h*D^(h-1) := by gcongr

/-- Candidate next vertices of an unblocked hub. The start `a` is excluded as
well: in every observed simple trace the next vertex occurs after `a`. -/
private noncomputable def candidates [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : Finset V) (a q : V) : Finset V := by
  classical
  exact (G.neighborFinset q).filter fun b => q ∉ P ∧ b ∉ P ∧ b ≠ a

private noncomputable def good [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (R P : Finset V) (h W : ℕ) (a q : V) : Finset V := by
  classical
  exact (candidates G P a q).filter (PoleTail G R h W)

/-- All suffixes available after the prefix ends at `q`. -/
private noncomputable def options [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (R P : Finset V) (h : ℕ) (a q : V) : Finset (Trace G h) := by
  classical
  exact (candidates G P a q).biUnion fun b => (toTips G h b R).image Subtype.val

private lemma options_le [Fintype V] [DecidableRel G.Adj] {D W M : ℕ}
    (hD : ∀ v, G.degree v ≤ D) {R P : Finset V} {a q : V}
    (hgood : (good G R P h W a q).card ≤ M) :
    (options G R P h a q).card ≤ (M + W*h)*D^h := by
  classical
  let N := candidates G P a q
  let A := good G R P h W a q
  let f := fun b => (toTips G h b R).card
  have hAN : A ⊆ N := filter_subset ..
  have hD' : N.card ≤ D := (card_filter_le ..).trans (hD q)
  have hbad (b) (hb : b ∈ N \ A) : f b ≤ W*h*D^(h-1) := by
    apply bad_tails hD; intro h
    exact (mem_sdiff.mp hb).2 (mem_filter.mpr ⟨(mem_sdiff.mp hb).1, h⟩)
  have hbig (b) : f b ≤ D^h := (card_le_univ _).trans (starts_card_le hD h b)
  have hprod : D*(W*h*D^(h-1)) = W*h*D^h := by
    cases h with
    | zero => simp
    | succ h => simp [pow_succ, mul_comm, mul_left_comm, mul_assoc]
  calc (options G R P h a q).card ≤ ∑ b ∈ N, #((toTips G h b R).image Subtype.val) := card_biUnion_le
       _ ≤ ∑ b ∈ N, f b := sum_le_sum fun _ _ => card_image_le
       _ = (∑ b ∈ N \ A, f b) + ∑ b ∈ A, f b := (sum_sdiff hAN).symm
       _ ≤ (∑ _ ∈ N \ A, W*h*D^(h-1)) + ∑ _ ∈ A, D^h :=
         Nat.add_le_add (sum_le_sum hbad) (sum_le_sum fun b _ => hbig b)
       _ = (N \ A).card*(W*h*D^(h-1)) + A.card*D^h := by simp
       _ ≤ D*(W*h*D^(h-1)) + M*D^h :=
         Nat.add_le_add (Nat.mul_le_mul_right _ ((card_le_card sdiff_subset).trans hD'))
           (Nat.mul_le_mul_right _ hgood)
       _ = (M + W*h)*D^h := by rw [hprod, add_mul, add_comm]

/-- Split the positions as `[0,k]`, `[k+1,j]`. The intervening edge is fixed
by the end of the prefix and the start of the tail. -/
private lemma unblocked_le [Fintype V] [DecidableRel G.Adj] {D W M k : ℕ}
    (hD : ∀ v, G.degree v ≤ D) {R P : Finset V} {a : V} (hlen : k+1+h=j)
    (E : Finset (Starts G j a)) (hE : ∀ p ∈ E, Function.Injective p.val.atPos ∧
      last p.val ∈ R ∧ ∀ i, p.val i ∉ P)
    (hgood : ∀ q, (good G R P h W a q).card ≤ M) :
    E.card ≤ (M + W*h)*D^(j-1) := by
  classical
  let pre (p : Starts G j a) : Starts G k a :=
    ⟨seg p.val 0 k (by omega), by rw [first_seg]; exact p.prop⟩
  let tail (p : Starts G j a) := seg p.val (k+1) h hlen.le
  let f (p : Starts G j a) : (Σ _ : Starts G k a, Trace G h) := ⟨pre p, tail p⟩
  have hf : Function.Injective f := by
    intro p q he
    have h₁ : (pre p).val = (pre q).val := congrArg (fun z => z.1.val) he
    have h₂ : tail p = tail q := congrArg (fun z => z.2) he
    apply Subtype.ext; ext i
    rcases le_or_gt i.val k with hi | hi
    · exact apply_eq_of_seg_eq (by omega) h₁ i (by omega) (by omega)
    · exact apply_eq_of_seg_eq hlen.le h₂ i (by omega) (by omega)
  let Q := univ.sigma (fun u : Starts G k a => options G R P h a (last u.val))
  have hmap : (E : Set _).MapsTo f Q := by
    intro p hp
    obtain ⟨hinj, hend, hout⟩ := hE p hp
    let b := first (tail p)
    have hb : b ≠ a := by
      intro he
      have heq := congrArg Fin.val (hinj (he.trans p.prop.symm))
      change k+1+0 = 0 at heq
      omega
    have hadj : G.Adj (last (pre p).val) b := by
      change G.Adj (p.val ⟨0+k, _⟩) (p.val ⟨k+1+0, _⟩)
      have hs := p.val.step ⟨k, by omega⟩
      change G.Adj (p.val.atPos ⟨k, _⟩) (p.val.atPos ⟨k+1, _⟩) at hs
      simpa only [zero_add, add_zero] using hs
    have hbc : b ∈ candidates G P a (last (pre p).val) :=
      mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr hadj, hout _, hout _, hb⟩
    have ht : Function.Injective (tail p).atPos := by
      intro i i' he
      have heq := congrArg Fin.val (hinj he)
      change k+1+i.val = k+1+i'.val at heq
      exact Fin.ext (by omega)
    have htR : last (tail p) ∈ R := by
      change p.val ⟨k+1+h, _⟩ ∈ R
      change p.val.atPos ⟨j, _⟩ ∈ R at hend
      simpa only [hlen] using hend
    exact mem_sigma.mpr ⟨mem_univ _, mem_biUnion.mpr ⟨b, hbc, mem_image.mpr
      ⟨⟨tail p, rfl⟩, mem_filter.mpr ⟨mem_univ _, ht, htR⟩, rfl⟩⟩⟩
  calc E.card ≤ Q.card := card_le_card_of_injOn f hmap hf.injOn
       _ = ∑ u : Starts G k a, (options G R P h a (last u.val)).card := card_sigma ..
       _ ≤ ∑ _ : Starts G k a, (M + W*h)*D^h := sum_le_sum fun _ _ => options_le hD (hgood _)
       _ = Fintype.card (Starts G k a)*((M+W*h)*D^h) := by simp
       _ ≤ D^k*((M+W*h)*D^h) := Nat.mul_le_mul_right _ (starts_card_le hD k a)
       _ = (M+W*h)*D^(j-1) := by rw [show j-1=k+h by omega, pow_add]; ac_rfl

/-- A one-tail extraction with the additional freshness `a ∉ Z`. It requires
no condition on `R ∩ P`. When `h=0` the tail has no positive positions and
the conclusion gives actual neighbors of `q` in `R`. -/
theorem one_tail_fresh [Fintype V] [DecidableRel G.Adj] {c W M J B D : ℕ} {a : V}
    {R P : Finset V} (hj : 2 ≤ j) (hh : h < j) (hD : ∀ v, G.degree v ≤ D)
    (hpos : 0 < D) (hB : budget c j W M J ≤ B) (hR : D^(j-1) ≤ c*R.card)
    (hr : ∀ r ∈ R, Rich G B j a r) (ha : a ∉ P) (hP : P.card ≤ J) :
    ∃ q ∉ P, ∃ Z : Finset V, Z.card = M ∧ Disjoint Z P ∧
      (∀ z ∈ Z, G.Adj q z) ∧ (∀ z ∈ Z, PoleTail G R h W z) ∧ a ∉ Z := by
  classical
  obtain ⟨q, hq⟩ : ∃ q, M < (good G R P h W a q).card := by
    by_contra! hsmall
    let K := J*j + M + W*j
    let C := c*(K+1)
    let T := toTips G j a R
    have hmass : (K+1)*D^(j-1) ≤ T.card := calc
      _ ≤ (K+1)*(c*R.card) := Nat.mul_le_mul_left _ hR
      _ = C*R.card := by dsimp [C]; ac_rfl
      _ ≤ T.card := pack_mass hj (C := C) hB hr
    let H := univ.filter (fun p : Starts G j a => ∃ i : Fin j, p.val i.succ ∈ P)
    have hhit : H.card ≤ J*j*D^(j-1) := (starts_hitting_le hD j a P).trans (by gcongr)
    have hE (p) (hp : p ∈ T \ H) : Function.Injective p.val.atPos ∧
        last p.val ∈ R ∧ ∀ i, p.val i ∉ P := by
      obtain ⟨hT,hH⟩ := mem_sdiff.mp hp
      obtain ⟨hi,hm⟩ := (mem_filter.mp hT).2
      refine ⟨hi, hm, ?_⟩
      intro i
      induction i using Fin.cases with
      | zero => simpa only [show p.val 0 = a from p.prop] using ha
      | succ i => exact fun h => hH (mem_filter.mpr ⟨mem_univ _, i, h⟩)
    have hup := unblocked_le (k := j-h-1) hD (by omega) (T \ H) hE hsmall
    have hub : T.card ≤ K*D^(j-1) := calc
      T.card ≤ (T \ H).card + H.card := card_le_card_sdiff_add_card
      _ ≤ (M + W*h)*D^(j-1) + J*j*D^(j-1) := Nat.add_le_add hup hhit
      _ = (M + W*h + J*j)*D^(j-1) := (add_mul ..).symm
      _ ≤ K*D^(j-1) := by
        apply Nat.mul_le_mul_right; dsimp [K]; have := Nat.mul_le_mul_left W hh.le; omega
    exact (Nat.not_lt_of_ge (hmass.trans hub))
      (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self K) (pow_pos hpos _))
  obtain ⟨u, hu⟩ := card_pos.mp (Nat.zero_lt_of_lt hq)
  obtain ⟨Z, hZ, hcard⟩ := exists_subset_card_eq hq.le
  have hmem (z) (hz : z ∈ good G R P h W a q) :
      G.Adj q z ∧ q ∉ P ∧ z ∉ P ∧ z ≠ a ∧ PoleTail G R h W z := by
    obtain ⟨hc,ht⟩ := mem_filter.mp hz
    obtain ⟨hadj,hy,hz',hne⟩ := mem_filter.mp hc
    exact ⟨(G.mem_neighborFinset _ _).mp hadj, hy, hz', hne, ht⟩
  exact ⟨q, (hmem u hu).2.1, Z, hcard, Finset.disjoint_left.mpr (fun _ hz => (hmem _ (hZ hz)).2.2.1),
    fun z hz => (hmem z (hZ hz)).1, fun z hz => (hmem z (hZ hz)).2.2.2.2,
    fun hz => (hmem a (hZ hz)).2.2.2.1 rfl⟩

/-- The one-tail interface. Only `c,j,W,M,J` enter the blocker threshold;
the degree threshold is `1` and is uniform over all of these parameters. -/
theorem one_tail [Fintype V] [DecidableRel G.Adj] {c W M J B D : ℕ} {a : V}
    {R P : Finset V} (hj : 2 ≤ j) (hh : h < j) (hD : ∀ v, G.degree v ≤ D)
    (hpos : 0 < D) (hB : budget c j W M J ≤ B) (hR : D^(j-1) ≤ c*R.card)
    (hr : ∀ r ∈ R, Rich G B j a r) (ha : a ∉ P) (hP : P.card ≤ J) :
    ∃ q ∉ P, ∃ Z : Finset V, Z.card = M ∧ Disjoint Z P ∧
      (∀ z ∈ Z, G.Adj q z) ∧ ∀ z ∈ Z, PoleTail G R h W z := by
  obtain ⟨q,hq,Z,hZ,hd,hn,ht,-⟩ := one_tail_fresh hj hh hD hpos hB hR hr ha hP
  exact ⟨q,hq,Z,hZ,hd,hn,ht⟩

end Erdos571.PathCount.RLTail
