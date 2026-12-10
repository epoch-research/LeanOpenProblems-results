import Submission.EGLocal

/-!
# Amortized accounting for dense and sparse patches

A pass spends potential both on pieces and on marked vertices. Within a pass,
children are processed on disjoint edge sets, not necessarily disjoint vertex
sets. Between passes only edges internal to the marks need further recursion.
-/

namespace EGAccounting

open EG

noncomputable def factor (n : ℕ) : ℝ := 2 - 1 / logSize n

noncomputable def U (V : Finset ℕ) : ℝ := weight V * factor V.card

theorem one_le_logSize (n : ℕ) : 1 ≤ logSize n := by
  simpa [logSize] using Real.log_natCast_nonneg n

theorem logSize_pos (n : ℕ) : 0 < logSize n := zero_lt_one.trans_le (one_le_logSize n)

theorem one_le_factor (n : ℕ) : 1 ≤ factor n := by
  have h : 1 / logSize n ≤ 1 := (div_le_iff₀ (logSize_pos n)).2 (by simpa using one_le_logSize n)
  unfold factor
  linarith

theorem factor_le_two (n : ℕ) : factor n ≤ 2 :=
  sub_le_self _ (div_nonneg zero_le_one (logSize_pos n).le)

theorem factor_mono {m n : ℕ} (hmn : m ≤ n) : factor m ≤ factor n := by
  apply sub_le_sub_left
  apply one_div_le_one_div_of_le (logSize_pos m)
  cases m with
  | zero => simpa [logSize] using one_le_logSize n
  | succ m =>
    apply add_le_add_right
    exact Real.log_le_log (by positivity) (by exact_mod_cast hmn)

theorem weight_le_U (V : Finset ℕ) : (weight V : ℝ) ≤ U V := by
  simpa [U] using mul_le_mul_of_nonneg_left (one_le_factor V.card) (Nat.cast_nonneg (α := ℝ) (weight V))

theorem U_le_twice (V : Finset ℕ) : U V ≤ 2 * (weight V : ℝ) := by
  simpa [U, mul_comm] using mul_le_mul_of_nonneg_left (factor_le_two V.card)
    (Nat.cast_nonneg (α := ℝ) (weight V))

/-- An upper bound on every child's factor can be taken outside the sum. -/
theorem sum_U_le {L : List (Finset ℕ)} {a : ℝ} (h : ∀ S ∈ L, factor S.card ≤ a) :
    (L.map U).sum ≤ ((L.map weight).sum : ℝ) * a := by
  induction L with
  | nil => simp
  | cons S L ih =>
    obtain ⟨hS, hL⟩ := List.forall_mem_cons.mp h
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hS (Nat.cast_nonneg _)) (ih hL)

/-- In a sparse patch the logarithmic size decreases by at least `log (3/2)`.
The zero-order child uses `Real.log 0 = 0`, just like an order-one child. -/
theorem logSize_shrink {m n : ℕ} (hn : 2 ≤ n) (hm : 3 * m ≤ 2 * n) :
    logSize m + Real.log (3 / 2) ≤ logSize n := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  by_cases h : m = 0
  · subst m
    simpa [logSize] using Real.log_le_log (by norm_num : (0 : ℝ) < 3 / 2)
      (by linarith : (3 / 2 : ℝ) ≤ n)
  · have hm' : (3 : ℝ) * m ≤ 2 * n := by exact_mod_cast hm
    have hpos : 0 < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
    have hlog := Real.log_le_log (mul_pos hpos (by norm_num : (0 : ℝ) < 3 / 2))
      (by linarith : (m : ℝ) * (3 / 2) ≤ n)
    rw [Real.log_mul hpos.ne' (by norm_num)] at hlog
    simpa [logSize, add_assoc] using hlog

theorem third_le_log : (1 / 3 : ℝ) ≤ Real.log (3 / 2) := by
  have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 3 / 2)
  norm_num at h ⊢
  exact h

/-- A decrease `d` in logarithmic size yields a factor decrease of at least
`d / b²`, where `b` is the parent's logarithmic size. -/
theorem factor_shrink {m n : ℕ} (hn : 2 ≤ n) (hm : 3 * m ≤ 2 * n) :
    factor m ≤ factor n - Real.log (3 / 2) / (logSize n)^2 := by
  let a := logSize m
  let b := logSize n
  let d := Real.log (3 / 2)
  have ha : 0 < a := logSize_pos _
  have hb : 0 < b := logSize_pos _
  have hd : 0 ≤ d := Real.log_nonneg (by norm_num)
  have hab : a + d ≤ b := logSize_shrink hn hm
  have hab' : a ≤ b := by linarith
  change 2 - 1 / a ≤ 2 - 1 / b - d / b^2
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hab hb.le, mul_le_mul_of_nonneg_right hab' hd]

/-- What the recursive construction needs of a patch: strict descent and two
charges against the *same* difference of potentials. -/
structure Charged {V : Finset ℕ} {E : Edges} (K : ℕ) (p : Patch V E) : Prop where
  smaller : ∀ S ∈ p.kids, S.card < V.card
  price_le : (p.price : ℝ) ≤ K * (U V - (p.kids.map U).sum)
  mark_le : 4 * (p.mark.card : ℝ) ≤ U V - (p.kids.map U).sum

theorem dense_charge {V : Finset ℕ} {E : Edges} {p : Patch V E} {K C t : ℕ}
    (hK : C ≤ K) (ht : 0 < t) (hw : (p.kids.map weight).sum + t ≤ weight V)
    (hp : p.price ≤ C * t) (hz : 8 * p.mark.card ≤ t) : Charged K p := by
  have hsum := sum_U_le (fun S hS => factor_mono (Finset.card_le_card (p.kids_sub S hS)))
  have hreal : ((p.kids.map weight).sum : ℝ) + t ≤ weight V := by exact_mod_cast hw
  have hprod := mul_le_mul_of_nonneg_right hreal ((zero_le_one.trans (one_le_factor V.card)))
  have htprod := mul_le_mul_of_nonneg_left (one_le_factor V.card) (Nat.cast_nonneg (α := ℝ) t)
  have hdrop : (t : ℝ) ≤ U V - (p.kids.map U).sum := by
    change (t : ℝ) ≤ (weight V : ℝ) * factor V.card - _
    linarith only [hsum, hprod, htprod]
  constructor
  · intro S hS
    have hle : weight S ≤ (p.kids.map weight).sum := List.le_sum_of_mem (List.mem_map_of_mem hS)
    unfold weight at hw hle
    omega
  · calc
      (p.price : ℝ) ≤ (K : ℝ) * t := by exact_mod_cast hp.trans (Nat.mul_le_mul_right t hK)
      _ ≤ _ := mul_le_mul_of_nonneg_left hdrop (Nat.cast_nonneg _)
  · have : 4 * p.mark.card ≤ t := by omega
    exact (show 4 * (p.mark.card : ℝ) ≤ t by exact_mod_cast this).trans hdrop

/-- Summing the sparse factor bound costs no extra term for a long list of
children: only their total weight appears. -/
theorem sparse_drop {V : Finset ℕ} {L : List (Finset ℕ)} (hn : 2 ≤ V.card)
    (hs : ∀ S ∈ L, 3 * S.card ≤ 2 * V.card) (hw : (L.map weight).sum ≤ weight V) :
    (weight V : ℝ) * Real.log (3 / 2) / (logSize V.card)^2 ≤ U V - (L.map U).sum := by
  let a := factor V.card - Real.log (3 / 2) / (logSize V.card)^2
  have ha : 0 ≤ a := (zero_le_one.trans (one_le_factor 0)).trans (factor_shrink hn (by omega))
  have hsum := sum_U_le (fun S hS => factor_shrink hn (hs S hS))
  have hweight : ((L.map weight).sum : ℝ) ≤ weight V := by exact_mod_cast hw
  have hle := hsum.trans (mul_le_mul_of_nonneg_right hweight ha)
  change _ ≤ (weight V : ℝ) * factor V.card - _
  rw [mul_sub, ← mul_div_assoc] at hle
  linarith only [hle]

theorem sparse_charge {V : Finset ℕ} {E : Edges} {p : Patch V E} {C K : ℕ}
    (hK : 6 * C ≤ K) (hn : 2 ≤ V.card) (hs : ∀ S ∈ p.kids, 3 * S.card ≤ 2 * V.card)
    (hw : (p.kids.map weight).sum ≤ weight V)
    (hp : (p.price : ℝ) * (logSize V.card)^2 ≤ C * (V.card : ℝ))
    (hz : 100 * (p.mark.card : ℝ) * (logSize V.card)^2 ≤ V.card) : Charged K p := by
  let b := (logSize V.card)^2
  let g := U V - (p.kids.map U).sum
  have hb : 0 < b := sq_pos_of_pos (logSize_pos _)
  have hg : (weight V : ℝ) * Real.log (3 / 2) ≤ g * b :=
    (div_le_iff₀ hb).mp (sparse_drop hn hs hw)
  have hwV : V.card ≤ 2 * weight V := by unfold weight; omega
  have hwV' : (V.card : ℝ) ≤ 2 * (weight V : ℝ) := by exact_mod_cast hwV
  have hsix : (V.card : ℝ) ≤ 6 * (g * b) := by
    linarith only [hwV', hg, mul_le_mul_of_nonneg_left third_le_log (Nat.cast_nonneg (α := ℝ) (weight V))]
  have hgb : 0 ≤ g * b := by linarith [Nat.cast_nonneg (α := ℝ) V.card]
  have hK' : (6 : ℝ) * C ≤ K := by exact_mod_cast hK
  change (p.price : ℝ) * b ≤ _ at hp
  change 100 * (p.mark.card : ℝ) * b ≤ _ at hz
  constructor
  · intro S hS
    have := hs S hS
    omega
  · apply (mul_le_mul_iff_left₀ hb).mp
    change (p.price : ℝ) * b ≤ (K * g) * b
    linarith only [hp, mul_le_mul_of_nonneg_left hsix (Nat.cast_nonneg (α := ℝ) C),
      mul_le_mul_of_nonneg_right hK' hgb]
  · apply (mul_le_mul_iff_left₀ hb).mp
    change 4 * (p.mark.card : ℝ) * b ≤ g * b
    linarith only [hz, hsix, hgb]

/-- The uniform constant also serves as the upper order for singleton bases. -/
theorem parameters (hd : DenseSteps) (hs : SparseSteps) :
    ∃ K : ℕ, ∀ (V : Finset ℕ) (E : Edges), Valid V E → K < V.card →
      ∃ p : Patch V E, Charged K p := by
  obtain ⟨Cd, Nd, hd⟩ := hd
  obtain ⟨Cs, Ns, hs⟩ := hs
  let K := 2 + Nd + Ns + Cd + 6 * Cs
  refine ⟨K, ?_⟩
  intro V E hv hn
  dsimp [K] at hn
  by_cases d : Dense V.card E.card
  · obtain ⟨p, t, ht, hw, hp, hz⟩ := hd V E hv (by omega) d
    exact ⟨p, dense_charge (by dsimp [K]; omega) ht hw hp hz⟩
  · obtain ⟨p, hsh, hw, hp, hz⟩ := hs V E hv (by omega) d
    exact ⟨p, sparse_charge (by dsimp [K]; omega) (by omega) hsh hw hp hz⟩

/-- Ordered pairs of distinct vertices suffice for an upper bound, including
at orders zero and one, where validity forces the edge set to be empty. -/
theorem card_edges_le {V : Finset ℕ} {E : Edges} (hv : Valid V E) :
    E.card ≤ V.card * weight V := by
  have hsub : E ⊆ V.offDiag.image (fun xy => s(xy.1, xy.2)) := by
    intro e he
    induction e using Sym2.ind with
    | h x y => exact Finset.mem_image.mpr ⟨(x,y), Finset.mem_offDiag.mpr (hv x y he), rfl⟩
  simpa [weight, Nat.mul_sub, Finset.offDiag_card] using
    (Finset.card_le_card hsub).trans Finset.card_image_le

/-- Actual pieces paid for so far, with a set of vertices allowed to carry
unpaid edges. The cost certificate is always for the exact `used` multiset. -/
structure Bill where
  mark : Finset ℕ
  used : Edges
  price : ℕ
  paid : Cost used.val price

def Bill.Hit (a : Bill) (x y : ℕ) : Prop := s(x,y) ∈ a.used ∨ x ∈ a.mark ∨ y ∈ a.mark

structure Bill.Fits (a : Bill) (V : Finset ℕ) (E : Edges) (K : ℕ) (u : ℝ) : Prop where
  mark_sub : a.mark ⊆ V
  used_sub : a.used ⊆ E
  price_le : (a.price : ℝ) ≤ K * u
  mark_le : 4 * (a.mark.card : ℝ) ≤ u

theorem Bill.Fits.enlarge {a : Bill} {V W : Finset ℕ} {E F : Edges} {K : ℕ} {u : ℝ}
    (h : a.Fits V E K u) (hs : V ⊆ W) (ht : E ⊆ F) : a.Fits W F K u :=
  ⟨h.mark_sub.trans hs, h.used_sub.trans ht, h.price_le, h.mark_le⟩

def Bill.merge (a b : Bill) (hd : Disjoint a.used b.used) : Bill :=
  ⟨a.mark ∪ b.mark, a.used ∪ b.used, a.price + b.price, a.paid.union_of_disjoint b.paid hd⟩

theorem Bill.hit_merge {a b : Bill} {hd : Disjoint a.used b.used} {x y : ℕ} :
    (a.merge b hd).Hit x y ↔ a.Hit x y ∨ b.Hit x y := by
  simp only [Bill.Hit, Bill.merge, Finset.mem_union]
  tauto

theorem Bill.Fits.merge {a b : Bill} {V : Finset ℕ} {E : Edges} {K : ℕ} {u v : ℝ}
    (ha : a.Fits V E K u) (hb : b.Fits V E K v) (hd : Disjoint a.used b.used) :
    (a.merge b hd).Fits V E K (u + v) := by
  constructor
  · exact Finset.union_subset ha.mark_sub hb.mark_sub
  · exact Finset.union_subset ha.used_sub hb.used_sub
  · simpa only [Bill.merge, Nat.cast_add, mul_add] using add_le_add ha.price_le hb.price_le
  · have hcard : ((a.mark ∪ b.mark).card : ℝ) ≤ a.mark.card + (b.mark.card : ℝ) := by
      exact_mod_cast Finset.card_union_le a.mark b.mark
    change 4 * ((a.mark ∪ b.mark).card : ℝ) ≤ u + v
    linarith only [hcard, ha.mark_le, hb.mark_le]

def Pass (K : ℕ) (V : Finset ℕ) (E : Edges) : Prop :=
  ∃ a : Bill, a.Fits V E K (U V) ∧ ∀ x y, s(x,y) ∈ E → a.Hit x y

theorem small_pass {K : ℕ} {V : Finset ℕ} {E : Edges} (hv : Valid V E) (hn : V.card ≤ K) :
    Pass K V E := by
  let a : Bill := ⟨∅, E, E.card, cost_singletons E.val⟩
  refine ⟨a, ⟨Finset.empty_subset _, Finset.Subset.rfl, ?_, ?_⟩, fun _ _ he => Or.inl he⟩
  · have h := (card_edges_le hv).trans (Nat.mul_le_mul_right (weight V) hn)
    exact (show (E.card : ℝ) ≤ (K : ℝ) * weight V by exact_mod_cast h).trans
      (mul_le_mul_of_nonneg_left (weight_le_U V) (Nat.cast_nonneg _))
  · simpa [a] using (Nat.cast_nonneg (α := ℝ) (weight V)).trans (weight_le_U V)

/-- Assign all edges induced on the head to the head; the tail sees only the
complement. Thus an edge with endpoints in several children is accounted for
by its first child, whether that child pays it or marks one of its endpoints. -/
theorem process_kids {K : ℕ} {V : Finset ℕ} (kids : List (Finset ℕ))
    (hsub : ∀ S ∈ kids, S ⊆ V) (hp : ∀ S ∈ kids, ∀ D : Edges, Valid S D → Pass K S D)
    (E : Edges) (hv : Valid V E) :
    ∃ a : Bill, a.Fits V E K (kids.map U).sum ∧
      ∀ S ∈ kids, ∀ x ∈ S, ∀ y ∈ S, s(x,y) ∈ E → a.Hit x y := by
  induction kids generalizing E with
  | nil =>
    let a : Bill := ⟨∅, ∅, 0, Cost.zero⟩
    exact ⟨a, ⟨Finset.empty_subset _, Finset.empty_subset _, by simp [a], by simp [a]⟩, by simp⟩
  | cons S L ih =>
    obtain ⟨subS, subL⟩ := List.forall_mem_cons.mp hsub
    obtain ⟨passS, passL⟩ := List.forall_mem_cons.mp hp
    let D := restrict E S
    obtain ⟨a, ha, hhitA⟩ := passS D (hv.restrict S)
    obtain ⟨b, hb, hhitB⟩ := ih subL passL (E \ D) (hv.mono_edges Finset.sdiff_subset)
    have hd : Disjoint a.used b.used := Finset.disjoint_sdiff.mono ha.used_sub hb.used_sub
    refine ⟨a.merge b hd, (ha.enlarge subS (restrict_subset E S)).merge
      (hb.enlarge Finset.Subset.rfl Finset.sdiff_subset) hd, ?_⟩
    intro T hT x hx y hy he
    apply Bill.hit_merge.mpr
    by_cases hD : s(x,y) ∈ D
    · exact Or.inl (hhitA x y hD)
    · rcases List.mem_cons.mp hT with rfl | hT
      · exact (hD (mk_mem_restrict.mpr ⟨he, hx, hy⟩)).elim
      · exact Or.inr (hhitB T hT x hx y hy (Finset.mem_sdiff.mpr ⟨he, hD⟩))

/-- Assemble a charged patch and its children into a complete pass. The patch
itself has first claim on its used edges, before the first-child allocation. -/
theorem patch_pass {K : ℕ} {V : Finset ℕ} {E : Edges} {p : Patch V E} (hv : Valid V E)
    (hc : Charged K p) (hp : ∀ S ∈ p.kids, ∀ D : Edges, Valid S D → Pass K S D) : Pass K V E := by
  let a : Bill := ⟨p.mark, p.used, p.price, p.paid⟩
  have ha : a.Fits V E K (U V - (p.kids.map U).sum) := ⟨p.mark_sub, p.used_sub, hc.price_le, hc.mark_le⟩
  obtain ⟨b, hb, hhit⟩ := process_kids p.kids p.kids_sub hp (E \ p.used) (hv.mono_edges Finset.sdiff_subset)
  have hd : Disjoint a.used b.used := Finset.disjoint_sdiff.mono_right hb.used_sub
  have hfits := ha.merge (hb.enlarge Finset.Subset.rfl Finset.sdiff_subset) hd
  rw [sub_add_cancel] at hfits
  refine ⟨a.merge b hd, hfits, ?_⟩
  intro x y he
  apply Bill.hit_merge.mpr
  by_cases h : s(x,y) ∈ p.used
  · exact Or.inl (Or.inl h)
  · rcases (p.covers x y he).resolve_left h with hx | hy | ⟨S, hS, hx, hy⟩
    · exact Or.inl (Or.inr (Or.inl hx))
    · exact Or.inl (Or.inr (Or.inr hy))
    · exact Or.inr (hhit S hS x hx y hy (Finset.mem_sdiff.mpr ⟨he, h⟩))

theorem passes (hd : DenseSteps) (hs : SparseSteps) :
    ∃ K : ℕ, ∀ (V : Finset ℕ) (E : Edges), Valid V E → Pass K V E := by
  obtain ⟨K, hK⟩ := parameters hd hs
  refine ⟨K, ?_⟩
  intro V
  induction V using (measure (fun W : Finset ℕ => W.card)).wf.induction with
  | h V ih =>
    intro E hv
    by_cases hn : V.card ≤ K
    · exact small_pass hv hn
    · obtain ⟨p, hc⟩ := hK V E hv (lt_of_not_ge hn)
      exact patch_pass hv hc (fun S hS => ih S (hc.smaller S hS))

/-- Integral consequences of the real-valued pass budget. -/
theorem Bill.Fits.linear {a : Bill} {V : Finset ℕ} {E : Edges} {K : ℕ}
    (h : a.Fits V E K (U V)) : a.price ≤ 2 * K * V.card ∧ 2 * a.mark.card ≤ V.card := by
  have hw : (weight V : ℝ) ≤ V.card := by exact_mod_cast Nat.sub_le V.card 1
  have hu : U V ≤ 2 * (V.card : ℝ) := (U_le_twice V).trans (by linarith only [hw])
  constructor
  · have hp := h.price_le.trans (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) K))
    have : (a.price : ℝ) ≤ 2 * (K : ℝ) * V.card := by linarith only [hp]
    exact_mod_cast this
  · have : 2 * (a.mark.card : ℝ) ≤ V.card := by linarith only [h.mark_le, hu]
    exact_mod_cast this

/-- If every remaining edge meets `Z`, those not internal to `Z` form a
single bipartite graph across the cut of `Z`. -/
theorem across_rest {R : Edges} (Z : Finset ℕ) (h : ∀ x y, s(x,y) ∈ R → x ∈ Z ∨ y ∈ Z) :
    Across (Z : Set ℕ) (R \ restrict R Z) := by
  intro x y hxy
  obtain ⟨he, hout⟩ := Finset.mem_sdiff.mp hxy
  change x ∈ Z ↔ y ∉ Z
  exact ⟨fun hx hy => hout (mk_mem_restrict.mpr ⟨he, hx, hy⟩), (h x y he).resolve_right⟩

theorem join_sdiff {E F : Edges} {k l : ℕ} (h : F ⊆ E) (hf : Cost F.val k)
    (hr : Cost (E \ F).val l) : Cost E.val (k + l) := by
  simpa only [Finset.union_sdiff_of_subset h] using hf.union_of_disjoint hr disjoint_sdiff_self_right

end EGAccounting

namespace EG

open EGAccounting

/-- Iterate the pass on the marked vertices only. The pieces from the pass
and one application of the bipartite bound cost at most `(2*K+2) * V.card`;
the recursive order is at most half of `V.card`. -/
theorem global_of_steps (hd : DenseSteps) (hs : SparseSteps) :
    ∃ C : ℕ, ∀ V E, Valid V E → Cost E.val (C * V.card) := by
  obtain ⟨K, hpass⟩ := passes hd hs
  let A := 2 * K + 2
  refine ⟨2 * A, ?_⟩
  intro V
  induction V using (measure (fun W : Finset ℕ => W.card)).wf.induction with
  | h V ih =>
    intro E hv
    by_cases hsmall : V.card ≤ 1
    · have hw : weight V = 0 := Nat.sub_eq_zero_of_le hsmall
      have hE : E.card = 0 := by simpa [hw] using card_edges_le hv
      rw [Finset.card_eq_zero.mp hE]
      exact Cost.zero.mono (Nat.zero_le _)
    · obtain ⟨a, hf, hhit⟩ := hpass V E hv
      obtain ⟨hp, hhalf⟩ := hf.linear
      let R := E \ a.used
      have hvR : Valid V R := hv.mono_edges Finset.sdiff_subset
      have ht (x y : ℕ) (he : s(x,y) ∈ R) : x ∈ a.mark ∨ y ∈ a.mark := by
        obtain ⟨heE, hnot⟩ := Finset.mem_sdiff.mp he
        exact (hhit x y heE).resolve_left hnot
      have hlt : a.mark.card < V.card := by omega
      have core := ih a.mark hlt (restrict R a.mark) (hvR.restrict a.mark)
      have cut := bipartite_bound V (R \ restrict R a.mark) (hvR.mono_edges Finset.sdiff_subset)
        ⟨(a.mark : Set ℕ), across_rest a.mark ht⟩
      apply (join_sdiff hf.used_sub a.paid (join_sdiff (restrict_subset R a.mark) core cut)).mono
      have hrec : 2 * A * a.mark.card ≤ A * V.card := by
        simpa [mul_comm, mul_left_comm, mul_assoc] using Nat.mul_le_mul_left A hhalf
      have hstep : a.price + 2 * V.card ≤ A * V.card := by
        simpa [A, Nat.add_mul] using Nat.add_le_add_right hp (2 * V.card)
      calc
        a.price + (2 * A * a.mark.card + 2 * V.card)
            = (a.price + 2 * V.card) + 2 * A * a.mark.card := by omega
        _ ≤ A * V.card + A * V.card := Nat.add_le_add hstep hrec
        _ = 2 * A * V.card := by ring

end EG
