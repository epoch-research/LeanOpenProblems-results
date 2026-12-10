import Submission.Pattern

/-!
# From bounded-wing colorings to a Turán lower bound

In `large_graph`, label `n` vertices injectively by vectors in `K^b`; join distinct vertices
if either ordering has the chosen color. In `large_bipartite_graph`, give each of two copies
of `K^b` its own tag and color the ordered pairs from the left copy to the right copy.

A copy of a power in either host gives a subfamily of wings with a common orientation on every
edge and a common tag for the designated nonroot. On this subfamily the ordered edge points
are distinct, so `BoundedWings` applies. The one-copy construction works at arbitrary orders
up to `|K|^b`, allowing `powerGraph_lower_of_colorings` to avoid padding by isolated vertices.
-/

open Function SimpleGraph Finset Filter Asymptotics

namespace Erdos571

private def forgetWing {R U I : Type} : R ⊕ I × U → R ⊕ U := Sum.map id Prod.snd

@[simp] private theorem forgetWing_wing {R U I : Type} (i : I) (v : R ⊕ U) :
    forgetWing (wing i v) = v := by cases v <;> rfl

private theorem wing_injective {R U I : Type} (i : I) : Injective (@wing R U I i) :=
  (show LeftInverse forgetWing (wing i) from forgetWing_wing i).injective

/-- An edge of the power remembers both its template edge and its wing. -/
private theorem wingEdges_injective {r a b : ℕ} {I : Type}
    (l h : Fin b → Fin r ⊕ Fin a) (hne : ∀ e, l e ≠ h e)
    (hsimple : Injective (fun e => s(l e, h e)))
    (hnr : ∀ e, (∃ u, l e = .inr u) ∨ (∃ u, h e = .inr u)) :
    Injective (fun p : I × Fin b => s(wing p.1 (l p.2), wing p.1 (h p.2))) := by
  rintro ⟨i, e⟩ ⟨j, d⟩ hed
  change s(wing i (l e), wing i (h e)) = s(wing j (l d), wing j (h d)) at hed
  have hbase := congrArg (Sym2.map forgetWing) hed
  simp only [Sym2.map_mk, forgetWing_wing] at hbase
  have he : e = d := hsimple hbase
  subst d
  rcases Sym2.eq_iff.mp hed with ⟨hl, hh⟩ | ⟨hl, _⟩
  · suffices i = j by subst j; rfl
    rcases hnr e with ⟨u, hu⟩ | ⟨u, hu⟩
    · simpa [hu] using hl
    · simpa [hu] using hh
  · have heq := congrArg forgetWing hl
    simp only [forgetWing_wing] at heq
    exact (hne e heq).elim

/-- A color class on injectively labeled vertices. The two tags may agree (one-copy host),
or distinguish the two parts of a bipartite host. -/
private def colorGraph {V S X C : Type} (label : V → S × X) (left right : S)
    (col : X → X → C) (c : C) : SimpleGraph V :=
  fromRel fun v w => (label v).1 = left ∧ (label w).1 = right ∧ col (label v).2 (label w).2 = c

private theorem free_colorGraph {r a b t B : ℕ} {K V S : Type} [Fintype S] {ha : 0 < a}
    (l h : Fin b → Fin r ⊕ Fin a) (hne : ∀ e, l e ≠ h e)
    (hsimple : Injective (fun e => s(l e, h e)))
    (hnr : ∀ e, (∃ u, l e = .inr u) ∨ (∃ u, h e = .inr u))
    (col : (Fin b → K) → (Fin b → K) → Fin a → K) (bound : BoundedWings r a b ha K B col)
    (label : V ↪ S × (Fin b → K)) (left right : S) (c : Fin a → K)
    (ht : Fintype.card S * 2 ^ b * B < t) :
    (powerGraph l h t).Free (colorGraph label left right col c) := by
  classical
  rintro ⟨f⟩
  let g : Fin r ⊕ Fin t × Fin a → S × (Fin b → K) := label ∘ f
  have hg : Injective g := label.injective.comp f.injective
  let R (v w : S × (Fin b → K)) := v.1 = left ∧ w.1 = right ∧ col v.2 w.2 = c
  let L (i : Fin t) (e : Fin b) := g (wing i (l e))
  let H (i : Fin t) (e : Fin b) := g (wing i (h e))
  have hedge (i : Fin t) (e : Fin b) : R (L i e) (H i e) ∨ R (H i e) (L i e) := by
    have hadj : (powerGraph l h t).Adj (wing i (l e)) (wing i (h e)) :=
      ⟨(wing_injective i).ne (hne e), Or.inl ⟨i, e, rfl, rfl⟩⟩
    exact (f.toHom.map_rel' hadj).2
  let mask (i : Fin t) : S × (Fin b → Bool) :=
    ((g (.inr (i, ⟨0, ha⟩))).1, fun e => decide (R (L i e) (H i e)))
  obtain ⟨σ, hσ⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card mask (by simpa using ht)
  let I := {i : Fin t // mask i = σ}
  have hlarge : B < Fintype.card I := by simpa [I, Fintype.card_subtype] using hσ
  let l' (e : Fin b) := if σ.2 e then l e else h e
  let h' (e : Fin b) := if σ.2 e then h e else l e
  let incl : Fin r ⊕ I × Fin a → Fin r ⊕ Fin t × Fin a := Sum.map id (Prod.map Subtype.val id)
  have hi : Injective incl := Sum.map_injective.mpr ⟨injective_id, fun ⟨i, u⟩ ⟨j, v⟩ hij =>
    Prod.ext (Subtype.ext (congrArg Prod.fst hij)) (congrArg (@Prod.snd (Fin t) (Fin a)) hij)⟩
  let tagged := g ∘ incl
  let z (v : Fin r ⊕ I × Fin a) := (tagged v).2
  have htagged : Injective tagged := hg.comp hi
  have hwing (i : I) (v : Fin r ⊕ Fin a) : tagged (wing i v) = g (wing (i : Fin t) v) := by
    cases v <;> rfl
  have horient (i : I) (e : Fin b) : R (tagged (wing i (l' e))) (tagged (wing i (h' e))) := by
    rw [hwing, hwing]
    have hm := congrFun (congrArg Prod.snd i.property) e
    cases hs : σ.2 e with
    | false =>
      have hn : ¬R (L i e) (H i e) := by simpa [mask, hs] using hm
      simpa [l', h', hs, L, H] using (hedge i e).resolve_left hn
    | true =>
      have hc : R (L i e) (H i e) := by simpa [mask, hs] using hm
      simpa [l', h', hs, L, H] using hc
  apply hlarge.not_ge (bound I l' h' z c ?_ ?_ (fun i e => (horient i e).2.2))
  · have hswap (i : I) (e : Fin b) :
        s(wing i (l' e), wing i (h' e)) = s(wing i (l e), wing i (h e)) := by
      cases hs : σ.2 e <;> simp only [l', h', hs, Bool.false_eq_true, if_false, if_true]
      exact Sym2.eq_swap
    rintro ⟨i, e⟩ ⟨j, d⟩ hpt
    have h₁ : wing i (l' e) = wing j (l' d) := htagged <| Prod.ext
      ((horient i e).1.trans (horient j d).1.symm) (congrArg Prod.fst hpt)
    have h₂ : wing i (h' e) = wing j (h' d) := htagged <| Prod.ext
      ((horient i e).2.1.trans (horient j d).2.1.symm)
      (congrArg (@Prod.snd (Fin b → K) (Fin b → K)) hpt)
    apply wingEdges_injective l h hne hsimple hnr
    change s(wing i (l e), wing i (h e)) = s(wing j (l d), wing j (h d))
    rw [← hswap i e, ← hswap j d, h₁, h₂]
  · have hside (i : I) : (tagged (.inr (i, ⟨0, ha⟩))).1 = σ.1 := congrArg Prod.fst i.property
    intro i j hij
    have he := htagged (Prod.ext ((hside i).trans (hside j).symm) hij)
    simpa only [Sum.inr.injEq, Prod.mk.injEq, and_true] using he

/-- Finite lower construction. Any `n` vertices that fit in the vector space admit a graph
avoiding the specified power and having at least `n.choose 2 / (card K)^a` edges (the bound
below is written without division). -/
theorem large_graph {r a b t B n : ℕ} {ha : 0 < a} {K : Type} [Fintype K] [Nonempty K]
    (l h : Fin b → Fin r ⊕ Fin a) (hne : ∀ e, l e ≠ h e)
    (hsimple : Injective (fun e => s(l e, h e)))
    (hnr : ∀ e, (∃ u, l e = .inr u) ∨ (∃ u, h e = .inr u))
    (col : (Fin b → K) → (Fin b → K) → Fin a → K) (bound : BoundedWings r a b ha K B col)
    (ht : 2 ^ b * B < t) (hn : n ≤ (Fintype.card K) ^ b) :
    ∃ G : SimpleGraph (Fin n), ∃ _ : DecidableRel G.Adj, (powerGraph l h t).Free G ∧
      n.choose 2 ≤ #G.edgeFinset * (Fintype.card K) ^ a := by
  classical
  obtain ⟨label⟩ := Embedding.nonempty_of_card_le (α := Fin n)
    (β := Unit × (Fin b → K)) (by simpa using hn)
  let S := (⊤ : SimpleGraph (Fin n)).edgeFinset
  -- Choose one ordering per unordered pair only for counting. The host contains both
  -- orientations allowed by its color, so this choice is immaterial for freeness.
  let color (e : Sym2 (Fin n)) := col (label e.out.1).2 (label e.out.2).2
  have repr (e : Sym2 (Fin n)) : s(e.out.1, e.out.2) = e := e.out_eq
  have covers (c : Fin a → K) :
      S.filter (fun e => color e = c) ⊆ (colorGraph label () () col c).edgeFinset := by
    intro e he
    obtain ⟨htop, hc⟩ := mem_filter.mp he
    have hmem := mem_edgeFinset.mp htop
    change e ∈ (⊤ : SimpleGraph (Fin n)).edgeSet at hmem
    rw [← repr e, mem_edgeSet, top_adj] at hmem
    rw [mem_edgeFinset, ← repr e, mem_edgeSet]
    exact ⟨hmem, Or.inl ⟨Subsingleton.elim _ _, Subsingleton.elim _ _, hc⟩⟩
  obtain ⟨c, _, hmax⟩ := exists_max_image (univ : Finset (Fin a → K))
    (fun c' => #(colorGraph label () () col c').edgeFinset) univ_nonempty
  refine ⟨colorGraph label () () col c, inferInstanceAs (DecidableRel _),
    free_colorGraph l h hne hsimple hnr col bound label () () c (by simpa using ht), ?_⟩
  have hcount := card_le_mul_card_image_of_maps_to (s := S) (t := univ) (f := color)
    (fun _ _ => mem_univ _) #(colorGraph label () () col c).edgeFinset
    (fun c' hc' => (card_le_card (covers c')).trans (hmax c' hc'))
  simpa only [S, card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin, card_univ,
    Fintype.card_fun] using hcount

/-- At the natural field scale the bipartite host on two copies of `K^b` has a color class
with at least `q^(2*b-a)` edges, where `q = card K`. One extra Boolean in the pigeonhole
argument records the side of the designated nonroot. -/
theorem large_bipartite_graph {r a b t B : ℕ} {ha : 0 < a} (hab : a < b)
    {K : Type} [Fintype K] [Nonempty K] (l h : Fin b → Fin r ⊕ Fin a)
    (hne : ∀ e, l e ≠ h e) (hsimple : Injective (fun e => s(l e, h e)))
    (hnr : ∀ e, (∃ u, l e = .inr u) ∨ (∃ u, h e = .inr u))
    (col : (Fin b → K) → (Fin b → K) → Fin a → K) (bound : BoundedWings r a b ha K B col)
    (ht : 2 * 2 ^ b * B < t) :
    ∃ G : SimpleGraph (Bool × (Fin b → K)), ∃ _ : DecidableRel G.Adj,
      G.IsBipartite ∧ (powerGraph l h t).Free G ∧
        (Fintype.card K) ^ (2 * b - a) ≤ #G.edgeFinset := by
  classical
  let X := Fin b → K
  let cellColor (p : X × X) := col p.1 p.2
  have havg : Fintype.card (Fin a → K) * (Fintype.card K) ^ (2 * b - a) ≤
      Fintype.card (X × X) := by
    simp only [X, Fintype.card_fun, Fintype.card_fin, Fintype.card_prod]
    rw [← pow_add, ← pow_add, Nat.add_sub_of_le (by omega : a ≤ 2 * b), two_mul]
  obtain ⟨c, hc⟩ := Fintype.exists_le_card_fiber_of_mul_le_card cellColor havg
  let label := Function.Embedding.refl (Bool × X)
  let G := colorGraph label false true col c
  refine ⟨G, inferInstanceAs (DecidableRel G.Adj), ?_,
    free_colorGraph l h hne hsimple hnr col bound label false true c (by simpa using ht), ?_⟩
  · have coloring : G.Coloring Bool := Coloring.mk Prod.fst (by
      intro v w hvw heq
      rcases hvw.2 with ⟨h₁, h₂, _⟩ | ⟨h₁, h₂, _⟩
      · exact Bool.false_ne_true (h₁.symm.trans (heq.trans h₂))
      · exact Bool.false_ne_true (h₁.symm.trans (heq.symm.trans h₂)))
    simpa only [Fintype.card_bool] using coloring.colorable
  · let edge (p : X × X) : Sym2 (Bool × X) := s((false, p.1), (true, p.2))
    have hinj : Injective edge := by
      rintro ⟨x, y⟩ ⟨x', y'⟩ he
      simpa [edge, Sym2.eq_iff] using he
    apply hc.trans (card_le_card_of_injOn edge ?_ hinj.injOn)
    intro p hp
    have hc' := (mem_filter.mp hp).2
    apply mem_edgeFinset.mpr
    exact ⟨by simp [Prod.mk.injEq], Or.inl ⟨rfl, rfl, hc'⟩⟩

private theorem pow_sub_ratio_le {a b n q x : ℕ} (hb : 0 < b) (hn : 2 ≤ n)
    (hs : q ^ b ≤ n) (hcount : n.choose 2 ≤ x * (2 * q) ^ a) :
    (n : ℝ) ^ (2 - (a : ℝ) / b) ≤ (4 * (2 : ℝ) ^ a) * x := by
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hq : (q : ℝ) ^ a ≤ (n : ℝ) ^ ((a : ℝ) / b) := calc
    (q : ℝ) ^ a = ((q : ℝ) ^ b) ^ ((a : ℝ) / b) := by
      rw [← Real.rpow_natCast_mul (Nat.cast_nonneg q),
        show (b : ℝ) * ((a : ℝ) / b) = a by field_simp, Real.rpow_natCast]
    _ ≤ _ := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hs) (by positivity)
  have hc : ((n.choose 2 : ℕ) : ℝ) ≤ (x : ℝ) * (2 * (q : ℝ)) ^ a := by exact_mod_cast hcount
  rw [mul_pow] at hc
  rw [Real.rpow_sub hnpos, Real.rpow_two, div_le_iff₀ (Real.rpow_pos_of_pos hnpos _)]
  calc
    (n : ℝ) ^ 2 ≤ 4 * (n.choose 2 : ℝ) := by
      rw [Nat.cast_choose_two]
      nlinarith [mul_nonneg hnpos.le (sub_nonneg.mpr hn')]
    _ ≤ 4 * ((x : ℝ) * ((2 : ℝ) ^ a * (q : ℝ) ^ a)) := by gcongr
    _ ≤ 4 * ((x : ℝ) * ((2 : ℝ) ^ a * (n : ℝ) ^ ((a : ℝ) / b))) := by gcongr
    _ = _ := by ring

/-- Bounded-wing colorings over sufficiently large finite extensions of `ZMod 2` imply the
extremal lower bound, for every sufficiently large power of this rooted edge template.
No bipartition choice, balance condition or hypothesis on isolated vertices is needed. -/
theorem powerGraph_lower_of_colorings {r a b : ℕ} (ha : 0 < a) (hab : a < b)
    (l h : Fin b → Fin r ⊕ Fin a) (hne : ∀ e, l e ≠ h e)
    (hsimple : Injective (fun e => s(l e, h e)))
    (hnr : ∀ e, (∃ u, l e = .inr u) ∨ (∃ u, h e = .inr u))
    (hc : HasWingColorings r a b ha) :
    ∃ t0 : ℕ, ∀ t ≥ t0,
      (fun n : ℕ => (n : ℝ) ^ (2 - (a : ℝ) / (b : ℝ))) =O[atTop]
        (fun n : ℕ => (extremalNumber n (powerGraph l h t) : ℝ)) := by
  classical
  obtain ⟨B, M, hcolor⟩ := hc
  refine ⟨2 ^ b * B + 1, fun t ht => ?_⟩
  have ht' : 2 ^ b * B < t := ht
  apply IsBigO.of_bound (4 * (2 : ℝ) ^ a)
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop ((2 ^ b) ^ M)] with n hn hnM
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _),
    Real.norm_of_nonneg (Nat.cast_nonneg _)]
  -- Successive powers of `2^b` bracket n. The larger field has room for an injection
  -- of all n vertices; the smaller scale controls the number of colors in the estimate.
  let s := Nat.log (2 ^ b) n
  have hd : 1 < 2 ^ b := Nat.one_lt_pow (by omega) (by decide)
  have hMs : M ≤ s := Nat.le_log_of_pow_le hd hnM
  have hMq : M < 2 ^ (s + 1) := (hMs.trans (Nat.le_succ s)).trans_lt (Nat.lt_pow_self (by decide))
  let K := GaloisField 2 (s + 1)
  let : Fintype K := Fintype.ofFinite K
  have hK : Fintype.card K = 2 ^ (s + 1) := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 _ (Nat.succ_ne_zero _)
  obtain ⟨col, bound⟩ := hcolor K (by rwa [hK])
  have hnfit : n ≤ (Fintype.card K) ^ b := by
    rw [hK, pow_right_comm]
    exact (Nat.lt_pow_succ_log_self hd n).le
  obtain ⟨G, dG, hf, hcount⟩ := large_graph l h hne hsimple hnr col bound ht' hnfit
  have hedge : #G.edgeFinset ≤ extremalNumber n (powerGraph l h t) := by
    simpa only [Fintype.card_fin] using card_edgeFinset_le_extremalNumber hf
  have hcount' := hcount.trans (Nat.mul_le_mul_right _ hedge)
  rw [hK, pow_succ' 2 s] at hcount'
  have hs : (2 ^ s) ^ b ≤ n := by
    rw [pow_right_comm]; exact Nat.pow_log_le_self _ (by omega)
  exact pow_sub_ratio_le (ha.trans hab) hn hs hcount'

end Erdos571
