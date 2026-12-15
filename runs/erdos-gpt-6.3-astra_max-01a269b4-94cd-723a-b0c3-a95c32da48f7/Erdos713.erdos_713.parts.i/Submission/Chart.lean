import Submission.PlaneDef

/-! Padded coordinates for a pair of carriers, and the two-point law of their projections. -/

namespace EP713
open SimpleGraph Finset
open scoped Classical BigOperators

namespace ChartConstruction
noncomputable section
variable {V : Type} {G R : SimpleGraph V} {L M : V} {q : ℕ}

/-- Total version of the operation of taking a unique common neighbor. -/
private def joint (R : SimpleGraph V) (a b : V) : V :=
  if h : ∃ x, Join R a b x then h.choose else a

private lemma joint_eq {a b x : V} (h : Join R a b x) : joint R a b = x := by
  have hex : ∃ x, Join R a b x := ⟨x, h⟩
  rw [joint, dif_pos hex]
  exact h.uniq _ hex.choose_spec.left hex.choose_spec.right

private structure Pad (R : SimpleGraph V) (L M : V) (q : ℕ) where
  f : Fin q → V
  g : Fin q → V
  fi : Function.Injective f
  gi : Function.Injective g
  fg : ∀ i j, f i ≠ g j
  fcar : ∀ i, f i ≠ L ∧ f i ≠ M
  gcar : ∀ j, g j ≠ L ∧ g j ≠ M
  cover : ∀ {x c t y}, Spot R L M x c t y → (∃ i, f i = x) ∧ ∃ j, g j = y

/-- A spot input cannot be on M: uniqueness on M would identify it with the output.
Thus we can reserve *all* neighbors of M while padding the inputs. -/
private lemma pad_exists [Fintype V] (hc : Fintype.card V = q^2) (hq : 3 ≤ q)
    (hr : ∀ v, R.degree v ≤ q) (hne : L ≠ M) (hna : ¬ R.Adj L M) :
    Nonempty (Pad R L M q) := by
  let U : Finset V := univ \ {L, M}
  have memU (x : V) : x ∈ U ↔ x ≠ L ∧ x ≠ M := by simp [U, not_or]
  have hu : q + q ≤ #U := by
    refine le_trans ?_ (le_card_sdiff _ _)
    rw [card_univ, hc, card_pair hne]
    have : q + q + 2 ≤ q^2 := by nlinarith
    omega
  have room (s : Finset V) (hs : #s ≤ q) : q ≤ #(U \ s) :=
    (show q ≤ #U - #s by omega).trans (le_card_sdiff _ _)
  let N := R.neighborFinset L
  let T := R.neighborFinset M
  have hn : #N ≤ q := by rw [card_neighborFinset_eq_degree]; exact hr L
  have ht : #T ≤ q := by rw [card_neighborFinset_eq_degree]; exact hr M
  have hsub : N \ T ⊆ U \ T := by
    intro x hx
    obtain ⟨hx, hx'⟩ := mem_sdiff.mp hx
    have ha := (R.mem_neighborFinset L x).mp hx
    exact mem_sdiff.mpr ⟨(memU x).mpr ⟨ha.ne.symm, fun e => hna (e ▸ ha)⟩, hx'⟩
  obtain ⟨A, hNA, hAU, hA⟩ := exists_subsuperset_card_eq hsub
    ((card_le_card sdiff_subset).trans hn) (room T ht)
  have hsub' : T ⊆ U \ A := by
    intro y hy
    have ha := (R.mem_neighborFinset M y).mp hy
    exact mem_sdiff.mpr ⟨(memU y).mpr ⟨fun e => hna (e ▸ ha.symm), ha.ne.symm⟩,
      fun h => (mem_sdiff.mp (hAU h)).2 hy⟩
  obtain ⟨B, hTB, hBU, hB⟩ := exists_subsuperset_card_eq hsub' ht (room A hA.le)
  let a : Fin q ≃ A := (equivFinOfCardEq hA).symm
  let b : Fin q ≃ B := (equivFinOfCardEq hB).symm
  refine ⟨{
    f := fun i => (a i).val
    g := fun j => (b j).val
    fi := Subtype.val_injective.comp a.injective
    gi := Subtype.val_injective.comp b.injective
    fg := fun i j e => (mem_sdiff.mp (hBU (b j).property)).2 (e ▸ (a i).property)
    fcar := fun i => (memU _).mp (mem_sdiff.mp (hAU (a i).property)).1
    gcar := fun j => (memU _).mp (mem_sdiff.mp (hBU (b j).property)).1
    cover := ?_ }⟩
  intro x c t y h
  have ax : x ∈ A := by
    refine hNA (mem_sdiff.mpr ⟨(R.mem_neighborFinset L x).mpr h.lx.left, fun hx => ?_⟩)
    exact h.xy.ne (h.my.uniq x ((R.mem_neighborFinset M x).mp hx) h.lx.right)
  have by' : y ∈ B := hTB ((R.mem_neighborFinset M y).mpr h.my.left)
  exact ⟨⟨a.symm ⟨x, ax⟩, congrArg Subtype.val (a.apply_symm_apply ⟨x, ax⟩)⟩,
    ⟨b.symm ⟨y, by'⟩, congrArg Subtype.val (b.apply_symm_apply ⟨y, by'⟩)⟩⟩

/-- Both projections of the graph of the partial correspondence are injective:
from either endpoint and the center one recovers the transversal and hence the other endpoint. -/
private lemma perm_exists (a : Pad R L M q) (c : V) :
    ∃ F : Equiv.Perm (Fin q), ∀ i j t, Spot R L M (a.f i) c t (a.g j) → F i = j := by
  let D := {z : Fin q × Fin q // ∃ t, Spot R L M (a.f z.1) c t (a.g z.2)}
  have fi : Function.Injective (fun z : D => z.val.1) := by
    rintro ⟨⟨i,j⟩, t, h⟩ ⟨⟨i',j'⟩, t', h'⟩ (e : i = i')
    subst i'
    have et := h.xc.uniq t' h'.xc.left h'.xc.right
    subst t'
    exact Subtype.ext (Prod.ext rfl (a.gi (h'.my.uniq _ h.my.left h.my.right)))
  have gi : Function.Injective (fun z : D => z.val.2) := by
    rintro ⟨⟨i,j⟩, t, h⟩ ⟨⟨i',j'⟩, t', h'⟩ (e : j = j')
    subst j'
    have et := h.yc.uniq t' h'.yc.left h'.yc.right
    subst t'
    exact Subtype.ext (Prod.ext (a.fi (h'.lx.uniq _ h.lx.left h.lx.right)) rfl)
  obtain ⟨F,hF⟩ := Equiv.Perm.exists_extending_pair _ _ fi gi
  exact ⟨F, fun i j t h => hF ⟨(i,j), t, h⟩⟩

private def used (f g : Fin q → V) : Finset V := univ.image f ∪ univ.image g

/-- Agreement with the original geometry, including coverage except at forbidden transversals. -/
private structure Faithful (p : Chart G (Fin q)) (R : SimpleGraph V) (L M : V) : Prop where
  spot : ∀ c i, p.ok c i → Spot R L M (p.f i) c (p.t c i) (p.g (p.F c i))
  covers : ∀ {x c t y}, Spot R L M x c t y → t ∉ used p.f p.g →
    ∃ i, p.f i = x ∧ p.t c i = t ∧ p.ok c i

private lemma make (a : Pad R L M q) (hne : L ≠ M) (hRG : R ≤ G) :
    ∃ p : Chart G (Fin q), Faithful p R L M := by
  choose F hF using perm_exists a
  let line := fun c i => joint R (a.f i) c
  let ok := fun c i => Spot R L M (a.f i) c (line c i) (a.g (F c i)) ∧
    line c i ∉ used a.f a.g
  let p : Chart G (Fin q) := {
    L := L
    M := M
    lm := hne
    f := a.f
    g := a.g
    fi := a.fi
    gi := a.gi
    fg := a.fg
    fcar := a.fcar
    gcar := a.gcar
    F := F
    t := line
    ok := ok
    left := fun _ _ h => ⟨hRG h.1.lx.left, hRG h.1.lx.right⟩
    right := fun _ _ h => ⟨hRG h.1.my.left, hRG h.1.my.right⟩
    center := fun _ _ h => hRG h.1.xc.right.symm
    tcar := fun _ _ h => ⟨h.1.lx.ne.symm, h.1.my.ne.symm⟩
    tf := fun _ _ h j e => h.2 (mem_union_left _ (mem_image.mpr ⟨j, mem_univ _, e.symm⟩))
    tg := fun _ _ h j e => h.2 (mem_union_right _ (mem_image.mpr ⟨j, mem_univ _, e.symm⟩))
    uniq := by
      intro c d i j hi hj he
      have l := hi.1.lx
      have m := hi.1.my
      rw [he] at l m
      exact ⟨a.fi (hj.1.lx.uniq _ l.left l.right), a.gi (hj.1.my.uniq _ m.left m.right)⟩ }
  refine ⟨p, fun _ _ h => h.1, ?_⟩
  intro x c t y h ht
  obtain ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩ := a.cover h
  have he : line c i = t := joint_eq h.xc
  refine ⟨i, rfl, he, ?_⟩
  change ok c i
  unfold ok
  rw [he, hF c i j t h]
  exact ⟨h, ht⟩

/-- On these triples, the two projections are recorded, and the transversals
jointly determine the center. -/
private def Usable (p : Chart G (Fin q)) (R : SimpleGraph V) (z : V × Fin q × Fin q) : Prop :=
  p.ok z.1 z.2.1 ∧ p.ok z.1 z.2.2 ∧ Join R (p.t z.1 z.2.1) (p.t z.1 z.2.2) z.1

/-- To encode a pair lost to a forbidden transversal `t`, store `t`, the *other*
input and the center. The missing input can be recovered as `joint R L t`. -/
private def discards [Fintype V] (p : Chart G (Fin q)) (R : SimpleGraph V) (L : V) :
    Finset (Σ _ : V, V × V) :=
  (used p.f p.g).sigma fun t => R.neighborFinset L ×ˢ R.neighborFinset t

private lemma discards_count [Fintype V] (hr : ∀ v, R.degree v ≤ q) (L : V)
    (p : Chart G (Fin q)) : #(discards p R L) ≤ 2*q^3 := by
  have hi (f : Fin q → V) : #(univ.image f) ≤ q := by
    simpa only [card_univ, Fintype.card_fin] using (card_image_le (s := univ) (f := f))
  have hs : #(used p.f p.g) ≤ 2*q := by
    rw [two_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add (hi p.f) (hi p.g))
  rw [discards, card_sigma]
  calc
    _ ≤ #(used p.f p.g) • (q*q) := by
      apply sum_le_card_nsmul
      intro t _
      simp only [card_product, card_neighborFinset_eq_degree]
      exact Nat.mul_le_mul (hr L) (hr t)
    _ ≤ 2*q * (q*q) := by rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ hs
    _ = _ := by ring

private lemma pairs_count [Fintype V] (hr : ∀ v, R.degree v ≤ q)
    {p : Chart G (Fin q)} (hp : Faithful p R L M) :
    #(pairsAt R L M) ≤ #{z | Usable p R z} + 4*q^3 := by
  let S := univ.filter (Usable p R)
  let A := S.image fun z => (p.f z.2.1, p.f z.2.2, z.1)
  let B := (discards p R L).image fun ⟨t,x',c⟩ => (joint R L t, x', c)
  let B' := (discards p R L).image fun ⟨t',x,c⟩ => (x, joint R L t', c)
  have hs : pairsAt R L M ⊆ A ∪ (B ∪ B') := by
    rintro ⟨x,x',c⟩ hz
    obtain ⟨t,y,t',y',h,h',hj⟩ := (mem_filter.mp hz).2
    by_cases ht : t ∈ used p.f p.g
    · refine mem_union_right _ (mem_union_left _
        (mem_image.mpr ⟨⟨t,x',c⟩, ?_, Prod.ext (joint_eq h.lx) rfl⟩))
      exact mem_sigma.mpr ⟨ht, mem_product.mpr ⟨(R.mem_neighborFinset _ _).mpr h'.lx.left,
        (R.mem_neighborFinset _ _).mpr hj.left⟩⟩
    by_cases ht' : t' ∈ used p.f p.g
    · refine mem_union_right _ (mem_union_right _
        (mem_image.mpr ⟨⟨t',x,c⟩, ?_, Prod.ext rfl (Prod.ext (joint_eq h'.lx) rfl)⟩))
      exact mem_sigma.mpr ⟨ht', mem_product.mpr ⟨(R.mem_neighborFinset _ _).mpr h.lx.left,
        (R.mem_neighborFinset _ _).mpr hj.right⟩⟩
    obtain ⟨i, ei, ti, oi⟩ := hp.covers h ht
    obtain ⟨j, ej, tj, oj⟩ := hp.covers h' ht'
    refine mem_union_left _ (mem_image.mpr ⟨(c,i,j),
      mem_filter.mpr ⟨mem_univ _, oi, oj, ?_⟩, Prod.ext ei (Prod.ext ej rfl)⟩)
    change Join R (p.t c i) (p.t c j) c
    rw [ti, tj]
    exact hj
  have hd := discards_count hr L p
  calc
    _ ≤ #(A ∪ (B ∪ B')) := card_le_card hs
    _ ≤ #S + (2*q^3 + 2*q^3) := by
      refine (card_union_le _ _).trans (Nat.add_le_add card_image_le ?_)
      exact (card_union_le _ _).trans
        (Nat.add_le_add (card_image_le.trans hd) (card_image_le.trans hd))
    _ = _ := by rw [show 2*q^3 + 2*q^3 = 4*q^3 by ring]

private def quad (p : Chart G (Fin q)) (z : V × Fin q × Fin q) :
    Fin q × Fin q × Fin q × Fin q :=
  (z.2.1, z.2.2, p.F z.1 z.2.1, p.F z.1 z.2.2)

/-- The input/output pairs recover both transversals by their endpoint joins;
the join of the transversals then recovers the center. -/
private lemma quad_inj {p : Chart G (Fin q)} (hp : Faithful p R L M) :
    Set.InjOn (quad p) {z | Usable p R z} := by
  rintro ⟨c,i,j⟩ hc ⟨d,i',j'⟩ hd he
  simp only [quad, Prod.mk.injEq] at he
  rcases he with ⟨rfl, rfl, ei, ej⟩
  simp only [Set.mem_ofPred_eq, Usable] at hc hd
  obtain ⟨hci,hcj,hc⟩ := hc
  obtain ⟨hdi,hdj,hd⟩ := hd
  have recover (k : Fin q) (hk : p.ok c k) (hk' : p.ok d k) (e : p.F c k = p.F d k) :
      p.t c k = p.t d k := by
    have h := (hp.spot c k hk).xy
    rw [e] at h
    exact (hp.spot d k hk').xy.uniq _ h.left h.right
  rw [recover i hci hdi ei, recover j hcj hdj ej] at hc
  exact Prod.ext (hd.uniq _ hc.left hc.right) rfl

/-- An injection on a large part of a finite space can be coupled with the uniform
law on an equicardinal target by extending it to a bijection. -/
private lemma couple {A B : Type} [Fintype A] [Fintype B] {s : A → Prop} {δ : ℝ}
    (hc : Fintype.card A = Fintype.card B) (hl : Round.Likely δ s)
    (v : A → B) (hi : Set.InjOn v {a | s a})
    (f : B → ℝ) (h0 : ∀ b, 0 ≤ f b) (h1 : ∀ b, f b ≤ 1) :
    (𝔼 a, f (v a)) ≤ (𝔼 b, f b) + δ := by
  let e := Fintype.equivOfCardEq hc
  have hj : Function.Injective (fun a : Subtype s => v a.val) :=
    fun a b h => Subtype.ext (hi a.property b.property h)
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair (fun a : Subtype s => e a.val) _
    (e.injective.comp Subtype.val_injective) hj
  let w := e.trans σ
  have hw : (𝔼 a, f (w a)) = (𝔼 b, f b) := Fintype.expect_equiv w _ _ fun _ => rfl
  calc
    _ ≤ 𝔼 a, (f (w a) + Round.err (s a)) := by
      apply expect_le_expect
      intro a _
      by_cases ha : s a
      · have he : w a = v a := hσ ⟨a,ha⟩
        rw [he]
        exact le_add_of_nonneg_right (Round.err_nonneg _)
      · rw [Round.err, if_neg ha]
        exact (h1 _).trans (le_add_of_nonneg_left (h0 _))
    _ ≤ _ := by rw [expect_add_distrib, hw]; exact add_le_add le_rfl hl

private lemma expand_pair {X Y : Type} [Fintype X] [Fintype Y] (f : X × Y → ℝ) :
    (𝔼 z, f z) = (𝔼 x, 𝔼 y, f (x,y)) := by
  simpa only [univ_product_univ] using expect_product univ univ f

private lemma transfer [Fintype V] [Nonempty (Fin q)] (hc : Fintype.card V = q^2)
    {p : Chart G (Fin q)} (hp : Faithful p R L M) {δ : ℝ} (h : Round.Likely δ (Usable p R)) :
    p.Good δ := by
  constructor
  · have hl := h.mono (q := fun z => p.ok z.1 z.2.1) (fun _ hz => hz.1)
    unfold Round.Likely at hl
    simpa only [expand_pair, Fintype.expect_const] using hl
  · intro f h0 h1
    have hcard : Fintype.card (V × Fin q × Fin q) = Fintype.card (Fin q × Fin q × Fin q × Fin q) := by
      simp only [Fintype.card_prod, Fintype.card_fin, hc]
      ring
    have hl := couple hcard h (quad p) (quad_inj hp)
      (fun z => f z.1 z.2.1 z.2.2.1 z.2.2.2) (fun _ => h0 _ _ _ _) (fun _ => h1 _ _ _ _)
    simpa only [expand_pair, quad] using hl

end
end ChartConstruction

variable {V : Type} [Fintype V]

open ChartConstruction in
theorem good_chart {q : ℕ} (G R : SimpleGraph V) (hc : Fintype.card V = q^2) (hRG : R ≤ G)
    (d : ℝ) (hd : 0 < d) (hle : d ≤ 1/1000) (hq : 1 ≤ d * (q:ℝ))
    (hr : ∀ v, R.degree v ≤ q)
    (L M : V) (hne : L ≠ M) (hna : ¬ R.Adj L M)
    (hcells : (1-d) * (q:ℝ)^4 ≤ ((pairsAt R L M).card : ℝ)) :
    ∃ p : Chart G (Fin q), p.Good (100*d) := by
  have hq3 : 3 ≤ q := by
    have h : (3:ℝ) ≤ q := by
      linarith only [hq, mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg (α := ℝ) q)]
    exact_mod_cast h
  let : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
  let : Nonempty V := ⟨L⟩
  obtain ⟨a⟩ := pad_exists hc hq3 hr hne hna
  obtain ⟨p,hp⟩ := make a hne hRG
  refine ⟨p, transfer hc hp ?_⟩
  rw [Round.Likely.iff_card]
  have hcard : Fintype.card (V × Fin q × Fin q) = q^4 := by
    simp only [Fintype.card_prod, Fintype.card_fin, hc]
    ring
  rw [hcard, Nat.cast_pow]
  have loss : (#(pairsAt R L M) : ℝ) ≤ (#{z | Usable p R z} : ℝ) + 4*(q:ℝ)^3 := by
    exact_mod_cast pairs_count hr hp
  have hdq : 0 ≤ d * (q:ℝ)^4 := by positivity
  linarith only [hcells, loss, hdq, mul_le_mul_of_nonneg_right hq (show 0 ≤ (q:ℝ)^3 by positivity)]

end EP713
