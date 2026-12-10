import Submission.Polynomials

/-! # Specialization of the generic page obstruction

Finite counterexamples on every principal open give, in a single ultrapower,
algebraically independent coefficients and a copy on Cantor-indexed pages.
The host sides of the vertices need not agree with the coloring of the pattern.
-/

namespace E571

open Filter
open MvPolynomial (aeval)

noncomputable section

private abbrev L := AlgebraicClosure (ZMod 2)
private abbrev U : Filter ℕ := hyperfilter ℕ
private abbrev Ultra := Germ U L
private abbrev quotientMap : (ℕ → L) →+* Ultra := Germ.coeRingHom U

local instance : Algebra (ZMod 2) Ultra :=
  (quotientMap.comp (algebraMap (ZMod 2) (ℕ → L))).toAlgebra

/-- Pass a sequence of tuples to the germ of each coordinate. -/
private def family {I : Type} (v : ℕ → I → L) : I → Ultra :=
  fun i => quotientMap (fun n => v n i)

private theorem aeval_family {I : Type} (c : ℕ → I → L) (p : MvPolynomial I (ZMod 2)) :
    aeval (family c) p = quotientMap (fun n => aeval (c n) p) := by
  induction p using MvPolynomial.induction_on with
  | C r => simp only [MvPolynomial.aeval_C]; rfl
  | add p q hp hq => simp only [map_add, hp, hq]; rfl
  | mul_X p i hp => simp only [map_mul, MvPolynomial.aeval_X, hp]; rfl

private theorem score_family {I : Type} [Fintype I] {d : ℕ}
    (c : ℕ → Word I d → L) (z : ℕ → I → L) :
    score (family c) (family z) = quotientMap (fun n => score (c n) (z n)) := by
  classical
  let w (m : Word I d) (i : Fin d) (n : ℕ) := (m i).elim 1 (z n)
  have hw (m : Word I d) (i : Fin d) : (m i).elim 1 (family z) = quotientMap (w m i) := by
    cases h : m i <;> simp [w, h, family]
    rfl
  calc
    score (family c) (family z) = ∑ m, quotientMap (fun n => c n m) * ∏ i, quotientMap (w m i) := by
      simp only [score, family, hw]
    _ = quotientMap (∑ m, (fun n => c n m) * ∏ i, w m i) := by simp only [map_sum, map_mul, map_prod]
    _ = _ := by
      apply congrArg quotientMap
      funext n
      simp only [Finset.sum_apply, Pi.mul_apply, Finset.prod_apply, w, score]

private theorem family_elim {I J : Type} (l : ℕ → I → L) (r : ℕ → J → L) :
    Sum.elim (family l) (family r) = family (fun n => Sum.elim (l n) (r n)) := by
  funext q
  cases q <;> rfl

private theorem eventually_eq_of_family_eq {I : Type} [Finite I] {v w : ℕ → I → L}
    (h : family v = family w) : v =ᶠ[U] w := by
  have hi (i : I) : ∀ᶠ n in U, v n i = w n i := Germ.coe_eq.mp (congrFun h i)
  exact (eventually_all.mpr hi).mono fun _ hn => funext hn

private abbrev Host (e : ℕ) (K : Type) := Vec e K ⊕ Vec e K

private def coords {V : Type} : V ⊕ V → V := Sum.elim id id

private def pack {V : Type} : Bool → V → V ⊕ V
  | true => Sum.inl
  | false => Sum.inr

private theorem side_pack {V : Type} (s : Bool) (v : V) : (pack s v).isLeft = s := by cases s <;> rfl
private theorem coords_pack {V : Type} (s : Bool) (v : V) : coords (pack s v) = v := by cases s <;> rfl
private theorem pack_coords {V : Type} (x : V ⊕ V) : pack x.isLeft (coords x) = x := by cases x <;> rfl

private theorem hasSide {V : Type} (x : ℕ → V ⊕ V) : ∃ s : Bool, ∀ᶠ n in U, (x n).isLeft = s :=
  Ultrafilter.eventually_exists_iff.mp <| Eventually.of_forall fun _ => ⟨_, rfl⟩

private def side {V : Type} (x : ℕ → V ⊕ V) : Bool := (hasSide x).choose

private theorem repack_eventually {V : Type} (x : ℕ → V ⊕ V) :
    ∀ᶠ n in U, pack (side x) (coords (x n)) = x n :=
  (hasSide x).choose_spec.mono fun n hn =>
    (congrArg (fun s => pack s (coords (x n))) hn.symm).trans (pack_coords (x n))

/-- Keep the eventual side of a vertex and take germs of its coordinates. -/
private def liftHost {e : ℕ} (x : ℕ → Host e L) : Host e Ultra :=
  pack (side x) (family (fun n => coords (x n)))

private theorem eventually_eq_of_host_eq {e : ℕ} {x y : ℕ → Host e L}
    (h : liftHost x = liftHost y) : x =ᶠ[U] y := by
  have hs : side x = side y := by simpa only [liftHost, side_pack] using congrArg Sum.isLeft h
  have hv : family (fun n => coords (x n)) = family (fun n => coords (y n)) := by
    simpa only [liftHost, coords_pack] using congrArg coords h
  filter_upwards [repack_eventually x, repack_eventually y, eventually_eq_of_family_eq hv] with n hx hy hn
  exact hx.symm.trans ((congrArg₂ pack hs hn).trans hy)

private theorem adj_lr {a e d : ℕ} {K : Type} [Field K] {c : Param a e d → K} {b : Fin a → K}
    {l r : Vec e K} : (algGraph c b).Adj (.inl l) (.inr r) ↔
      ∀ j, score (fun m => c (j,m)) (Sum.elim l r) = b j := by simp [algGraph]

private theorem transfer_lr {a e d : ℕ} {c : ℕ → Param a e d → L} {b : ℕ → Fin a → L}
    (l r : ℕ → Vec e L) (h : ∀ᶠ n in U, (algGraph (c n) (b n)).Adj (.inl (l n)) (.inr (r n))) :
    (algGraph (family c) (family b)).Adj (.inl (family l)) (.inr (family r)) := by
  apply adj_lr.mpr
  intro j
  rw [family_elim]
  exact (score_family (fun n m => c n (j,m)) _).trans <|
    Germ.coe_eq.mpr (h.mono fun _ hn => adj_lr.mp hn j)

private theorem transfer_packed {a e d : ℕ} {c : ℕ → Param a e d → L} {b : ℕ → Fin a → L}
    {s t : Bool} {v w : ℕ → Vec e L}
    (h : ∀ᶠ n in U, (algGraph (c n) (b n)).Adj (pack s (v n)) (pack t (w n))) :
    (algGraph (family c) (family b)).Adj (pack s (family v)) (pack t (family w)) := by
  cases s <;> cases t
  · obtain ⟨n, hn⟩ := h.exists
    simp [pack, algGraph] at hn
  · exact (transfer_lr w v (h.mono fun _ hn => hn.symm)).symm
  · exact transfer_lr v w h
  · obtain ⟨n, hn⟩ := h.exists
    simp [pack, algGraph] at hn

private theorem transfer_adj {a e d : ℕ} {c : ℕ → Param a e d → L} {b : ℕ → Fin a → L}
    {x y : ℕ → Host e L} (h : ∀ᶠ n in U, (algGraph (c n) (b n)).Adj (x n) (y n)) :
    (algGraph (family c) (family b)).Adj (liftHost x) (liftHost y) := by
  apply transfer_packed
  filter_upwards [repack_eventually x, repack_eventually y, h] with n hx hy hn
  rwa [hx, hy]

/-- Arrange independence simultaneously with any sequence of bad properties that
can be realized off the zero locus of each nonzero polynomial. -/
private theorem independent_choices {I : Type} [Countable I] (Bad : ℕ → (I → L) → Prop)
    (bad : ∀ n (p : MvPolynomial I (ZMod 2)), p ≠ 0 → ∃ c, aeval c p ≠ 0 ∧ Bad n c) :
    ∃ c : ℕ → I → L, AlgebraicIndependent (ZMod 2) (family c) ∧ ∀ n, Bad n (c n) := by
  classical
  let NZ := {p : MvPolynomial I (ZMod 2) // p ≠ 0}
  have : Countable (MvPolynomial I (ZMod 2)) := AddMonoidAlgebra.coeff_injective.countable
  have : Nonempty NZ := ⟨⟨1, one_ne_zero⟩⟩
  obtain ⟨q, hq⟩ := exists_surjective_nat NZ
  let product (n : ℕ) : MvPolynomial I (ZMod 2) := ∏ k ∈ Finset.range n, (q k).val
  have hnz (n) : product n ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => (q k).property
  choose c hc hbad using fun n => bad n (product n) (hnz n)
  refine ⟨c, algebraicIndependent_iff.mpr ?_, hbad⟩
  intro p hz
  by_contra hp
  obtain ⟨k, hk⟩ := hq ⟨p, hp⟩
  have hval : (q k).val = p := congrArg Subtype.val hk
  have hne : ∀ᶠ n in U, aeval (c n) p ≠ 0 := by
    filter_upwards [Nat.hyperfilter_le_atTop (eventually_gt_atTop k)] with n hn
    have hprod : (∏ i ∈ Finset.range n, aeval (c n) (q i).val) ≠ 0 := by
      simpa only [product, map_prod] using hc n
    simpa only [hval] using Finset.prod_ne_zero_iff.mp hprod k (Finset.mem_range.mpr hn)
  have heq : ∀ᶠ n in U, aeval (c n) p = 0 := Germ.coe_eq.mp ((aeval_family c p).symm.trans hz)
  obtain ⟨_, hn, he⟩ := (hne.and heq).exists
  exact hn he

/-- Use exactly as many pages at stage `n` as there are length-`n` binary words. -/
private abbrev pageCount (n : ℕ) := Fintype.card (Fin n → Bool)

private def prefixIndex (n : ℕ) (s : ℕ → Bool) : Fin (pageCount n) :=
  Fintype.equivFin (Fin n → Bool) (fun i => s i)

private theorem prefix_ne {s t : ℕ → Bool} (h : s ≠ t) : ∀ᶠ n in U, prefixIndex n s ≠ prefixIndex n t := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp h
  filter_upwards [Nat.hyperfilter_le_atTop (eventually_gt_atTop k)] with n hn heq
  exact hk (congrFun ((Fintype.equivFin (Fin n → Bool)).injective heq) ⟨k, hn⟩)

/-- Fix the roots and send every infinite tag to its finite prefix. -/
private def truncatePage (P : Rooted) (n : ℕ) : P.R ⊕ ((ℕ → Bool) × P.F) → (P.power (pageCount n)).V :=
  Sum.map id (Prod.map (prefixIndex n) id)

private theorem truncate_ne (P : Rooted) {x y : P.R ⊕ ((ℕ → Bool) × P.F)} (hne : x ≠ y) :
    ∀ᶠ n in U, truncatePage P n x ≠ truncatePage P n y := by
  rcases x with r | ⟨s, f⟩ <;> rcases y with r' | ⟨t, g⟩
  · exact Eventually.of_forall fun _ heq => hne (congrArg Sum.inl (Sum.inl.inj heq))
  · exact Eventually.of_forall fun _ => Sum.inl_ne_inr
  · exact Eventually.of_forall fun _ => Sum.inr_ne_inl
  · by_cases hfg : f = g
    · subst g
      have hst : s ≠ t := by rintro rfl; exact hne rfl
      filter_upwards [prefix_ne hst] with n hn heq
      exact hn (congrArg Prod.fst (Sum.inr.inj heq))
    · exact Eventually.of_forall fun _ heq => hfg (congrArg Prod.snd (Sum.inr.inj heq))

private theorem truncate_place (P : Rooted) (n : ℕ) (s : ℕ → Bool) (x : P.R ⊕ P.F) :
    truncatePage P n (Sum.map id (Prod.mk s) x) = P.place (prefixIndex n s) x := by cases x <;> rfl

private theorem shape_edge_adj (H : Shape) (e : H.E) : H.graph.Adj (H.src e) (H.dst e) := by
  refine ⟨?_, Or.inl ⟨e, rfl, rfl⟩⟩
  intro h
  have := congrArg H.col h
  simp [H.src_col, H.dst_col] at this

private theorem lift_pages (P : Rooted) (c : ℕ → P.Params → L) (b : ℕ → Fin (Fintype.card P.F) → L)
    (w : ∀ n, (P.power (pageCount n)).graph.Copy (algGraph (c n) (b n))) :
    ∃ v : (P.R ⊕ ((ℕ → Bool) × P.F)) ↪ Host (Fintype.card P.E) Ultra,
      ∀ s e, (algGraph (family c) (family b)).Adj (v (Sum.map id (Prod.mk s) (P.src e)))
        (v (Sum.map id (Prod.mk s) (P.dst e))) := by
  let seq (x : P.R ⊕ ((ℕ → Bool) × P.F)) (n : ℕ) := w n (truncatePage P n x)
  let v : (P.R ⊕ ((ℕ → Bool) × P.F)) ↪ Host (Fintype.card P.E) Ultra :=
    ⟨fun x => liftHost (seq x), by
      intro x y h
      by_contra hne
      have heq : seq x =ᶠ[U] seq y := eventually_eq_of_host_eq h
      obtain ⟨n, he, hn⟩ := (heq.and (truncate_ne P hne)).exists
      exact hn ((w n).injective he)⟩
  refine ⟨v, fun s e => transfer_adj (Eventually.of_forall fun n => ?_)⟩
  simp only [seq, truncate_place]
  exact (w n).toHom.map_adj (shape_edge_adj (P.power (pageCount n)) (prefixIndex n s, e))

/-- If independent coefficients never admit an edge-preserving injection of the
Cantor-indexed pages, one finite power is forbidden on an entire principal open
of coefficient space, uniformly in the offsets `b`. No nonemptiness assumptions
on the shape are needed for this implication. -/
theorem Rooted.specialize (P : Rooted)
    (obstruction : ∀ {K : Type} [Field K] [Algebra (ZMod 2) K] (c : P.Params → K),
      AlgebraicIndependent (ZMod 2) c → ∀ (b : Fin (Fintype.card P.F) → K)
        (v : (P.R ⊕ ((ℕ → Bool) × P.F)) ↪ (Vec (Fintype.card P.E) K ⊕ Vec (Fintype.card P.E) K)),
        (∀ s e, (algGraph c b).Adj (v (Sum.map id (Prod.mk s) (P.src e)))
          (v (Sum.map id (Prod.mk s) (P.dst e)))) → False) :
    ∃ t : ℕ, 1 ≤ t ∧ ∃ f : MvPolynomial P.Params (ZMod 2), f ≠ 0 ∧
      ∀ c : P.Params → AlgebraicClosure (ZMod 2), aeval c f ≠ 0 →
        ∀ b : Fin (Fintype.card P.F) → AlgebraicClosure (ZMod 2), (P.power t).graph.Free (algGraph c b) := by
  classical
  by_contra h
  let Bad (n : ℕ) (c : P.Params → L) :=
    ∃ b, Nonempty ((P.power (pageCount n)).graph.Copy (algGraph c b))
  have bad (n : ℕ) (p : MvPolynomial P.Params (ZMod 2)) (hp : p ≠ 0) :
      ∃ c, aeval c p ≠ 0 ∧ Bad n c := by
    by_contra hn
    exact h ⟨pageCount n, Fintype.card_pos, p, hp, fun c hc b hw => hn ⟨c, hc, b, hw⟩⟩
  obtain ⟨c, hc, hb⟩ := independent_choices Bad bad
  choose b hw using hb
  obtain ⟨v, hv⟩ := lift_pages P c b (fun n => (hw n).some)
  exact obstruction (family c) hc (family b) v hv

end
end E571
