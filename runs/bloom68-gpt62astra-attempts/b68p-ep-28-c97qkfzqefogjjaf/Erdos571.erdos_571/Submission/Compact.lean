import Submission.LowerDefs

namespace E571

namespace Compact

open Filter

/-- A finite stage specifies the labels that must stay distinct, and the integer
polynomials in the coefficients that must not vanish. -/
private abbrev Test (P : Template) := {q : MvPolynomial P.Indices ℤ // q ≠ 0}
private abbrev Stage (P : Template) := Finset ℝ × Finset (Test P)
private abbrev Vertex (P : Template) := P.R ⊕ (ℝ × P.U)

private def Active {P : Template} (s : Finset ℝ) : Vertex P → Prop
  | .inl _ => True
  | .inr (i, _) => i ∈ s

private def reindex (P : Template) {J : Type} (k : ℝ → J) : Vertex P → P.R ⊕ (J × P.U) :=
  Sum.map id (Prod.map k id)

private theorem reindex_atCopy (P : Template) {J : Type} (k : ℝ → J) (i : ℝ) (v : P.R ⊕ P.U) :
    reindex P k (P.atCopy i v) = P.atCopy (k i) v := by cases v <;> rfl

private theorem reindex_injOn (P : Template) {J : Type} {k : ℝ → J} {s : Finset ℝ}
    (hk : Set.InjOn k (↑s)) : Set.InjOn (reindex P k) {v | Active s v} := by
  rintro (r | ⟨i, u⟩) hi (r' | ⟨j, u'⟩) hj h
  · exact congrArg Sum.inl (Sum.inl.inj h)
  · cases h
  · cases h
  · have e : (k i, u) = (k j, u') := Sum.inr.inj h
    have huu : u = u' := congrArg Prod.snd e
    exact congrArg Sum.inr (Prod.ext (hk hi hj (congrArg Prod.fst e)) huu)

private theorem badPrime (P : Template) (hn : ¬P.FiniteFree) (t N : ℕ) (ht : 0 < t) :
    ∃ p : ℕ, p.Prime ∧ N ≤ p ∧ ∀ c : P.Indices → ZMod p,
      Placements P (Fin t) (PolyGraph (z := P.nz) c) := by
  by_contra! h
  exact hn ⟨t, N, ht, fun p hp hNp => h p hp.out hNp⟩

private structure Model (P : Template) (s : Stage P) where
  p : ℕ
  prime : p.Prime
  c : P.Indices → ZMod p
  avoid : ∀ q ∈ s.2, MvPolynomial.aeval c q.val ≠ 0
  x : Vertex P → Pt P.nz P.nu (ZMod p)
  inj : Set.InjOn x {v | Active s.1 v}
  edge : ∀ (i : ℝ) (e : P.E), (PolyGraph c).Adj (x (P.atCopy i (P.src e))) (x (P.atCopy i (P.dst e)))

/-- First avoid the product of the tests over the infinite domain `ℤ`, then reduce
that same evaluation modulo a bad prime larger than its absolute value. -/
private theorem model_nonempty (P : Template) (hn : ¬P.FiniteFree) (s : Stage P) :
    Nonempty (Model P s) := by
  classical
  let D : MvPolynomial P.Indices ℤ := ∏ q ∈ s.2, q.val
  have hD : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q _ => q.property
  obtain ⟨a, ha⟩ : ∃ a : P.Indices → ℤ, MvPolynomial.eval a D ≠ 0 := by
    by_contra! h
    exact hD (MvPolynomial.funext fun a => by simpa using h a)
  let b := MvPolynomial.eval a D
  let t := Fintype.card ↥s.1 + 1
  obtain ⟨p, hp, hbp, hall⟩ := badPrime P hn t (b.natAbs + 1) (Nat.succ_pos _)
  have : Fact p.Prime := ⟨hp⟩
  let c := (Int.castRingHom (ZMod p)) ∘ a
  have hval : MvPolynomial.aeval c D ≠ (0 : ZMod p) := by
    have he : MvPolynomial.aeval c D = (b : ZMod p) :=
      (MvPolynomial.eval₂_comp (Int.castRingHom (ZMod p)) a D).symm
    rw [he, ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_dvd]
    intro hd
    exact (Nat.not_le_of_lt hbp) (Nat.le_of_dvd (Int.natAbs_pos.mpr ha) hd)
  obtain ⟨f, hf⟩ := hall c
  let k (i : ℝ) : Fin t := if h : i ∈ s.1 then (Fintype.equivFin ↥s.1 ⟨i,h⟩).castSucc else 0
  have hk : Set.InjOn k (↑s.1) := by
    intro i hi j hj e
    simp only [k, dif_pos (show i ∈ s.1 from hi), dif_pos (show j ∈ s.1 from hj)] at e
    exact congrArg Subtype.val ((Fintype.equivFin ↥s.1).injective (Fin.castSucc_injective _ e))
  refine ⟨⟨p, hp, c, ?_, fun v => f (reindex P k v), ?_, ?_⟩⟩
  · simpa only [D, map_prod, Finset.prod_ne_zero_iff] using hval
  · exact fun _ hv _ hw e => reindex_injOn P hk hv hw (f.injective e)
  · intro i e
    simpa only [reindex_atCopy] using hf (k i) e

private noncomputable def stageFilter (P : Template) : Ultrafilter (Stage P) := by
  classical exact Ultrafilter.of atTop

private theorem stage_ge {P : Template} (b : Stage P) : ∀ᶠ s : Stage P in stageFilter P, b ≤ s :=
  (eventually_ge_atTop b).filter_mono (Ultrafilter.of_le _)

private theorem eventually_active {P : Template} (v : Vertex P) :
    ∀ᶠ s : Stage P in stageFilter P, Active s.1 v := by
  classical
  cases v with
  | inl r => exact .of_forall fun _ => trivial
  | inr v => exact (stage_ge (({v.1}, ∅) : Stage P)).mono fun _ hs => hs.1 (Finset.mem_singleton_self _)

private theorem eventually_test {P : Template} (q : Test P) : ∀ᶠ s : Stage P in stageFilter P, q ∈ s.2 := by
  classical
  exact (stage_ge ((∅, {q}) : Stage P)).mono fun _ hs => hs.2 (Finset.mem_singleton_self _)

section Ultraproduct

variable {A : Type} (U : Ultrafilter A) (k : A → Type) [∀ a, Field (k a)]

/-- The ultraproduct ideal in a product of possibly different fields. -/
private def zeroIdeal : Ideal ((a : A) → k a) where
  carrier := {x | ∀ᶠ a in U, x a = 0}
  zero_mem' := .of_forall fun _ => rfl
  add_mem' {x y} hx hy := by
    filter_upwards [hx, hy] with a ha hb
    change x a + y a = 0
    rw [ha, hb, add_zero]
  smul_mem' r x hx := by
    filter_upwards [hx] with a ha
    change r a * x a = 0
    rw [ha, mul_zero]

private theorem zeroIdeal_maximal : (zeroIdeal U k).IsMaximal := by
  apply Ideal.isMaximal_iff.mpr
  constructor
  · intro h
    obtain ⟨a, ha⟩ := (show ∀ᶠ a in U, (1 : k a) = 0 from h).exists
    exact one_ne_zero ha
  · intro J x hIJ hx hxJ
    let y : ∀ a, k a := fun a => (x a)⁻¹
    have hne : ∀ᶠ a in U, x a ≠ 0 := Ultrafilter.eventually_not.mpr hx
    have hmem : 1 - y * x ∈ zeroIdeal U k := by
      filter_upwards [hne] with a ha
      change 1 - (x a)⁻¹ * x a = 0
      rw [inv_mul_cancel₀ ha, sub_self]
    simpa only [sub_add_cancel] using J.add_mem (hIJ hmem) (J.mul_mem_left y hxJ)

private abbrev residue := Ideal.Quotient.mk (zeroIdeal U k)

private theorem residue_eq {x y : (a : A) → k a} : residue U k x = residue U k y ↔ ∀ᶠ a in U, x a = y a := by
  rw [Ideal.Quotient.eq]
  change (∀ᶠ a in U, x a - y a = 0) ↔ _
  simp only [sub_eq_zero]

/-- Equality of finite coordinate tuples in the ultraproduct is eventual equality
of the entire tuples, not just equality at separately chosen stages. -/
private theorem point_eq {z u : ℕ} {x y : Pt z u ((a : A) → k a)} :
    (fun d => residue U k (x d)) = (fun d => residue U k (y d)) ↔
      ∀ᶠ a in U, (fun d => x d a) = (fun d => y d a) := by
  simp only [funext_iff, residue_eq, eventually_all]

private theorem limit_independent {I : Type} (c : I → (a : A) → k a)
    (hav : ∀ q : MvPolynomial I ℤ, q ≠ 0 → ∀ᶠ a in U, MvPolynomial.aeval (fun i => c i a) q ≠ 0) :
    AlgebraicIndependent ℤ (fun i => residue U k (c i)) := by
  apply algebraicIndependent_iff.mpr
  intro q he
  by_contra hn
  have hzero : residue U k (MvPolynomial.aeval c q) = 0 :=
    (MvPolynomial.comp_aeval_apply c (residue U k).toIntAlgHom q).trans he
  have hz : ∀ᶠ a in U, (MvPolynomial.aeval c q) a = 0 := Ideal.Quotient.eq_zero_iff_mem.mp hzero
  obtain ⟨a, ha, hq⟩ := (hz.and (hav q hn)).exists
  apply hq
  exact (MvPolynomial.comp_aeval_apply c (Pi.evalAlgHom ℤ k a) q).symm.trans ha

private theorem limit_rel {z u h s : ℕ} {c : CIdx u h s → (a : A) → k a}
    {x y : Pt z u ((a : A) → k a)}
    (hr : ∀ᶠ a in U, PolyRel (fun i => c i a) (fun d => x d a) (fun d => y d a)) :
    PolyRel (fun i => residue U k (c i)) (fun d => residue U k (x d)) (fun d => residue U k (y d)) := by
  intro i
  calc residue U k (y (.inr i)) = residue U k (∑ t : Fin h, ∑ j : Fin s, c (i,t,j) * (proj t.val x y)^j.val) := by
         apply (residue_eq U k).mpr
         filter_upwards [hr] with a ha
         simpa only [proj, Finset.sum_apply, Pi.mul_apply, Pi.pow_apply, Pi.add_apply, Pi.natCast_apply] using ha i
       _ = _ := by simp [proj]

private theorem limit_adj {z u h s : ℕ} {c : CIdx u h s → (a : A) → k a}
    {x y : Pt z u ((a : A) → k a)}
    (ha : ∀ᶠ a in U, (PolyGraph (fun i => c i a)).Adj (fun d => x d a) (fun d => y d a)) :
    (PolyGraph (fun i => residue U k (c i))).Adj (fun d => residue U k (x d)) (fun d => residue U k (y d)) := by
  constructor
  · intro he
    obtain ⟨a, hadj, heq⟩ := (ha.and ((point_eq U k).mp he)).exists
    exact hadj.1 heq
  · rcases Ultrafilter.eventually_or.mp (ha.mono fun _ h => h.2) with h | h
    · exact Or.inl (limit_rel U k h)
    · exact Or.inr (limit_rel U k h)

end Ultraproduct

end Compact

open E571.Compact Filter in
/-- Generic freeness in characteristic zero implies a uniform finite-copy
obstruction in every sufficiently large prime field. -/
theorem finiteFree_of_genericFree (P : Template) (h : P.GenericFree) : P.FiniteFree := by
  classical
  by_contra hn
  let m (s : Stage P) := Classical.choice (model_nonempty P hn s)
  let k (s : Stage P) := ZMod (m s).p
  have (s : Stage P) : Fact (m s).p.Prime := ⟨(m s).prime⟩
  let (s : Stage P) : Field (k s) := inferInstanceAs (Field (ZMod (m s).p))
  let U := stageFilter P
  let K := ((s : Stage P) → k s) ⧸ zeroIdeal U k
  have : (zeroIdeal U k).IsMaximal := zeroIdeal_maximal U k
  let : Field K := Ideal.Quotient.field (zeroIdeal U k)
  let c₀ (i : P.Indices) (s : Stage P) : k s := (m s).c i
  let c (i : P.Indices) : K := residue U k (c₀ i)
  have hc : AlgebraicIndependent ℤ c := by
    apply limit_independent U k c₀
    intro q hq
    exact (eventually_test (P := P) ⟨q, hq⟩).mono fun s hs => (m s).avoid ⟨q, hq⟩ hs
  have : CharZero K := charZero_of_injective_algebraMap hc.algebraMap_injective
  have : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
  apply h K c (hc.extendScalars ℚ)
  let x₀ (v : Vertex P) : Pt P.nz P.nu ((s : Stage P) → k s) := fun d s => (m s).x v d
  let x (v : Vertex P) : Pt P.nz P.nu K := fun d => residue U k (x₀ v d)
  have hx : Function.Injective x := by
    intro v w he
    have he' := (point_eq U k (x := x₀ v) (y := x₀ w)).mp he
    obtain ⟨s, ⟨hv, hw⟩, heq⟩ := (((eventually_active v).and (eventually_active w)).and he').exists
    exact (m s).inj hv hw heq
  refine ⟨⟨x, hx⟩, ?_⟩
  intro i e
  apply limit_adj U k (c := c₀) (x := x₀ (P.atCopy i (P.src e))) (y := x₀ (P.atCopy i (P.dst e)))
  exact .of_forall fun s => (m s).edge i e

end E571
