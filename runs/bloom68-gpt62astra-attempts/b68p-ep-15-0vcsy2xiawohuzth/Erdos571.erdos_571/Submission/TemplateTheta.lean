import Submission.TemplateModel
import Submission.PowerLower

/-! # Extremal growth of a realized template -/

noncomputable section
namespace Erdos571.Template
open SimpleGraph Filter

private theorem pow_edge_adj (T : Pattern) {t : ℕ} (e : T.Ed t) :
    (T.powGraph t).Adj (T.L e) (T.H e) := by
  refine (fromEdgeSet_adj _).2 ⟨⟨e, rfl⟩, ?_⟩
  intro he
  have h := congrArg T.sideT he
  simp only [Pattern.sideT_L, Pattern.sideT_H, Bool.false_eq_true] at h

/-- A root can use any strand; a nonroot must use its own strand. -/
private theorem pow_no_isolates (T : Pattern) {t : ℕ} (ht : 0 < t) (v : T.Vtx t) :
    ∃ w, (T.powGraph t).Adj v w := by
  obtain ⟨i, x, rfl⟩ : ∃ (i : Fin t) (x : T.R ⊕ T.U), T.liftV i x = v := by
    rcases v with r | ⟨i, u⟩
    · exact ⟨⟨0, ht⟩, .inl r, rfl⟩
    · exact ⟨i, .inr u, rfl⟩
  rcases T.incident x with ⟨e, rfl | rfl⟩
  · exact ⟨_, pow_edge_adj T (i, e)⟩
  · exact ⟨_, (pow_edge_adj T (i, e)).symm⟩

/-- Relabeling commutes with taking a power: the root label changes once,
while nonroot and edge labels change within each strand. -/
private def coreIso (T : Pattern) {r a d : ℕ} (eR : T.R ≃ Fin r) (eU : T.U ≃ Fin a)
    (eE : T.E ≃ Fin (a + d)) (t : ℕ) : T.powGraph t ≃g
      Power.corePower ((eR.sumCongr eU) ∘ T.l ∘ eE.symm) ((eR.sumCongr eU) ∘ T.r ∘ eE.symm) t := by
  let v : T.Vtx t ≃ Power.Vert r a t := eR.sumCongr ((Equiv.refl (Fin t)).prodCongr eU)
  let e : T.Ed t ≃ Power.EIdx a d t := (Equiv.refl (Fin t)).prodCongr eE
  have lift (i : Fin t) (x : T.R ⊕ T.U) :
      Power.strand i ((eR.sumCongr eU) x) = v (T.liftV i x) := by cases x <;> rfl
  refine ⟨v, ?_⟩
  intro x y
  simp only [Power.corePower, Pattern.powGraph, fromEdgeSet_adj, Set.mem_range]
  refine and_congr ?_ (not_congr v.injective.eq_iff)
  rw [e.surjective.exists]
  apply exists_congr
  rintro ⟨i, k⟩
  change s(Power.strand i ((eR.sumCongr eU) (T.l (eE.symm (eE k)))),
           Power.strand i ((eR.sumCongr eU) (T.r (eE.symm (eE k))))) = s(v x, v y) ↔ _
  simp only [Equiv.symm_apply_apply, lift, Sym2.eq_iff, v.injective.eq_iff, Pattern.L, Pattern.H]

private theorem pow_lower (T : Pattern) {a d : ℕ} (ha : 0 < a)
    (hu : Fintype.card T.U = a) (he : Fintype.card T.E = a + d) :
    ∃ t : ℕ, 0 < t ∧ Asymptotics.IsBigO atTop
      (fun n : ℕ => (n : ℝ) ^ (((a + 2*d : ℕ) : ℝ) / ((a + d : ℕ) : ℝ)))
      (fun n : ℕ => (extremalNumber n (T.powGraph t) : ℝ)) := by
  let eR := Fintype.equivFin T.R
  let eU := Fintype.equivFinOfCardEq hu
  let eE := Fintype.equivFinOfCardEq he
  let v := eR.sumCongr eU
  let l := v ∘ T.l ∘ eE.symm
  let h := v ∘ T.r ∘ eE.symm
  have disj (i j : T.E) : T.l i ≠ T.r j := by
    intro hij
    have hc := congrArg T.side hij
    simp only [T.sl, T.sr, Bool.false_eq_true] at hc
  have hinj₀ : Function.Injective (fun i => s(T.l i, T.r i)) := by
    intro i j hij
    rcases Sym2.eq_iff.mp hij with ⟨hl, hr⟩ | ⟨hl, _⟩
    · exact T.simple (Prod.ext hl hr)
    · exact (disj i j hl).elim
  have hne (i) : l i ≠ h i := fun hi => disj _ _ (v.injective hi)
  have hinj : Function.Injective (fun i => s(l i, h i)) :=
    (Sym2.map.injective v.injective).comp (hinj₀.comp eE.symm.injective)
  have hind (i) : (∃ u, l i = .inr u) ∨ (∃ u, h i = .inr u) := by
    rcases T.indep (eE.symm i) with ⟨u, hu⟩ | ⟨u, hu⟩
    · exact Or.inl ⟨eU u, congrArg v hu⟩
    · exact Or.inr ⟨eU u, congrArg v hu⟩
  obtain ⟨t₀, hlow⟩ := Power.corePower_lower ha l h hne hinj hind
  let iso := coreIso T eR eU eE (t₀ + 1)
  have his : ∀ x, ∃ y, (Power.corePower l h (t₀ + 1)).Adj x y := by
    intro x
    obtain ⟨u, rfl⟩ := iso.surjective x
    obtain ⟨w, hw⟩ := pow_no_isolates T (Nat.succ_pos t₀) u
    exact ⟨iso w, iso.map_adj_iff.mpr hw⟩
  refine ⟨t₀ + 1, Nat.succ_pos _, ?_⟩
  simp_rw [extremalNumber_congr_right iso]
  exact hlow _ (Nat.le_succ _) his

/-- To verify a symmetric relation on the edges of the power, it suffices to
verify it on the displayed endpoints of each edge label. -/
private theorem of_pow_adj {T : Pattern} {t : ℕ} {P : T.Vtx t → T.Vtx t → Prop}
    (hs : ∀ {x y}, P x y → P y x) (hed : ∀ e : T.Ed t, P (T.L e) (T.H e))
    {x y : T.Vtx t} (hxy : (T.powGraph t).Adj x y) : P x y := by
  obtain ⟨e, he⟩ := ((fromEdgeSet_adj _).mp hxy).1
  rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hed e
  · exact hs (hed e)

private theorem pow_bipartite (T : Pattern) (t : ℕ) : (T.powGraph t).IsBipartite := by
  refine ⟨Coloring.mk (fun v => finTwoEquiv.symm (T.sideT v)) ?_⟩
  intro x y hxy
  apply finTwoEquiv.symm.injective.ne
  exact of_pow_adj (P := fun x y => T.sideT x ≠ T.sideT y) Ne.symm (fun e => by simp) hxy

private theorem pow_upper (T : Pattern) {t : ℕ} {z : ℝ}
    (hf : Forces (@T.L t) (@T.H t) (@T.sideT t) z) : Asymptotics.IsBigO atTop
      (fun n : ℕ => (extremalNumber n (T.powGraph t) : ℝ)) (fun n : ℕ => (n : ℝ) ^ z) := by
  classical
  obtain ⟨C, hC⟩ := hf
  apply Asymptotics.isBigO_iff.mpr
  refine ⟨C, Eventually.of_forall fun n => ?_⟩
  simp only [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  conv_lhs => rw [← Fintype.card_fin n]
  apply (extremalNumber_le_iff_of_nonneg _ (by positivity)).mpr
  intro G dec hfree
  cases Subsingleton.elim dec (fun x y => Classical.propDecidable (G.Adj x y))
  apply le_of_not_gt
  intro hgt
  obtain ⟨f, hed, _⟩ := hC G (by simpa only [Fintype.card_fin] using hgt)
  apply hfree
  refine ⟨⟨⟨f, ?_⟩, f.injective⟩⟩
  exact fun hxy => of_pow_adj (P := fun x y => G.Adj (f x) (f y)) Adj.symm hed hxy

/-- A sufficiently large power of the realizing template has the prescribed
extremal exponent. Relabel its finite vertex type only after matching bounds. -/
theorem theta_of_realized {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) (hr : Realized a b) :
    ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧ Asymptotics.IsTheta atTop
      (fun n : ℕ => (extremalNumber n G : ℝ)) (fun n : ℕ => (n : ℝ) ^ (2 - (a : ℝ)/(b : ℝ))) := by
  obtain ⟨T, hu, he, hgood⟩ := hr
  let d := b - a
  have hb : a + d = b := by dsimp [d]; omega
  obtain ⟨t, ht, hl⟩ := pow_lower T ha hu (he.trans hb.symm)
  have hz : (((a + 2*d : ℕ) : ℝ) / ((a + d : ℕ) : ℝ)) = 2 - (a : ℝ)/(b : ℝ) := by
    rw [← hb]
    push_cast
    have hpos : (0 : ℝ) < a + (d : ℝ) :=
      add_pos_of_pos_of_nonneg (Nat.cast_pos.mpr ha) (Nat.cast_nonneg _)
    field_simp
    ring
  let e := Fintype.equivFin (T.Vtx t)
  let iso := Iso.map e (T.powGraph t)
  refine ⟨_, (T.powGraph t).map e, (colorable_congr iso).mp (pow_bipartite T t), ?_⟩
  simp_rw [← extremalNumber_congr_right iso]
  exact ⟨pow_upper T (hgood t ht), by simpa only [hz] using hl⟩

end Erdos571.Template
