import Submission.StarPatch

/-!
# Euclidean assembly of the exponent construction

The upper-bound step must work for each finite graph individually; the lower bound requires that
each exponent's graphs can be chosen with arbitrarily many petals over a *fixed* number of roots.
These quantifiers are kept separate in `family_of_transfer`.
-/

namespace Erdos571
open SimpleGraph Filter Asymptotics

abbrev ExUpper {V : Type} (F : SimpleGraph V) (t : ℝ) : Prop :=
  (fun n : ℕ => (extremalNumber n F : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ) ^ (1+t))

/-- The tagged path extension with path length `k+1`. -/
def HasPDTransfer : Prop := ∀ {v : ℕ} (F : SimpleGraph (Fin v)) (k : ℕ) (t : ℝ),
  F.Connected → F.IsBipartite → Nonempty F.edgeSet → 0 ≤ t → t < 1 → ExUpper F t →
  ∃ (W : Type), ∃ _ : Fintype W, ∃ H : SimpleGraph W, Nonempty (Stretch F H k) ∧
  H.Connected ∧ H.IsBipartite ∧ Nonempty H.edgeSet ∧ ExUpper H (1/((k:ℝ)+2-t))

private def Family (p q : ℕ) : Prop := ∃ r : ℕ, ∀ s : ℕ, 0 < s →
  ∃ (v : ℕ) (H : SimpleGraph (Fin v)), Nonempty (CleanPatch H (Fin s) (q-p) q r) ∧
    H.Connected ∧ H.IsBipartite ∧ Nonempty H.edgeSet ∧ ExUpper H ((p:ℝ)/q)

private theorem family_of_transfer (h : HasPDTransfer) (q : ℕ) : ∀ p < q, Family p q := by
  classical
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro p hpq
    by_cases hp0 : p = 0
    · subst p
      refine ⟨1,fun s hs => ?_⟩
      simpa only [Nat.sub_zero, Nat.cast_zero, zero_div, ExUpper, add_zero] using starBase q s hpq hs
    have hp : 0 < p := by omega
    let l := (q-1)/p
    let a := (q-1)%p+1
    have hal : a + p*l = q := by
      dsimp [a,l]
      have h' := Nat.mod_add_div (q-1) p
      omega
    have hap : 0 < a := by dsimp [a]; omega
    have halp : a ≤ p := Nat.mod_lt _ hp
    have hl : 0 < l := Nat.div_pos (by omega) hp
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
    have heq : a + k*p + p = q := by rw [hk, Nat.mul_succ, Nat.mul_comm p k] at hal; omega
    let u := p-a
    have hup : u < p := by dsimp [u]; omega
    have huu : p-u = a := by dsimp [u]; omega
    obtain ⟨r,hr⟩ := ih p hpq u hup
    have hpp : 0 < (p:ℝ) := by exact_mod_cast hp
    have hut : (u:ℝ)/p < 1 := (div_lt_one hpp).2 (by exact_mod_cast hup)
    refine ⟨r+2, fun s hs => ?_⟩
    obtain ⟨v,F,⟨T⟩,hc,hb,he,hef⟩ := hr s hs
    obtain ⟨W,hW,H,⟨S⟩,hc',hb',he',hbig⟩ := h F k ((u:ℝ)/p) hc hb he (by positivity) hut hef
    let _ : Fintype W := hW
    let f := H.overFinIso (rfl : Fintype.card W = Fintype.card W)
    have hT := (T.stretch S).mapCopy f.toCopy
    have ha' : p-u + k*p = q-p := by omega
    have hb' : (k+1)*p + (p-u) = q := by rw [Nat.add_mul, one_mul]; omega
    have ht' : 1 / ((k:ℝ)+2-(u:ℝ)/p) = (p:ℝ)/q := by
      have hueq : u+a=p := Nat.sub_add_cancel halp
      have h₁ : (u:ℝ)+(a:ℝ)=p := by exact_mod_cast hueq
      have h₂ : (a:ℝ)+k*p+p=q := by exact_mod_cast heq
      have hqp : 0 < (q:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hpq
      have key : ((k:ℝ)+2-(u:ℝ)/p) * p = q := by field_simp; nlinarith
      have hpos : 0 < ((k:ℝ)+2-(u:ℝ)/p) := by linarith [Nat.cast_nonneg (α:=ℝ) k]
      apply (div_eq_div_iff hpos.ne' hqp.ne').2
      linarith [mul_comm (p:ℝ) ((k:ℝ)+2-(u:ℝ)/p)]
    refine ⟨_,_,⟨by simpa only [ha',hb'] using hT⟩, f.connected_iff.mp hc',
      Colorable.of_hom f.symm.toHom ‹H.IsBipartite›, ?_, ?_⟩
    · obtain ⟨x,y,hxy⟩ := ne_bot_iff_exists_adj.mp (edgeSet_nonempty.mp (Set.nonempty_coe_sort.mp he'))
      exact ⟨⟨_, (H.overFin rfl).mem_edgeSet.mpr (f.toHom.map_adj hxy)⟩⟩
    · simpa only [ExUpper, ht', ← extremalNumber_congr_right f] using hbig

private def Generic.Patchwork.reindex {V P Q : Type} {G : SimpleGraph V} {a b r : ℕ}
    (T : Generic.Patchwork G P a b r) (i : Q ↪ P) : Generic.Patchwork G Q a b r where
  root := T.root
  petal z := T.petal (i z)
  petal_inj := T.petal_inj.comp i.injective
  fst z := T.fst (i z.1,z.2)
  snd z := T.snd (i z.1,z.2)
  edge z := T.edge (i z.1,z.2)
  edge_inj := T.edge_inj.comp (i.injective.prodMap Function.injective_id)

abbrev Realized (α : ℝ) : Prop := ∃ v : ℕ, ∃ G : SimpleGraph (Fin v), G.IsBipartite ∧
  IsTheta atTop (fun n : ℕ => (extremalNumber n G : ℝ)) (fun n : ℕ => (n : ℝ)^α)

theorem rational_of_transfer (h : HasPDTransfer) (hOne : Realized 1) :
    ∀ α : ℚ, 1 ≤ α → α < 2 → Realized (α:ℝ) := by
  classical
  intro α h1 h2
  rcases h1.eq_or_lt with h1 | h1
  · subst α; exact_mod_cast hOne
  let δ := α-1
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hδ1 : δ < 1 := by dsimp [δ]; linarith
  let p := δ.num.toNat
  let q := δ.den
  have hnum : 0 < δ.num := Rat.num_pos.mpr hδ
  have hz : (p:ℤ) = δ.num := Int.toNat_of_nonneg hnum.le
  have hp : 0 < p := by omega
  have hq : 0 < q := δ.pos
  have hratio : (p:ℚ)/q=δ := by rw [← Int.cast_natCast, hz]; exact δ.num_div_den
  have hpq : p<q := by
    rw [← hratio, div_lt_one (by exact_mod_cast hq)] at hδ1
    exact_mod_cast hδ1
  have hα : (α:ℝ) = 1+(p:ℝ)/q := by
    have eq' : (p:ℝ)/q=(δ:ℝ) := by rw [← hratio, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]
    rw [eq']; dsimp [δ]; push_cast; ring
  rw [hα]
  obtain ⟨r,hr⟩ := family_of_transfer h q p hpq
  obtain ⟨t,ht⟩ := Generic.patchwork_lower (q-p) q r (by omega)
  obtain ⟨v,H,⟨T⟩,_,hb,_,up⟩ := hr (Fintype.card (Generic.Pre t)) Fintype.card_pos
  have lo := ht (T.toPatchwork.reindex (Fintype.equivFin _).toEmbedding)
  have hm : 2-((q-p:ℕ):ℝ)/q = 1+(p:ℝ)/q := by
    have hn : (q:ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    rw [Nat.cast_sub hpq.le]; field_simp; ring
  exact ⟨v,H,hb,up,hm ▸ lo⟩

end Erdos571
