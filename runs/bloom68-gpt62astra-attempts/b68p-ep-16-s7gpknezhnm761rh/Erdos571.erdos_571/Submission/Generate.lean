import Submission.RootCap
import Submission.Packed

/-! Generation of rational exponents from the capped-subdivision upper transformation. -/

namespace E571

namespace RP

private theorem index_of_private_place (P : RP) {p : ℕ} {i j : Fin p} {u : P.U} {v : P.R ⊕ P.U}
    (h : P.place i (.inr u) = P.place j v) : i = j := by
  cases v with
  | inl => cases h
  | inr => exact congrArg Prod.fst (Sum.inr.inj h)

/-- Forgetting the copy labels recovers the old edge. At least one endpoint is
private, so the unordered pair also determines the copy label. -/
theorem power_simple (P : RP) (p : ℕ) (hs : P.Simple) (hr : P.RootIndependent) :
    (P.power p).Simple := by
  let forget : P.R ⊕ (Fin p × P.U) → P.R ⊕ P.U := Sum.map id Prod.snd
  have hf (i : Fin p) (v : P.R ⊕ P.U) : forget (P.place i v) = v := by cases v <;> rfl
  rintro ⟨i, e⟩ ⟨j, f⟩ h
  change s(P.place i (P.l e), P.place i (P.r e)) = s(P.place j (P.l f), P.place j (P.r f)) at h
  have hef : e = f := hs (by simpa only [Sym2.map_mk, hf] using congrArg (Sym2.map forget) h)
  subst f
  refine Prod.ext ?_ rfl
  rcases hr e with ⟨u, hu⟩ | ⟨u, hu⟩
  · rw [hu] at h
    rcases Sym2.eq_iff.mp h with hp | hp <;> exact index_of_private_place P hp.1
  · rw [hu] at h
    rcases Sym2.eq_iff.mp h with hp | hp <;> exact index_of_private_place P hp.2

theorem power_nonempty_edges (P : RP) (p : ℕ) (hp : 0 < p) (h : Nonempty P.E) :
    Nonempty (P.power p).E := by
  obtain ⟨e⟩ := h
  exact ⟨(⟨0, hp⟩, e)⟩

end RP

/-- The only root is the left endpoint. Its powers are stars. -/
private def seed : RP where
  R := Unit
  U := Unit
  E := Unit
  l := fun _ => .inl ()
  r := fun _ => .inr ()
  col := Sum.elim (fun _ => false) (fun _ => true)

private theorem star_fits {p : ℕ} {X : Type} {G : SimpleGraph X} {s : X → Bool}
    (hs : ∀ ⦃x y⦄, G.Adj x y → s x ≠ s y) (x : X) (g : Fin p ↪ G.neighborSet x) :
    (seed.power p).Fits G s := by
  have adj (i : Fin p) : G.Adj x (g i) := (g i).2
  let f : (seed.power p).V ↪ X := {
    toFun := Sum.elim (fun _ => x) (fun t => (g t.1).val)
    inj' := by
      rintro (⟨⟩ | ⟨i, ⟨⟩⟩) (⟨⟩ | ⟨j, ⟨⟩⟩) h
      · rfl
      · exact ((adj j).ne h).elim
      · exact ((adj i).ne h.symm).elim
      · obtain rfl : i = j := g.injective (Subtype.ext h)
        rfl }
  refine ⟨f, fun ⟨i, _⟩ => adj i, ?_⟩
  have leaf (i : Fin p) : s (g i) = !(s x) := Bool.eq_not_of_ne (hs (adj i)).symm
  cases hx : s x with
  | false =>
    left
    rintro (u | ⟨i, u⟩)
    · exact hx
    · change s (g i) = true
      simpa only [hx, Bool.not_false] using leaf i
  | true =>
    right
    rintro (u | ⟨i, u⟩)
    · exact hx
    · change s (g i) = false
      simpa only [hx, Bool.not_true] using leaf i

private theorem seed_power_upper (p : ℕ) (hp : 0 < p) : (seed.power p).Upper 1 := by
  classical
  refine ⟨p, by exact_mod_cast hp, ?_⟩
  intro X _ G s hs hm
  rw [Real.rpow_one] at hm
  have hm' : p * Fintype.card X < G.edgeFinset.card := by exact_mod_cast hm
  obtain ⟨x, hx⟩ : ∃ x, p ≤ G.degree x := by
    by_contra! hn
    have H : 2 * G.edgeFinset.card ≤ p * Fintype.card X := calc
      _ = ∑ x, G.degree x := G.sum_degrees_eq_twice_card_edges.symm
      _ ≤ ∑ _ : X, p := Finset.sum_le_sum fun x _ => (hn x).le
      _ = _ := by simp [mul_comm]
    omega
  obtain ⟨g⟩ : Nonempty (Fin p ↪ G.neighborSet x) := Function.Embedding.nonempty_of_card_le
    (by simpa only [Fintype.card_fin, G.card_neighborSet_eq_degree] using hx)
  exact star_fits hs x g

/-- Invariant preserved by the rooted cap. The upper bound always uses the
exponent determined by the template's own counts. -/
private structure Good (P : RP) : Prop where
  bip : P.Bip
  simple : P.Simple
  roots : P.RootIndependent
  pos : 0 < Fintype.card P.U
  le_edges : Fintype.card P.U ≤ Fintype.card P.E
  upper : ∀ p : ℕ, 0 < p → (P.power p).Upper (2 - (Fintype.card P.U : ℝ) / Fintype.card P.E)

private theorem seed_good : Good seed := by
  refine ⟨fun _ => Bool.false_ne_true, fun e f _ => Subsingleton.elim (α := Unit) e f,
    fun _ => .inr ⟨(), rfl⟩, ?_, le_rfl, ?_⟩
  · change 0 < Fintype.card Unit
    simp
  · intro p hp
    change (seed.power p).Upper (2 - (Fintype.card Unit : ℝ) / Fintype.card Unit)
    norm_num
    exact seed_power_upper p hp

private theorem cap_exponent (k : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    2 - (a + b * k) / (b * (k + 1 : ℝ) + a) = 1 + 1 / ((k + 1 : ℝ) + a / b) := by
  field_simp
  ring

/-- Express proportionality of the counts by cross multiplication, so that
neither the old nor the new counts have to be in lowest terms. -/
private theorem cap_counts {P : RP} (k c d : ℕ) (h : c * Fintype.card P.E = Fintype.card P.U * d) :
    (c + d * k) * Fintype.card (P.cap k).E = Fintype.card (P.cap k).U * ((c + d * k) + d) := by
  simp only [RP.card_cap_E, RP.card_cap_U]
  nlinarith only [h]

variable (transform : ∀ (P : Pat) (k : ℕ) (β : ℝ), P.Bip → Nonempty P.E → P.Simple →
  0 < β → β ≤ 1 → P.Upper (2 - β) → (P.cap k).Upper (1 + 1 / (((k + 1 : ℕ) : ℝ) + β)))
include transform

private theorem good_cap {P : RP} (h : Good P) (k : ℕ) : Good (P.cap k) := by
  have ep := h.pos.trans_le h.le_edges
  have hu : (0 : ℝ) < Fintype.card P.U := Nat.cast_pos.mpr h.pos
  have he : (0 : ℝ) < Fintype.card P.E := Nat.cast_pos.mpr ep
  refine ⟨P.cap_bip k h.bip, P.cap_simple k h.bip h.simple, P.cap_rootIndependent k h.roots,
    ?_, ?_, ?_⟩
  · rw [RP.card_cap_U]
    exact Nat.add_pos_left h.pos _
  · rw [RP.card_cap_U, RP.card_cap_E, Nat.mul_succ]
    omega
  · intro p hp
    apply P.cap_power_upper
    have H := transform (P.power p) k ((Fintype.card P.U : ℝ) / Fintype.card P.E)
      (P.power_bip p h.bip) (P.power_nonempty_edges p hp (Fintype.card_pos_iff.mp ep))
      (P.power_simple p h.simple h.roots) (div_pos hu he)
      ((div_le_one₀ he).mpr (by exact_mod_cast h.le_edges)) (h.upper p hp)
    simpa only [RP.card_cap_U, RP.card_cap_E, Nat.cast_add, Nat.cast_mul, Nat.cast_one,
      cap_exponent k hu he] using H

/-- Realize `a/b = |U|/|E|`. If `a < b`, put `d = b - a` and divide `a-1`
by `d`, so `a = c + d*k` with `1 ≤ c ≤ d`. A cap with `k` internal vertices
sends the predecessor `c/d` to `(c + d*k)/(c + d*k + d) = a/b`.
Using a *positive* remainder `c` also handles `d ∣ a`. -/
private theorem realize_fraction (a b : ℕ) (ha : 0 < a) (hab : a ≤ b) :
    ∃ P : RP, Good P ∧ a * Fintype.card P.E = Fintype.card P.U * b := by
  induction b using Nat.strong_induction_on generalizing a with
  | h b ih =>
    by_cases heq : a = b
    · subst a
      refine ⟨seed, seed_good, ?_⟩
      change b * Fintype.card Unit = Fintype.card Unit * b
      simp
    · let d := b - a
      let c := (a - 1) % d + 1
      let k := (a - 1) / d
      have hd : 0 < d := by dsimp only [d]; omega
      have hdb : d < b := by dsimp only [d]; omega
      have hcd : c ≤ d := Nat.succ_le_of_lt (Nat.mod_lt _ hd)
      obtain ⟨P, hP, hm⟩ := ih d hdb c (Nat.succ_pos _) hcd
      have hca : c + d * k = a := by
        dsimp only [c, k]
        have := Nat.mod_add_div (a - 1) d
        omega
      have hadd : a + d = b := Nat.add_sub_of_le hab
      exact ⟨P.cap k, good_cap transform hP k, by
        simpa only [hca, hadd] using cap_counts k c d hm⟩

/-- Every rational exponent in `[1,2)` is witnessed by a rooted template
whose every positive power satisfies the claimed upper bound. -/
theorem generate : ∀ α : ℚ, 1 ≤ α → α < 2 →
    ∃ P : RP, P.Bip ∧ P.Simple ∧ P.RootIndependent ∧ 0 < Fintype.card P.U ∧
      Fintype.card P.U ≤ Fintype.card P.E ∧
      (α : ℝ) = 2 - (Fintype.card P.U : ℝ) / Fintype.card P.E ∧
      ∀ p : ℕ, 0 < p → (P.power p).Upper (α : ℝ) := by
  intro α h₁ h₂
  let β : ℚ := 2 - α
  have hβ : 0 < β := sub_pos.mpr h₂
  have hβ' : β ≤ 1 := by dsimp only [β]; linarith
  let a := β.num.toNat
  have hn : 0 < β.num := Rat.num_pos.mpr hβ
  have ha : 0 < a := by dsimp only [a]; omega
  have hc : (a : ℤ) = β.num := Int.toNat_of_nonneg hn.le
  have hfrac : (β : ℝ) = (a : ℝ) / β.den := by rw [Rat.cast_def, ← hc, Int.cast_natCast]
  have hd : (0 : ℝ) < β.den := Nat.cast_pos.mpr β.pos
  have hab : a ≤ β.den := by
    have hle : (β : ℝ) ≤ 1 := by exact_mod_cast hβ'
    rw [hfrac, div_le_one₀ hd] at hle
    exact_mod_cast hle
  obtain ⟨P, hP, hm⟩ := realize_fraction transform a β.den ha hab
  have he : (0 : ℝ) < Fintype.card P.E := Nat.cast_pos.mpr (hP.pos.trans_le hP.le_edges)
  have eqβ : (β : ℝ) = (Fintype.card P.U : ℝ) / Fintype.card P.E :=
    hfrac.trans ((div_eq_div_iff hd.ne' he.ne').mpr (by exact_mod_cast hm))
  have eqα : (α : ℝ) = 2 - (Fintype.card P.U : ℝ) / Fintype.card P.E := by
    dsimp only [β] at eqβ
    rw [Rat.cast_sub, Rat.cast_ofNat] at eqβ
    linarith
  refine ⟨P, hP.bip, hP.simple, hP.roots, hP.pos, hP.le_edges, eqα, ?_⟩
  rw [eqα]
  exact hP.upper

end E571
