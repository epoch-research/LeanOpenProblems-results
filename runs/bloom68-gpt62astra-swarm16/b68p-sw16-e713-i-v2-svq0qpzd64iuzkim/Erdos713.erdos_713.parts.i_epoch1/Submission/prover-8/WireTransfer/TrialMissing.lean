import Submission.WireTransfer.Trial
import Submission.WireTransfer.TermEnergy

/-!
# Missing joins and meets in labelled trials

For a missing `UZ` join, pin the missing ordered pair `(U,Z)` and use the
point marginal for `Z`. For a missing terminal meet, count the *keys* first:
at a missing ordered line pair `(g,h)`, the labels `X,Y,U` are row entries and
`r,V` are free. The key test in `TermEnergy` then counts actual trials, without
assuming uniform multiplicities for keys or existence of any other lookup.
-/

namespace Erdos713.WT.Plane

/-- A set covered by a family of cells, each with at most `bound` elements. No
injectivity is needed: one may use any actual witness to place a key in a cell. -/
private theorem card_le_of_cell_cover {A K : Type*} {S : Set A} {D : K → Type*}
    [Finite K] [∀ k, Finite (D k)] (read : (Σ k, D k) → A) (cover : S ⊆ Set.range read)
    {bound : ℕ} (hD : ∀ k, Nat.card (D k) ≤ bound) : Nat.card S ≤ Nat.card K * bound := by
  let := Fintype.ofFinite K
  calc
    Nat.card S ≤ Nat.card (Set.range read) := Nat.card_mono (Set.finite_range read) cover
    _ ≤ Nat.card (Σ k, D k) := Finite.card_range_le read
    _ ≤ Nat.card K * bound := by
      rw [Nat.card_sigma]
      simpa only [Finset.card_univ, ← Nat.card_eq_fintype_card, smul_eq_mul] using
        Finset.sum_le_card_nsmul Finset.univ (fun k => Nat.card (D k)) bound (fun k _ => hD k)

private abbrev Missing {P : Type*} (R : P → P → Prop) :=
  {ab : P × P // ¬ ∃ t, R ab.1 t ∧ R ab.2 t}

variable {P : Type*} [Fintype P] {q : ℕ} (G : Plane P q)

/-- The totalized lookup succeeds exactly when the ordered pair has a join,
even on the diagonal. -/
theorem uzDefined_iff (a : G.Trial) :
    G.UZDefined a ↔ ∃ l, G.I (Trial.U G a) l ∧ G.I (Trial.Z G a) l := by
  refine ⟨fun h => ⟨_, h⟩, ?_⟩
  intro h
  simpa only [UZDefined, Trial.h, projJoin, dif_pos h] using h.choose_spec

/-- As for joins, an undefined totalized meet is a genuinely missing pair. -/
theorem tipDefined_iff (a : G.Trial) :
    G.TipDefined a ↔ ∃ p, G.I p (Trial.g G a) ∧ G.I p (Trial.h G a) := by
  refine ⟨fun h => ⟨_, h⟩, ?_⟩
  intro h
  simpa only [TipDefined, Trial.tip, projMeet, dif_pos h] using h.choose_spec

/-- At each missing ordered pair `(U,Z)` choose a frame with this `Z` and
then the two unrestricted labels `r,V`. -/
theorem card_uz_undefined_le_size :
    Nat.card {a : G.Trial // ¬ G.UZDefined a} ≤
      missingPairs G.I * (q^6 * (Fintype.card P)^2) := by
  let D := fun m : Missing G.I => {F : Frame G.I // F.pt 6 = m.1.2} × P × P
  let read : (Σ m, D m) → G.Trial := fun ⟨m,F,r,v⟩ => (F.1,r,m.1.1,v)
  apply card_le_of_cell_cover (S := {a : G.Trial | ¬ G.UZDefined a}) read
  · rintro ⟨F,r,u,v⟩ ha
    let m : Missing G.I := ⟨(u,F.pt 6), fun h => ha ((G.uzDefined_iff _).2 h)⟩
    exact ⟨⟨m,⟨F,rfl⟩,r,v⟩,rfl⟩
  · intro m
    simp only [D, Nat.card_prod, Nat.card_eq_fintype_card (α := P), sq]
    exact Nat.mul_le_mul_right _ (G.card_point_le 6 m.1.2)

/-- The missing-join budget for sampled trials. -/
theorem card_uz_undefined_le (hn : Fintype.card P ≤ q^2) :
    Nat.card {a : G.Trial // ¬ G.UZDefined a} ≤ missingPairs G.I * q^10 :=
  G.card_uz_undefined_le_size.trans <| Nat.mul_le_mul_left _ <| calc
    q^6 * (Fintype.card P)^2 ≤ q^6 * (q^2)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn 2)
    _ = q^10 := by ring

/-- The image of the actual defined-`UZ`, undefined-tip trials, not a count
of their lifts (several different frames may give exactly the same key). -/
def terminalMissingKeys : Set (TKey P) :=
  Set.range fun a : {a : G.Trial // G.UZDefined a ∧ ¬ G.TipDefined a} => G.trialKey a.1

theorem trialKey_mem_terminalMissingKeys {a : G.Trial} (hu : G.UZDefined a)
    (ht : ¬ G.TipDefined a) : G.trialKey a ∈ G.terminalMissingKeys := ⟨⟨a,hu,ht⟩,rfl⟩

/-- Charge terminal keys to missing ordered pairs of *lines*. On `(g,h)`,
`X,Y` are on `g`, `U` is on `h`; the two other stored labels are free. -/
theorem card_terminalMissingKeys_le_size : Nat.card G.terminalMissingKeys ≤
    missingPairs (fun l p => G.I p l) * (q^3 * (Fintype.card P)^2) := by
  let D := fun m : Missing (fun l p => G.I p l) =>
    {x // G.I x m.1.1} × {y // G.I y m.1.1} × {u // G.I u m.1.2} × P × P
  let read : (Σ m, D m) → TKey P := fun ⟨m,x,y,u,r,v⟩ => (x.1,y.1,m.1.2,r,u.1,v)
  apply card_le_of_cell_cover read
  · rintro k ⟨⟨a,hu,ht⟩,rfl⟩
    let m : Missing (fun l p => G.I p l) :=
      ⟨(Trial.g G a,Trial.h G a), fun h => ht ((G.tipDefined_iff a).2 h)⟩
    exact ⟨⟨m,⟨_,a.1.inc 4 6 (by decide)⟩,⟨_,a.1.inc 5 6 (by decide)⟩,
      ⟨_,hu.1⟩,Trial.r G a,Trial.V G a⟩,rfl⟩
  · intro m
    simp only [D, Nat.card_prod, Nat.card_eq_fintype_card (α := P)]
    calc
      _ ≤ q * (q * (q * (Fintype.card P * Fintype.card P))) :=
        Nat.mul_le_mul (G.line_cap _) (Nat.mul_le_mul (G.line_cap _)
          (Nat.mul_le_mul_right _ (G.line_cap _)))
      _ = q^3 * (Fintype.card P)^2 := by ring

theorem card_terminalMissingKeys_le (hn : Fintype.card P ≤ q^2) : Nat.card G.terminalMissingKeys ≤
    missingPairs (fun l p => G.I p l) * q^7 :=
  G.card_terminalMissingKeys_le_size.trans <| Nat.mul_le_mul_left _ <| calc
    q^3 * (Fintype.card P)^2 ≤ q^3 * (q^2)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn 2)
    _ = q^7 := by ring

/-- Missing-meet bound for actual trials, with no hypothesis on the number of
lifts of an individual terminal key. Only trials with defined `UZ` are charged. -/
theorem card_tip_undefined_sq_le (hn : Fintype.card P ≤ q^2) :
    Nat.card {a : G.Trial // G.UZDefined a ∧ ¬ G.TipDefined a} ^ 2 ≤
      (missingPairs (fun l p => G.I p l) * q^7) * (2*q^17) := by
  let S : Set G.Trial := {a | G.UZDefined a ∧ ¬ G.TipDefined a}
  let T : Set G.Trial := {a | G.UZDefined a ∧ G.trialKey a ∈ G.terminalMissingKeys}
  have hST : S ⊆ T := fun _ h => ⟨h.1, G.trialKey_mem_terminalMissingKeys h.1 h.2⟩
  calc
    Nat.card S ^ 2 ≤ Nat.card T ^ 2 := Nat.pow_le_pow_left (Nat.card_mono T.toFinite hST) 2
    _ ≤ Nat.card G.terminalMissingKeys * (2*q^17) := G.card_key_test_sq_le hn _
    _ ≤ _ := Nat.mul_le_mul_right _ (G.card_terminalMissingKeys_le hn)

/-- Per frame, `U` belongs to the row of `g` or is the single point `Z`;
`r,V` are arbitrary. This count does not require any lookup to succeed. -/
theorem card_terminal_degenerate_le_size :
    Nat.card {a : G.Trial // G.I (Trial.U G a) (Trial.g G a) ∨ Trial.U G a = Trial.Z G a} ≤
      (q+1) * (Fintype.card P)^6 := by
  let D := fun F : Frame G.I => Option {u // G.I u (F.ln 6)} × P × P
  let read : (Σ F, D F) → G.Trial := fun ⟨F,w,r,v⟩ => (F,r,w.elim (F.pt 6) Subtype.val,v)
  let corners := fun (F : Frame G.I) (c : Fin 4) => F.pt (corner c)
  have inj : Function.Injective corners := fun _ _ he => G.eq_of_corners (congrFun he)
  have frames : Nat.card (Frame G.I) ≤ (Fintype.card P)^4 := by
    simpa only [Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card (α := P)] using
      Nat.card_le_card_of_injective corners inj
  calc
    _ ≤ Nat.card (Frame G.I) * ((q+1) * (Fintype.card P)^2) := by
      apply card_le_of_cell_cover read
      · rintro ⟨F,r,u,v⟩ (hu | hu)
        · exact ⟨⟨F,some ⟨u,hu⟩,r,v⟩,rfl⟩
        · change u = F.pt 6 at hu
          subst u
          exact ⟨⟨F,none,r,v⟩,rfl⟩
      · intro F
        simp only [D, Nat.card_prod, Finite.card_option, Nat.card_eq_fintype_card (α := P), sq]
        exact Nat.mul_le_mul_right _ (Nat.add_le_add_right (G.line_cap _) 1)
    _ ≤ (Fintype.card P)^4 * ((q+1) * (Fintype.card P)^2) := Nat.mul_le_mul_right _ frames
    _ = (q+1) * (Fintype.card P)^6 := by ring

theorem card_terminal_degenerate_le (hq : 1 ≤ q) (hn : Fintype.card P ≤ q^2) :
    Nat.card {a : G.Trial // G.I (Trial.U G a) (Trial.g G a) ∨ Trial.U G a = Trial.Z G a} ≤
      2*q^13 :=
  G.card_terminal_degenerate_le_size.trans <| calc
    (q+1) * (Fintype.card P)^6 ≤ (2*q) * (q^2)^6 :=
      Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hn 6)
    _ = 2*q^13 := by ring

end Erdos713.WT.Plane
