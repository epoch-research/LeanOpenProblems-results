import Submission.WireTransfer.TrialMissing
import Submission.WireTransfer.GeoBase

/-! # Lifting the free-input exception bounds to actual common frame trials -/

namespace Erdos713.WT.Plane

open Erdos713.WGeo

variable {P : Type*} [Fintype P] {q : ℕ} (G : Plane P q)

def secInput (a : G.Trial) (s : Fin 6) : Input G.I where
  g := a.1.ln (secLine s)
  pt i := a.1.pt ((![secA s, secB s, secD s] : Fin 3 → Fin 7) i)
  inc i := by
    fin_cases i
    · exact a.1.inc _ _ (edgeP_secA s)
    · exact a.1.inc _ _ (edgeP_secB s)
    · exact a.1.inc _ _ (edgeP_secD s)
  U := a.2.2.1
  V := a.2.2.2
  r := a.2.1

noncomputable def tipInput (a : G.Trial) (ht : G.TipDefined a) : Input G.I where
  g := a.1.ln 6
  pt := ![a.1.pt 4, a.1.pt 5, Trial.tip G a]
  inc i := by
    fin_cases i
    · exact a.1.inc 4 6 (by decide)
    · exact a.1.inc 5 6 (by decide)
    · exact ht.1
  U := a.2.2.1
  V := a.2.2.2
  r := a.2.1

/-- The input of each true secant controls three named points and leaves at most
`q^3` choices for the whole frame. This concerns the order used in the wire. -/
theorem card_secInput_fail_le (s : Fin 6) (OK : Input G.I → Prop) :
    Nat.card {a : G.Trial // ¬OK (G.secInput a s)} ≤
      Nat.card {i : Input G.I // ¬OK i} * q^3 := by
  let D (i : Input G.I) := {F : Frame G.I // F.ln (secLine s) = i.g ∧
    F.pt (secA s) = i.pt 0 ∧ F.pt (secB s) = i.pt 1 ∧ F.pt (secD s) = i.pt 2}
  let E := {a : G.Trial // ¬ OK (G.secInput a s)}
  let f (a : E) : {i : Input G.I // ¬OK i} × (Fin q × Fin q × Fin q) :=
    let i := G.secInput a.1 s
    let d : D i := ⟨a.1.1, rfl, rfl, rfl, rfl⟩
    (⟨i,a.2⟩, G.secantEmbedding s i.g (i.pt 0) (i.pt 1) (i.pt 2) d)
  have inj : Function.Injective f := by
    rintro ⟨⟨F,r,U,V⟩,hf⟩ ⟨⟨H,r',U',V'⟩,hh⟩ he
    apply Subtype.ext
    have ei : G.secInput (F,r,U,V) s = G.secInput (H,r',U',V') s :=
      congrArg Subtype.val (congrArg Prod.fst he)
    have hrest : (r,U,V) = (r',U',V') := congrArg (fun i => (i.r,i.U,i.V)) ei
    apply Prod.ext _ hrest
    let i := G.secInput (F,r,U,V) s
    let i' := G.secInput (H,r',U',V') s
    let u : D i := ⟨F,rfl,rfl,rfl,rfl⟩
    let v : D i' := ⟨H,rfl,rfl,rfl,rfl⟩
    let e (b : Input G.I) : D b ↪ Fin q × Fin q × Fin q :=
      G.secantEmbedding s b.g (b.pt 0) (b.pt 1) (b.pt 2)
    have ed : e i u = e i' v := congrArg Prod.snd he
    have recover {b c : Input G.I} (ebc : b = c) (x : D b) (y : D c) (ex : e b x = e c y) :
        x.1 = y.1 := by
      subst c
      exact congrArg Subtype.val ((e b).injective ex)
    exact recover ei u v ed
  simpa only [Nat.card_prod, Nat.card_fin, pow_succ, pow_zero, one_mul, mul_assoc] using (Nat.card_le_card_of_injective f inj)

/-- Any of the six true secant inputs failing the common test. -/
theorem card_any_secInput_fail_le (OK : Input G.I → Prop) :
    Nat.card {a : G.Trial // ∃ s, ¬OK (G.secInput a s)} ≤
      6*(Nat.card {i : Input G.I // ¬OK i} * q^3) := by
  classical
  let A := {a : G.Trial // ∃ s, ¬OK (G.secInput a s)}
  let D (s : Fin 6) := {a : G.Trial // ¬OK (G.secInput a s)}
  let code (a : A) : Σ s : Fin 6, D s := ⟨a.2.choose,a.1,a.2.choose_spec⟩
  have hc : Function.Injective code := fun a b he => Subtype.ext
    (congrArg (fun d : Σ s : Fin 6, D s => d.2.val) he)
  calc
    _ ≤ Nat.card (Σ s : Fin 6, D s) := Nat.card_le_card_of_injective code hc
    _ ≤ _ := by
      rw [Nat.card_sigma]
      simpa [D] using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 6)))
        (fun s _ => G.card_secInput_fail_le s OK)

/-- Forget the raw free input to the terminal key, replacing its third position
by the line from `U` to that position. -/
noncomputable def inputKey (b : Input G.I) : TKey P :=
  (b.pt 0,b.pt 1,G.projJoin b.U (b.pt 2),b.r,b.U,b.V)

theorem inputKey_tipInput (a : G.Trial) (hu : G.UZDefined a) (ht : G.TipDefined a)
    (hoff : ¬G.I (Trial.U G a) (Trial.g G a)) :
    G.inputKey (G.tipInput a ht) = G.trialKey a := by
  have hne : Trial.U G a ≠ Trial.tip G a := fun h => hoff (h ▸ ht.1)
  have e := G.projJoin_eq hne hu.1 ht.2
  change (_, _, G.projJoin (Trial.U G a) (Trial.tip G a), _, _, _) = (_, _, Trial.h G a, _, _, _)
  rw [e]
  rfl

/-- Terminal inputs of full trials can have positive powers of `q` in their
fibres. The second moment, rather than a pointwise bound, controls them. -/
theorem card_tipInput_fail_sq_le (hn : Fintype.card P ≤ q^2) (OK : Input G.I → Prop) :
    Nat.card {a : G.Trial // G.UZDefined a ∧ ¬G.I (Trial.U G a) (Trial.g G a) ∧
      ∃ ht : G.TipDefined a, ¬OK (G.tipInput a ht)} ^ 2 ≤
      Nat.card {i : Input G.I // ¬OK i} * (2*q^17) := by
  let B := G.inputKey '' {i : Input G.I | ¬OK i}
  let S := {a : G.Trial | G.UZDefined a ∧ ¬G.I (Trial.U G a) (Trial.g G a) ∧
    ∃ ht : G.TipDefined a, ¬OK (G.tipInput a ht)}
  let T := {a : G.Trial | G.UZDefined a ∧ G.trialKey a ∈ B}
  have incl : S ⊆ T := by
    rintro a ⟨hu,hoff,ht,hbad⟩
    exact ⟨hu,G.tipInput a ht,hbad,G.inputKey_tipInput a hu ht hoff⟩
  calc
    Nat.card S ^ 2 ≤ Nat.card T ^ 2 := Nat.pow_le_pow_left (Nat.card_mono T.toFinite incl) 2
    _ ≤ Nat.card B * (2*q^17) := G.card_key_test_sq_le hn B
    _ ≤ _ := Nat.mul_le_mul_right _ (Set.ncard_image_le (f := G.inputKey) (s := {i | ¬OK i}))

end Erdos713.WT.Plane
