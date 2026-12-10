import Submission.Regime
import Submission.PrepareMask
import Submission.PrepareSubhost

/-! # Preparing a typical guard anchor

A positive density of bad sources gives a comparable-degree subhost made
from their witness edges. An oriented occurrence there realizes the very
row that its guard source claimed could not be realized. -/

namespace E571
open Filter Finset SimpleGraph Chain Chain.Piece

/-- Read an oriented placement in the subhost as a realization of the
witness at its own guard. In particular, shared roots *other* than that
guard avoid the forbidden set, since the whole subhost lies in `S`. -/
private theorem realizes_row {n m i q : ℕ} {H : Host n} {J : Host m} [Nonempty (Fin m)]
    {F : Chain.Word} {b : Bool} (hi : F.start ≤ i ∧ i < F.stop) (hq : 0 < q)
    (occ : F.Occurs J b q) (f : J.G.Copy H.G) (hside : ∀ x, H.side (f x) = J.side x)
    {T S : Finset (Fin n)} {Y X : Fin n → Finset (Fin n)} (inMask : ∀ x, f x ∈ S)
    (row : ∀ {x y}, J.G.Adj x y → H.side (f x) = side F.k b (.guard i) →
      f x ∈ T ∧ f y ∈ Y (f x) ∧ Disjoint S (X (f x))) :
    ∃ v ∈ T, ∃ g : Placement H.G F.shape F.k (Permanent F.k) q,
      g.Oriented (H := H) b ∧ g.get (none,.guard i) = v ∧
      (∀ j : Fin q, g.get (some j,.core i) ∈ Y v) ∧
      ∀ p, Live F.shape F.k (Permanent F.k) p → g.get p ∉ X v := by
  obtain ⟨g,hg⟩ := (F.occurs_iff J b q).mp occ
  let x := g.get (none,.guard i)
  have live : Live F.shape F.k (Permanent F.k) ((none,.guard i) : Name q) :=
    ⟨(F.guard i hi).property, ⟨fun _ => trivial, fun _ => rfl⟩⟩
  have hx : H.side (f x) = side F.k b (.guard i) := (hside x).trans (hg _ live)
  have hit (j : Fin q) : f x ∈ T ∧ f (g.get (some j,.core i)) ∈ Y (f x) ∧ Disjoint S (X (f x)) :=
    row (g.edge j (.guard i) (mem_panel_guard.mpr hi) 0 Nat.zero_lt_one).symm hx
  let lift : Placement H.G F.shape F.k (Permanent F.k) q := {
    get := fun p => f (g.get p)
    clean := fun _ hp _ hq he => g.clean hp hq (f.injective he)
    edge := fun j s hs d hd => f.toHom.map_adj (g.edge j s hs d hd) }
  have hz := hit ⟨0,hq⟩
  exact ⟨f x, hz.1, lift, fun p hp => (hside _).trans (hg p hp), rfl,
    fun j => (hit j).2.1, fun p _ => disjoint_left.mp hz.2.2 (inMask (g.get p))⟩

/-- Forcing every positive oriented power of `F` (or the monotone alternative
`out`) prepares any designated guard of `F`, in every regularity regime. -/
theorem prepared_of_forces {P B : ℕ} (F : Chain.Word) (i : ℕ) (hstart : F.start ≤ i)
    (hstop : i < F.stop) (b : Bool) (out : Goal) (hmono : MonotoneGoal out)
    (hforce : ∀ q : ℕ, 0 < q → Forces P B (fun H => F.Occurs H b q ∨ out H)) :
    ∀ K : ℕ, Prepared P B K out F b i := by
  classical
  intro K q hq L budget loss
  let c := loss*(2*L)*2^(budget+2)
  obtain ⟨C,hC⟩ := hforce q hq (K*(4*c))
  filter_upwards [World.eventually_degree P B K (2*(L*budget)+1),
    World.eventually_big P B K ((4*c)^B*C)] with w hroom hbig
  intro hout
  let T := univ.filter (fun v => w.H.side v = side F.k b (.guard i) ∧
    ¬ AtGuard F b i q L budget w.d w.H v)
  have memT (v : Fin w.n) : v ∈ T ↔ w.H.side v = side F.k b (.guard i) ∧
      ¬ AtGuard F b i q L budget w.d w.H v := by simp [T]
  refine ⟨T, ?_, fun v hv hside => by
    by_contra h; exact hv ((memT v).mpr ⟨hside,h⟩)⟩
  apply le_of_lt
  by_contra! hbad
  have fail (v : Fin w.n) (hv : v ∈ T) := ((memT v).mp hv).2
  simp only [AtGuard, not_forall] at fail
  choose! Y near many X bound misses blocked using fail
  obtain ⟨S,D,dense,keep⟩ := Prepare.mask_rows T Y X hbad (by omega) many bound misses
  obtain ⟨m,a,J,f,hm,hmn,_,hscale,reg,hside,inMask,edge⟩ := Prepare.masked_subhost w.H w.reg S D (by
    intro e he; obtain ⟨hv,hy,hs,ht,_⟩ := keep e he
    exact ⟨(w.H.G.mem_neighborFinset _ _).mp (near _ hv hy),hs,ht⟩) dense (Nat.mul_pos w.hn (by omega))
  -- The subhost has order at most `w.n`; only the fixed degree loss `4*c`
  -- needs to be absorbed in the forcing coefficient.
  have hden : C*m^P < a^B := by
    by_contra! small
    apply hbig.not_ge
    calc
      w.d^B ≤ ((4*c)*a)^B := Nat.pow_le_pow_left hscale B
      _ = (4*c)^B*a^B := mul_pow ..
      _ ≤ (4*c)^B*(C*m^P) := Nat.mul_le_mul_left _ small
      _ ≤ (4*c)^B*(C*w.n^P) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hmn P))
      _ = _ := (mul_assoc ..).symm
  have occ := (hC m a J hm reg hden).resolve_right (fun ho => hout (hmono f hside ho))
  let : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  obtain ⟨v,hv,g,hg⟩ := realizes_row (T := T) (Y := Y) (X := X)
    ⟨hstart,hstop⟩ hq occ f hside inMask (by
      intro x y hxy hx
      -- The reverse order would put both endpoints on the guard side.
      have directed := (edge hxy).resolve_right (fun rev => w.H.apart (f.toHom.map_adj hxy)
        (hx.trans (((memT _).mp (keep _ rev).1).1).symm))
      obtain ⟨ht,hy,_,_,hd⟩ := keep _ directed
      exact ⟨ht,hy,hd⟩)
  exact blocked v hv ⟨g,hg⟩

end E571
