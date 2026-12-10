import Submission.EDigit
import Submission.EGlue
import Submission.ESignatures
import Submission.ETables
import Submission.EParams

/-! ## Coloring the interval

The arithmetic progressions are compressed to signatures to select moduli and
base bits. The sparse tables are then chosen using two different families of
tests: quadratic templates for local mixing, and the actual progressions for
bounding the effects of the corrections. -/

namespace E138
open Filter Finset
open scoped Classical

private theorem card_edges_le (N k : ℕ) : Fintype.card (Edge N k) ≤ N^2 := by
  calc
    _ ≤ Fintype.card (Fin N × Fin N) := Fintype.card_subtype_le _
    _ = _ := by simp [pow_two]

/-- Image of the edge set under an arbitrary map recording the queried sites. -/
private noncomputable def tests {Z : Type*} {N k : ℕ} (f : Edge N k → Finset Z) : Finset (Finset Z) :=
  univ.image f

private theorem mem_tests {Z : Type*} {N k : ℕ} (f : Edge N k → Finset Z) (e : Edge N k) :
    f e ∈ tests f := mem_image_of_mem f (mem_univ e)

private theorem tests_size {Z : Type*} {N k : ℕ} (f : Edge N k → Finset Z)
    (hk : ∀ e, (f e).card ≤ k) (X : Finset Z) (hX : X ∈ tests f) : X.card ≤ k := by
  obtain ⟨e,_,rfl⟩ := mem_image.mp hX
  exact hk e

private theorem tests_budget {Z : Type*} {N k q r : ℕ} (f : Edge N k → Finset Z)
    (hq : 2 ≤ q) (h : N^2 * 2^(2*k) < q^r) :
    ((tests f).card:ℝ)*((2:ℝ)^(2*k)*(1/(q:ℝ))^r) < 1 := by
  have hc : (tests f).card ≤ N^2 := card_image_le.trans ((card_univ ..).le.trans (card_edges_le N k))
  have h' := Dyadic.inv_cost_lt ((Nat.mul_le_mul_right (2^(2*k)) hc).trans_lt h) (by omega)
  simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc] using h'

private theorem last_radius (q r : ℕ) : 1000*q*r ≤ 2*(500*q+1)*r :=
  Nat.mul_le_mul_right r (by omega)

private theorem finite_coloring (B m k : ℕ) (hk : 3 ≤ k) (hm : 1 ≤ m) (hB : 8*k^2+1 < B)
    (V : Params B m k 32 (fun q => 500*q+1)) :
    ∃ color : ℕ → Bool, ∀ e : Edge (B^m) k, ∀ b : Bool, ∃ i, color (value e i) = b := by
  classical
  obtain ⟨U,lab,zval,A,S₀,hcard₀,he⟩ := digit_data B m k hk hm hB
  let R := quadBound B m k
  let w (e : Edge (B^m) k) := lab ∘ value e
  let z (e : Edge (B^m) k) := zval ∘ value e
  let S := S₀.filter (fun s => 0 < s.2 ∧ s.2 ≤ R)
  have hS : S.card ≤ sigBound B m k := (card_filter_le ..).trans hcard₀
  have heS (e : Edge (B^m) k) : (w e,A e) ∈ S :=
    mem_filter.mpr ⟨(he e).1,(he e).2.1,(he e).2.2.1⟩
  obtain ⟨p,g,hpool,hsig⟩ := select_signature_tables (R:=R) (H:=V.H) (T:=V.T) S V.pool
    (card_pos.mp V.hpool_pos) (fun v hv => (V.hpool v hv).1) (by have := V.hT; omega)
    (fun s hs => (mem_filter.mp hs).2)
    ((Nat.mul_le_mul_right _ hS).trans_lt V.primeBudget) (lt_of_le_of_lt (by gcongr) V.fairBudget)
  have hp (y : Fin U) : (p y).Prime ∧ k ≤ p y ∧ p y ≤ V.pmax := by
    have hp := V.hpool _ (hpool y)
    exact ⟨hp.1,hp.2.1.le,hp.2.2⟩
  letI (y : Fin U) : NeZero (p y) := ⟨(hp y).1.ne_zero⟩
  let F y := modSets V.pmax (p y) k V.T
  let X (e : Edge (B^m) k) := midQueries (w e) (z e) p V.pmax (A e)
  have hsmall y : 4*((F y).card:ℝ)*(2:ℝ)^(-((V.T/2:ℕ):ℝ)/(4*V.q₂)) ≤ 1/2 := by
    have hc : (F y).card ≤ (k+1)*(V.pmax+1)^3 := (card_modSets ..).trans <|
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ((hp y).2.2.trans (Nat.le_succ _)) _)
    apply le_trans ?_ V.localMed
    gcongr
  obtain ⟨f,hrob,hfer⟩ := exists_sparse_robust F (tests X) V.q₂ k V.r₂ (V.T/2) V.q2large
    (fun y s hs => by have h := modSets_size (show s ∈ modSets V.pmax (p y) k V.T from hs); omega)
    (tests_size X (fun _ => card_midQueries_le ..)) hsmall (tests_budget X V.q2large V.globMed)
  let base (y : Fin U) (v : Fin (R+1)) := (g y ^^ f y (msite V.pmax (p y) v.val))
  let X' (e : Edge (B^m) k) := lastQueries (w e) (z e) R
  have hsmall' : 2*((intSets R k V.H).card:ℝ)*(2:ℝ)^(-((V.H/2:ℕ):ℝ)/V.q₃) ≤ 1/2 := by
    have hc := card_intSets R k V.H
    apply le_trans ?_ V.localBig
    gcongr
  obtain ⟨l,hmix,hler⟩ := exists_sparse_mixed (fun _ => intSets R k V.H) (tests X') base
    V.q₃ k V.r₃ (V.H/2) V.q3large (fun _ s hs => by have h := intSets_size hs; omega)
    (tests_size X' (fun _ => card_lastQueries_le ..)) (fun _ => hsmall') (tests_budget X' V.q3large V.globBig)
  let color (n : ℕ) := ((g (lab n) ^^ f (lab n) (msite V.pmax (p (lab n)) (zval n))) ^^
    l (lab n) (site R (zval n)))
  refine ⟨color,fun e b => ?_⟩
  have H := he e
  apply edge_hits_both (w e) (z e) p hp H.2.1 H.2.2.1 H.2.2.2.1 H.2.2.2.2
    (show 2 ≤ V.H by have := V.hH; omega) V.q2large (r₂:=V.r₂) (r₃:=V.r₃)
    (by simpa only using V.hRTk) ((last_radius ..).trans V.hRHk) g f l
    ?_ hrob hmix (hfer _ (mem_tests X e)) (hler _ (mem_tests X' e)) b
  intro hno
  have h := hsig _ (heS e) hno
  have eq : sigShort p (w e) (A e) V.T = shortPos (w e) p (A e) V.T := by
    ext i; simp [sigShort,shortPos,goodPos]
  simpa only [badPos,eq] using h

/-- Progressions of length `4^t` in `[0, 2^(C*4^t))` can be simultaneously split
by a two-coloring, for any exponential rate `C` and sufficiently large `t`. -/
theorem dyadic_coloring (C : ℕ) (hC : 0 < C) : ∀ᶠ t : ℕ in atTop, ∃ color : ℕ → Bool,
    ∀ e : Edge ((2^(C*2^t))^(2^t)) (4^t), ∀ b : Bool, ∃ i, color (value e i) = b := by
  filter_upwards [eventually_params C 32 (fun q => 500*q+1) hC (by decide) (fun _ => by omega)] with t h
  exact finite_coloring _ _ _ h.2.1 Nat.one_le_two_pow h.1 h.2.2.some

end E138
