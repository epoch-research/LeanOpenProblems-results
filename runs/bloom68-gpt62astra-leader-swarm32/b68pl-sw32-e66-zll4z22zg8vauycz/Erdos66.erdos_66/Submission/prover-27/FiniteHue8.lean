import Submission.ChordOrient14
import Submission.HueInv2
import Submission.HueFamilies16
import Submission.HueOrient2
import Submission.SlopeSafe2
import Submission.ShortKernel25
import Submission.GlobalHue29
import Submission.Signed3

/-! # Prime-field hue from a separating finite-order table

On a fixed slope-sum layer, orient every nontrivial equal-hue pair against one such
reference pair. The lift and auxiliary reductions force the exceptional left-label set
to have cardinality at most `4 * sqrt m + 3`.
-/

namespace Erdos66.PrimeHue

open ChordHue HueCoeff Roll Finset Filter
noncomputable section

/-- A single prime tableau with a prepared chord hue gives the required natural-number
coloring of all finite slope layers. -/
theorem hueOK_of_ready {k m p ℓ Q : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
    [NeZero (2 : GaloisField ℓ 2)] (hk : 0 < k)
    (slope : ℕ → ℕ) (u : Fin k → ℤ) (hfor : ∀ i, u i = (slope i : ℤ))
    (hlayer : ∀ i j r t : Fin k, (i:ℕ)+j = (r:ℕ)+t → u i + u j = u r + u t)
    {G : Finset (Idx (Fin k))} (T : PairTable u G) (πp : T.M.R →+* ZMod p)
    (hDp : (T.D : ZMod p) ≠ 0) (hDℓ : (T.D : GaloisField ℓ 2) ≠ 0)
    (hmask : ∀ e, e ∈ G ↔ IsSquare ((ratioA u e : ZMod p) * (ratioB u e : ZMod p)))
    (hp0 : ∀ i, (u i : ZMod p) ≠ 0) (hpsum : ∀ i j, (u i : ZMod p) + u j ≠ 0)
    (hℓ0 : ∀ i, (u i : GaloisField ℓ 2) ≠ 0)
    (hℓsum : ∀ i j, (u i : GaloisField ℓ 2) + u j ≠ 0)
    (hinj : Function.Injective fun i => (u i : GaloisField ℓ 2))
    {L : ZMod p → T.M.R} {coarse : ZMod p → Fin Q}
    (P : Ready ℓ p m T.finBasis T.V L coarse)
    (hsec : ∀ z, πp (L z) = z)
    (hchord : ∀ i j x y v t, coarse x = coarse y → coarse v = coarse t → x+y = v+t →
      πp (T.V i)*(x-y) = πp (T.V j)*(v-t) → L x + L y = L v + L t ∧
      T.V i*(L x-L y) = T.V j*(L v-L t)) :
    Factor3.hueOK p k m 4 slope := by
  classical
  let H (i : Fin k) := P.hue (u i : GaloisField ℓ 2)
  apply NatHue.hueOK_of_norm_families hk slope H
  · intro i; simpa only [hfor,Int.cast_natCast] using hp0 i
  · simpa only [Fintype.card_fin] using P.palette_le
  intro h X Y B j r htot hc
  let i : B → Fin k := fun z => z.1
  let e : B → Idx (Fin k) := fun z => cmpIdx i j z r
  have hz (z : B) : u (i z) + u (j z) = u (i r) + u (j r) :=
    hlayer _ _ _ _ ((htot z).trans (htot r).symm)
  have htp (z : B) : (u (i z) : ZMod p)+u (j z) = (u (i r) : ZMod p)+u (j r) := by
    simpa only [Int.cast_add] using congrArg (fun a : ℤ => (a : ZMod p)) (hz z)
  have htℓ (z : B) : (u (i z) : GaloisField ℓ 2)+u (j z) = (u (i r) : GaloisField ℓ 2)+u (j r) := by
    simpa only [Int.cast_add] using congrArg (fun a : ℤ => (a : GaloisField ℓ 2)) (hz z)
  obtain ⟨w,g,-,hg⟩ := T.orient_family πp hDp hmask i j r (S:=X) (T:=Y) H
    (fun z => hp0 (i z)) (hpsum _ _) htp (by
      simpa only [i, hfor, Int.cast_natCast] using hc)
  let d (z : B) := T.lam πp (e z) * g
  have hs (z : B) : e z ∈ G ∧ w+d z ≠ w-d z ∧ H (i z) (w+d z) = H (i z) (w-d z) := hg z
  exact P.card_oriented πp hsec hchord r e w d (hs r).2.1 ((T.D:ZMod p)*g)
    (fun z => T.scaled_chord πp hDp (e z) w g)
    (fun z => (u (i z) : GaloisField ℓ 2)) (hinj.comp Subtype.val_injective)
    (fun l z => T.lam (P.red l) (e z)) _ _ _ (hℓsum (i r) (j r))
    (div_ne_zero (hℓ0 (j r)) (hℓ0 (i r))) (div_ne_zero hDℓ (NeZero.ne 2))
    (fun l z => T.lam_ne_zero (P.red l) hDℓ (e z))
    (fun l z => T.red_V (P.red l) hDℓ (e z))
    (fun l z => (T.label_identity (P.red l) hDℓ (hs z).1 (hℓ0 (i z)) (hℓ0 (i r))).trans (htℓ z))
    (fun z => (hs z).2.2)

/-- Once a radical table is fixed, all lift/auxiliary-field constants stabilize
independently of the main prime. -/
private theorem threshold_of_table {k m : ℕ} (hk : 0 < k) (hm : 0 < m)
    (slope : ℕ → ℕ) (u : Fin k → ℤ) (hfor : ∀ i, u i = (slope i : ℤ))
    (hpos : ∀ i, 0 < u i) (hinj : Function.Injective u)
    (hlayer : ∀ i j r t : Fin k, (i:ℕ)+j = (r:ℕ)+t → u i + u j = u r + u t)
    (G : Finset (Idx (Fin k))) (T : PairTable u G) :
    ∃ N : ℕ, ∀ p > N, ∀ (_ : Fact p.Prime) (_πp : T.M.R →+* ZMod p),
      (T.D : ZMod p) ≠ 0 → (∀ e, e ∈ G ↔ IsSquare ((ratioA u e : ZMod p) * (ratioB u e : ZMod p))) →
      Factor3.hueOK p k m 4 slope := by
  classical
  have ha := ratioA_ne_zero u (fun i => (hpos i).ne')
  have hb := ratioB_ne_zero u (fun i => (hpos i).ne')
  obtain ⟨C,-,hC⟩ := exists_short_kernel_bound T.finBasis
  obtain ⟨K,Q,N₀,-,-,hL⟩ := HueLift.exists_global_lift_hue T.rank_pos T.finBasis T.V hC
  let cutoff := max T.badPrimeBound (slopeBound u)
  have prep := ChordHue.exists_radix_data T.rank_pos hm Q K cutoff T.finBasis T.V
    (fun ell hp hell => (T.auxFin ell ((le_max_left ..).trans_lt hell) ha hb).2)
  rcases eventually_atTop.mp prep with ⟨N₁,hprep⟩
  refine ⟨max (max N₀ N₁) (max 2 (slopeBound u)), ?_⟩
  intro p hp hprime πp hd hmask
  have hp₀ : N₀ ≤ p := by omega
  have hp₁ : N₁ ≤ p := by omega
  have hp₂ : 2 < p := by omega
  have h₂p : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (by rw [ringChar.eq _ p]; omega)
  obtain ⟨L,coarse,hsec,hsize,hchord⟩ := hL p hp₀ hprime.out h₂p πp
  obtain ⟨ell,hell,hℓcut,⟨P⟩⟩ := hprep p hp₁ (ZMod p) L coarse hsize
  have hℓbp : T.badPrimeBound < ell := (le_max_left ..).trans_lt ((le_max_right ..).trans_lt hℓcut)
  have hℓsb : slopeBound u < ell := (le_max_right ..).trans_lt ((le_max_right ..).trans_lt hℓcut)
  have hℓ₂ : 2 < ell := (le_max_left ..).trans_lt hℓcut
  let : NeZero (2 : GaloisField ell 2) := ⟨Ring.two_ne_zero (by rw [ringChar.eq _ ell]; omega)⟩
  obtain ⟨hp0,hpsum,-⟩ := slope_bound_spec hpos hinj (show slopeBound u < p by omega) (ZMod p)
  obtain ⟨hl0,hlsum,hlinj⟩ := slope_bound_spec hpos hinj hℓsb (GaloisField ell 2)
  exact hueOK_of_ready hk slope u hfor hlayer T πp hd (T.auxFin ell hℓbp ha hb).1 hmask
    hp0 hpsum hl0 hlsum hlinj P hsec hchord

/-- The finite prime-field coloring exists at every sufficiently large prime
for any finite positive, injective list of slopes affine in the label. -/
theorem eventually_hueOK {k m : ℕ} (hk : 0 < k) (hm : 0 < m)
    (slope : ℕ → ℕ) (u : Fin k → ℤ) (hfor : ∀ i, u i = (slope i : ℤ))
    (hpos : ∀ i, 0 < u i) (hinj : Function.Injective u)
    (hlayer : ∀ i j r t : Fin k, (i:ℕ)+j = (r:ℕ)+t → u i + u j = u r + u t) :
    ∀ᶠ p : ℕ in atTop, p.Prime → Factor3.hueOK p k m 4 slope := by
  classical
  choose N hT using threshold_of_table hk hm slope u hfor hpos hinj hlayer
  obtain ⟨P,hP⟩ := HueCoeff.exists_threshold (ratioA u) (ratioB u)
    (ratioA_ne_zero u (fun i => (hpos i).ne')) (ratioB_ne_zero u (fun i => (hpos i).ne')) N
  filter_upwards [eventually_ge_atTop P] with p hp hprime
  let hp' : Fact p.Prime := ⟨hprime⟩
  obtain ⟨G,T,hN,hD,⟨πp⟩,hmask⟩ := hP p hp hp'
  exact hT G T p hN hp' πp hD hmask

/-- The signed-prime menu used on a rolling factor has a valid hue for every
sufficiently large prime. This is independent of the choice of signs. -/
theorem eventually_hueOK_signed {k m : ℕ} (hk : 0 < k) (hm : 0 < m) :
    ∀ᶠ p : ℕ in atTop, p.Prime → Factor3.hueOK p k m 4 (Erdos66Template.signSlope k) := by
  let a := Erdos66Template.signStride k
  have ha : 2 ≤ a := by
    dsimp [a,Erdos66Template.signStride]
    have := Nat.factorial_pos k
    nlinarith [sq_nonneg (k.factorial - 1:ℤ)]
  obtain ⟨hpos,hinj,hlayer⟩ := apSlope_data (k:=k) ha
  exact eventually_hueOK hk hm (Erdos66Template.signSlope k) (apSlope a)
    (fun _ => rfl) hpos hinj hlayer

end
end Erdos66.PrimeHue
