import Submission.RadicalColor
import Submission.DesignFamily

/-! # The signed-curvature coloring specialized to the mixed-radix layer -/
namespace Erdos66.Design

open Filter

/-- The hash for one local design, using all (possibly repeated) curvature
labels and one additional prescribed nonsquare, the last progression label. -/
theorem hash (R L : ℕ) (hR : 0<R) (_hL : 0<L) (w : LabelSetup.Word (R^4)) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], LabelSetup.AtPrime (R^4) p w.σ →
      ∃ K : ℕ, ∃ H : ZMod p → Fin K, 0<K ∧
        Real.log ((16*K:ℕ):ℝ) ≤ ((2*AuxCalibrate.gapLoss+1)/(R:ℝ)^6) * Real.log p ∧
        Separates (value (R^4) (L^2)) H (2*(2*R^3-1)) := by
  let T := R^4
  let t := T*L^2*L^2
  let v := value T (L^2)
  let ρ := Labels.val (T+1) T
  let pos (i : Fin t) := decide (w.σ (i.val%T)=1)
  have hm : 0<R^6 := pow_pos hR _
  have hd : R^6 ≤ (R^3)^2 := by rw [←pow_mul]
  have hρ : 0<ρ := Labels.val_one_le _ _
  have hv i : 0<v i := Labels.val_one_le _ _
  filter_upwards [RadicalColor.eventually_signed_color v pos ρ hv hρ (R^6) (R^3) 16 hm hd (by decide)] with p h
  intro hp hw
  have hdum := quadraticChar_neg_one_iff_not_isSquare.mpr hw.dummy
  have hχρ : legendreSym p ρ = -1 := by
    simpa only [legendreSym,Int.cast_natCast,ρ,T,LabelSetup.a] using hdum
  have hs (i : Fin t) : legendreSym p (v i) = if pos i then 1 else -1 := by
    have hχ := hw.chi (i.val%T) (Nat.mod_lt _ (pow_pos hR 4))
    have he : legendreSym p (v i) = w.σ (i.val%T) := by
      simpa only [legendreSym, Int.cast_natCast, LabelSetup.a,T,v,value] using hχ
    cases w.sign (i.val%T) with
    | inl h' => simp [he,pos,h']
    | inr h' => simp [he,pos,h']
  obtain ⟨K,hK,H,hlog,hsep⟩ := h hχρ hs
  exact ⟨K,H,hK,by simpa only [Nat.cast_pow] using hlog,hsep⟩

end Erdos66.Design
