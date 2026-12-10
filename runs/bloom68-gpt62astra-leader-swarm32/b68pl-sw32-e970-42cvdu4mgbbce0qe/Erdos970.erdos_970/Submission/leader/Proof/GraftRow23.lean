import Submission.Proof.ShellGraft23
import Submission.Proof.GraftFiscal23
import Submission.Proof.L23
import Submission.Proof.CloseArm20

/-! The actual natural row, one coherent lift and its pair of retained frost sums.
The total gcd/Möbius truncation error is o(H), uniformly in all phases and hosts.
The retained sums are intentionally left explicit; no cancellation is assumed. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.Graft23
open Finset Real Filter HostFreeze29 ArmSupport23 HostArm20 Host20 CRT23
open scoped Classical
noncomputable section

def colors (h : ℚ) (r : ℕ → ℤ) : Set ℕ := {p | Matched h r p}

def bandPalette {H al ah : ℝ} {h : ℚ} {r : ℕ → ℤ} {T : Finset ℕ}
    (hT : T ⊆ band H al ah h r) : Palette :=
  ⟨colors h r,T,fun _ hp ↦ Nat.prime_of_mem_primesLE (mem_filter.1 (hT hp)).1,
    fun _ hp ↦ (matched_iff (Nat.prime_of_mem_primesLE (mem_filter.1 (hT hp)).1)).2 (mem_filter.1 (hT hp)).2.2⟩

/-- The same lift works for every choice of the tags, every `a`, and all allowed
pure factors up to `Z`. `Z` can be enlarged to cover even whole dyadic cells. -/
theorem realize {B Z : ℕ} (hBZ : B≤Z) (h : ℚ) (r : ℕ → ℤ) :
    ∃ b:ℤ, ∃ L : Lift Z h.den h.num b B.primesLE (colors h r),
      Data h.den h.num b B.primesLE (colors h r) ∧ ∀ p∈B.primesLE,Int.ModEq p L.c (r p) := by
  have hp (p) (hm : p∈B.primesLE) := Nat.prime_of_mem_primesLE hm
  obtain ⟨b,hb⟩ := Masked23.crt_translate B.primesLE hp r
  have hred : IsCoprime h.num (h.den:ℤ) := Int.isCoprime_iff_nat_coprime.2 (by simpa using h.reduced)
  have hD := data_of_phases (F:=colors h r) hred hp r hb (fun _ _ ↦ Iff.rfl)
  obtain ⟨L⟩ := lift_exists (M:=Z) hD (fun p hm ↦ (Nat.le_of_mem_primesLE hm).trans hBZ)
  exact ⟨b,L,hD,fun p hm ↦ (L.phase p hm).trans (hb p hm)⟩

/-- A one-sided frozen cross in the actual radii, for the alpha-tag set `T`.
The extension uses exactly the unmatched factors through `safe H`. -/
def rowShell {H : ℕ} (rad al ah ξ : ℝ) {h : ℚ} {r : ℕ → ℤ} {T : Finset ℕ}
    (hT : T ⊆ band H al ah h r) (a lift : ℤ) : ℝ :=
  shellCross (bandPalette hT) (safe H) (cut H rad) (upper H rad) (layerCut H rad) ⌊(H:ℝ)^ξ⌋₊
    (fun q ↦ Masked23.clippedErr a H (anchor a h.num h.den) q lift)

/-- Final natural-row front. No `ε` loss after division by the shell's main term,
only an arbitrary `ε H` truncation error at the raw level. Neither an assumed
coefficient bound nor a CRT oracle survives. In particular `∃b,L` precedes any
choice of origin, tag set, off-part threshold exponent, or upper tag exponent. -/
theorem actual_eventually {rad al ε : ℝ} (hb : 0≤rad) (hal : 0<al) (he : 0<ε) :
    ∀ᶠ H : ℕ in atTop, ∀ (h : ℚ) (r : ℕ→ℤ) (Z : ℕ), safe H ≤ Z →
      ∃ b:ℤ, ∃ L : Lift Z h.den h.num b (safe H).primesLE (colors h r),
        Data h.den h.num b (safe H).primesLE (colors h r) ∧
        (∀p∈(safe H).primesLE, Int.ModEq p L.c (r p)) ∧
        ∀ (a : ℤ) (ah ξ : ℝ) (T : Finset ℕ) (hT : T ⊆ band H al ah h r),
        |cross a H (anchor a h.num h.den) L.c (extension H rad ξ T (off H h r)) (safe H) (cut H rad) (upper H rad) -
          rowShell rad al ah ξ hT a L.c| ≤ ε*H := by
  obtain ⟨c,hc,h⟩ := abs_cross
  have hn : Tendsto ((↑):ℕ→ℝ) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hn.eventually (budget_eventually hb hc hal he)] with H hQ
  intro q r Z hZ
  obtain ⟨b,L,hD,hL⟩ := realize hZ q r
  refine ⟨b,L,hD,hL,fun a ah ξ T hT ↦ ?_⟩
  have htag (p : ℕ) (hp : p∈T) : max (jlen (cut H rad) (upper H rad)) (layerCut H rad) < p := by
    rw [jlen,max_eq_right hQ.j_le_layer]
    exact_mod_cast hQ.layer_small.trans ((mem_filter.1 (hT hp)).2.1)
  exact (h (bandPalette hT) hQ.cut_pos (hQ.cut_safe.trans hQ.safe_upper) hQ.safe_upper hQ.layer_pos htag
    a H (anchor a q.num q.den) L.c).trans hQ.total_fee

/-- Convert an estimate on the (one) signed combination of retained sums to the
requested uniform bound for the genuine high/high error. The caller may bound
the two frozen sums separately, not necessarily their coefficient signs. -/
theorem cross_of_shell {H : ℕ} {rad al ah ξ ε C : ℝ} {h : ℚ} {r : ℕ → ℤ} {a s : ℤ}
    {T : Finset ℕ} (hT : T ⊆ band H al ah h r)
    (hclose : |cross a H (anchor a h.num h.den) s (extension H rad ξ T (off H h r)) (safe H) (cut H rad) (upper H rad) -
        rowShell rad al ah ξ hT a s| ≤ ε*H)
    (hs : rowShell rad al ah ξ hT a s ≤ C*H) :
    cross a H (anchor a h.num h.den) s (extension H rad ξ T (off H h r)) (safe H) (cut H rad) (upper H rad) ≤ (C+ε)*H := by
  have hh := (abs_le.1 hclose).2
  linarith only [hh,hs]

#print axioms realize
#print axioms actual_eventually
#print axioms cross_of_shell
end
end Erdos970.Graft23
