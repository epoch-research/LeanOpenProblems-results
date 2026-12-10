import Submission.E773.ReciprocalRowsGrid
import Submission.E773.SqReturns

/-!
# Concrete budgets for reciprocal rows

All inverse densities and losses are integers; the only scales that must be
large are the explicit dyad size and the noise margin in the quadratic return.
-/
noncomputable section
namespace E773.ReciprocalRowsFinish
open Finset E773.Reciprocal E773.ReciprocalRows E773.ReciprocalRowsGrid

/-- Number of grid samples per frequency period. -/
def oversample (N G T : ℕ) : ℕ := 100*N*(G+3)*T

/-- Number of frequency bins at a gap of normalized energy ≤G and height ≥1/T. -/
def listCost (G T : ℕ) : ℕ := 400*(G+3)*(G+1)*T^3

/-- The box `[-N,N]` case of `gap_lists`, with all grid choices made. -/
theorem physical_lists (N G T : ℕ) (hN : 0 < N) (hT : 0 < T)
    (B : Finset ℤ) (hB : B ⊆ Icc (-(N:ℤ)) (N:ℤ)) (a : E773.Wave) (x : ℤ) :
    ∃ bins : ℤ → Finset ℝ, (∀ r, (bins r).card ≤ listCost G T) ∧
      ∀ r, incEnergy B N a (r*x) ≤ (G:ℝ) → ∀ s : ℝ, 1/(T:ℝ) ≤ ‖wigner B N a (r*x) s‖ →
        ∃ c ∈ bins r, AlmostInt (1/(N:ℝ)) (s-c) := by
  let F := oversample N G T
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  have hTr : (0:ℝ) < T := by exact_mod_cast hT
  have hG : (0:ℝ) ≤ G := Nat.cast_nonneg _
  have hF : 3*N ≤ F := calc
    3*N = 3*N*1*1 := by ring
    _ ≤ 100*N*(G+3)*T := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right N (by decide)) (by omega)) hT
  have hFpos : 0 < F := by omega
  have hFr : (0:ℝ) < F := by exact_mod_cast hFpos
  have hFE : (F:ℝ) = 100*(N:ℝ)*((G:ℝ)+3)*T := by dsimp [F,oversample]; push_cast; rfl
  have hbox (z : ℤ) (hz : z ∈ B) : |(z:ℝ)| ≤ N := by
    exact_mod_cast abs_le.mpr (mem_Icc.mp (hB hz))
  have hgap (z : ℤ) (hz : z ∈ B) (w : ℤ) (hw : w ∈ B) : |w-z| < (F:ℤ) := by
    have h₁ := mem_Icc.mp (hB hz); have h₂ := mem_Icc.mp (hB hw)
    rw [abs_lt]; omega
  have hcard : (B.card:ℝ)/(N:ℝ) ≤ 3 := by
    apply (div_le_iff₀ hNr).2
    have hh : B.card ≤ 2*N+1 := by
      have h' := card_le_card hB; rw [Int.card_Icc] at h'; omega
    exact_mod_cast (show B.card ≤ 3*N by omega)
  have hsize : 4*((F:ℝ)/N)*G ≤ (listCost G T:ℝ)*(1/(T:ℝ))^2 := by
    calc
      _ = 400*((G:ℝ)+3)*(G:ℝ)*T := by rw [hFE]; field_simp; ring
      _ ≤ 400*((G:ℝ)+3)*((G:ℝ)+1)*T := by gcongr; linarith
      _ = _ := by unfold listCost; push_cast; field_simp
  have hres : (2*Real.pi*(N:ℝ))*(1/(F:ℝ))*((B.card:ℝ)/N+G) ≤ (1/(T:ℝ))/2 := by
    calc
      _ ≤ (2*4*(N:ℝ))*(1/(F:ℝ))*(3+G) := by gcongr; exact Real.pi_lt_four.le
      _ = 8/(100*(T:ℝ)) := by rw [hFE]; field_simp; ring
      _ ≤ _ := by field_simp; norm_num
  obtain ⟨bins,hJ,hb⟩ := gap_lists hFpos B (N:ℝ) (N:ℝ) a x (listCost G T) hNr hNr.le
    (by positivity : (0:ℝ) < 1/(T:ℝ)) hgap hbox hsize hres
  refine ⟨bins,hJ,?_⟩
  intro r hr s hs; obtain ⟨c,hc,hd⟩ := hb r hr s hs
  exact ⟨c,hc,hd.mono (one_div_le_one_div_of_le hNr (by exact_mod_cast (show N ≤ F by omega)))⟩

/-- Inverse density available in each surviving `(gap,bin)` fiber. -/
def richInv (P J : ℕ) : ℕ := 16*P*J

private lemma cut_density {Y P J : ℕ} (ha : 0 < 8*P*J) (hy : 8*P*J ≤ Y) :
    Y ≤ richInv P J * cut Y P J := by
  let d := 8*P*J
  have h1 : 0 < Y/d := Nat.div_pos hy ha
  have h₂ := Nat.lt_div_mul_add (a:=Y) (b:=d) ha
  have h₃ : d ≤ Y/d*d := by simpa only [one_mul] using Nat.mul_le_mul_right d (show 1 ≤ Y/d from h1)
  change Y ≤ 16*P*J*(Y/d)
  have he : 16*P*J*(Y/d) = Y/d*d+Y/d*d := by dsimp [d]; ring
  rw [he]; omega

/-- Bad pairs in one row. These are the missed gaps charged in `high_energy_card`. -/
def excluded (B : Finset ℤ) (N : ℕ) (a : E773.Wave) (M : Finset ℤ) (x : ℤ) (G : ℕ) :=
  (M ×ˢ M).filter fun p => (G:ℝ) < incEnergy B N a ((p.1-p.2)*x)

/-- These definitions display the successive denominator and error bin losses. -/
def denCost (U : ℕ) : ℕ := 64*U^3
def errorCost (U Q W : ℕ) : ℕ := 1+512*U^5*(2*W+Q)
def interceptCost (P J Q W : ℕ) : ℕ :=
  gridCost (Q * denCost (richInv P J)) (errorCost (richInv P J) Q W)

private def Aerr (U Q W N : ℕ) : ℝ := 512*(U:ℝ)^5*(2*(W:ℝ)+Q)/(N:ℝ)

private lemma res_ok (U Q W N : ℕ) :
    (1/(N:ℝ))+Aerr U Q W N ≤ (errorCost U Q W : ℝ)*(1/(N:ℝ)) := by
  unfold Aerr errorCost; push_cast; exact le_of_eq (by ring)

/-- Exact numeric parameters for the collinear quadratic inverse. -/
private lemma budget_data {Y P J Q W N : ℕ} {M : Finset ℤ}
    (hP : 0<P) (hJ : 0<J) (hN : 0<N) (hbox : M ⊆ Icc (0:ℤ) (Y:ℤ))
    (hlarge : 8*richInv P J ≤ Y) (hnoise : 1024*(richInv P J)^3*(2*W+Q)*Y^4 ≤ N) :
    QuadReturn M (cut Y P J) (denCost (richInv P J))
      (2*(Y:ℝ)*((W:ℝ)*Y/N)+(Q:ℝ)*(Y:ℝ)^2*(1/(N:ℝ))) (Aerr (richInv P J) Q W N) := by
  let U := richInv P J
  have hU : 1 ≤ U := by change 0 < 16*P*J; positivity
  have hPL : 8*P*J ≤ Y := (show 8*P*J ≤ 8*richInv P J by unfold richInv; nlinarith [Nat.zero_le (P*J)]).trans hlarge
  have hL : Y ≤ U*cut Y P J := cut_density (by positivity) hPL
  have hY : 0 < Y := by change 8*U ≤ Y at hlarge; omega
  have hYr : (0:ℝ) < Y := by exact_mod_cast hY
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  let V := 2*(Y:ℝ)*((W:ℝ)*Y/N)+(Q:ℝ)*(Y:ℝ)^2*(1/(N:ℝ))
  have hV : V = (2*(W:ℝ)+Q)*(Y:ℝ)^2/N := by dsimp [V]; ring
  have hv : 0 ≤ V := by dsimp [V]; positivity
  have hsm : 1024*(U:ℝ)^3*V*(Y:ℝ)^2 ≤ 1 := by
    rw [hV,show 1024*(U:ℝ)^3*((2*(W:ℝ)+Q)*(Y:ℝ)^2/N)*(Y:ℝ)^2 =
      (1024*(U:ℝ)^3*(2*(W:ℝ)+Q)*(Y:ℝ)^4)/N by ring,div_le_one hNr]
    exact_mod_cast hnoise
  have hA : 512*(U:ℝ)^5*V/(Y:ℝ)^2 ≤ Aerr U Q W N := by
    apply le_of_eq; rw [hV,Aerr]; field_simp
  intro r S α c
  exact E773.SqReturns.reciprocal_callback hU hlarge hL (fun _ hm => mem_Icc.mp (hbox hm)) hv hsm (le_refl _) hA r α c S

/-- The fully quantified graph-only version. On `S` the intercept is common,
with radius `1/N`, not merely a polynomial multiple of it. -/
theorem of_dense_pairs (M : Finset ℤ) (E : Finset (ℤ × ℤ)) (bins : ℤ → Finset ℝ)
    (N Y P Q J W : ℕ) (s : ℤ → ℝ) (θ β : ℝ) (hN : 0<N) (hY : 0<Y) (hP : 0<P)
    (hQ : 0<Q) (hJ : 0<J) (hM : M ⊆ Icc (0:ℤ) (Y:ℤ)) (he : E ⊆ M ×ˢ M)
    (hdense : Y^2 ≤ P*E.card)
    (hrow : ∀ m ∈ M, AlmostInt ((W:ℝ)*Y/N) ((Q:ℝ)*m*(s m-(m:ℝ)*θ)-β))
    (hb : ∀ r ∈ Icc (-(Y:ℤ)) (Y:ℤ), (bins r).card ≤ J)
    (hcover : ∀ p ∈ E, ∃ T ∈ bins (p.1-p.2),
      AlmostInt (1/(N:ℝ)) ((s p.1-(p.1:ℝ)*θ)-(s p.2-(p.2:ℝ)*θ)-T))
    (hlarge : 8*richInv P J ≤ Y) (hnoise : 1024*(richInv P J)^3*(2*W+Q)*Y^4 ≤ N) :
    ∃ b : ℝ, ∃ S ⊆ M, cut Y P (interceptCost P J Q W) < S.card ∧
      ∀ m ∈ S, AlmostInt (1/(N:ℝ)) (s m-(m:ℝ)*θ-b) := by
  let U := richInv P J
  exact reciprocal_rows_dense M E bins Y P Q J (denCost U) (errorCost U Q W) s θ β
    ((W:ℝ)*Y/N) (1/(N:ℝ)) (Aerr U Q W N) (1/(N:ℝ)) hM he hY hdense hQ (by positivity)
    (by positivity) (by unfold Aerr; positivity) (by positivity) (res_ok ..) hrow hb hcover
    (budget_data hP hJ hN hM hlarge hnoise)

/-- Direct-Wigner ending with **no** bin, collinearity or pair-difference
hypothesis. The only graph-density premise is the explicit room left after
the *number* of exceptional high-energy pairs on this row is paid. There is
no condition on their frequencies. -/
theorem of_wigner (B M : Finset ℤ) (a : E773.Wave) (x : ℤ) (s : ℤ → ℝ)
    (N Y P Q W G T : ℕ) (C η θ β : ℝ) (hN : 0<N) (hY : 0<Y) (hP : 0<P) (hQ : 0<Q)
    (hT : 0<T) (hC : 0<C) (hη : 0≤η) (htest : 1/(T:ℝ) ≤ η^2/(2*C))
    (hB : B ⊆ Icc (-(N:ℤ)) (N:ℤ)) (ha : ∀ z ∉ B, a z = 0)
    (hmass : (∑ z ∈ B, ‖a z‖^2)/(N:ℝ) ≤ C) (hM : M ⊆ Icc (0:ℤ) (Y:ℤ))
    (hh : ∀ m ∈ M, η ≤ ‖wigner B N a (m*x) (s m)‖)
    (hrow : ∀ m ∈ M, AlmostInt ((W:ℝ)*Y/N) ((Q:ℝ)*m*(s m-(m:ℝ)*θ)-β))
    (hroom : (Y:ℝ)^2+(P:ℝ)*(excluded B N a M x G).card ≤
      (P:ℝ)*(η^2*(M.card:ℝ)^2/(2*C^2)))
    (hlarge : 8*richInv P (listCost G T) ≤ Y)
    (hnoise : 1024*(richInv P (listCost G T))^3*(2*W+Q)*Y^4 ≤ N) :
    ∃ b : ℝ, ∃ S ⊆ M, cut Y P (interceptCost P (listCost G T) Q W) < S.card ∧
      ∀ m ∈ S, AlmostInt (1/(N:ℝ)) (s m-(m:ℝ)*θ-b) ∧ η ≤ ‖wigner B N a (m*x) (s m)‖ := by
  let J := listCost G T
  let U := richInv P J
  have hJ : 0 < J := by dsimp [J,listCost]; positivity
  obtain ⟨bins,hb,hfit⟩ := physical_lists N G T hN hT B hB a x
  apply wigner_reciprocal_rows B N a ha (by positivity) M x s C η hC hη hmass hh
    (excluded B N a M x G) bins Y P Q J (denCost U) (errorCost U Q W) θ β
    ((W:ℝ)*Y/N) (1/(N:ℝ)) (Aerr U Q W N) (1/(N:ℝ)) hM hY hroom hQ (by positivity)
    (by positivity) (by unfold Aerr; positivity) (by positivity) (res_ok ..) hrow (fun r _ => hb r)
    _ (budget_data hP hJ hN hM hlarge hnoise)
  intro p hp hgood hw
  have hg : incEnergy B N a ((p.1-p.2)*x) ≤ (G:ℝ) :=
    le_of_not_gt (fun hbad => hgood (mem_filter.mpr ⟨hp,hbad⟩))
  exact hfit _ hg _ (htest.trans hw)

end E773.ReciprocalRowsFinish
