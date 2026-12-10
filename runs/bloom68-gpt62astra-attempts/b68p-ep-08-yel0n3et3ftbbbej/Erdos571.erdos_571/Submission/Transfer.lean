import Submission.DegreeExponent
import Submission.Expansion
import Submission.Regularize
import Submission.Routing
import Submission.WireRouter

/-!
# The anchored-subdivision transfer

Suppose the core has edge exponent `1+β`. A router with branch sets of total
size `O(d)` and `Ω(d^(k+3)/n)` links contains the core once
`d^(k+2-β) ≫ n`. Its private paths then give the upper bound for the next
rooted template. The large-biclique alternative from `routing` always suffices.
-/

noncomputable section
open scoped Classical
open SimpleGraph
namespace Erdos571

private def GoodCopy.push {P : Template} {t : ℕ} {V W : Type}
    {H : SimpleGraph V} {G : SimpleGraph W} (h : GoodCopy P t H) (e : H.Copy G) :
    GoodCopy P t G where
  f := ⟨fun v => e (h.f v), e.injective.comp h.f.injective⟩
  mapEdge i j := e.toHom.map_adj (h.mapEdge i j)
  recolor c hc := h.recolor (c ∘ e) (fun x y hxy => hc (e x) (e y) (e.toHom.map_adj hxy))

/-- Numerical form of the threshold for the dense router. `B` is the path
counting constant and `C` is the extremal constant for the core. -/
private theorem router_scale (k K B d₀ : ℕ) {β C : ℝ}
    (hβ : 0 ≤ β) (hβ' : β < 1) (hC : 0 < C) (hB : 0 < B) (hK : 0 < K) :
    ∃ A : ℝ, ∀ {n d v m : ℕ}, 0 < n → 0 < d →
      A * (n : ℝ)^((k:ℝ) + 2 - β)⁻¹ ≤ d →
      d₀ ≤ d ∧ (v ≤ 2*K*d → d^(k+3) ≤ B*n*m → C * (v:ℝ)^(1+β) < m) := by
  let h : ℝ := (k : ℝ) + 2 - β
  let F : ℝ := C * ((2 : ℝ)*K)^(1+β)
  let A : ℝ := d₀ + B*F + 1
  have h1 : 1 < h := by dsimp [h]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have h0 : 0 < h := by linarith
  have hf : 0 < F := by dsimp [F]; positivity
  have hbf : 0 ≤ (B:ℝ)*F := by positivity
  have ha : 1 ≤ A := by dsimp [A]; linarith [Nat.cast_nonneg (α := ℝ) d₀]
  have hbig : B*F < A^h := lt_of_lt_of_le (by dsimp [A]; linarith [Nat.cast_nonneg (α := ℝ) d₀])
    (Real.self_le_rpow_of_one_le ha h1.le)
  refine ⟨A, ?_⟩
  intro n d v m hn hd hdn
  change A*(n:ℝ)^h⁻¹ ≤ d at hdn
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by positivity
  have hd0 : 0 < (d:ℝ) := by positivity
  have hge : 1 ≤ (n:ℝ)^h⁻¹ := Real.one_le_rpow hn1 (by positivity)
  have hdA : A ≤ d := (le_mul_of_one_le_right (by linarith : 0 ≤ A) hge).trans hdn
  constructor
  · exact_mod_cast (show (d₀:ℝ) ≤ d from le_trans (by dsimp [A]; linarith : (d₀:ℝ) ≤ A) hdA)
  intro hv hm
  have hpower : (B*F) * n < (d:ℝ)^h := calc
    (B*F)*n < A^h*n := mul_lt_mul_of_pos_right hbig hn0
    _ = (A*(n:ℝ)^h⁻¹)^h := by rw [Real.mul_rpow (by linarith : 0 ≤ A) (by positivity), Real.rpow_inv_rpow hn0.le h0.ne']
    _ ≤ (d:ℝ)^h := Real.rpow_le_rpow (by positivity) hdn h0.le
  have hrs : 0 ≤ 1+β := by linarith
  have hex : h + (1+β) = ((k+3 : ℕ) : ℝ) := by simp [h]; ring
  have hcast : (d:ℝ)^(k+3) ≤ (B:ℝ)*n*m := by exact_mod_cast hm
  have hmain : (B:ℝ)*n * (F*(d:ℝ)^(1+β)) < B*n*m := calc
    _ = (B*F*n) * (d:ℝ)^(1+β) := by ring
    _ < (d:ℝ)^h * (d:ℝ)^(1+β) := mul_lt_mul_of_pos_right hpower (Real.rpow_pos_of_pos hd0 _)
    _ = (d:ℝ)^(k+3) := by rw [← Real.rpow_add hd0, hex, Real.rpow_natCast]
    _ ≤ _ := hcast
  have hv' : (v:ℝ) ≤ 2*K*d := by exact_mod_cast hv
  calc
    C * (v:ℝ)^(1+β) ≤ C * ((2:ℝ)*K*d)^(1+β) := by gcongr
    _ = F*(d:ℝ)^(1+β) := by rw [Real.mul_rpow (by positivity : 0 ≤ (2:ℝ)*K) hd0.le]; dsimp [F]; ring
    _ < m := lt_of_mul_lt_mul_left hmain (by positivity)

private theorem transfer_upper {P Q : Template} {k : ℕ} {β : ℝ}
    (hβ : 0 ≤ β) (hβ' : β < 1) (hP : Upper P β)
    (assemble : ∀ t : ℕ, 0 < t → ∀ {W : Type} (G : SimpleGraph W), Wiring P t k G → Nonempty (GoodCopy Q t G)) :
    Upper Q ((k:ℝ)+2-β)⁻¹ := by
  classical
  let h : ℝ := (k:ℝ)+2-β
  have hh : 1 < h := by dsimp [h]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hh' : 0 < h := by linarith
  obtain ⟨K,hK,hreg⟩ := regularize h⁻¹ (inv_pos.mpr hh') ((inv_lt_one₀ hh').mpr hh)
  intro t ht
  obtain ⟨C,hC,old⟩ := hP t ht
  obtain ⟨B,d₀,hB,route⟩ := routing k (Fintype.card (P.V t)) K hK
  obtain ⟨A,scale⟩ := router_scale k K B d₀ hβ hβ' hC hB hK
  obtain ⟨D,hD,hsub⟩ := hreg A
  refine ⟨D,hD,?_⟩
  intro V _ G _ hG
  obtain ⟨n,d,H,hn,hd,⟨e⟩,hdeg,hnd⟩ := hsub G hG
  let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have hmin := (scale (v := 0) (m := 0) hn hd hnd).1
  obtain ⟨R,hR⟩ := route H d hmin hdeg
  have hw : Nonempty (Wiring P t k H) := by
    rcases hR with hfull | ⟨hv,hm⟩
    · exact wire_full R hfull
    · apply wire_dense R old
      exact (scale hn hd hnd).2 hv (by simpa only [Fintype.card_fin] using hm)
  exact ⟨(assemble t ht H hw.some).some.push e⟩

/-- Closure of realizable degree exponents under anchored subdivision. The
incidence density transforms by the same fractional linear map as the upper bound. -/
theorem realizes_step {β : ℝ} (hβ : 0 ≤ β) (hβ' : β < 1) (hr : RealizesDegree β)
    (k : ℕ) : RealizesDegree ((k:ℝ) + 2 - β)⁻¹ := by
  obtain ⟨P,hu,he,hle,heq,hup⟩ := hr
  obtain ⟨Q,hU,hE,assem⟩ := expansion P k he
  refine ⟨Q, ?_, ?_, ?_, ?_, transfer_upper hβ hβ' hup assem⟩
  · rw [hU]; positivity
  · rw [hE]; positivity
  · rw [hU, hE, Nat.add_mul, Nat.one_mul]; omega
  · rw [hU, hE, heq]
    push_cast
    let u : ℝ := Fintype.card P.U
    let e : ℝ := Fintype.card P.E
    have epos : 0 < e := by dsimp [e]; exact_mod_cast he
    have upos : 0 < u := by dsimp [u]; exact_mod_cast hu
    change ((k:ℝ) + 2 - (1 - u / e))⁻¹ = 1 - (u + k*e)/((k+1)*e+u)
    have hp : 0 < ((k:ℝ)+1)*e+u := by positivity
    have ht : (k:ℝ)+2-(1-u/e) = ((k+1)*e+u)/e := by field_simp; ring
    rw [ht, inv_div]
    field_simp [hp.ne']
    ring

end Erdos571
