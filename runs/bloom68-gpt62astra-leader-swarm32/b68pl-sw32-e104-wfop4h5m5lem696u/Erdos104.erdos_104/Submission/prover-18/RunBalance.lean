import Submission.RunStop

/-! Large near-optimal configurations cannot always possess another almost-full tangent
child, even though every individual step may have errors. Cumulative exceptional losses are
only tested once on the full run leading to the stopping endpoint. -/
namespace Erdos104.RunExits
open Filter Relation
noncomputable section
variable {X : Type*}
namespace Diagram
variable (D : Diagram X)

def Attains (v : ℝ) := ∀ N : ℕ, ∃ x, N≤(D.p x).size ∧ v ≤ (D.p x).density

def envelope : ℝ := sSup {v | D.Attains v}

theorem asymptote {d : ℕ} (hcap : ∀ x, (D.p x).Caps d) {δ : ℝ} (hδ : D.Attains δ) :
    δ ≤ D.envelope ∧ D.envelope ≤ (d:ℝ)^3 ∧
    (∀ α > 0, ∃ N : ℕ, ∀ x, N ≤ (D.p x).size → (D.p x).density ≤ D.envelope+α) ∧
    (∀ α > 0, ∀ N : ℕ, ∃ x, N≤(D.p x).size ∧ D.envelope-α < (D.p x).density) := by
  let s := {v | D.Attains v}
  have ht (v : ℝ) (h : v ∈ s) : v ≤ (d:ℝ)^3 := by
    obtain ⟨x,_,hx⟩ := h 0
    exact hx.trans ((D.p x).ceiling (hcap x))
  have hb : BddAbove s := ⟨(d:ℝ)^3,fun _ hv => ht _ hv⟩
  have hne : s.Nonempty := ⟨δ,hδ⟩
  have h₀ : δ ≤ D.envelope := le_csSup hb hδ
  refine ⟨h₀,csSup_le hne (fun a ha => ht a ha),?_,?_⟩
  · intro α hp; by_contra! h
    have hs : D.envelope+α ∈ s := fun N => by obtain ⟨x,hx,hv⟩ := h N; exact ⟨x,hx,le_of_lt hv⟩
    have hle : D.envelope+α ≤ D.envelope := le_csSup hb hs
    linarith
  · intro α hp N
    have hx : ∃ a ∈ s, D.envelope-α < a := by
      by_contra! h
      have hle : D.envelope ≤ D.envelope-α := csSup_le hne h
      linarith
    obtain ⟨a,ha,he⟩ := hx; obtain ⟨x,hn,hv⟩ := ha N; exact ⟨x,hn,he.trans_le hv⟩

/-- Aggregate spill assumption with a *fixed root*, even for runs of unbounded length.
It is only requested up to the small cumulative loss `2η`; geometric arguments may use
any normalization or arbitrary fixed choice of reference center along the run. -/
def Cumulative (d : ℕ) (η : ℝ) := ∀ γ > 0, ∃ N : ℕ, ∀ x y, N ≤ (D.p x).size →
    D.Run η x y → (D.p x).loss (D.p y) ≤ 2*η →
    ((D.p x).m:ℝ) - (D.p y).m ≤ d * (D.p x).pairLoss (D.p y) + γ * (D.p x).size^2

/-- At any sufficiently small fixed modal cutoff, unbounded-density failure yields
arbitrarily large *balanced* nodes arbitrarily close to the supremal cubed density.
Sharper split rules or a geometric classification can now be used at just those nodes. -/
theorem balanced_extremizers {d : ℕ} (hd : 0<d) (hcap : ∀ x, (D.p x).Caps d) {δ : ℝ}
    (hδ : 0<δ) (hf : D.Attains (2*δ)) {η : ℝ} (hη : 0<η) (heta : η ≤ 1/4)
    (hcut : 36*(d:ℝ)^3*η ≤ δ) (herr : D.Cumulative d η) :
    ∀ r > 0, ∀ N : ℕ, ∃ y, N ≤ (D.p y).size ∧ D.envelope-r < (D.p y).density ∧ D.Balanced η y := by
  obtain ⟨hlo,_,hu,hl⟩ := D.asymptote hcap hf
  intro r hr N
  let t := min (r/4) (min (δ/2) (δ*η/12))
  have ht : 0<t := by dsimp [t]; positivity
  have ht₁ : t≤r/4 := min_le_left ..
  have ht₂ : t≤δ/2 := (min_le_right ..).trans (min_le_left ..)
  have ht₃ : t≤δ*η/12 := (min_le_right ..).trans (min_le_right ..)
  let γ := t*δ/(6*(d:ℝ)^5)
  have hγ : 0<γ := by dsimp [γ]; positivity
  have hco : (6*(d:ℝ)^5/δ)*γ=t := by dsimp [γ]; field_simp [hδ.ne',(Nat.cast_pos.mpr hd : (0:ℝ)<d).ne']
  obtain ⟨Nu,hNu⟩ := hu t ht
  obtain ⟨Ng,hNg⟩ := herr γ hγ
  obtain ⟨x,hx,hDx⟩ := hl t ht (2 * max (max N Nu) Ng)
  obtain ⟨y,hy,he,hend⟩ := D.stopping hη.le x
  have hn := D.inside_run hy
  have hem : (D.p x).loss (D.p y) ≤ 1/2 := by linarith only [he,heta]
  have hsize := (D.p x).keep_size (D.p y) hn
  have hs : ((D.p x).size:ℝ)/2 ≤ (D.p y).size := by
    have h := mul_le_mul_of_nonneg_right hem (Nat.cast_nonneg (D.p x).size : 0≤((D.p x).size:ℝ))
    linarith only [h,hsize]
  have hsn : (D.p x).size ≤ 2*(D.p y).size := by exact_mod_cast (by linarith only [hs] : ((D.p x).size:ℝ) ≤ 2*(D.p y).size)
  have hyN : N≤(D.p y).size := by omega
  have hyU := hNu y (by omega)
  have hD : δ≤(D.p x).density := by linarith only [hlo,hDx,ht₂,hδ]
  have hc : 18*(d:ℝ)^3*((D.p x).loss (D.p y)) ≤ δ := by
    have hc := mul_le_mul_of_nonneg_left he (by positivity : 0≤18*(d:ℝ)^3)
    linarith only [hcut,hc]
  have hgain := (D.p x).gain (D.p y) (hcap x) hn hδ hD hγ.le (hNg x y (by omega) hy he) hem hc
  rw [hco] at hgain
  refine ⟨y,hyN,?_,hend.resolve_left ?_⟩
  · have he' := mul_nonneg hδ.le ((D.p x).loss_nonneg _ hn)
    linarith only [hgain,hDx,ht₁,he',hr]
  · intro hlarge
    have h := mul_le_mul_of_nonneg_left hlarge hδ.le
    linarith only [hgain,hyU,ht₃,h,hDx,ht]

/-- An admissible modal threshold always exists, uniformly in the asymptotic family. -/
theorem choose_cut {d : ℕ} (hd : 0<d) {δ : ℝ} (h : 0<δ) :
    ∃ η : ℝ, 0<η ∧ η≤1/4 ∧ 36*(d:ℝ)^3*η≤δ := by
  refine ⟨min (1/4) (δ/(36*(d:ℝ)^3)),by positivity,min_le_left ..,?_⟩
  have hh := (le_div_iff₀ (by positivity : 0<36*(d:ℝ)^3)).mp (min_le_right (1/4) (δ/(36*(d:ℝ)^3)))
  linarith only [hh]

end Diagram
end
end Erdos104.RunExits
