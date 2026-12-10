import Submission.Erdos571Regularize

/-! # Power-law estimate from a link graph on a bounded neighborhood -/

open SimpleGraph Filter Asymptotics Finset
namespace Erdos571.AnchorTransfer

/-- Convenient everywhere upper bound including the finitely many orders below
the eventual extremal estimate. -/
theorem global_upper {A : Type*} (H : SimpleGraph A) (t : ℝ) (ht : 0 ≤ t)
    (h : IsBigO atTop (fun m : ℕ => (extremalNumber m H : ℝ)) (fun m => (m : ℝ)^t)) :
    ∃ B : ℝ, 0 < B ∧ ∀ m : ℕ, (extremalNumber m H : ℝ) ≤ B * (max 1 (m:ℝ)) ^ t := by
  classical
  obtain ⟨c,hc,hc'⟩ := h.exists_pos
  obtain ⟨m₀,hm₀⟩ := eventually_atTop.1 hc'.bound
  let S : ℝ := ∑ i ∈ range m₀, (extremalNumber i H : ℝ)
  have hS : 0 ≤ S := by dsimp [S]; positivity
  refine ⟨c+S, by positivity, fun m => ?_⟩
  by_cases hm : m₀ ≤ m
  · have h' := hm₀ m hm
    dsimp at h'
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)] at h'
    exact h'.trans (mul_le_mul (by linarith) (Real.rpow_le_rpow (by positivity) (le_max_right ..) ht)
      (by positivity) (by positivity))
  · have h' : (extremalNumber m H : ℝ) ≤ S := single_le_sum (f := fun i => (extremalNumber i H : ℝ))
        (fun _ _ => by positivity) (mem_range.2 (lt_of_not_ge hm))
    have h1 : 1 ≤ (max 1 (m:ℝ))^t := Real.one_le_rpow (le_max_left ..) ht
    exact h'.trans ((by linarith : S ≤ c+S).trans (le_mul_of_one_le_right (by positivity) h1))

/-- If a too-dense almost-regular `T`-free graph provides a link obstruction
on at most `2 D` vertices for `H`, with sufficiently many edges on the scale
`D^(k+2)/n`, its extremal exponent transforms by `β ↦ 1/(k+1−β)`. -/
theorem isBigO_of_link_bound {A B : Type*} (H : SimpleGraph A) (T : SimpleGraph B)
    (k : ℕ) (hk : 1 ≤ k) (β : ℝ) (hβ : 0 ≤ β) (hβ' : β < 1)
    (hold : IsBigO atTop (fun n : ℕ => (extremalNumber n H : ℝ)) (fun n => (n:ℝ)^(1+β)))
    (hlink : ∀ K : ℕ, 1 ≤ K → ∃ C D₀ : ℕ,
      ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ),
        D₀ ≤ D → G.IsBipartite → (∀ v, G.degree v ≤ D) → (∀ v, D ≤ K * G.degree v) →
        T.Free G → ∃ m ≤ 2*D, D^(k+2) ≤ C * Fintype.card V * extremalNumber m H) :
    IsBigO atTop (fun n : ℕ => (extremalNumber n T : ℝ))
      (fun n => (n:ℝ)^(1 + 1 / ((k:ℝ)+1-β))) := by
  classical
  let γ : ℝ := (k:ℝ) + 1 - β
  have hkr : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hγ : 0 < γ := by dsimp [γ]; linarith
  obtain ⟨b,hb,hbound⟩ := global_upper H (1+β) (by positivity) hold
  apply Regularize.isBigO_extremalNumber_of_almostRegular T (1/γ) (by positivity)
  intro K hK
  let R := ⌈K⌉₊
  have hR : 1 ≤ R := Nat.ceil_pos.2 hK
  obtain ⟨C,D₀,hlink⟩ := hlink R hR
  let M : ℝ := C * b * 2^(1+β)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  let c : ℝ := (M + 1)^(1/γ) + D₀ + 1
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c,hc,1,?_⟩
  intro V _ G _ hn hbi δ hδ hdeg
  let n := Fintype.card V
  have hn' : (1:ℝ) ≤ n := by dsimp [n]; exact_mod_cast hn
  have : Nonempty V := Fintype.card_pos_iff.mp hn
  let D := G.maxDegree
  obtain ⟨w, hw⟩ := G.exists_maximal_degree_vertex
  have hw' : D = G.degree w := hw
  have hD₁ : δ ≤ (D:ℝ) := hw'.symm ▸ (hdeg w).1
  have hD₂ : (D:ℝ) ≤ K*δ := hw'.symm ▸ (hdeg w).2
  have hpow : 1 ≤ (n:ℝ)^(1/γ) := Real.one_le_rpow hn' (by positivity)
  have hc₀ : (D₀:ℝ)+1 ≤ c := by dsimp [c]; linarith [Real.rpow_nonneg (by positivity : 0 ≤ M+1) (1/γ)]
  have hcD : c ≤ (D:ℝ) := (le_mul_of_one_le_right hc.le hpow).trans (hδ.trans hD₁)
  have hD₀ : D₀ ≤ D := by exact_mod_cast (show (D₀:ℝ) ≤ D by linarith)
  have hDpos : (0:ℝ) < D := hc.trans_le hcD
  have hratio (v : V) : D ≤ R * G.degree v := by
    exact_mod_cast hD₂.trans (mul_le_mul (Nat.le_ceil K) (hdeg v).1
      (hc.trans_le (le_mul_of_one_le_right hc.le hpow) |>.trans_le hδ).le (by positivity))
  by_contra hfree
  obtain ⟨m,hm,hed⟩ := hlink V G D hD₀ hbi G.degree_le_maxDegree hratio hfree
  have hm' : max 1 (m:ℝ) ≤ 2*D := by
    exact max_le (by linarith) (by exact_mod_cast hm)
  have hupper := (hbound m).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) hm' (by positivity : 0 ≤ 1+β)) hb.le)
  have hl : (D:ℝ)^(k+2) ≤ C * (n:ℝ) * (extremalNumber m H : ℝ) := by exact_mod_cast hed
  have hcancel : (D:ℝ)^γ ≤ M * (n:ℝ) := by
    apply le_of_mul_le_mul_right (a := (D:ℝ)^(1+β)) _ (by positivity)
    rw [← Real.rpow_add hDpos]; have heq : γ + (1+β) = ((k+2:ℕ):ℝ) := by dsimp [γ]; push_cast; ring
    rw [heq,Real.rpow_natCast]
    apply hl.trans ((mul_le_mul_of_nonneg_left hupper (by positivity : 0 ≤ (C:ℝ) * n)).trans_eq _)
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hDpos.le]; dsimp [M]; ring
  have hcr : (M+1)^(1/γ) ≤ c := by dsimp [c]; linarith
  have hlow : ((M+1)*(n:ℝ))^(1/γ) ≤ D := by
    rw [Real.mul_rpow (by positivity : (0:ℝ) ≤ M+1) (by positivity)]
    exact (mul_le_mul_of_nonneg_right hcr (by positivity)).trans (hδ.trans hD₁)
  have hfin := Real.rpow_le_rpow (by positivity) hlow hγ.le
  rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hγ.ne', Real.rpow_one] at hfin
  nlinarith

/-- Version with an explicit projected test graph `J`, so that the path
counting argument need not itself refer to `extremalNumber`. -/
theorem upper_of_link_graph {A B : Type*} (H : SimpleGraph A) (T : SimpleGraph B)
    (k : ℕ) (hk : 1 ≤ k) (β : ℝ) (hβ : 0 ≤ β) (hβ' : β < 1)
    (hold : IsBigO atTop (fun n : ℕ => (extremalNumber n H : ℝ)) (fun n => (n:ℝ)^(1+β)))
    (hlink : ∀ K : ℕ, 1 ≤ K → ∃ C D₀ : ℕ,
      ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ),
        D₀ ≤ D → G.IsBipartite → (∀ v, G.degree v ≤ D) → (∀ v, D ≤ K * G.degree v) →
        T.Free G → ∃ (U : Type) (_ : Fintype U) (J : SimpleGraph U) (_ : DecidableRel J.Adj),
            Fintype.card U ≤ 2*D ∧ H.Free J ∧ D^(k+2) ≤ C * Fintype.card V * J.edgeFinset.card) :
    IsBigO atTop (fun n : ℕ => (extremalNumber n T : ℝ))
      (fun n => (n:ℝ)^(1 + 1 / ((k:ℝ)+1-β))) := by
  apply isBigO_of_link_bound H T k hk β hβ hβ' hold
  intro K hK
  obtain ⟨C,D₀,hs⟩ := hlink K hK
  refine ⟨C,D₀,?_⟩
  intro V fV nV G dG D h₀ hbi hdeg hbound hfree
  obtain ⟨U,fU,J,dJ,hU,hJ,hE⟩ := hs V G D h₀ hbi hdeg hbound hfree
  exact ⟨_,hU,hE.trans (Nat.mul_le_mul_left _ (card_edgeFinset_le_extremalNumber hJ))⟩

end Erdos571.AnchorTransfer
