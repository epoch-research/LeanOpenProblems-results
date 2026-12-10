import Submission.Proof.Cells16
import Submission.Proof.BudgetAPI21

/-!
# Uniform actual-start rarity of repeated-bin sparse histogram tests

We assemble the checked complete-model concentration, its empirical affine
CRT transfer, disjoint color panels, and the actual prime-pattern histogram.
There is no supposition here concerning rarity of a fixed-color event, nor an
assumption that the tiny core slots have their predicted Euler density.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.ActualCost16
open Finset Filter
open scoped Classical
open Panel21 (Arc)
noncomputable section

def shelves (P S : Finset ℕ) (c : ↥P→ℕ) (r : List ℕ) (χ : P→Fin r.length) (h : ℕ→ℝ) :
    List Panel21.Shelf := List.ofFn fun i => ⟨Catalog16.cell P S c r χ i,h (r.get i)⟩

private lemma period_shelves (P S : Finset ℕ) (c : ↥P→ℕ) (r : List ℕ) (χ : P→Fin r.length)
    (h : ℕ→ℝ) (hpos : ∀p∈S,0<p) : Panel21.period (shelves P S c r χ h) ≤ ∏p∈S,p := by
  unfold Panel21.period shelves
  simp only [List.map_ofFn,List.prod_ofFn,Function.comp_apply]
  exact Nat.le_of_dvd (prod_pos hpos) (Cells16.cell_period P S c r χ)

private lemma amount (P S : Finset ℕ) (c : P→ℕ) (r : List ℕ) (χ : P→Fin r.length)
    (h : ℕ→ℝ) (N : ℕ) : Panel21.NH (shelves P S c r χ h) N=N*(r.map h).prod := by
  simp only [Panel21.NH,shelves,List.map_ofFn,List.prod_ofFn,Function.comp_apply]
  exact congrArg ((N:ℝ)*·) (Cells16.mass_ofFn ..)

private theorem ready (P S : Finset ℕ) (C : ℕ) (K : ℝ) (c : P→ℕ) (r : List ℕ)
    (χ : P→Fin r.length) (h : ℕ→ℝ) (hps : ∀p∈S,Nat.Prime p) (hcop : ∀p∈S,C.Coprime p)
    (hh : ∀k∈r, h k ∈ Set.Ioc 0 1)
    (hσ : ∀k∈r,Center16.bin c (Catalog16.mark P S (fun p ↦ 1/(p:ℝ))) k ≤ h k)
    (hsafe : ∀p:P,(p:ℕ)∈S → K≤h (c p)*p) : Panel21.Ready C K (shelves P S c r χ h) := by
  classical
  constructor
  · exact List.pairwise_ofFn.mpr (fun i j hh ↦ Catalog16.cell_disjoint P S c r χ i j hh.ne)
  · intro s hs; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hs
    exact fun p hp ↦ hps p ((Catalog16.cell_sub P S c r χ i) hp |> mem_inter.mp |>.2)
  · intro s hs; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hs
    exact fun p hp ↦ hcop p ((Catalog16.cell_sub P S c r χ i) hp |> mem_inter.mp |>.2)
  · intro s hs; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hs; exact (hh _ (r.get_mem i)).1
  · intro s hs; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hs; exact (hh _ (r.get_mem i)).2
  · intro s hs; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hs
    exact (Cells16.cell_density P S c r χ i).trans (hσ _ (r.get_mem i))
  · intro s hs; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hs
    intro p hp
    obtain ⟨hpP,hpS,_,he⟩ := (Cells16.mem_cell P S c r χ i).mp hp
    exact he ▸ hsafe ⟨p,hpP⟩ hpS

/-- Actual tiny-core slot set transported to a particular start. -/
def slots {C T:ℕ} [NeZero C] (J : Fin C→Finset ℕ) (i : Fin T) : Finset ℕ :=
  J (Fin.ofNat C i)

/-- The statistic measured on the actual progression, with repeated bin slots
counting distinct primes only and the exact sampled model at the same slots. -/
def dev {C T : ℕ} [NeZero C] (P S : Finset ℕ) (c : P→ℕ) (l : List P) (r : List ℕ)
    (A : Fin C→∀p,Arc p) (J : Fin C→Finset ℕ) (u : Fin C→ℕ→ℝ) (i : Fin T) : ℝ :=
  let α := Fin.ofNat C i
  Catalog16.defect c l r (slots J i) (u α) (fun j ↦ Catalog16.mark P S
    (fun p ↦ if (A α p).hit i j then (1:ℝ) else 0)) (Catalog16.mark P S (fun p ↦ 1/(p:ℝ)))

/-- Positive-power precision and arbitrary power rarity, uniform in every
bounded-cost pattern and every tiny-period-conditioned choice of signed core
weights and affine unit templates. The input bounds are on the FULL sample,
not on samples after coloring. -/
theorem sparse_catalog (m : ℕ) (δ : ℝ) (hd : 0 < δ) : ∃ ν:ℝ, 0 < ν ∧ ∀ R Jmax : ℝ,
    ∀ᶠ w : ℝ in atTop, ∀ (C T : ℕ) [NeZero C] [NeZero T] (N : ℕ) (P S : Finset ℕ)
    (c : P→ℕ) (l : List P) (r : List ℕ) [Nonempty (Fin r.length)] (h : ℕ→ℝ)
    (A : Fin C→∀p,Arc p) (J : Fin C→Finset ℕ) (u : Fin C→ℕ→ℝ),
    l.Nodup → (∀p,p∈l) → l.Pairwise (fun p q ↦ c q≤c p) → r.Pairwise (·≥·) → r.length ≤ m →
    (N:ℝ) ≤ w^Jmax → (∀p∈S,(p:ℝ)≤w^Jmax) → C*(∏p∈S,p) ≤ T →
    (∀p∈S,Nat.Prime p) → (∀p∈S,C.Coprime p) → (∀k∈r,h k∈Set.Ioc 0 1) →
    (∀k∈r,Center16.bin c (Catalog16.mark P S (fun p ↦ 1/(p:ℝ))) k ≤ h k) →
    (∀p:P,(p:ℕ)∈S → w^δ ≤ h (c p)*p) → w^δ ≤ N*(r.map h).prod →
    (∀x,J x ⊆ range N) → (∀x j,j∈J x → |u x j|≤w^ν) →
    ((univ.filter (fun i : Fin T ↦ N*(r.map h).prod/w^ν ≤ |dev P S c l r A J u i|)).card:ℝ) ≤
      T*w^(-R) := by
  obtain ⟨η,hη,hmom⟩ := Panel21.standardized m δ hd
  let ν := η/3
  have hν : 0 < ν := by dsimp [ν]; positivity
  refine ⟨ν,hν,?_⟩
  intro R Jmax
  let k := ⌈R/ν⌉₊
  have hk : R ≤ ν*(k+1:ℕ) := by
    have h := (div_le_iff₀ hν).mp (Nat.le_ceil (R/ν)); dsimp [k]; push_cast; nlinarith
  filter_upwards [hmom Jmax (k+1) (Nat.succ_pos _),eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop hν).eventually_ge_atTop ((m+1:ℝ)^m)] with w H hw hfee C T _ _ N P S c l r _ h A J u
      hl hf ho hr hm hN hPrimeSize hperiod hps hcop hh hdens hsafe hNlow hslots hweights
  have hw0 := zero_lt_one.trans_le hw
  have hrad := Real.rpow_pos_of_pos hw0 ν
  have hK := Real.rpow_pos_of_pos hw0 η
  have hp : (m+1:ℝ)^m*w^ν*w^ν ≤ w^η := by
    calc
      _ ≤ w^ν*w^ν*w^ν := by gcongr
      _ = _ := by rw [←Real.rpow_add hw0,←Real.rpow_add hw0]; congr 1; dsimp [ν]; ring
  let F (i : Fin T) (j p : ℕ) := (A (Fin.ofNat C i) p).hit i j
  have hc := Cells16.priced_catalog P S c l r hl hf ho hr (slots J) (fun i ↦ u (Fin.ofNat C i)) F k m
    (w^η) (w^ν) (N*(r.map h).prod) (w^ν) hm hK hrad hrad ((Real.rpow_pos_of_pos hw0 δ).trans_le hNlow) hp (by
      intro χ
      let L := shelves P S c r χ h
      have hg : Panel21.Ready C (w^δ) L := ready P S C _ c r χ h hps hcop hh hdens hsafe
      have len : L.length ≤ m := by simpa [L,shelves] using hm
      have he := H C T L N A J u len hN (fun s hs p hp' ↦ by
        obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hs
        exact hPrimeSize p (mem_inter.mp (Catalog16.cell_sub P S c r χ i hp')).2)
        ((Nat.mul_le_mul_left _ (period_shelves P S c r χ h (fun p hp ↦ (hps p hp).pos))).trans hperiod) hg
        (by rwa [amount]) hslots (fun x j hj ↦ (hweights x j hj).trans (Real.rpow_le_rpow_of_exponent_le hw
          (by dsimp [ν]; linarith)))
      rw [show Panel21.NH L N=N*(r.map h).prod from amount P S c r χ h N] at he
      simp only [L,Panel21.dev,Panel21.obs,Panel21.density,shelves,List.map_ofFn,List.prod_ofFn,
        Function.comp_apply] at he
      exact he)
  apply hc.trans
  rw [div_eq_mul_inv, ← Real.rpow_mul_natCast hw0.le, ← Real.rpow_neg hw0.le]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hw (neg_le_neg hk)) (Nat.cast_nonneg T)

/-- The core survivor function is core-periodic, but the physical slot endpoints
need not be. Even the union of the exceptions over all possible cuts has the
requested relative power saving; the cutoff pair may depend on the full start. -/
theorem with_cut (m : ℕ) (δ : ℝ) (hd : 0 < δ) : ∃ ν:ℝ, 0 < ν ∧ ∀ R Jmax : ℝ,
    ∀ᶠ w : ℝ in atTop, ∀ (C T : ℕ) [NeZero C] [NeZero T] (N : ℕ) (P S : Finset ℕ)
    (c : P→ℕ) (l : List P) (r : List ℕ) [Nonempty (Fin r.length)] (h : ℕ→ℝ)
    (A : Fin C→∀p,Arc p) (J : Fin C→Finset ℕ) (u : Fin C→ℕ→ℝ),
    l.Nodup → (∀p,p∈l) → l.Pairwise (fun p q ↦ c q≤c p) → r.Pairwise (·≥·) → r.length ≤ m →
    (N+1:ℝ) ≤ w^Jmax → (∀p∈S,(p:ℝ)≤w^Jmax) → C*(∏p∈S,p) ≤ T →
    (∀p∈S,Nat.Prime p) → (∀p∈S,C.Coprime p) → (∀k∈r,h k∈Set.Ioc 0 1) →
    (∀k∈r,Center16.bin c (Catalog16.mark P S (fun p ↦ 1/(p:ℝ))) k ≤ h k) →
    (∀p:P,(p:ℕ)∈S → w^δ ≤ h (c p)*p) → w^δ ≤ N*(r.map h).prod →
    (∀x,J x ⊆ range N) → (∀x j,j∈J x → |u x j|≤w^ν) →
    ((univ.filter (fun i : Fin T ↦ ∃a b:Fin (N+1), N*(r.map h).prod/w^ν ≤
      |dev P S c l r A (Panel21.cut J a b) u i|)).card:ℝ) ≤ T*w^(-R) := by
  obtain ⟨ν,hν,hm⟩ := sparse_catalog m δ hd
  refine ⟨ν,hν,?_⟩
  intro R Jmax
  filter_upwards [hm (R+2*Jmax) Jmax,eventually_ge_atTop (1:ℝ)] with w hw hw1 C T _ _ N P S c l r _ h A J u
    hl hf ho hr hm hN hPrimeSize hperiod hps hcop hh hdens hsafe hNlow hslots hweights
  have hw0 := zero_lt_one.trans_le hw1
  let Z (a b : Fin (N+1)) (i : Fin T) := N*(r.map h).prod/w^ν ≤ |dev P S c l r A (Panel21.cut J a b) u i|
  have ht : 0 < (T:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne T)
  have loc (a b : Fin (N+1)) : Panel21.Pr (Z a b) ≤ w^(-(R+2*Jmax)) := by
    have hcard := hw C T N P S c l r h A (Panel21.cut J a b) u hl hf ho hr hm
      (by linarith) hPrimeSize hperiod hps hcop hh hdens hsafe hNlow
      (fun x ↦ (filter_subset ..).trans (hslots x)) (fun x j hj ↦ hweights x j (mem_filter.mp hj).1)
    rw [Panel21.Pr_card_fin] at hcard
    exact (mul_le_mul_iff_right₀ ht).mp hcard
  have hU (a : Fin (N+1)) : Panel21.Pr (fun i ↦ ∃b, Z a b i) ≤ (N+1:ℝ)*w^(-(R+2*Jmax)) := by
    refine (Panel21.Pr_exists _).trans ?_
    exact (sum_le_sum (fun b _ ↦ loc a b)).trans_eq (by simp)
  have heq := Panel21.Pr_card_fin (fun i : Fin T ↦ ∃ a b : Fin (N+1), Z a b i)
  convert heq.trans_le (c := (T:ℝ)*w^(-R)) ?_ using 1
  · congr 2; ext i; simp only [mem_filter,mem_univ,true_and,Z]
  apply mul_le_mul_of_nonneg_left _ ht.le
  calc
    _ ≤ (N+1:ℝ)*((N+1:ℝ)*w^(-(R+2*Jmax))) := (Panel21.Pr_exists _).trans
      ((sum_le_sum (fun a _ ↦ hU a)).trans_eq (by simp))
    _ ≤ w^Jmax*(w^Jmax*w^(-(R+2*Jmax))) := by gcongr
    _ = _ := by rw [←Real.rpow_add hw0,←Real.rpow_add hw0]; congr 1; ring

end
end Erdos970.ActualCost16
