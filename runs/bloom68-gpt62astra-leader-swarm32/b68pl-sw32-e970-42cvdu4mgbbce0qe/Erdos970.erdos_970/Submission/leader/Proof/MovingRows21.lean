import Submission.Proof.PanelRates21

/-!
# Uniform empirical estimates with non-periodic cuts

Endpoint rounding in a prime-conditioned interval can change the set of
eligible slots with the actual large-prime offset. These endpoints need
not be periodic on the tiny core. We bound the union of ALL endpoint
choices on a single row, not just a fixed prefix.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true


set_option maxHeartbeats 1000000
noncomputable section
open Finset Filter
open scoped BigOperators Classical
namespace Erdos970.Panel21

def cut {c : ℕ} (S : Fin c→Finset ℕ) (a b : ℕ) (x : Fin c) : Finset ℕ :=
  (S x).filter fun j => a ≤ j ∧ j < b

lemma pow_tail {α : Type*} [Fintype α] (f : α→ℝ) (k : ℕ) {a : ℝ} (ha : 0<a) :
    Pr (fun x => a < |f x|) ≤ avg (fun x => |f x|^k)/a^k := by
  rw [le_div_iff₀ (pow_pos ha _),mul_comm]; unfold Pr; rw [←avg_mul]; apply avg_le; intro x
  split_ifs with h
  · simpa using pow_le_pow_left₀ ha.le h.le k
  · simpa only [mul_zero] using pow_nonneg (abs_nonneg (f x)) k

lemma Pr_card_fin {T:ℕ} [NeZero T] (f : Fin T→Prop) : (((univ : Finset (Fin T)).filter f).card:ℝ) = T*Pr f := by
  have ht : (0:ℝ)<T := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne T))
  simp only [Pr,avg,Fintype.card_fin,sum_boole]; field_simp

/-- Any fixed power of rarity, on every genuinely affordable pattern,
including simultaneous arbitrary prefix or suffix cuts. No density
assumption is made on any colored sub-bin. -/
theorem maximal_power (m : ℕ) (δ : ℝ) (hd : 0<δ) : ∃ ε:ℝ, 0<ε ∧ ∀ R J:ℝ,
    ∀ᶠ w : ℝ in atTop, ∀ (c T : ℕ) [NeZero c] [NeZero T] (L : List Shelf) (N : ℕ)
    (A : Fin c → ∀p,Arc p) (S : Fin c→Finset ℕ) (u : Fin c→ℕ→ℝ), L.length ≤ m →
    (N+1:ℝ) ≤ w^J → (∀s∈L, ∀p∈s.primes, (p:ℝ) ≤ w^J) → c*period L ≤ T →
    Ready c (w^δ) L → w^δ ≤ NH L N → (∀x, S x ⊆ range N) → (∀ x j, j∈S x → |u x j| ≤ w^ε) →
    Pr (fun i : Fin T => ∃ a b : Fin (N+1), NH L N/w^ε < |dev L A (cut S a b) u i|) ≤ w^(-R) := by
  obtain ⟨η,hη,hm⟩ := standardized m δ hd
  let ε := η/2
  have he : 0<ε := by dsimp [ε]; linarith
  refine ⟨ε,he,?_⟩; intro R J
  let k := ⌈(R+2*J)/ε⌉₊+1
  have hk : 0<k := Nat.succ_pos _
  have hKR : R+2*J ≤ ε*k := by
    have h := (div_le_iff₀ he).mp (Nat.le_ceil ((R+2*J)/ε)); dsimp [k]; push_cast; nlinarith
  filter_upwards [hm J k hk,eventually_ge_atTop (1:ℝ)] with w hw' hw c T _ _ L N A S u hlen hN hp hP H hr hS hu
  have hw0 : 0<w := lt_of_lt_of_le zero_lt_one hw
  have hew : w^ε ≤ w^η := Real.rpow_le_rpow_of_exponent_le hw (by dsimp [ε]; linarith)
  have hNH : 0 < NH L N := (Real.rpow_pos_of_pos hw0 _).trans_le hr
  have hR : 0 < NH L N /w^ε := div_pos hNH (Real.rpow_pos_of_pos hw0 _)
  have hpwr (aa bb: Fin (N+1)) : Pr (fun i : Fin T => NH L N/w^ε < |dev L A (cut S aa bb) u i|) ≤ w^(-ε*k) := by
    have hx := hw' c T L N A (cut S aa bb) u hlen (by linarith) hp hP H hr (fun x => Subset.trans (filter_subset _ _) (hS x))
      (fun x j hj => (hu x j (mem_filter.mp hj).1).trans hew)
    refine (pow_tail _ k hR).trans (le_trans (div_le_div_of_nonneg_right hx (pow_pos hR _).le) ?_)
    have hvv : (NH L N/w^η)/(NH L N/w^ε) = w^(-ε) := by
      rw [show -ε=ε-η by dsimp [ε]; ring,Real.rpow_sub hw0]
      field_simp
    rw [←div_pow,hvv,←Real.rpow_mul_natCast hw0.le]
  have hU (a:Fin (N+1)) : Pr (fun i : Fin T => ∃ b:Fin (N+1), NH L N/w^ε < |dev L A (cut S a b) u i|) ≤
      (N+1:ℝ)*w^(-ε*k) :=
    (Pr_exists _).trans (by grw [sum_le_sum (fun b _ => hpwr a b)]; simp)
  calc
    _ ≤ (N+1:ℝ)*((N+1:ℝ)*w^(-ε*k)) := (Pr_exists _).trans (by grw [sum_le_sum (fun a _ => hU a)]; simp)
    _ ≤ w^J*(w^J*w^(-ε*k)) := by gcongr
    _ = w^(J+(J+-ε*k)) := by simp only [Real.rpow_add hw0]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hw (by linarith)

theorem varying_catalog (m : ℕ) (δ : ℝ) (hd : 0<δ) : ∃ ε:ℝ, 0<ε ∧ ∀ R J:ℝ,
    ∀ᶠ w : ℝ in atTop, ∀ (c T : ℕ) [NeZero c] [NeZero T] (L : List Shelf) (N : ℕ)
    (A : Fin c → ∀p,Arc p) (S : Fin c→Finset ℕ) (u : Fin c→ℕ→ℝ) (lo hi : Fin T→Fin (N+1)), L.length ≤ m →
    (N+1:ℝ) ≤ w^J → (∀s∈L, ∀p∈s.primes, (p:ℝ) ≤ w^J) → c*period L ≤ T →
    Ready c (w^δ) L → w^δ ≤ NH L N → (∀x, S x ⊆ range N) → (∀ x j, j∈S x → |u x j| ≤ w^ε) →
    ((univ.filter (fun i : Fin T => NH L N/w^ε < |dev L A (cut S (lo i) (hi i)) u i|)).card:ℝ) ≤ T*w^(-R) := by
  obtain ⟨ε,he,hm⟩ := maximal_power m δ hd; refine ⟨ε,he,?_⟩; intro R J
  filter_upwards [hm R J] with w hw c T _ _ L N A S u lo hi hlen hN hp hP H hr hS hu
  rw [Pr_card_fin]; refine mul_le_mul_of_nonneg_left ((Pr_mono (fun i hh => ?_)).trans (hw c T L N A S u hlen hN hp hP H hr hS hu)) (Nat.cast_nonneg _)
  exact ⟨lo i,hi i,hh⟩

end Erdos970.Panel21
