import Submission.E571.PathTools

/-! Counting retained walks terminating in the exceptional sets of the row cores. -/
noncomputable section
open SimpleGraph Function Filter
open scoped Classical BigOperators Topology
namespace Erdos571.Upper.PathTools

theorem card_sigma_le {I : Type*} [Finite I] {Z : I → Type*} [∀ j, Finite (Z j)]
    {B : ℕ} (h : ∀ j, Nat.card (Z j) ≤ B) : Nat.card (Sigma Z) ≤ Nat.card I * B := by
  let := Fintype.ofFinite I
  rw [Nat.card_sigma]; simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => h j)

variable {β : ℝ} (H : HostSeq β)

/-- Code a retained walk by its row end, its adjacent pivot, its lost end, and
one of at most `B` retained walks from lost end to pivot. -/
theorem card_retained_lost (i r : ℕ) (good : (Fin (r+1) → H.V i) → Prop) {B M : ℕ}
    (hB : ∀ u v, Nat.card {p : Path r →g H.G i // good p ∧ p 0 = u ∧ p (Fin.last r) = v} ≤ B)
    (D : H.V i → Finset (H.V i)) (hD : ∀ b, (D b).card ≤ M) :
    Nat.card {f : Path (r+1) →g H.G i // good (f ∘ dropLast r) ∧ f 0 ∈ D (f (Fin.last (r+1)))} ≤
      H.n i * ((H.K * H.d i) * (M * B)) := by
  let Bucket (u w : H.V i) := {p : Path r →g H.G i // good p ∧ p 0 = u ∧ p (Fin.last r) = w}
  let Row (b w : H.V i) := (u : D b) × Bucket u.val w
  let Pivot (b : H.V i) := (w : (H.G i).neighborSet b) × Row b w.val
  let Code := (b : H.V i) × Pivot b
  let X := {f : Path (r+1) →g H.G i // good (f ∘ dropLast r) ∧ f 0 ∈ D (f (Fin.last (r+1)))}
  let encode (x : X) : Code :=
    ⟨x.val (Fin.last (r+1)),⟨x.val (Fin.last r).castSucc,(adj_last x.val).symm⟩,
      ⟨x.val 0,x.prop.2⟩, x.val.comp (dropLast r).toHom, x.prop.1, rfl, by simp⟩
  let report : Code → (Path r →g H.G i) × H.V i := fun z => (z.2.2.2.val,z.1)
  have hin : Injective encode := fun _ _ he => Subtype.ext (ext_dropLast
    (congrArg (fun z => (report z).1) he) (congrArg (fun z => (report z).2) he))
  have hrow (b w) : Nat.card (Row b w) ≤ M*B :=
    (card_sigma_le (fun u : D b => hB u.val w)).trans (Nat.mul_le_mul_right _ (by simpa using hD b))
  have hpiv (b) : Nat.card (Pivot b) ≤ (H.K*H.d i)*(M*B) :=
    (card_sigma_le (fun w : (H.G i).neighborSet b => hrow b w.val)).trans (Nat.mul_le_mul_right _ (by
      rw [Nat.card_eq_fintype_card,card_neighborSet_eq_degree]; exact H.degHi i b))
  exact (Nat.card_le_card_of_injective encode hin).trans (by simpa only [Nat.card_fin] using card_sigma_le hpiv)

/-- Quantitative loss on the original scaffold: `K^(r+1) L B / J`, without
conditioning on any row or endpoint pair. -/
theorem mass_retained_lost (r J L B : ℕ) (hJ : 0 < J) (good : ∀ i, (Fin (r+1) → H.V i) → Prop)
    (hB : ∀ i u v, Nat.card {p : Path r →g H.G i // good i p ∧ p 0 = u ∧ p (Fin.last r) = v} ≤ B)
    (D : ∀ i, H.V i → Finset (H.V i)) (hD : ∀ i b, J*(D i b).card ≤ L * (H.K * H.d i)^r) (i : ℕ) :
    H.mass (Path (r+1)) (fun i f => good i (f ∘ dropLast r) ∧ f 0 ∈ D i (f (Fin.last (r+1)))) i ≤
      (H.K : ℝ)^(r+1) * L * B / J := by
  let Δ := H.K * H.d i
  let M := (L * Δ^r) / J
  let X := {f : Path (r+1) →g H.G i // good i (f ∘ dropLast r) ∧ f 0 ∈ D i (f (Fin.last (r+1)))}
  have hM : M * J ≤ L * Δ^r := Nat.div_mul_le_self ..
  have hc : Nat.card X ≤ H.n i * (Δ * (M * B)) := card_retained_lost H i r (good i) (hB i) (D i)
    (fun b => (Nat.le_div_iff_mul_le hJ).mpr (by simpa only [Nat.mul_comm J] using hD i b))
  have hh : Nat.card X * J ≤ H.n i * Δ^(r+1) * L * B := calc
    _ ≤ H.n i * (Δ * (M * B)) * J := Nat.mul_le_mul_right _ hc
    _ = H.n i * Δ * B * (M*J) := by ring
    _ ≤ H.n i * Δ * B * (L*Δ^r) := Nat.mul_le_mul_left _ hM
    _ = _ := by rw [pow_succ]; ring
  unfold HostSeq.mass
  rw [Nat.card_fin, Nat.add_sub_cancel]
  apply (div_le_div_iff₀ (H.scale_pos _ _) (by exact_mod_cast hJ)).mpr
  calc
    (Nat.card X : ℝ) * J ≤ (H.n i : ℝ) * ((H.K : ℝ) * H.d i)^(r+1) * L * B := by exact_mod_cast hh
    _ = _ := by rw [mul_pow, HostSeq.scale]; ring

/-- A positive denominator can always be chosen after all the constant losses. -/
theorem exists_large_div (C : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∃ J : ℕ, 0 < J ∧ C / (J : ℝ) < δ := by
  obtain ⟨n,hn⟩ := exists_nat_gt (C / δ)
  refine ⟨n+1,by omega,(div_lt_iff₀ (by positivity)).mpr ?_⟩
  have := (div_lt_iff₀ hδ).mp hn
  push_cast; linarith

end Erdos571.Upper.PathTools
