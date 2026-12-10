import Submission.CapSampling
import Submission.CapGraftBounded
import Submission.CapGraftHelpers

/-! The two screened grafts give uniform little-o pair-count estimates on prepared
`H`-free graphs. These corollaries keep the oriented relation arbitrary. -/
namespace Cap713.Sample
open Finset SimpleGraph Filter
open scoped Classical
noncomputable section

/-- Uniform bounded-pool estimate, with the order threshold independent of the graph
and the ordered pair relation. Isolated vertices are allowed. -/
theorem eventually_sparse_many_aux (η β a b : ℝ) (hη : 0 < η) (hβ : 0 < β) (ha : 0 < a)
    (hb : 0 < b) (K : ℕ) (C : ℝ → ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (G : Graph n) (R : Fin n → Fin n → Prop), H.Free G →
      (∀ x, 0 < G.degree x → a*Real.sqrt n ≤ G.degree x) → (∀ x, G.degree x ≤ b*Real.sqrt n) →
      (∀ r : ℝ, 0 < r → ∀ x, (hot G r x).card ≤ C r) →
      (∀ x y, R x y → t ≤ code G x y ∧ code G x y ≤ K) →
      (∀ x y, R x y → ∃ l, η*Real.sqrt n ≤ (validAux G x y l).card) →
      ((univ.filter fun xy : Fin n × Fin n => R xy.1 xy.2).card : ℝ) < β*(n:ℝ)^2 := by
  classical
  let h := (graftSize : ℝ)^2
  have hh : 0 ≤ h := sq_nonneg _
  let τ := η / (h+1)
  have hτ : 0 < τ := div_pos hη (by positivity)
  have hτ' : h*τ < η := by
    dsimp only [τ]; rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]; linarith only [hη]
  filter_upwards [eventually_screen τ 1 β a b hτ zero_lt_one hβ ha hb K C, sqrt_eventually η h hη]
    with n hscreen hn
  intro G R hfree hlo hhi hC hc hm; apply lt_of_not_ge; intro hdense
  obtain ⟨cfg⟩ := hscreen G R (fun _ => ∅) hlo hhi hC hdense hc (fun _ => empty_subset _)
  exact hfree ⟨copyOfBoundedPool cfg K η hη hτ' hn hc hm⟩

/-- Uniform two-helper estimate, including prescriptions which fail to be valid on
unrelated sources. Clipping to the punctured hot list is used *only* for sampling:
on every related source the two prescribed helpers survive. -/
theorem eventually_sparse_two_helpers (γ β a b : ℝ) (hγ : 0 < γ) (hβ : 0 < β) (ha : 0 < a)
    (hb : 0 < b) (C : ℝ → ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (G : Graph n) (R : Fin n → Fin n → Prop) (u₁ u₂ : Fin n → Fin n), H.Free G →
      (∀ x, 0 < G.degree x → a*Real.sqrt n ≤ G.degree x) → (∀ x, G.degree x ≤ b*Real.sqrt n) →
      (∀ r : ℝ, 0 < r → ∀ x, (hot G r x).card ≤ C r) →
      (∀ x y, R x y → code G x y = t+1 ∧ u₁ x ≠ u₂ x ∧
        ∀ u ∈ ({u₁ x, u₂ x} : Finset _), γ*Real.sqrt n ≤ code G x u ∧ 2 ≤ ((pool G x y).filter (G.Adj u)).card) →
      ((univ.filter fun xy : Fin n × Fin n => R xy.1 xy.2).card : ℝ) < β*(n:ℝ)^2 := by
  classical
  filter_upwards [eventually_screen 1 γ β a b zero_lt_one hγ hβ ha hb (t+1) C,
    sqrt_eventually γ graftSize hγ] with n hscreen hn
  intro G R u₁ u₂ hfree hlo hhi hC hR; apply lt_of_not_ge; intro hdense
  let assist (x : Fin n) := ({u₁ x,u₂ x} : Finset _) ∩ (hot G γ x).erase x
  obtain ⟨cfg⟩ := hscreen G R assist hlo hhi hC hdense
    (fun x y h => by rw [(hR x y h).1]; omega) (fun _ => inter_subset_right)
  apply hfree (nonempty_copy_of_two_helpers cfg γ hn.le ?_)
  intro x y h; obtain ⟨hc,hd,hu⟩ := hR x y h
  have he : assist x = {u₁ x,u₂ x} := inter_eq_left.mpr (by
    intro u hmem; obtain ⟨hcode,_⟩ := hu _ hmem; apply mem_erase.mpr; refine ⟨?_,?_⟩
    · rintro rfl; simp only [code,if_true,Nat.cast_zero] at hcode
      exact (lt_of_le_of_lt (Nat.cast_nonneg graftSize) hn).not_ge hcode
    · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,hcode⟩))
  rw [he]; exact ⟨hc.ge,(card_pair hd).ge,hu⟩

end
end Cap713.Sample
