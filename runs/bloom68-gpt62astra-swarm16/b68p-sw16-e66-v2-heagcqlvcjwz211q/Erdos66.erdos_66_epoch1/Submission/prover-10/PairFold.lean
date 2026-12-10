import Submission.StreamCore

/-! # Folding weighted ordered representations onto a half antidiagonal -/

namespace Erdos66.Stream.PairFold
open Finset

theorem twice_half_eq (S : Finset (ℕ × ℕ)) (f : ℕ × ℕ → ℝ)
    (hs : ∀ z ∈ S, z.swap ∈ S) (hf : ∀ z ∈ S, f z.swap = f z) :
    2 * (∑ z ∈ S with z.1 ≤ z.2, f z) = (∑ z ∈ S, f z) + ∑ z ∈ S with z.1 = z.2, f z := by
  classical
  have hflip : (∑ z ∈ S, if z.1 ≤ z.2 then f z else 0) =
      ∑ z ∈ S, if z.2 ≤ z.1 then f z else 0 := by
    refine sum_bij' (fun z _ => z.swap) (fun z _ => z.swap) hs hs (by simp) (by simp) ?_
    intro z hz
    simp [hf z hz]
  rw [two_mul, sum_filter, sum_filter]
  conv_lhs => rhs; rw [hflip]
  rw [←sum_add_distrib,←sum_add_distrib]
  refine sum_congr rfl fun z _ => ?_
  rcases lt_trichotomy z.1 z.2 with h|h|h
  · simp [h.le,h.ne,h.not_ge]
  · simp [h]
  · simp [h.le,h.ne',h.not_ge]

theorem diag_sum_le_one {S : Finset (ℕ × ℕ)} {n : ℕ} (hs : S ⊆ antidiagonal n)
    {f : ℕ × ℕ → ℝ} (hf : ∀ z ∈ S, z.1 = z.2 → f z ≤ 1) :
    ∑ z ∈ S with z.1 = z.2, f z ≤ 1 := by
  classical
  have h : (S.filter fun z : ℕ×ℕ => z.1=z.2).card ≤ 1 := by
    rw [card_le_one]; intro z hz w hw
    have hz' := mem_filter.mp hz
    have hw' := mem_filter.mp hw
    have hn := mem_antidiagonal.mp (hs hz'.1)
    have hm := mem_antidiagonal.mp (hs hw'.1)
    exact Prod.ext (by omega) (by omega)
  calc
    _ ≤ ∑ _z ∈ S.filter (fun z : ℕ×ℕ => z.1=z.2), (1:ℝ) := sum_le_sum fun z hz => hf z (mem_filter.mp hz).1 (mem_filter.mp hz).2
    _ = ((S.filter (fun z : ℕ×ℕ => z.1=z.2)).card:ℝ) := by simp
    _ ≤ (1:ℝ) := by exact_mod_cast h

/-- Raw ordered rows, determined using a specified internal stage index. -/
noncomputable def ordered (C : Configuration) (idx : ℕ → ℕ) (R : ℕ → ℕ → Prop) (n : ℕ) : Finset (ℕ × ℕ) := by
  classical exact (antidiagonal n).filter fun z => C.accept (idx z.1) z.1 ∧ C.accept (idx z.2) z.2 ∧ R (idx z.1) (idx z.2)

lemma mem_ordered {C : Configuration} {idx : ℕ → ℕ} {R : ℕ → ℕ → Prop} {n : ℕ} {z : ℕ×ℕ} :
    z ∈ ordered C idx R n ↔ z.1+z.2=n ∧ C.accept (idx z.1) z.1 ∧ C.accept (idx z.2) z.2 ∧ R (idx z.1) (idx z.2) := by
  classical simp [ordered]

lemma ordered_swap {C : Configuration} {idx : ℕ → ℕ} {R : ℕ → ℕ → Prop} (hs : ∀ ⦃i j⦄, R i j → R j i) {n : ℕ} :
    ∀ z ∈ ordered C idx R n, z.swap ∈ ordered C idx R n := by
  intro z hz
  obtain ⟨hn,h1,h2,hr⟩ := mem_ordered.mp hz
  exact mem_ordered.mpr ⟨(Nat.add_comm ..).trans hn,h2,h1,hs hr⟩

noncomputable def lowerPairs (C : Configuration) (i j n : ℕ) : Finset (ℕ × ℕ) :=
  (C.rawPairs i j n).filter fun z => z.1≤z.2

/-- Criterion allowing a stage-pair list to omit empty rows. -/
def Represents (C : Configuration) (idx : ℕ → ℕ) (R : ℕ → ℕ → Prop) (n : ℕ) (T : Finset (ℕ × ℕ)) : Prop :=
  ∀ x y, C.accept (idx x) x → C.accept (idx y) y → x+y=n → x≤y → (R (idx x) (idx y) ↔ (idx x,idx y)∈T)

/-- Group the half-row by increasing endpoint stages. `f` can include any mark mask. -/
theorem half_group (C : Configuration) {idx : ℕ → ℕ} {R : ℕ → ℕ → Prop} (n : ℕ) (T : Finset (ℕ × ℕ))
    (hidx : ∀ i a, C.accept i a → idx a = i) (hT : Represents C idx R n T)
    (f : (ℕ × ℕ) → (ℕ × ℕ) → ℝ) :
    (∑ z ∈ ordered C idx R n with z.1 ≤ z.2, f (idx z.1,idx z.2) z) =
      ∑ ij ∈ T, ∑ z ∈ lowerPairs C ij.1 ij.2 n, f ij z := by
  classical
  let S := (ordered C idx R n).filter fun z => z.1≤z.2
  let id2 (z : ℕ×ℕ) := (idx z.1,idx z.2)
  have hmem (z) (hz:z∈S) : id2 z ∈ T := by
    obtain ⟨hz,hxy⟩ := mem_filter.mp hz
    obtain ⟨hn,hx,hy,hR⟩ := mem_ordered.mp hz
    exact (hT _ _ hx hy hn hxy).mp hR
  have hrow (ij) (hij:ij∈T) : (S.filter fun z => id2 z=ij) = lowerPairs C ij.1 ij.2 n := by
    ext z
    simp only [S,lowerPairs,mem_filter,mem_ordered,Configuration.mem_rawPairs]
    constructor
    · rintro ⟨⟨⟨hn,hx,hy,_⟩,hle⟩,hij'⟩; subst ij
      exact ⟨⟨hn,hx,hy⟩,hle⟩
    · rintro ⟨⟨hn,hx,hy⟩,hle⟩
      have e1 := hidx _ _ hx
      have e2 := hidx _ _ hy
      have e : id2 z=ij := Prod.ext e1 e2
      rw [←e1] at hx
      rw [←e2] at hy
      refine ⟨⟨⟨hn,hx,hy,(hT _ _ hx hy hn hle).mpr ?_⟩,hle⟩,e⟩
      change id2 z ∈ T; rwa [e]
  calc
    _ = ∑ z ∈ S, ∑ ij ∈ T, if id2 z=ij then f ij z else 0 := by
      apply sum_congr rfl; intro z hz; rw [sum_ite_eq,if_pos (hmem z hz)]
    _ = ∑ ij ∈ T, ∑ z ∈ S, if id2 z=ij then f ij z else 0 := sum_comm
    _ = _ := by exact sum_congr rfl fun ij hij => by rw [←sum_filter,hrow ij hij]

/-- The two weighted estimates needed from ordered and marked rows. -/
theorem ordered_fold (C : Configuration) {idx : ℕ → ℕ} {R : ℕ → ℕ → Prop} (hs : ∀ ⦃i j⦄, R i j → R j i)
    (n : ℕ) (T : Finset (ℕ × ℕ)) (hidx : ∀ i a, C.accept i a → idx a = i) (hT : Represents C idx R n T)
    (f : (ℕ × ℕ) → (ℕ × ℕ) → ℝ) (hf : ∀ z ∈ ordered C idx R n,
      f (idx z.2,idx z.1) z.swap = f (idx z.1,idx z.2) z)
    (h0 : ∀ z ∈ ordered C idx R n, z.1=z.2 → 0 ≤ f (idx z.1,idx z.2) z)
    (h1 : ∀ z ∈ ordered C idx R n, z.1=z.2 → f (idx z.1,idx z.2) z ≤ 1) :
    let S := ordered C idx R n
    let H := ∑ ij ∈ T, ∑ z ∈ lowerPairs C ij.1 ij.2 n, f ij z
    (∑ z ∈ S, f (idx z.1,idx z.2) z) ∈ Set.Icc (2*H-1) (2*H) := by
  classical
  dsimp
  let S := ordered C idx R n
  let F (z : ℕ×ℕ) := f (idx z.1,idx z.2) z
  have h := twice_half_eq S F (ordered_swap hs) hf
  have h₀ : 0 ≤ ∑ z ∈ S with z.1=z.2, F z := sum_nonneg fun z hz => h0 z (mem_filter.mp hz).1 (mem_filter.mp hz).2
  have h₁ := diag_sum_le_one (n:=n) (S:=S) (f:=F) (fun _ hz => mem_antidiagonal.mpr (mem_ordered.mp hz).1) h1
  change 2 * (∑ z ∈ ordered C idx R n with z.1 ≤ z.2, f (idx z.1,idx z.2) z) = _ at h
  rw [half_group C n T hidx hT f] at h
  constructor <;> linarith

end Erdos66.Stream.PairFold
